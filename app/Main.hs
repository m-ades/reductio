{-# LANGUAGE OverloadedStrings #-}

{-|
  The page. The header holds the task, each row is a line, and the corner
  holds the verdict. 'check' judges the table. "Reductio.Feedback" words the
  problems.

  Message flow:

  * Click the task → 'EditTask': the header becomes a text box.
  * The box appears, on load or after 'EditTask' → 'FocusTaskBox': it takes
    focus. The model doesn't change.
  * Type in the box → 'TypeTask': only the text changes.
  * Press Enter in the box → 'ConfirmTask': the text is parsed. If it parses,
    the header shows it, and a new task starts an empty table with no verdict.
    If not, the box stays, the character the error points at is selected, and
    the reason shows under the box.
  * Click a cell → 'CycleValue': blank, T, F, blank.
  * Shift-click a cell, or press C on it → 'ToggleChoice': the value becomes or
    stops being a branch choice, shown underlined.
  * Right-click a cell, or press X on it → 'ToggleCross': adds or removes a ✗.
  * Press T, F, Backspace, or Delete on a cell → 'SetValue'.
  * Press a key on a cell with Ctrl, Cmd, or Alt held → 'NoOp', so browser
    shortcuts such as Ctrl+F still work.
  * Click the corner → 'CycleVerdict': none, closed, open, none, each shown by
    its 'verdictName'. With a verdict, the table shows the result: a green
    outline when accepted, or the problems in red with reasons in the caption
    and tooltips.

  One blank line always ends the table. Writing in it adds a line.
-}
module Main (main) where

import Control.Monad (void)
import Data.Foldable (for_)
import Data.List (dropWhileEnd)
import Data.List.NonEmpty (toList)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust)
import Miso
  ( DOMRef
  , Decoder
  , Effect
  , KeyCode (..)
  , KeyInfo (..)
  , MisoString
  , View
  , at
  , boolProp
  , callFunction
  , component
  , defaultEvents
  , fromMisoString
  , gets
  , io_
  , keyboardEvents
  , modify
  , ms
  , on
  , onCreatedWith
  , preventDefault
  , setSelectionRange
  , startApp
  , text
  , textProp
  )
import Miso.Html
  ( caption_
  , input_
  , onClick
  , onContextMenuWithOptions
  , onEnter
  , onInput
  , onKeyDownWithInfo
  , table_
  , tbody_
  , td_
  , th_
  , thead_
  , tr_
  )
import Miso.Html.Property (autocomplete_, class_, classes_, id_, tabindex_, title_)
import Miso.JSON (withObject, (.:))
import Reductio.Check
import Reductio.Feedback (Location (..), describe, locate)
import Reductio.Formula (ParseError (..), Task, parseTask, renderTask)
import Reductio.Layout (Cell, Column (..), columns)

-- | What the user has decided. 'view' computes the rest. Nothing derived is stored.
data Model = Model
  { taskText :: MisoString
  -- ^ The text box's contents.
  , task :: Maybe Task
  -- ^ Nothing until the user enters one.
  , editing :: Bool
  -- ^ Whether the header shows the text box.
  , parseError :: Maybe ParseError
  -- ^ Why the text last confirmed didn't parse.
  , tableLines :: [Line]
  -- ^ Without the blank line 'view' adds.
  , verdict :: Maybe Verdict
  -- ^ No feedback shows until there is one.
  }
  deriving (Eq)

-- | Something the user did, or the task box appearing. Lines count from 1.
data Action
  = EditTask
  | FocusTaskBox DOMRef
  | TypeTask MisoString
  | ConfirmTask
  | CycleValue Int Cell
  | ToggleChoice Int Cell
  | ToggleCross Int Cell
  | SetValue Int Cell (Maybe Bool)
  | CycleVerdict
  | NoOp

main :: IO ()
main = startApp (defaultEvents <> keyboardEvents) (component start update view)

foreign export javascript "hs_start" main :: IO ()

-- | An empty text box, waiting for a task.
start :: Model
start = Model "" Nothing True Nothing [] Nothing

update :: Action -> Effect () () Model Action
update (FocusTaskBox box) = io_ (void (callFunction box "focus" ()))
update ConfirmTask = do
  modify (step ConfirmTask)
  failure <- gets parseError
  for_ failure $ \problem ->
    io_ (setSelectionRange taskBoxId (errorOffset problem) (errorOffset problem + 1)) -- the character the error points at
update action = modify (step action)

step :: Action -> Model -> Model
step action model = case action of
  EditTask -> model {editing = True, taskText = confirmedText model}
  FocusTaskBox _ -> model
  TypeTask typed -> model {taskText = typed}
  ConfirmTask -> case parseTask (fromMisoString (taskText model)) of
    Left problem -> model {parseError = Just problem}
    Right parsed
      | Just parsed == task model -> model {editing = False, parseError = Nothing}
      | otherwise -> model {task = Just parsed, editing = False, parseError = Nothing, tableLines = [], verdict = Nothing}
  CycleValue n cell -> edit n cell cycleValue model
  ToggleChoice n cell -> edit n cell toggleChoice model
  ToggleCross n cell -> edit n cell toggleCross model
  SetValue n cell value -> edit n cell (setValue value) model
  CycleVerdict -> model {verdict = nextVerdict (verdict model)}
  NoOp -> model

-- | Changes one cell of line n. Writing in the trailing blank line adds it.
-- Blank lines left at the end are dropped.
edit :: Int -> Cell -> (Entry -> Entry) -> Model -> Model
edit n cell change model = model {tableLines = dropWhileEnd isBlank (zipWith editLine [1 ..] shown)}
  where
    shown = tableLines model ++ [Line Map.empty]
    editLine i line@(Line entries)
      | i == n = Line (Map.alter (nonBlank . change . fromMaybe blank) cell entries)
      | otherwise = line
    blank = Entry Nothing False
    nonBlank entry = if entry == blank then Nothing else Just entry
    isBlank (Line entries) = Map.null entries

cycleValue :: Entry -> Entry
cycleValue (Entry mark crossed) = Entry (next mark) crossed
  where
    next Nothing = Just (Written True)
    next (Just (Written True)) = Just (Written False)
    next (Just (Chosen True)) = Just (Chosen False)
    next (Just _) = Nothing

toggleChoice :: Entry -> Entry
toggleChoice (Entry mark crossed) = Entry (swap <$> mark) crossed
  where
    swap (Written value) = Chosen value
    swap (Chosen value) = Written value

toggleCross :: Entry -> Entry
toggleCross (Entry mark crossed) = Entry mark (not crossed)

-- | Sets or clears the value, keeping whether it is a branch choice.
setValue :: Maybe Bool -> Entry -> Entry
setValue value (Entry mark crossed) = Entry (sameKind <$> value) crossed
  where
    sameKind v = case mark of
      Just (Chosen _) -> Chosen v
      _ -> Written v

nextVerdict :: Maybe Verdict -> Maybe Verdict
nextVerdict Nothing = Just Closed
nextVerdict (Just Closed) = Just Open
nextVerdict (Just Open) = Nothing

------------------------------------------------------------------------------
-- View

view :: Model -> View () () Model Action
view model = case task model of
  Just parsed | not (editing model) -> tableFor model parsed
  _ ->
    table_
      []
      [ caption_ [] [text (maybe "" (ms . errorMessage) (parseError model))] -- always there, so an error doesn't rebuild the box
      , thead_ [] [tr_ [] [th_ [] [taskBox model]]]
      ]

{-|
  The task's text box, filled with the confirmed task. It sets only the
  default value: Miso's @value_@ resyncs on every render and drops fast
  keystrokes. It takes focus on creation because browsers ignore @autofocus@
  after the first click.
-}
taskBox :: Model -> View () () Model Action
taskBox model =
  input_
    ( [ id_ taskBoxId
      , textProp "defaultValue" (confirmedText model)
      , onInput TypeTask
      , onEnter NoOp ConfirmTask
      , onCreatedWith FocusTaskBox
      , boolProp "spellcheck" False
      , autocomplete_ "off"
      ]
        ++ [class_ "error" | isJust (parseError model)]
    )

taskBoxId :: MisoString
taskBoxId = "task"

-- | The confirmed task's text, or empty.
confirmedText :: Model -> MisoString
confirmedText model = maybe "" (ms . renderTask) (task model)

tableFor :: Model -> Task -> View () () Model Action
tableFor model parsed =
  table_
    [classes_ ["accepted" | result == Just Accepted]]
    -- The caption renders even when empty. Rows then keep their place, and
    -- Miso patches them instead of rebuilding them and losing focus.
    [ caption_ [] [text (ms (unlines (map snd feedback)))]
    , thead_ [] [tr_ [] (map columnHeader layout ++ [verdictCell])]
    , tbody_ [] (zipWith lineRow [1 ..] (tableLines model ++ [Line Map.empty]))
    ]
  where
    layout = columns parsed
    result = (\v -> check (Attempt parsed v (tableLines model))) <$> verdict model
    feedback = case result of
      Just (Rejected problems) -> [(locate problem, describe problem) | problem <- toList problems]
      _ -> []
    -- Problems at a place, shown in red and as a tooltip.
    messagesAt location = [message | (place, message) <- feedback, place == location]
    problemClass location = ["problem" | not (null (messagesAt location))]
    tooltip location = [title_ (ms (unlines (messagesAt location))) | not (null (messagesAt location))]
    columnHeader (Column symbol _) = th_ [onClick EditTask] [text (ms symbol)]
    verdictCell =
      th_
        ([classes_ ("verdict" : problemClass OnVerdict), onClick CycleVerdict] ++ tooltip OnVerdict)
        [text (maybe "?" (ms . verdictName parsed) (verdict model))]
    lineRow n (Line entries) =
      tr_ (classes_ (problemClass (OnLine n)) : tooltip (OnLine n)) (map (cellView n entries) layout ++ [td_ [] []])
    cellView _ _ (Column _ Nothing) = td_ [] []
    cellView n entries (Column _ (Just cell)) =
      let entry = fromMaybe (Entry Nothing False) (Map.lookup cell entries)
          place = InCell n cell
       in td_
            ( [ classes_ (["cell"] ++ ["chosen" | isChosen entry] ++ ["crossed" | entryCrossed entry] ++ problemClass place)
              , tabindex_ "0"
              , on "click" shiftKeyDecoder (\shift _ _ -> if shift then ToggleChoice n cell else CycleValue n cell)
              , onContextMenuWithOptions preventDefault (ToggleCross n cell)
              , onKeyDownWithInfo (keyAction n cell)
              ]
                ++ tooltip place
            )
            [text (maybe "" (truthSymbol . markValue) (entryMark entry))]

isChosen :: Entry -> Bool
isChosen (Entry (Just (Chosen _)) _) = True
isChosen _ = False

truthSymbol :: Bool -> MisoString
truthSymbol True = "T"
truthSymbol False = "F"

-- | Whether the shift key was down during a click.
shiftKeyDecoder :: Decoder Bool
shiftKeyDecoder = at [] (withObject "event" (\event -> event .: "shiftKey"))

keyAction :: Int -> Cell -> KeyInfo -> Action
keyAction n cell info
  | ctrlKey info || metaKey info || altKey info = NoOp -- the browser's shortcuts
  | otherwise = case keyCode info of
      KeyCode 84 -> SetValue n cell (Just True) -- T
      KeyCode 70 -> SetValue n cell (Just False) -- F
      KeyCode 67 -> ToggleChoice n cell -- C
      KeyCode 88 -> ToggleCross n cell -- X
      KeyCode 8 -> SetValue n cell Nothing -- Backspace
      KeyCode 46 -> SetValue n cell Nothing -- Delete
      _ -> NoOp
