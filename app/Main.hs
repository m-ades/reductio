{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Control.Monad (mfilter, void)
import Data.Foldable (traverse_)
import Data.List (intercalate, intersperse)
import Data.List.NonEmpty (toList)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import Miso
  ( Attribute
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
  , focus
  , fromMisoString
  , getElementById
  , gets
  , io
  , io_
  , jsg
  , keyboardEvents
  , modify
  , ms
  , on
  , preventDefault
  , setField
  , setSelectionRange
  , startApp
  , text
  , textProp
  )
import Miso.Html
  ( a_
  , br_
  , button_
  , div_
  , fieldset_
  , footer_
  , h2_
  , input_
  , label_
  , legend_
  , main_
  , onClick
  , onContextMenuWithOptions
  , onEnter
  , onFocus
  , onInput
  , onKeyDownWithInfo
  , p_
  , strong_
  , table_
  , tbody_
  , td_
  , th_
  , thead_
  , tr_
  )
import Miso.Html.Property
  ( aria_
  , autocomplete_
  , class_
  , classes_
  , for_
  , href_
  , id_
  , placeholder_
  , role_
  , tabindex_
  , title_
  )
import Miso.JSON (withObject, (.:))
import Reductio.Check
import Reductio.Connective (BinaryConnective (And, Iff, Or), binarySymbol, unarySymbol)
import Reductio.Feedback (Description (..), Location (..), cellName, describe, locate, sentence)
import Reductio.Formula
  ( Argument (..)
  , Formula (..)
  , ParseError (..)
  , Task (..)
  , conclusionSeparator
  , parseTask
  , renderTask
  , statementSeparator
  )
import Reductio.Layout (Cell, Column (..), columns)
import Reductio.RandomTask (randomTask)
import System.Random (initStdGen)

-- | What the user has decided. 'view' computes the rest. Nothing derived is stored.
data Model = Model
  { taskText :: MisoString
  -- ^ The text box's contents.
  , task :: Task
  -- ^ The table's task: the last confirmed text that parsed.
  , parseError :: Maybe ParseError
  -- ^ Why the text last confirmed didn't parse.
  , tableLines :: [Line]
  -- ^ At least one.
  , verdict :: Maybe Verdict
  -- ^ No feedback shows until there is one.
  , selected :: Maybe Selection
  -- ^ The cell the ✗ Contradiction and Trial value buttons mark: the last one clicked or tabbed to.
  , explained :: Maybe Term
  }
  deriving (Eq)

-- | A cell of line n.
data Selection = Selection Int Cell
  deriving (Eq)

-- | A term in part 2's hint that a click explains.
data Term = TrialValues | Contradictions
  deriving (Eq)

-- | Something the user did. Lines count from 1.
data Action
  = TypeTask MisoString
  | InsertSymbol MisoString
  | ConfirmTask
  | RollDie
  | Rolled Task -- sent by 'update' once the die has rolled
  | SelectCell Int Cell
  | FocusCell Int Cell -- an arrow key's target, which focusing selects
  | CycleValue Int Cell
  | ToggleChoice Int Cell
  | ToggleCross Int Cell
  | SetValue Int Cell (Maybe Bool)
  | AddLine
  | RemoveLine
  | ChooseVerdict (Maybe Verdict)
  | Explain Term
  | NoOp

main :: IO ()
main = startApp (defaultEvents <> keyboardEvents) (component start update view)

foreign export javascript "hs_start" main :: IO ()

-- | The first task, with one blank line.
start :: Model
start = Model (ms (renderTask firstTask)) firstTask Nothing [blankLine] Nothing Nothing Nothing

update :: Action -> Effect () () Model Action
update (InsertSymbol symbol) = io_ (typeIntoTaskBox symbol)
update ConfirmTask = do
  modify (step ConfirmTask)
  failure <- gets parseError
  traverse_ (\problem -> io_ (setSelectionRange taskBoxId (errorOffset problem) (errorOffset problem + 1))) failure -- the character the error points at
update (FocusCell n cell) = do
  targetId <- gets (\model -> cellId model n cell)
  io_ (focus targetId)
update RollDie = io (Rolled . randomTask <$> initStdGen) -- a fresh generator each roll, so the model holds only what the user did
update (Rolled rolled) = do
  modify (step (Rolled rolled))
  boxText <- gets taskText
  io_ (getElementById taskBoxId >>= \box -> setField box "value" boxText) -- the box sets only its default value, so the view can't
update action = modify (step action)

step :: Action -> Model -> Model
step action model = case action of
  TypeTask typed -> model {taskText = typed}
  InsertSymbol _ -> model
  ConfirmTask -> case parseTask (fromMisoString (taskText model)) of
    Left problem -> model {parseError = Just problem}
    Right parsed -> makeTable parsed model
  RollDie -> model
  Rolled rolled -> makeTable rolled model {taskText = ms (renderTask rolled)}
  SelectCell n cell -> model {selected = Just (Selection n cell)}
  FocusCell _ _ -> model
  CycleValue n cell -> edit n cell cycleValue model
  ToggleChoice n cell -> edit n cell toggleChoice model
  ToggleCross n cell -> edit n cell toggleCross model
  SetValue n cell value -> edit n cell (setValue value) model
  AddLine -> changeTable (tableLines model ++ [blankLine]) model
  RemoveLine -> changeTable (take (max 1 (length (tableLines model) - 1)) (tableLines model)) model
  ChooseVerdict chosen -> model {verdict = chosen}
  Explain term -> model {explained = if explained model == Just term then Nothing else Just term}
  NoOp -> model

{-|
  Types the symbol into the task box at its cursor, as the keyboard would.
  The box then sends 'TypeTask' itself, and Ctrl+Z undoes the symbol.
-}
typeIntoTaskBox :: MisoString -> IO ()
typeIntoTaskBox symbol = do
  box <- getElementById taskBoxId
  void (callFunction box "focus" ())
  document <- jsg "document"
  void (callFunction document "execCommand" ("insertText" :: MisoString, False, symbol))

blankLine :: Line
blankLine = Line Map.empty

makeTable :: Task -> Model -> Model
makeTable new model = model {task = new, parseError = Nothing, tableLines = [blankLine], verdict = Nothing, selected = Nothing}

{-|
  Gives the table new lines. The verdict judged the old ones, so a real change
  takes it back. The selection goes if its line does.
-}
changeTable :: [Line] -> Model -> Model
changeTable new model
  | new == tableLines model = model
  | otherwise = model {tableLines = new, verdict = Nothing, selected = mfilter onTable (selected model)}
  where
    onTable (Selection n _) = n <= length new

-- | Changes one cell of line n.
edit :: Int -> Cell -> (Entry -> Entry) -> Model -> Model
edit n cell change model = changeTable (zipWith editLine [1 ..] (tableLines model)) model
  where
    editLine i line@(Line entries)
      | i == n = Line (Map.alter (nonBlank . change . fromMaybe blank) cell entries)
      | otherwise = line
    blank = Entry Nothing False
    nonBlank entry = if entry == blank then Nothing else Just entry

cycleValue :: Entry -> Entry
cycleValue (Entry mark crossed) = Entry (next mark) crossed
  where
    next Nothing = Just (Written True)
    next (Just (Written True)) = Just (Written False)
    next (Just (Chosen True)) = Just (Chosen False)
    next (Just _) = Nothing

toggleChoice :: Entry -> Entry
toggleChoice (Entry mark crossed) = Entry (Just (swap mark)) crossed
  where
    swap Nothing = Chosen True -- a choice needs a value
    swap (Just (Written value)) = Chosen value
    swap (Just (Chosen value)) = Written value

toggleCross :: Entry -> Entry
toggleCross (Entry mark crossed) = Entry mark (not crossed)

-- | Sets or clears the value, keeping whether it is a trial value.
setValue :: Maybe Bool -> Entry -> Entry
setValue value (Entry mark crossed) = Entry (sameKind <$> value) crossed
  where
    sameKind v = case mark of
      Just (Chosen _) -> Chosen v
      _ -> Written v

------------------------------------------------------------------------------
-- View

view :: Model -> View () () Model Action
view model =
  div_
    []
    [ main_ [] ([label_ [for_ taskBoxId] [text "1. Enter a propositional argument or a set of statements"], taskHint, taskBox model, parseErrorText model, connectiveButtons] ++ worksheet model)
    , footer_ [] [a_ [href_ "https://github.com/m-ades/reductio"] [text "Source"]]
    ]

{-|
  The task's text box, with a die and an arrow at its end. The die rolls a
  random task, and the arrow confirms the box as Enter does. The box sets
  only the default value: Miso's @value_@ resyncs on every render and drops
  fast keystrokes.
-}
taskBox :: Model -> View () () Model Action
taskBox model =
  div_
    [class_ "task-field"]
    [ input_ boxAttributes
    , div_
        [class_ "task-buttons"]
        [ button_ [class_ "die", onClick RollDie, aria_ "label" "Random task"] [text "⚄"]
        , button_ [class_ "confirm", onClick ConfirmTask, aria_ "label" "Make the table"] [text "↓"]
        ]
    ]
  where
    boxAttributes =
      [ id_ taskBoxId
      , textProp "defaultValue" (taskText start)
      , onInput TypeTask
      , onEnter NoOp ConfirmTask
      , boolProp "spellcheck" False
      , autocomplete_ "off"
      , placeholder_ (ms (renderTask firstTask))
      , aria_ "describedby" (taskHintId <> " " <> parseErrorId)
      ]
        ++ concat [[class_ "error", aria_ "invalid" "true"] | isJust (parseError model)]

taskBoxId :: MisoString
taskBoxId = "task"

-- | How to write a task.
taskHint :: View () () Model Action
taskHint =
  hint
    [id_ taskHintId]
    [text ("Separate statements with '" <> ms statementSeparator <> "' and the conclusion with '" <> ms conclusionSeparator <> "'.")]

taskHintId :: MisoString
taskHintId = "task-hint"

-- | A paragraph under a part's heading: how the part works, or what a term means.
hint :: [Attribute Model Action] -> [View () () Model Action] -> View () () Model Action
hint attributes = p_ (class_ "hint" : attributes)

-- | Why the text last confirmed didn't parse. Its status region renders even
-- when empty, so screen readers announce the reason when it appears.
parseErrorText :: Model -> View () () Model Action
parseErrorText model =
  p_ [id_ parseErrorId, class_ "parse-error", role_ "status"] [text (maybe "" (ms . errorMessage) (parseError model))]

parseErrorId :: MisoString
parseErrorId = "parse-error"

-- | The first task, and the empty box's example. Nothing forces B or A, so its
-- table needs trial values.
firstTask :: Task
firstTask = Validity (Argument [Binary Or a b, Binary Iff a b] (Binary And b a))
  where
    a = Variable 'A'
    b = Variable 'B'

-- | What the term means, with an example that stands on its own, one sentence to a line.
explanation :: Term -> [MisoString]
explanation TrialValues =
  [ "A \"trial\" value is one you pick when nothing forces it."
  , "For example, if A ∧ B is false, A could be T or F."
  , "Give A a trial value: T on one line, F on another."
  ]
explanation Contradictions =
  [ "A contradiction is a cell the line forces to be both T and F."
  , "For example, a line where A → B and A are true but B is false has a contradiction at B."
  , "Write T or F in that cell and mark it ✗."
  ]

-- | A button for each connective, and one for the conclusion separator, as the printer writes them. A click types its symbol into the box.
connectiveButtons :: View () () Model Action
connectiveButtons =
  div_ [class_ "connectives", role_ "group", aria_ "label" "Connectives"] [button_ [onClick (InsertSymbol symbol)] [text symbol] | symbol <- symbols]
  where
    symbols =
      [ms (unarySymbol c) | c <- [minBound .. maxBound]]
        ++ [ms (binarySymbol c) | c <- [minBound .. maxBound]]
        ++ [ms conclusionSeparator]

-- | The table, its line buttons and tools, the verdicts, and the result of checking the table against the verdict.
worksheet :: Model -> [View () () Model Action]
worksheet model =
  [ h2_ [] [text "2. Complete the indirect truth table"]
  , hint [] [text "Mark where a line hits a ", termLink Contradictions "contradiction", text ", and any ", termLink TrialValues "\"trial\" values", text "."]
  , hint [id_ explanationId, boolProp "hidden" (isNothing (explained model))] explanationLines -- hidden, not removed, so Miso keeps what follows in place
  , div_
      [class_ "sheet"]
      [ table_
          [classes_ ["accepted" | accepted]]
          [ thead_ [] [tr_ [] [th_ [classes_ (statementEdge column)] [text (ms (columnText column))] | column <- layout]]
          , tbody_ [] (zipWith lineRow [1 ..] (tableLines model))
          ]
      ]
  , div_
      [class_ "table-buttons"]
      [ button_ [onClick AddLine] [text "Add line"]
      , button_ [onClick RemoveLine, boolProp "disabled" (length (tableLines model) == 1)] [text "Remove line"]
      , markButton ToggleCross "✗\x00A0\&Contradiction" -- no-break spaces keep a button's name on one line, and \& ends the escape before the hex digit C
      , markButton ToggleChoice "Trial\x00A0value"
      ]
  , fieldset_
      [class_ "verdict"]
      (legend_ [] [text "3. Decide the verdict"] : map verdictButton [Closed, Open])
  , p_ [classes_ ("feedback" : ["accepted" | accepted]), role_ "status"] resultView -- a status region, so it renders even when empty
  ]
  where
    layout = columns (task model)
    markButton mark label = case selected model of
      Just (Selection n cell) -> button_ [onClick (mark n cell)] [text label]
      Nothing -> button_ [boolProp "disabled" True] [text label]
    explanationId = "explanation"
    explanationLines = intersperse (br_ []) (map text (maybe [] explanation (explained model)))
    termLink term label =
      button_
        [class_ "link", onClick (Explain term), ariaState "expanded" (explained model == Just term), aria_ "controls" explanationId]
        [text label]
    verdictButton v =
      let chosen = verdict model == Just v
       in button_
            ( [ ariaState "pressed" chosen
              , onClick (ChooseVerdict (if chosen then Nothing else Just v))
              , classes_ (if chosen then problemClass OnVerdict else [])
              ]
                ++ (if chosen then tooltip OnVerdict else [])
            )
            [text (ms (verdictName (task model) v))]
    result = (\v -> check (Attempt (task model) v (tableLines model))) <$> verdict model
    accepted = result == Just Accepted
    resultView
      | accepted = [text "Correct."]
      | otherwise = concatMap problemLine feedback
    problemLine (_, description) =
      [strong_ [] [text (ms (placeName description))], text (ms (reason description ++ "\n"))] -- the paragraph's pre-line style breaks the line at the \n
    feedback = case result of
      Just (Rejected problems) -> [(locate problem, describe (task model) problem) | problem <- toList problems]
      _ -> []
    -- Problems at a place, shown in red and as a tooltip.
    messagesAt location = [sentence description | (place, description) <- feedback, place == location]
    problemClass location = ["problem" | not (null (messagesAt location))]
    tooltip location = [title_ (ms (unlines (messagesAt location))) | not (null (messagesAt location))]
    lineRow n (Line entries) =
      tr_ (classes_ (problemClass (OnLine n)) : tooltip (OnLine n)) (map (cellView n entries) layout)
    cellView n entries column = case columnCell column of
      Nothing -> td_ [classes_ (statementEdge column)] []
      Just cell ->
        let entry = fromMaybe (Entry Nothing False) (Map.lookup cell entries)
            place = InCell n cell
         in td_
              ( [ classes_ (["cell"] ++ statementEdge column ++ ["selected" | selected model == Just (Selection n cell)] ++ ["blank" | isNothing (entryMark entry)] ++ ["chosen" | isChosen entry] ++ ["crossed" | entryCrossed entry] ++ problemClass place)
                , tabindex_ "0"
                , id_ (cellId model n cell)
                , aria_ "label" (ms (cellName n cell ++ ": " ++ spoken entry))
                , onFocus (SelectCell n cell)
                , on "click" shiftKeyDecoder (\shift _ _ -> if shift then ToggleChoice n cell else CycleValue n cell)
                , onContextMenuWithOptions preventDefault (ToggleCross n cell)
                , onKeyDownWithInfo (keyAction model n cell)
                ]
                  ++ tooltip place
              )
              [text (maybe "" (truthSymbol . markValue) (entryMark entry))]

-- | Draws a line down the edge before a statement's first column, where the printer puts a separator.
statementEdge :: Column -> [MisoString]
statementEdge column = ["statement-start" | isJust (columnSeparator column)]

-- | Sets an on/off ARIA state, such as pressed or expanded, for screen readers and the stylesheet.
ariaState :: MisoString -> Bool -> Attribute model action
ariaState name isOn = aria_ name (if isOn then "true" else "false")

isChosen :: Entry -> Bool
isChosen (Entry (Just (Chosen _)) _) = True
isChosen _ = False

truthSymbol :: Bool -> MisoString
truthSymbol True = "T"
truthSymbol False = "F"

-- | What a cell holds, in words for a screen reader: "T, trial value, ✗".
spoken :: Entry -> String
spoken entry@(Entry mark crossed) =
  intercalate ", " ([maybe "blank" (fromMisoString . truthSymbol . markValue) mark] ++ ["trial value" | isChosen entry] ++ ["✗" | crossed])

-- | Whether the shift key was down during a click.
shiftKeyDecoder :: Decoder Bool
shiftKeyDecoder = at [] (withObject "event" (\event -> event .: "shiftKey"))

keyAction :: Model -> Int -> Cell -> KeyInfo -> Action
keyAction model n cell info
  | ctrlKey info || metaKey info || altKey info = NoOp -- the browser's shortcuts
  | otherwise = case keyCode info of
      KeyCode 84 -> SetValue n cell (Just True) -- T
      KeyCode 70 -> SetValue n cell (Just False) -- F
      KeyCode 88 -> ToggleCross n cell -- X
      KeyCode 8 -> SetValue n cell Nothing -- Backspace
      KeyCode 46 -> SetValue n cell Nothing -- Delete
      KeyCode 13 -> CycleValue n cell -- Enter
      KeyCode 37 -> maybe NoOp (FocusCell n) (listToMaybe (reverse before)) -- Left
      KeyCode 39 -> maybe NoOp (FocusCell n) (listToMaybe (drop 1 after)) -- Right
      KeyCode 38 -> if n > 1 then FocusCell (n - 1) cell else NoOp -- Up
      KeyCode 40 -> if n < length (tableLines model) then FocusCell (n + 1) cell else NoOp -- Down
      _ -> NoOp
  where
    (before, after) = break (== cell) (taskCells model)

-- | The task's cells in printed order.
taskCells :: Model -> [Cell]
taskCells model = mapMaybe columnCell (columns (task model))

-- | The id of a cell's element, which an arrow key focuses.
cellId :: Model -> Int -> Cell -> MisoString
cellId model n cell = ms ("cell-" ++ show n ++ "-" ++ show (length (takeWhile (/= cell) (taskCells model))))
