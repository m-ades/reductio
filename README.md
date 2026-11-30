# Reductio: an indirect truth table checker

**Reductio** is a Hurley-style, web-based indirect truth table checker written
in Haskell. You type an argument or a set of statements, fill in the table, and
choose a verdict: valid or invalid for an argument, consistent or inconsistent
for a set. Reductio says whether the work is correct. If it isn't, Reductio
points to the cell, line, or branch and says why. Here is an attempt that calls
affirming the consequent valid, and Reductio's reply:

```text
A ⊃ B / B // A      verdict: valid
F T T✗  T    F

line 1, premise 1, B: ✗ marked but these values agree
```

Each line assumes that every premise is true and the conclusion is false, or,
for a set, that every statement is true. You fill in only the cells you need,
branch on a letter or a compound statement, and mark a ✗ where a line
contradicts itself. Reductio accepts any correct table, whatever order you work
in.

Type the task in the header and press Enter. Separate statements with `/`, and
put `//` before an argument's conclusion. On a keyboard, type `.` for `•`, `v`
for `∨`, `>` for `⊃`, and `=` for `≡`.

The table uses the following controls:

| Action | Input |
|---|---|
| Write T or F | Click to cycle blank → T → F, or press T or F |
| Mark a branch choice | Shift-click, or press C |
| Mark a ✗ | Right-click, or press X |
| Clear a cell | Press Backspace or Delete |
| Choose a verdict | Click the corner cell |

Writing in the blank last line adds a line. Correct work gets a green outline.
Otherwise, each problem is marked in red, with its reason under the table.

## Build

To run the tests with native GHC, run the following command:

```sh
cabal test --test-show-details=direct
```

The browser interface uses Miso on the GHC WebAssembly backend. To build it,
install [ghc-wasm-meta](https://gitlab.haskell.org/haskell-wasm/ghc-wasm-meta),
build the app, serve `web/`, and open `http://localhost:8000`:

```sh
./build-web.sh
python3 -m http.server -d web 8000
```

To run the browser checks, run `node test/browser.mjs`. They need Node 18 or
later and Chrome. To use another browser binary, set `CHROME`.
