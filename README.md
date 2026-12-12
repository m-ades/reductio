# Reductio: an indirect truth table checker

**Reductio** is a Hurley-style, web-based indirect truth table checker written
in Haskell and retrofitted to Fitch notation. You type an argument or a set of
statements, fill in the table, and choose a verdict: valid or invalid for an
argument, consistent or inconsistent for a set. Reductio says whether the work
is correct. If it isn't, Reductio points to the cell, line, or missing case and
says why. 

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
