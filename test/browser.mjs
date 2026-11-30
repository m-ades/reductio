/*
  Drives the built page in headless Chrome as a user would. cabal test covers
  checking. These cover the wiring and the Miso workarounds in app/Main.hs.

  Run after ./build-web.sh: node test/browser.mjs
  Needs Node 18+ and Chrome. Set CHROME for another binary. No npm packages.
*/

import { spawn } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { extname, join, normalize } from "node:path";
import { fileURLToPath } from "node:url";

const story1 = "A > (B v C) / B > C // A > C";
const story2 = "A > B / C v A // B . C";
const modusPonens = "A > B / A // B";
const consistentSet = "A v B / B > C / ~(A . C)";
const forcedSet = "A v B / ~A";

// Lines in the notation of test/Notation.hs.
const story1Book = ["T Tx F F F F T F T F F"];
const story2Book = ["T T T F T T t F f", ". T . . T . f F t", ". T . . T . f F f"];
const consistentByBranching = ["t T F F T F T T F F"];

const checks = [
  [
    "typing a task fast keeps every character",
    async (page) => {
      await enterTask(page, story1);
      const shown = await snapshot(page);
      expect(shown.header, "A⊃(B∨C)/B⊃C//A⊃C", "the header");
      expect(shown.lines, [], "the lines");
    },
  ],
  [
    "a task that doesn't parse stays in the box, marked, with the reason under it",
    async (page) => {
      await enterTask(page, "A > B > C");
      await page.waitFor(() => find("task box").selectionStart === 6, "the second > to be selected"); // Miso selects after a short delay
      const shown = await snapshot(page);
      expect(shown.box, { value: "A > B > C", error: true, selection: [6, 7] }, "the box");
      expect(shown.caption, "add brackets to show which connective is the main one", "the caption");
    },
  ],
  [
    "keys held with Ctrl, Cmd, or Alt are left to the browser",
    async (page) => {
      await enterTask(page, modusPonens);
      await page.focus({ line: 1, cell: 1 });
      await page.press("T");
      for (const modifier of ["Ctrl", "Meta", "Alt"]) {
        for (const key of ["F", "C", "X"]) await page.press(key, modifier);
      }
      expect((await snapshot(page)).lines, ["T . . . ."], "the lines");
    },
  ],
  [
    "story 1, the book's line, is accepted",
    async (page) => {
      await enterTask(page, story1);
      await setVerdict(page, "valid"); // first, so every keystroke below re-checks the table
      await fill(page, story1Book);
      expectAccepted(await snapshot(page));
    },
  ],
  [
    "story 2, the book's three lines, are accepted",
    async (page) => {
      await enterTask(page, story2);
      await setVerdict(page, "invalid");
      await fill(page, story2Book);
      expectAccepted(await snapshot(page));
    },
  ],
  [
    "a changed cell is pointed at, and changing it back is accepted",
    async (page) => {
      await enterTask(page, story1);
      await setVerdict(page, "valid");
      await fill(page, story1Book);
      const premise2B = { line: 1, cell: 6 };
      await page.focus(premise2B);
      await page.press("T");
      let shown = await snapshot(page);
      expect(shown.accepted, false, "accepted");
      expect(Object.keys(shown.marked), ["line 1, cell 6"], "the cells marked as problems");
      expect(shown.caption.startsWith("line 1, premise 2, B: "), true, `the caption ${JSON.stringify(shown.caption)} naming the cell`);
      expect(shown.marked["line 1, cell 6"], shown.caption, "the cell's tooltip");
      expect(shown.focused, premise2B, "the focused cell");
      await page.press("F");
      shown = await snapshot(page);
      expectAccepted(shown);
      expect(shown.focused, premise2B, "the focused cell");
    },
  ],
  [
    "the mouse: click cycles a value, shift-click marks a choice, right-click a ✗",
    async (page) => {
      await enterTask(page, modusPonens);
      const seen = [];
      for (const how of [{}, {}, {}, {}, { shift: true }, {}, { right: true }, { right: true }]) {
        await page.click({ line: 1, cell: 1 }, how);
        const [line = "."] = (await snapshot(page)).lines; // a blank cell leaves no lines
        seen.push(line.split(" ")[0]);
      }
      expect(seen, ["T", "F", ".", "T", "t", "f", "fx", "f"], "the first cell after each click");
      const verdicts = [];
      for (let i = 0; i < 3; i++) {
        await page.click("verdict");
        verdicts.push((await snapshot(page)).verdict);
      }
      expect(verdicts, ["valid", "invalid", "?"], "the verdict after each click");
    },
  ],
  [
    "a set of statements: its verdicts, and a consistent table accepted",
    async (page) => {
      await enterTask(page, consistentSet);
      expect((await snapshot(page)).header, "A∨B/B⊃C/~(A•C)", "the header");
      const verdicts = [];
      for (let i = 0; i < 3; i++) {
        await page.click("verdict");
        verdicts.push((await snapshot(page)).verdict);
      }
      expect(verdicts, ["inconsistent", "consistent", "?"], "the verdict after each click");
      await setVerdict(page, "consistent");
      await fill(page, consistentByBranching);
      expectAccepted(await snapshot(page));
    },
  ],
  [
    "an open line missing a letter is pointed at",
    async (page) => {
      await enterTask(page, forcedSet);
      await setVerdict(page, "consistent");
      await fill(page, ["F T . T F"]);
      const shown = await snapshot(page);
      expect([shown.accepted, shown.caption.trim(), shown.marked], [false, "line 1: B has no value", {}], "accepted, caption and marked cells");
    },
  ],
  [
    "editing the task: the same one keeps the table, a new one starts over",
    async (page) => {
      await enterTask(page, modusPonens);
      await fill(page, ["T Tx F T F"]);
      await setVerdict(page, "valid");
      await page.click("header");
      expect((await snapshot(page)).box?.value, "A ⊃ B / A // B", "the box's text");
      await page.press("Enter");
      let shown = await snapshot(page);
      expect([shown.lines, shown.verdict, shown.accepted], [["T Tx F T F"], "valid", true], "lines, verdict and acceptance");
      await page.click("header");
      await enterTask(page, "A > B / B // A");
      shown = await snapshot(page);
      expect([shown.header, shown.lines, shown.verdict], ["A⊃B/B//A", [], "?"], "header, lines and verdict");
    },
  ],
];

// --- Working the table ------------------------------------------------------

async function enterTask(page, text) {
  await page.waitFor(() => document.activeElement === find("task box"), "the task box to have focus"); // it focuses itself (no page.focus)
  await page.evaluate(() => find("task box").select());
  await page.type(text);
  await page.press("Enter");
}

async function setVerdict(page, symbol) {
  for (let i = 0; i < 3 && (await snapshot(page)).verdict !== symbol; i++) { // the corner cycles through three states
    await page.click("verdict");
  }
  expect((await snapshot(page)).verdict, symbol, "the verdict");
}

// Types the lines into an empty table, each cell's keys then Tab, as a user would.
async function fill(page, lines) {
  await page.focus({ line: 1, cell: 1 });
  for (let line = 1; line <= lines.length; line++) {
    const tokens = lines[line - 1].split(" ");
    for (let cell = 1; cell <= tokens.length; cell++) {
      const place = { line, cell };
      const keys = keysFor(tokens[cell - 1]);
      for (const key of keys) await page.press(key);
      const after = keys.length ? `pressing ${keys.join(", ")}` : "Tab";
      expect((await snapshot(page)).focused, place, `the focused cell after ${after}`); // focus must survive each re-render
      await page.press("Tab");
    }
  }
  expect((await snapshot(page)).lines, lines, "the lines");
}

function keysFor(token) {
  const crossed = token.endsWith("x");
  const value = crossed ? token.slice(0, -1) : token;
  const keys = [];
  if (value !== ".") keys.push(value.toUpperCase());
  if (value === "t" || value === "f") keys.push("C");
  if (crossed) keys.push("X");
  return keys;
}

// What the page shows, read from the DOM. Lines use the notation above.
function snapshot(page) {
  return page.evaluate(() => {
    const table = document.querySelector("table");
    const box = document.querySelector("thead input");
    const rows = [...document.querySelectorAll("tbody tr")].map((tr) => [...tr.querySelectorAll("td.cell")]);
    const token = (td) => {
      const value = td.textContent || ".";
      return (td.classList.contains("chosen") ? value.toLowerCase() : value) + (td.classList.contains("crossed") ? "x" : "");
    };
    const marked = {};
    let focused = null;
    rows.forEach((cells, lineIndex) =>
      cells.forEach((td, cellIndex) => {
        const place = { line: lineIndex + 1, cell: cellIndex + 1 };
        if (td.classList.contains("problem")) marked[`line ${place.line}, cell ${place.cell}`] = td.title;
        if (td === document.activeElement) focused = place;
      }),
    );
    return {
      header: [...document.querySelectorAll("thead th:not(.verdict)")].map((th) => th.textContent).join(""), // "" while the task box is shown
      box: box && { value: box.value, error: box.classList.contains("error"), selection: [box.selectionStart, box.selectionEnd] }, // null unless the task box is shown
      lines: rows.slice(0, -1).map((cells) => cells.map(token).join(" ")), // minus the blank line the view always ends with
      verdict: document.querySelector("th.verdict")?.textContent ?? null,
      accepted: table?.classList.contains("accepted") ?? false,
      caption: document.querySelector("caption")?.textContent ?? "",
      marked,
      focused,
    };
  });
}

function expectAccepted(shown) {
  expect([shown.accepted, shown.caption, shown.marked], [true, "", {}], "accepted, caption and marked cells");
}

function expect(actual, expected, what) {
  if (JSON.stringify(actual) !== JSON.stringify(expected)) {
    throw new Error(`${what}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);
  }
}

// --- Chrome -----------------------------------------------------------------

async function serve(dir) {
  const types = { ".html": "text/html", ".js": "text/javascript", ".wasm": "application/wasm" }; // instantiateStreaming needs this type
  const server = createServer((request, response) => {
    const path = new URL(request.url, "http://localhost").pathname;
    const file = normalize(join(dir, path === "/" ? "index.html" : path));
    if (!file.startsWith(dir) || !existsSync(file)) {
      response.writeHead(404).end();
      return;
    }
    response.writeHead(200, { "content-type": types[extname(file)] ?? "application/octet-stream" });
    response.end(readFileSync(file));
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve)); // port 0: the OS picks a free one
  return server;
}

function launchChrome() {
  const profile = mkdtempSync(join(tmpdir(), "reductio-chrome-"));
  const chrome = spawn(
    process.env.CHROME ?? "google-chrome",
    ["--headless", "--remote-debugging-pipe", "--no-first-run", "--no-default-browser-check", `--user-data-dir=${profile}`],
    { stdio: ["ignore", "ignore", "ignore", "pipe", "pipe"] }, // the DevTools pipe: Chrome reads fd 3, writes fd 4
  );
  const exited = new Promise((resolve) => chrome.on("exit", resolve));
  const replies = new Map();
  const eventHandlers = new Map();
  let lastId = 0;
  let unread = "";
  const rejectWaiting = (reason) => {
    for (const reply of replies.values()) reply.reject(reason);
    replies.clear();
  };
  chrome.on("error", (error) => rejectWaiting(new Error(`couldn't start Chrome (set CHROME to its path): ${error.message}`)));
  chrome.on("exit", () => rejectWaiting(new Error("Chrome exited")));
  chrome.stdio[4].setEncoding("utf8");
  chrome.stdio[4].on("data", (chunk) => {
    unread += chunk;
    for (let end = unread.indexOf("\0"); end >= 0; end = unread.indexOf("\0")) { // each message is JSON ended by a NUL
      const message = JSON.parse(unread.slice(0, end));
      unread = unread.slice(end + 1);
      if (message.id === undefined) { // an event; replies carry their command's id
        eventHandlers.get(message.sessionId)?.(message);
        continue;
      }
      const reply = replies.get(message.id);
      replies.delete(message.id);
      if (message.error) reply.reject(new Error(`${reply.method}: ${message.error.message}`));
      else reply.resolve(message.result);
    }
  });
  const send = (method, params = {}, sessionId) =>
    new Promise((resolve, reject) => {
      const id = ++lastId;
      replies.set(id, { method, resolve, reject });
      chrome.stdio[3].write(JSON.stringify({ id, method, params, sessionId }) + "\0");
    });

  return {
    async open(url) {
      const { targetId } = await send("Target.createTarget", { url: "about:blank" }); // blank: load watches for errors before the app starts
      const { sessionId } = await send("Target.attachToTarget", { targetId, flatten: true }); // flatten: tabs share this pipe, by sessionId
      const page = new Page((method, params) => send(method, params, sessionId), () => send("Target.closeTarget", { targetId }));
      eventHandlers.set(sessionId, (event) => page.observe(event));
      await page.load(url);
      return page;
    },
    async close() {
      if (chrome.exitCode === null) {
        await send("Browser.close").catch(() => chrome.kill());
        await exited;
      }
      rmSync(profile, { recursive: true, force: true });
    },
  };
}

// A tab in Chrome. Places in it are named by targets (see find).
class Page {
  constructor(send, close) {
    this.send = send;
    this.close = close;
    this.errors = []; // uncaught exceptions and console errors. Any one fails the check.
  }

  observe(event) {
    if (event.method === "Runtime.exceptionThrown") {
      const details = event.params.exceptionDetails;
      this.errors.push(details.exception?.description ?? details.text);
    } else if (event.method === "Runtime.consoleAPICalled" && event.params.type === "error") {
      this.errors.push(event.params.args.map((arg) => arg.value ?? arg.description).join(" "));
    }
  }

  async load(url) {
    await this.send("Runtime.enable");
    await this.send("Page.navigate", { url });
    await this.waitFor(() => document.querySelector("thead input") !== null, "the app to start", 10000);
  }

  async waitFor(fn, what, timeout = 2000) {
    for (let waited = 0; !(await this.evaluate(fn)); waited += 50) {
      if (waited > timeout) throw new Error(`timed out waiting for ${what}\n${this.errors.join("\n")}`.trim());
      await new Promise((resolve) => setTimeout(resolve, 50));
    }
  }

  // Runs fn in the page as source text. It sees only its args and find. Its
  // result must be JSON.
  async evaluate(fn, ...args) {
    const expression = `(${fn})(...${JSON.stringify(args)})`;
    const { result, exceptionDetails } = await this.send("Runtime.evaluate", {
      expression: `{ const find = ${find}; ${expression} }`,
      returnByValue: true,
      awaitPromise: true,
    });
    if (exceptionDetails) throw new Error((exceptionDetails.exception?.description ?? exceptionDetails.text).split("\n")[0]); // drop the page's stack
    return result.value;
  }

  async click(target, { shift = false, right = false } = {}) {
    const point = await this.evaluate((target) => {
      const element = find(target);
      element.scrollIntoView({ block: "center", inline: "center" }); // mouse events hit whatever is at the point
      const box = element.getBoundingClientRect();
      return { x: box.x + box.width / 2, y: box.y + box.height / 2 };
    }, target);
    const button = right ? "right" : "left";
    const modifiers = shift ? 8 : 0; // 8 is Shift in the DevTools modifier bits
    for (const type of ["mousePressed", "mouseReleased"]) {
      await this.send("Input.dispatchMouseEvent", { type, ...point, button, clickCount: 1, modifiers });
    }
    await this.settle();
  }

  async focus(target) {
    await this.evaluate((target) => find(target).focus(), target);
  }

  async type(text) {
    for (const character of text) {
      await this.send("Input.dispatchKeyEvent", { type: "keyDown", key: character, text: character });
      await this.send("Input.dispatchKeyEvent", { type: "keyUp", key: character });
    }
    await this.settle(); // only after the last key: the check is that fast typing drops nothing
  }

  async press(name, modifier) {
    const keys = { // windowsVirtualKeyCode becomes the event's keyCode, which the app reads
      T: { key: "t", code: "KeyT", windowsVirtualKeyCode: 84, text: "t" },
      F: { key: "f", code: "KeyF", windowsVirtualKeyCode: 70, text: "f" },
      C: { key: "c", code: "KeyC", windowsVirtualKeyCode: 67, text: "c" },
      X: { key: "x", code: "KeyX", windowsVirtualKeyCode: 88, text: "x" },
      Tab: { key: "Tab", code: "Tab", windowsVirtualKeyCode: 9 },
      Enter: { key: "Enter", code: "Enter", windowsVirtualKeyCode: 13, text: "\r" },
    };
    const { text, ...key } = keys[name];
    const modifiers = { Alt: 1, Ctrl: 2, Meta: 4 }[modifier] ?? 0; // Meta is Cmd on a Mac
    await this.send("Input.dispatchKeyEvent", { type: "keyDown", ...key, text, modifiers });
    await this.send("Input.dispatchKeyEvent", { type: "keyUp", ...key, modifiers });
    await this.settle();
  }

  // Waits for Miso to show the last input. Miso patches just after a frame. One
  // frame fails the checks. Two pass.
  async settle() {
    await this.evaluate(
      () => new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(() => setTimeout(resolve)))),
    );
  }
}

// Runs in the page. A target is "task box", "header" (its first symbol),
// "verdict", or {line, cell}, counting cells from 1.
function find(target) {
  const selectors = { "task box": "thead input", header: "thead th", verdict: "th.verdict" };
  const element =
    typeof target === "string"
      ? document.querySelector(selectors[target])
      : document.querySelectorAll("tbody tr")[target.line - 1]?.querySelectorAll("td.cell")[target.cell - 1];
  if (!element) throw new Error(`nothing on the page for ${JSON.stringify(target)}`);
  return element;
}

// --- Running ----------------------------------------------------------------

const webDir = fileURLToPath(new URL("../web/", import.meta.url));
if (!existsSync(join(webDir, "app.wasm"))) {
  console.error("web/app.wasm is missing: run ./build-web.sh first");
  process.exit(1);
}
const server = await serve(webDir);
const browser = launchChrome();
let passed = 0;
try {
  for (const [name, check] of checks) {
    const page = await browser.open(`http://127.0.0.1:${server.address().port}/`);
    try {
      await check(page);
      if (page.errors.length) throw new Error(`the page reported errors:\n${page.errors.join("\n")}`);
      passed++;
    } catch (failure) {
      console.log(`FAIL: ${name}\n  ${failure.message.replaceAll("\n", "\n  ")}`);
    } finally {
      await page.close();
    }
  }
} finally {
  await browser.close();
  server.close();
}
console.log(`${passed}/${checks.length} browser checks passed`);
process.exit(passed === checks.length ? 0 : 1);
