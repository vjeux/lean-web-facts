// What `jsx`, `createElement`, `cloneElement`, `isValidElement` and `Children` of React itself return for some arguments: each line of the input is a value with calls of these in it, and the same
// line of the output says what comes back, of each element that a call returns whether it and its `props` are new objects or the very ones that it comes from, what `renderToString` makes of it, and
// what the functions got that were given to `Children.map` and `Children.forEach`. `lake exe react-dom-check elements` runs this with the folder where React and React DOM are. The first line of the
// output has the SHA-256 of each file.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), fs = require("node:fs"), crypto = require("node:crypto");
const files = ["react/cjs/react-jsx-runtime.production.js", "react/cjs/react.production.js", "react-dom/cjs/react-dom-server-legacy.browser.production.js"]
  .map((f) => path.join(path.resolve(process.argv[2]), f));
// (`react` has to be the one that React DOM loads, or the hooks of the two don't meet)
const [{ jsx, Fragment }, { createElement, cloneElement, isValidElement, Children, createContext }, { renderToString }] = files.map((f) => require(f));
const { useId, useContext } = require(path.join(path.resolve(process.argv[2]), "react")), called = { jsx, createElement, cloneElement, isValidElement, ...Children };
const symbols = [Symbol.for("react.transitional.element"), Fragment, Symbol("a"), Symbol.for("react.portal"), Symbol.for("react.lazy")], contexts = [createContext(null), createContext(7)];
const Uses = ({ ids, read0, read1, children }) => {
  const found = Array.from({ length: [1, 2, 3].includes(ids) ? ids : 0 }, () => useId());
  if (read0 !== undefined) found.push(useContext(contexts[0]));
  if (read1 !== undefined) found.push(useContext(contexts[1]));
  return [...found, children];
};
const functions = [() => null, Object.assign(() => null, { defaultProps: { id: "default" } }), Uses];
// A function of the page: in each call it returns the next one of these, and begins again after the last one. It writes down what it gets, and puts what it returns into `given`.
const page = {};
let log = [], there = new Set();
const pageFunction = (returns, given) => function (child, index) {
  const next = returns[log.length % returns.length];
  log.push(`${said(child)} ${index}${this === page && arguments.length === 2 ? "" : " with something else"}`);
  given.push(next && value(next, child));
  return given.at(-1);
};
// A part of the line, which is there before the line itself has its value: an argument, or what the function of the page returns. (`got` is the child that this function got)
const value = (v, got) => {
  const made = make(v, got);
  there.add(made);
  for (const o of elementsOf(made)) there.add(o).add(o.props);
  return made;
};
const elementsOf = (v) => [v].flat(Infinity).filter(isValidElement);
// (`given` gets the arguments of a call, or what the function of the page returns)
const make = (v, got, given = []) => {
  switch (v[0]) {
    case "u": return undefined;
    case "n": return null;
    case "b": case "t": return v[1];
    case "x": return Number(v[1]);
    case "i": return BigInt(v[1]);
    case "s": return symbols[v[1]];
    case "f": return functions[v[1]];
    case "k": return contexts[v[1]];
    case "l": return v[1].map((w) => value(w, got));
    case "o": {
      const o = {};
      for (const [name, w] of v[1]) Object.defineProperty(o, name, { value: value(w, got), writable: true, enumerable: true, configurable: true });
      return o;
    }
    case "c": given.push(...v[2].map((w) => value(w, got))); return called[v[1]](...given);
    case "e": return called[v[1]](value(v[2], got), pageFunction(v[3], given), page);
    case "g": return got;
  }
};
const plain = (s) => s.replace(/[^\x20-\x7e]|["\\]/g, (c) => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0"));
const quoted = (s) => '"' + plain(s) + '"';
const said = (v) => {
  switch (typeof v) {
    case "undefined": return '["u"]';
    case "boolean": return `["b",${v}]`;
    case "string": return `["t",${quoted(v)}]`;
    case "number": return `["x","${Object.is(v, -0) ? "-0" : v}"]`;
    case "bigint": return `["i","${v}"]`;
    case "symbol": return `["s",${symbols.indexOf(v)}]`;
    case "function": return `["f",${functions.indexOf(v)}]`;
  }
  if (v === null) return '["n"]';
  if (contexts.includes(v)) return `["k",${contexts.indexOf(v)}]`;
  if (Array.isArray(v)) return `["l",[${Array.from(v, said).join(",")}]]`;
  return `["o",[${Reflect.ownKeys(v).map((k) => `[${quoted(k)},${said(v[k])}]`).join(",")}]]`;
};
const attempt = (f) => { try { return f(); } catch (e) { return "throws " + plain(String(e?.message)); } };
const out = [files.map((f) => crypto.createHash("sha256").update(fs.readFileSync(f)).digest("hex")).join(" ")];
for (const line of fs.readFileSync(0, "utf8").split("\n")) {
  if (line === "") continue;
  log = [];
  there = new Set();
  out.push(attempt(() => {
    const v = JSON.parse(line), given = [], result = make(v, undefined, given), elements = v[0] === "c" || v[0] === "e" ? elementsOf(result) : [];
    // What each of them comes from: for `jsx` and `createElement` something that has `config` as its `props`, and otherwise an element in what was given, in the same order. An object of before that
    // isn't the one in there is "another" one, and that's never right.
    const from = v[1] === "jsx" || v[1] === "createElement" ? [{ props: given[1] }] : elementsOf(given);
    const which = (o, old) => (o === old ? "same" : there.has(o) ? "another" : "new");
    const objects = elements.map((e, i) => `${which(e, from[i])} ${which(e.props, from[i]?.props)}`).join(", ");
    return [said(result), objects, attempt(() => quoted(renderToString(result, { identifierPrefix: "p" }))), log.join(" ")].join("\t");
  }));
}
process.stdout.write(out.join("\n") + "\n");
