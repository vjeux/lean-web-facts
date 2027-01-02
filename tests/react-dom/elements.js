// What `jsx` and `createElement` of React itself return for some arguments: each line of the input is a value with calls of the two in it, and the same line of the output says what comes
// back, whether the properties of the element are the very object that the call got, and what `renderToString` makes of it. `lake exe react-dom-check elements` runs this with the folder where
// React and React DOM are. The first line of the output has the SHA-256 of each file.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), fs = require("node:fs"), crypto = require("node:crypto");
const files = ["react/cjs/react-jsx-runtime.production.js", "react/cjs/react.production.js", "react-dom/cjs/react-dom-server-legacy.browser.production.js"]
  .map((f) => path.join(path.resolve(process.argv[2]), f));
// (`react` has to be the one that React DOM loads, or the hooks of the two don't meet)
const [{ jsx, Fragment }, { createElement, createContext }, { renderToString }] = files.map((f) => require(f)), { useId, useContext } = require(path.join(path.resolve(process.argv[2]), "react"));
const symbols = [Symbol.for("react.transitional.element"), Fragment, Symbol("a")], contexts = [createContext(null), createContext(7)];
const Uses = ({ ids, read0, read1, children }) => {
  const found = Array.from({ length: [1, 2, 3].includes(ids) ? ids : 0 }, () => useId());
  if (read0 !== undefined) found.push(useContext(contexts[0]));
  if (read1 !== undefined) found.push(useContext(contexts[1]));
  return [...found, children];
};
const functions = [() => null, Object.assign(() => null, { defaultProps: { id: "default" } }), Uses];
const value = (v) => {
  switch (v[0]) {
    case "u": return undefined;
    case "n": return null;
    case "b": case "t": return v[1];
    case "x": return Number(v[1]);
    case "i": return BigInt(v[1]);
    case "s": return symbols[v[1]];
    case "f": return functions[v[1]];
    case "k": return contexts[v[1]];
    case "l": return v[1].map(value);
    case "o": {
      const o = {};
      for (const [name, w] of v[1]) Object.defineProperty(o, name, { value: value(w), writable: true, enumerable: true, configurable: true });
      return o;
    }
    case "c": return call(v).result;
  }
};
const call = (v) => {
  const given = v[2].map(value), result = (v[1] ? jsx : createElement)(...given);
  return { result, same: given.length > 1 && result.props === given[1] };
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
const attempt = (f) => { try { return f(); } catch (e) { return "throws " + plain(String(e.message)); } };
const out = [files.map((f) => crypto.createHash("sha256").update(fs.readFileSync(f)).digest("hex")).join(" ")];
for (const line of fs.readFileSync(0, "utf8").split("\n")) {
  if (line === "") continue;
  out.push(attempt(() => {
    const v = JSON.parse(line), { result, same } = v[0] === "c" ? call(v) : { result: value(v), same: false };
    return said(result) + "\t" + same + "\t" + attempt(() => quoted(renderToString(result, { identifierPrefix: "p" })));
  }));
}
process.stdout.write(out.join("\n") + "\n");
