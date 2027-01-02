// What React itself makes of some trees: each line of the input is a tree, and the same line of the output is what `renderToString` returns for it, or the error that it throws.
// `lake exe react-dom-check` runs this with the folder where React and React DOM are. The first line of the output is the SHA-256 of React's file.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), fs = require("node:fs"), crypto = require("node:crypto");
const folder = path.resolve(process.argv[2]);
const file = path.join(folder, "react-dom/cjs/react-dom-server-legacy.browser.production.js");
const { createElement, Fragment } = require(path.join(folder, "react")), { renderToString } = require(file);
const nothings = [null, undefined, true, false];
const value = (v) => v[0] === "n" ? nothings[v[1]] : v[0] === "b" ? v[1] : v[0] === "t" ? v[1] : v[0] === "x" ? Number(v[1]) : v[1] ? () => {} : Symbol("a");
let count = 0;
const tree = (t) => {
  switch (t[0]) {
    case "u": return count++ % 2 === 0 ? null : undefined; // (both are the same to React here)
    case "b": case "t": case "x": return value(t);
    case "f": return createElement(Fragment, t[1] === null ? null : { key: t[1] }, tree(t[2]));
    case "l": return t[1].map(tree);
    case "e": {
      const props = {};
      if (t[2] !== null) props.key = t[2];
      for (const [name, v] of t[3]) props[name] = value(v);
      return createElement(t[1], props, tree(t[4]));
    }
  }
};
const plain = (s) => s.replace(/[^\x20-\x7e]|["\\]/g, (c) => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0"));
const out = [crypto.createHash("sha256").update(fs.readFileSync(file)).digest("hex")];
for (const line of fs.readFileSync(0, "utf8").split("\n")) {
  if (line === "") continue;
  try { out.push(plain(renderToString(tree(JSON.parse(line))))); } catch (e) { out.push("throws " + plain(String(e.message))); }
}
process.stdout.write(out.join("\n") + "\n");
