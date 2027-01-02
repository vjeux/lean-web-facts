// What React's own functions for the properties of an element ask of it, one call at a time: each line of the input is a tag with its properties before and now, and the same line of the output has the
// operations of `setInitialProperties`, when there are none of before, or of `updateProperties`. `lake exe react-dom-check client` compares that with `ReactDom/Client.lean`.
// React doesn't hand these functions out. So its file is loaded with one line more at its end.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), fs = require("node:fs"), Module = require("node:module"), readTrees = require("./trees.js"), { plain, sha256 } = readTrees;
const folder = path.resolve(process.argv[2]), file = path.join(folder, "react-dom/cjs/react-dom-client.production.js"), opened = new Module(file, module);
opened.filename = file;
opened.paths = Module._nodeModulePaths(path.dirname(file));
opened._compile(fs.readFileSync(file, "utf8") + "\nexports.opened = { setInitialProperties, updateProperties };\n", file);
const { setInitialProperties, updateProperties } = opened.exports.opened, quoted = (s) => `"${plain(String(s))}"`;

// an element that only writes down what it's asked for
const element = (log) => ({
  firstChild: null,
  // (a `video` gets listeners, which aren't described)
  addEventListener() {},
  setAttribute(name, value) { log.push(`0 set ${quoted(name)} ${quoted(value)}`); },
  setAttributeNS(space, name, value) { log.push(`0 setNS ${quoted(space)} ${quoted(name)} ${quoted(value)}`); },
  removeAttribute(name) { log.push(`0 remove ${quoted(name)}`); },
  set textContent(text) { log.push(`0 content ${quoted(text)}`); },
});
const out = [sha256(file)];
for (const [tag, last, next] of readTrees(require(path.join(folder, "react")), ([tag, ...both], tree) => {
  // `tree` reads any value of an attribute, and the content of an element is the same for these functions whatever it is, when it's no text
  const value = (v) => v[0] === "n" ? [null, undefined][v[1]] : v[0] === "c" ? () => {} : v[0] === "e" || v[0] === "l" ? [] : tree(v);
  return [tag, ...both.map((props) => props && Object.fromEntries(props.map(([name, v]) => [name, value(v)])))];
})) {
  const log = [];
  try { last === null ? setInitialProperties(element(log), tag, next) : updateProperties(element(log), tag, last, next); out.push(log.join(", ")); } catch (e) { out.push("throws"); }
}
process.stdout.write(out.join("\n") + "\n");
