// What React's own functions do, one call at a time: each line of the input is the name of a function of React DOM and what it gets, and the same line of the output is what it gives back and what it has
// changed. `lake exe react-dom-check functions` compares that with `ReactDom/Server.lean`, which has one function for each of them.
// React doesn't hand these functions out. So its file is loaded with one line more at its end.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), fs = require("node:fs"), crypto = require("node:crypto"), Module = require("node:module");
const folder = path.resolve(process.argv[2]), file = path.join(folder, "react-dom/cjs/react-dom-server-legacy.browser.production.js"), text = fs.readFileSync(file, "utf8");
const names = ["pushAttribute", "pushStartInstance", "endChunkForTag", "pushTextInstance", "illegalAttributeNameCache", "validatedAttributeNameCache", "validatedTagCache", "endTagCache"];
const opened = new Module(file, module);
opened.filename = file;
opened.paths = Module._nodeModulePaths(path.dirname(file));
opened._compile(text + `\nexports.opened = { ${names.join(", ")} };\n`, file);
const react = opened.exports.opened, { createElement, Fragment } = require(path.join(folder, "react"));

const node = (v) => {
  switch (v[0]) {
    case "u": return undefined;
    case "n": return null;
    case "b": case "t": return v[1];
    case "x": return Number(v[1]);
    case "c": return v[1] ? () => {} : Symbol("a");
    case "l": return v[1].map(node);
    case "e": { const props = {}; for (const [name, value] of v[3]) props[name] = node(value); return { $$typeof: createElement("a").$$typeof, type: v[1] === null ? Fragment : v[1], key: v[2], ref: null, props }; }
  }
};
const plain = (s) => s.replace(/[^\x20-\x7e]|["\\]/g, (c) => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0")), quoted = (s) => '"' + plain(s) + '"';
const clear = () => {
  for (const cache of [react.illegalAttributeNameCache, react.validatedAttributeNameCache]) for (const key of Object.keys(cache)) delete cache[key];
  react.validatedTagCache.clear(); react.endTagCache.clear();
};
const fill = ([safe, unsafe, starts, ends]) => {
  clear();
  for (const s of safe) react.validatedAttributeNameCache[s] = true;
  for (const s of unsafe) react.illegalAttributeNameCache[s] = true;
  for (const [tag, chunk] of starts) react.validatedTagCache.set(tag, chunk);
  for (const [tag, chunk] of ends) react.endTagCache.set(tag, chunk);
};
const sorted = (a) => "[" + a.map(quoted).sort().join(",") + "]", pairs = (m) => "[" + [...m].map(([k, v]) => "[" + quoted(k) + "," + quoted(v) + "]").sort().join(",") + "]";
const caches = () => `[${sorted(Object.keys(react.validatedAttributeNameCache))},${sorted(Object.keys(react.illegalAttributeNameCache))},${pairs(react.validatedTagCache)},${pairs(react.endTagCache)}]`;
const chunks = (a) => "[" + a.map(quoted).join(",") + "]";
const calls = {
  pushAttribute: (target, name, value) => { react.pushAttribute(target, name, node(value)); return chunks(target); },
  pushStartInstance: (target, tag, props) => {
    const given = {}; for (const [name, value] of props) given[name] = node(value);
    const format = { insertionMode: 2, selectedValue: null, tagScope: 0, viewTransition: null };
    const rest = react.pushStartInstance(target, tag, given, {}, {}, null, null, format, false);
    // (null, or one of the values that went in: the content, if it's that one)
    return `${rest === null ? "null" : quoted(Object.is(given.children, rest) ? "children" : Object.keys(given).find((name) => Object.is(given[name], rest)))} ${chunks(target)}`;
  },
  endChunkForTag: (tag) => quoted(react.endChunkForTag(tag)),
  renderToString: (value) => quoted(opened.exports.renderToString(node(value))),
  pushTextInstance: (target, value, embedded) => `${react.pushTextInstance(target, value, { generateStaticMarkup: false }, embedded)} ${chunks(target)}`,
};
const out = [crypto.createHash("sha256").update(text).digest("hex")];
for (const line of fs.readFileSync(0, "utf8").split("\n")) {
  if (line === "") continue;
  const [name, before, ...args] = JSON.parse(line);
  fill(before);
  let said; try { said = calls[name](...args); } catch (e) { out.push("throws"); continue; }
  out.push(said + " " + caches());
}
process.stdout.write(out.join("\n") + "\n");
