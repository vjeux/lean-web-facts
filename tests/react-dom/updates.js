// What React asks of the DOM when it renders one tree after the other into the same container: each line of the input is a list of trees, and the same line of the output has the operations for each of
// them, in order, and the nodes that the container has then. Nodes have the numbers in which React makes them, and the container is 0. `lake exe react-dom-check updates` runs this with the folder where React, React DOM and jsdom are. The
// first line of the output is the SHA-256 of React's file.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), readTrees = require("./trees.js"), { plain, sha256 } = readTrees;
const folder = path.resolve(process.argv[2]), file = path.join(folder, "react-dom/cjs/react-dom-client.production.js"), { JSDOM } = require(path.join(folder, "jsdom"));
const { window } = new JSDOM("<!doctype html><body></body>", { pretendToBeVisual: true }), { document } = window;
// (the globals of a page that React DOM looks for)
Object.assign(globalThis, { window, document, HTMLIFrameElement: window.HTMLIFrameElement });
const { createRoot } = require(file), { flushSync } = require(path.join(folder, "react-dom"));

const quoted = (s) => `"${plain(String(s))}"`;
let log = null, numbers = new Map(), isInside = false;
const number = (node) => numbers.get(node) ?? "?";
const made = (node) => { numbers.set(node, numbers.size); return numbers.size - 1; };
// Calls `f`, and writes down what `say` makes of it, but not what the DOM calls itself.
const watch = (f, say) => function (...args) {
  if (isInside || log === null) return f.apply(this, args);
  isInside = true;
  try {
    const before = say.length > 2 ? null : say(this, args);
    const result = f.apply(this, args);
    log.push(before ?? say(this, args, result));
    return result;
  } finally { isInside = false; }
};
const method = (Class, name, say) => { Class.prototype[name] = watch(Class.prototype[name], say); };
const setter = (Class, name, say) => {
  const property = Object.getOwnPropertyDescriptor(Class.prototype, name);
  Object.defineProperty(Class.prototype, name, { ...property, set: watch(property.set, say) });
};
const { Document, Node, Element } = window;
method(Document, "createElement", (_, [tag], node) => `${made(node)} = element ${quoted(tag)}`);
method(Document, "createTextNode", (_, [data], node) => `${made(node)} = text ${quoted(data)}`);
method(Node, "appendChild", (node, [child]) => `${number(node)} append ${number(child)}`);
method(Node, "insertBefore", (node, [child, before]) => `${number(node)} insert ${number(child)} before ${number(before)}`);
method(Node, "removeChild", (node, [child]) => `${number(node)} without ${number(child)}`);
method(Element, "setAttribute", (node, [name, value]) => `${number(node)} set ${quoted(name)} ${quoted(value)}`);
method(Element, "setAttributeNS", (node, [space, name, value]) => `${number(node)} setNS ${quoted(space)} ${quoted(name)} ${quoted(value)}`);
method(Element, "removeAttribute", (node, [name]) => `${number(node)} remove ${quoted(name)}`);
setter(Node, "textContent", (node, [text]) => `${number(node)} content ${quoted(text)}`);
// a text that React has no fiber for is the content of its element: the DOM has made it itself for `textContent`, or the parser
const hasFiber = (node) => Object.keys(node).some((key) => key.startsWith("__reactFiber$"));
setter(Node, "nodeValue", (node, [text]) => hasFiber(node) ? `${number(node)} data ${quoted(text)}` : `${number(node.parentNode)} content ${quoted(text)}`);
for (const [Class, names] of [[Node, ["replaceChild"]], [Element, ["append", "prepend", "replaceChildren", "remove", "before", "after", "replaceWith", "insertAdjacentElement", "toggleAttribute", "removeAttributeNS"]]])
  for (const name of names) method(Class, name, () => `another operation: ${name}`);
setter(Element, "innerHTML", () => "another operation: innerHTML");

const attribute = (a) => ` ${a.namespaceURI === null ? "" : `{${a.namespaceURI}}`}${plain(a.name)}=${quoted(a.value)}`;
const shown = (node) => node.nodeType === 3 ? quoted(node.data) : node.nodeType === 8 ? `<!--${plain(node.data)}-->`
  : `<${plain(node.localName)}${[...node.attributes].map(attribute).join("")}>[${shownAll(node)}]`;
const shownAll = (node) => [...node.childNodes].map(shown).join(",");

// `hydrate.js` has other pages, and watches them in the same way.
const begin = (nodes) => { if (nodes) numbers = new Map(nodes.map((node, i) => [node, i])); log = []; };
const end = () => { const said = log; log = null; return said.join(", "); };
module.exports = { window, document, folder, file, flushSync, begin, end, shownAll };
if (require.main !== module) return;

const out = [sha256(file)];
for (const trees of readTrees(require(path.join(folder, "react")), (json, tree) => json.map(tree))) {
  const container = document.createElement("div"), errors = [], root = createRoot(container, { onUncaughtError: (e) => errors.push(e) });
  container.innerHTML = "<i>what was there before</i>";
  numbers = new Map([[container, 0]]);
  out.push(trees.map((tree) => {
    log = [];
    flushSync(() => root.render(tree));
    const said = log;
    log = null;
    return errors.length > 0 ? "throws " + plain(String(errors[0].message)) : said.join(", ") + " => " + shownAll(container);
  }).join(" | "));
  flushSync(() => root.unmount());
}
process.stdout.write(out.join("\n") + "\n", () => process.exit(0));
