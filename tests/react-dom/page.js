// What React puts on a page for some trees: each line of the input is a tree, and the same line of the output has the nodes of the container after `createRoot(container).render(tree)`, or the error that
// React reports. The page is that of jsdom. `lake exe react-dom-check page` runs this with the folder where React, React DOM and jsdom are. The first line of the output is the SHA-256 of React's file.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), readTrees = require("./trees.js"), { plain, sha256 } = readTrees;
const folder = path.resolve(process.argv[2]), file = path.join(folder, "react-dom/cjs/react-dom-client.production.js"), { JSDOM } = require(path.join(folder, "jsdom"));
const { window } = new JSDOM("<!doctype html><body></body>", { pretendToBeVisual: true }), { document } = window;
// (the globals of a page that React DOM looks for)
Object.assign(globalThis, { window, document, HTMLIFrameElement: window.HTMLIFrameElement });
const { createRoot } = require(file), { flushSync } = require(path.join(folder, "react-dom"));

const quoted = (s) => `"${plain(s)}"`;
const attribute = (a) => ` ${a.namespaceURI === null ? "" : `{${a.namespaceURI}}`}${plain(a.name)}=${quoted(a.value)}`;
const shown = (node) => node.nodeType === 3 ? quoted(node.data) : `<${plain(node.localName)}${[...node.attributes].map(attribute).join("")}>${shownAll(node)}`;
const shownAll = (node) => `[${[...node.childNodes].map(shown).join(",")}]`;

const main = async () => {
  const trees = readTrees(require(path.join(folder, "react"))), out = [sha256(file)];
  for (const [i, tree] of trees.entries()) {
    const container = document.createElement("div"), errors = [], root = createRoot(container, { onUncaughtError: (e) => errors.push(e) });
    container.innerHTML = "<i>what was there before</i>";
    document.body.append(container);
    // half of them at once, and half when React finds the time
    if (i % 2 === 0) flushSync(() => root.render(tree));
    else {
      root.render(tree);
      while (root._internalRoot.pendingLanes !== 0) await new Promise(setImmediate);
    }
    out.push(errors.length > 0 ? "throws " + plain(String(errors[0].message)) : shownAll(container).slice(1, -1));
    flushSync(() => root.unmount());
    container.remove();
  }
  process.stdout.write(out.join("\n") + "\n", () => process.exit(0));
};
main();
