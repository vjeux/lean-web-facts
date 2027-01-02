// What React does with the HTML of its own server renderer. Each line of the input is a list of trees: a server renders the first one, `hydrateRoot` gets the second one for that page, and the others
// are rendered after it. In the place of the first one there can be any text as the HTML. The same line of the output has the nodes that the parser of jsdom makes of the HTML, and then for each tree
// behind the first one the operations that React asks of the DOM, as `updates.js` has them, and the nodes of the container. The nodes of the page have the numbers from 1 on, in the order of the
// document. `lake exe react-dom-check hydrate` runs this with the folder where React, React DOM and jsdom are. The first line of the output is the SHA-256 of React's file.
"use strict";
const path = require("node:path"), { window, document, folder, file, flushSync, begin, end, shownAll } = require("./updates.js"), readTrees = require("./trees.js"), { plain, sha256 } = readTrees;
const { hydrateRoot } = require(file), { renderToString } = require(path.join(folder, "react-dom/cjs/react-dom-server-legacy.browser.production.js")), parser = new window.DOMParser();

const inOrder = (node) => [node, ...[...node.childNodes].flatMap(inOrder)];
// half of the pages are read as a whole, and half by `innerHTML`
const loaded = (html, isPage) => {
  if (isPage) return document.adoptNode(parser.parseFromString(`<!doctype html><title>a</title><div>${html}</div>`, "text/html").querySelector("div"));
  const container = document.createElement("div");
  container.innerHTML = html;
  return container;
};
const main = async () => {
  const out = [sha256(file)], all = readTrees(require(path.join(folder, "react")), (json, tree) => json.map((t) => t[0] === "h" ? t[1] : { tree: tree(t) }));
  for (const [i, [server, client, ...later]] of all.entries()) {
    const container = loaded(typeof server === "string" ? server : renderToString(server.tree), i % 2 === 0), errors = [], said = [shownAll(container)];
    document.body.append(container);
    begin(inOrder(container));
    const root = hydrateRoot(container, client.tree, {
      onUncaughtError: (e) => errors.push("throws " + plain(String(e.message))),
      onRecoverableError: (e) => errors.push("reports " + plain((/#418;.*?args\[\]=(\w+)/.exec(e.message) ?? /(#\d+);/.exec(e.message) ?? [0, String(e.message)])[1])),
    });
    while (root._internalRoot.pendingLanes !== 0) await new Promise(setImmediate);
    const ops = end();
    said.push([...errors, ops].join(" ") + " => " + shownAll(container));
    for (const { tree } of later) {
      errors.length = 0;
      begin();
      flushSync(() => root.render(tree));
      const ops = end();
      said.push([...errors, ops].join(" ") + " => " + shownAll(container));
    }
    out.push(said.join(" | "));
    flushSync(() => root.unmount());
    container.remove();
  }
  process.stdout.write(out.join("\n") + "\n", () => process.exit(0));
};
main();
