// What React itself makes of some trees: each line of the input is a tree, and the same line of the output is what `renderToString` returns for it, or the error that it throws.
// `lake exe react-dom-check html` runs this with the folder where React and React DOM are. The first line of the output is the SHA-256 of React's file.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), readTrees = require("./trees.js"), { plain, sha256 } = readTrees;
const folder = path.resolve(process.argv[2]), file = path.join(folder, "react-dom/cjs/react-dom-server-legacy.browser.production.js");
const { renderToString } = require(file), out = [sha256(file)];
for (const tree of readTrees(require(path.join(folder, "react")))) {
  try { out.push(plain(renderToString(tree))); } catch (e) { out.push("throws " + plain(String(e.message))); }
}
process.stdout.write(out.join("\n") + "\n");
