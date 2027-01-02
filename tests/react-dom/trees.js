// The trees that `lake exe react-dom-check` writes as JSON, one in each line, and how it writes texts.
"use strict";
const fs = require("node:fs"), crypto = require("node:crypto");
const nothings = [null, undefined, true, false];
const value = (v) => v[0] === "n" ? nothings[v[1]] : v[0] === "b" ? v[1] : v[0] === "t" ? v[1] : v[0] === "x" ? Number(v[1]) : v[1] ? () => {} : Symbol("a");

// `read` gets the JSON of a line, and a function that makes a tree of some JSON.
module.exports = ({ createElement, Fragment }, read = (json, tree) => tree(json)) => {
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
  return fs.readFileSync(0, "utf8").split("\n").filter((line) => line !== "").map((line) => read(JSON.parse(line), tree));
};
module.exports.plain = (s) => s.replace(/[^\x20-\x7e]|["\\]/g, (c) => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0"));
module.exports.sha256 = (file) => crypto.createHash("sha256").update(fs.readFileSync(file)).digest("hex");
