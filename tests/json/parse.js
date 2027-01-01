// What `JSON.parse` makes of some texts: each line of the input is a text as a JSON string, and the same line of the output is its value, written so that nothing of it is lost, or `none`.
// `lake exe json-check` runs this.
"use strict";
const plain = (s) => s.replace(/[^\x20-\x7e]|["\\]/g, (c) => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0"));
const bits = (x) => { const b = Buffer.alloc(8); b.writeDoubleBE(x); return b.toString("hex"); };
const show = (v) => v === null ? "null" : typeof v === "boolean" ? String(v) : typeof v === "number" ? "#" + bits(v) : typeof v === "string" ? '"' + plain(v) + '"'
  : Array.isArray(v) ? "[" + v.map(show).join(",") + "]" : "{" + Object.keys(v).sort().map((k) => '"' + plain(k) + '":' + show(v[k])).join(",") + "}";
const out = [];
for (const line of require("node:fs").readFileSync(0, "utf8").split("\n")) {
  if (line === "") continue;
  const text = JSON.parse(line);
  try { out.push(show(JSON.parse(text))); } catch (e) { if (!(e instanceof SyntaxError)) throw e; out.push("none"); }
}
process.stdout.write(out.join("\n") + "\n");
