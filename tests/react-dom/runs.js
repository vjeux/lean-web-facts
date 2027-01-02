// Which functions of React run, and how many of their lines, when it renders trees like those that `ReactDom.html` describes. V8 counts that itself.
//   node tests/react-dom/runs.js <node_modules> [trees | components]
// It says how much of React a theorem for every tree has to look at (spec 031).
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), fs = require("node:fs"), inspector = require("node:inspector");
const folder = path.resolve(process.argv[2]), files = ["react/cjs/react.production.js", "react/cjs/react-jsx-runtime.production.js", "react-dom/cjs/react-dom-server-legacy.browser.production.js"];
const session = new inspector.Session();
session.connect();
const post = (method, parameters) => new Promise((ok, no) => session.post(method, parameters, (error, result) => error ? no(error) : ok(result)));

let seed = 7;
const below = (n) => (seed = (seed * 48271) % 2147483647) % n, oneOf = (a) => a[below(a.length)];
const names = ["className", "id", "tabIndex", "href", "src", "onClick", "data-x", "aria-label", "hidden", "disabled", "cols", "rowSpan", "strokeWidth", "title", "width", "contentEditable", "download",
  "xlinkHref", "muted", "lang"];
const someValue = () => oneOf([null, true, false, "", "a & <b>", 5, 1.5, "/x?a=1&b=2", () => {}, "javascript:alert(1)"]);

const main = async () => {
  await post("Profiler.enable");
  await post("Profiler.startPreciseCoverage", { callCount: true, detailed: true });
  const React = require(path.join(folder, "react")), { jsx } = require(path.join(folder, "react/jsx-runtime")), { renderToString } = require(path.join(folder, files[2]));
  const { createElement, Fragment } = React;
  const element = (depth) => {
    const props = {};
    for (let i = below(4); i > 0; i--) props[oneOf(names)] = someValue();
    for (const name of ["cols", "rowSpan"]) if (typeof props[name] !== "number") delete props[name];
    const tag = oneOf(["div", "span", "p", "a", "ul", "li", "pre", "br", "td"]);
    if (tag !== "br") props.children = tree(depth - 1);
    return below(2) ? jsx(tag, props, below(2) ? "k" + depth : undefined) : createElement(tag, props);
  };
  const tree = (depth) => {
    if (depth === 0) return oneOf([null, undefined, true, 0, 7.25, "", "text", 'a & "b" <c>']);
    const which = below(8);
    if (which === 0) return tree(0);
    if (which === 1) return [tree(depth - 1), tree(depth - 1), tree(depth - 1)];
    if (which === 2) return createElement(Fragment, { key: "k" }, tree(depth - 1));
    if (which === 3) return jsx(Fragment, { children: tree(depth - 1) });
    return element(depth);
  };
  for (let i = 0; i < 20000; i++) renderToString(tree(i % 6));
  if (process.argv[3] === "components") {
    const Colour = React.createContext("red");
    const Counter = ({ n }) => {
      const colour = React.useContext(Colour), id = React.useId(), ref = React.useRef(n), [count] = React.useState(() => n + 1), [sum] = React.useReducer((a, b) => a + b, n);
      const twice = React.useMemo(() => n * 2, [n]), get = React.useCallback(() => count, [count]);
      React.useEffect(() => {});
      return createElement("b", { id, title: colour }, count, ref.current, twice, sum, get());
    };
    const Kept = React.memo(Counter), Forwarded = React.forwardRef((props) => createElement("i", null, props.x));
    const App = ({ n }) => createElement(Colour.Provider, { value: "blue" }, createElement(Counter, { n }), createElement(Kept, { n }), createElement(Forwarded, { x: n }), [1, 2, 3].map((k) => createElement(Counter, { key: k, n: k })));
    for (let i = 0; i < 300; i++) renderToString(createElement(App, { n: i }));
  }
  const { result } = await post("Profiler.takePreciseCoverage");
  for (const file of files) {
    const { functions } = result.find((r) => r.url.endsWith("/" + file)), text = fs.readFileSync(path.join(folder, file), "utf8");
    const ranges = functions.flatMap((f) => f.ranges), starts = [...text.matchAll(/^[ \t]*(?=\S)/gm)].map((m) => m.index + m[0].length);
    const ran = (at) => ranges.reduce((best, r) => r.startOffset <= at && at < r.endOffset && r.endOffset - r.startOffset <= best.endOffset - best.startOffset ? r : best, { startOffset: 0, endOffset: Infinity, count: 1 }).count > 0;
    const named = functions.filter((f) => f.functionName !== "" && f.functionName !== "requireReact"), rows = named.filter((f) => f.ranges[0].count > 0).map((f) => {
      const { startOffset, endOffset } = f.ranges[0], inside = starts.filter((at) => startOffset < at && at < endOffset);
      return { name: f.functionName, line: text.slice(0, startOffset).split("\n").length, lines: inside.filter(ran).length, of: inside.length };
    }).sort((a, b) => a.line - b.line);
    console.log(`${file}: ${rows.length} of ${named.length} functions that have a name, ${rows.reduce((n, r) => n + r.lines, 0)} lines`);
    for (const { name, line, lines, of } of rows) console.log(`  ${line} ${name}: ${lines} of ${of} lines`);
  }
};
main();
