// What components do that use hooks, when React renders them on a server. Each line of the input is `[functions, contexts, prefix, rounds]`: functions of a page in a small language, and which of them
// are rendered as components, one after the other, and where in the tree, or called as no component. The line of the output has what each component returned, whether it used an id, and what every hook gave on the way, in every
// run of the component. `lake exe react-dom-check hooks` compares that with `ReactDom/Hooks.lean`. React doesn't hand out its function for one component. So its file is loaded with some lines more at its end.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), fs = require("node:fs"), crypto = require("node:crypto"), Module = require("node:module");
const folder = path.resolve(process.argv[2]), file = path.join(folder, "react-dom/cjs/react-dom-server-legacy.browser.production.js"), text = fs.readFileSync(file, "utf8");
const opened = new Module(file, module);
opened.filename = file;
opened.paths = Module._nodeModulePaths(path.dirname(file));
opened._compile(text + `
exports.begin = (idPrefix) => { ReactSharedInternals.H = HooksDispatcher; currentResumableState = { idPrefix }; };
exports.end = () => { resetHooksState(); ReactSharedInternals.H = null; currentResumableState = null; };
exports.usedId = () => 0 !== localIdCounter;
Object.assign(exports, { renderWithHooks, pushTreeContext, emptyTreeContext });
`, file);
const dom = opened.exports, react = require(path.join(folder, "react"));

const plain = (s) => s.replace(/[^\x20-\x7e]|["\\]/g, (c) => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0")), quoted = (s) => '"' + plain(s) + '"';
const contextAt = (places) => places.reduce((c, [total, index]) => dom.pushTreeContext(c, total, index), dom.emptyTreeContext);

const render = (functions, contexts, prefix, rounds) => {
  const regs = [], log = [], setters = [], refs = [], Contexts = contexts.map(() => react.createContext());
  let calls = 0;
  const said = (v) => {
    switch (typeof v) {
      case "undefined": return '["u"]';
      case "boolean": return `["b",${v}]`;
      case "string": return `["t",${quoted(v)}]`;
      case "number": return `["x","${Object.is(v, -0) ? "-0" : v}"]`;
      case "symbol": return v === Symbol.for("react.memo_cache_sentinel") ? '["s",0]' : '["s",-1]';
      case "function": return setters.includes(v) ? `["set",${setters.indexOf(v)}]` : `["f",${table.indexOf(v)}]`;
    }
    return v === null ? '["n"]' : Array.isArray(v) ? `["l",[${v.map(said).join(",")}]]` : `["ref",${refs.indexOf(v)}]`;
  };
  const number = (all, v) => { if (!all.includes(v)) all.push(v); return v; };
  const value = (e, args) => {
    switch (e[0]) {
      case "const": return literal(e[1]);
      case "reg": return regs[e[1]];
      case "arg": return args[e[1]];
      case "func": return table[e[1]];
      case "list": return e[1].map((e) => value(e, args)).map((v) => Array.isArray(v) ? null : v);
      case "plus": {
        const a = value(e[1], args), b = value(e[2], args), isObject = (v) => typeof v === "object" && v !== null || typeof v === "function" || typeof v === "symbol";
        return isObject(a) || isObject(b) ? undefined : typeof a === "number" && typeof b === "number" ? a + b : `${a}${b}`.length < 100 ? `${a}${b}` : undefined;
      }
      case "less": { const a = value(e[1], args), b = value(e[2], args); return typeof a === "number" && typeof b === "number" && a < b; }
    }
  };
  const literal = (v) => v[0] === "u" ? undefined : v[0] === "n" ? null : v[0] === "x" ? Number(v[1]) : v[1];
  const put = (r, v) => { regs[r] = v; log.push(said(v)); };
  const both = (r, q, [state, setter]) => { number(setters, setter); put(r, state); put(q, setter); };
  const step = (s, args) => {
    const of = (e) => value(e, args);
    switch (s[0]) {
      case "put": return put(s[1], of(s[2]));
      case "useState": return both(s[1], s[2], react.useState(of(s[3])));
      case "useReducer": return both(s[1], s[2], react.useReducer(of(s[3]), of(s[4]), of(s[5])));
      case "useMemo": return put(s[1], react.useMemo(of(s[2]), of(s[3])));
      case "useCallback": return put(s[1], react.useCallback(of(s[2]), of(s[3])));
      case "useRef": return put(s[1], number(refs, react.useRef(of(s[2]))));
      case "useContext": return put(s[1], react.useContext(Contexts[s[2]]));
      case "useId": return put(s[1], react.useId());
      case "useEffect": return put(s[1], react[["useEffect", "useLayoutEffect", "useInsertionEffect", "useImperativeHandle", "useDebugValue"][s[2]]](() => log.push("an effect"), []));
      case "useDeferredValue": return put(s[1], react.useDeferredValue(of(s[2]), of(s[3])));
      case "useTransition": return put(s[1], react.useTransition()[0]);
      case "useOptimistic": return put(s[1], react.useOptimistic(of(s[2]))[0]);
      case "useSyncExternalStore": return put(s[1], react.useSyncExternalStore(() => log.push("subscribed"), () => log.push("asked"), of(s[2])));
      case "useMemoCache": return put(s[1], react.__COMPILER_RUNTIME.c(s[2]));
      case "read": return put(s[1], regs[s[2]].current);
      case "write": regs[s[1]].current = of(s[2]); return;
      case "set": regs[s[1]](of(s[2])); return;
      case "call": { const f = of(s[2]); return put(s[1], typeof f === "function" ? f(...s[3].map(of)) : undefined); }
      case "when": if (of(s[1]) === true) for (const t of s[2]) step(t, args); return;
    }
  };
  const table = functions.map(({ body, result }) => function (...args) {
    if (++calls > 300) throw Error("too many calls");
    for (const s of body) step(s, args);
    return value(result, args);
  });
  Contexts.forEach((c, i) => { c._currentValue2 = literal(contexts[i]); });
  const out = [];
  for (const [f, props, places] of rounds) {
    dom.begin(prefix);
    try {
      const result = places ? dom.renderWithHooks(null, { thenableState: null, treeContext: contextAt(places) }, null, table[f], literal(props), undefined) : table[f](literal(props));
      out.push(said(result) + " " + (places !== null && dom.usedId()));
    } finally { dom.end(); }
  }
  return [...out, ...log].join(" ");
};

const out = [crypto.createHash("sha256").update(text).digest("hex")];
for (const line of fs.readFileSync(0, "utf8").split("\n")) {
  if (line === "") continue;
  try { out.push(render(...JSON.parse(line))); } catch (e) { out.push("throws " + plain(String(e.message))); }
}
process.stdout.write(out.join("\n") + "\n");
