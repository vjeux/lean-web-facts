// What React does with small apps: each line of the input is `[things, events]`, an app in the language of `ReactDom/Client/Try/Language.lean` and what happens to it. The same line of the output is its
// log, with a tab between two entries: in order, each call of a function of the page with what it got and gave, what each hook gave, each operation of the DOM for which this file listens, and after each
// event the nodes of the container. `lake exe react-dom-check apps` runs this with the folder where React, React DOM and jsdom are, and the most calls that an app can have. The first line of the output
// has the SHA-256 of React's files.
//
// An object is said as `#3`, by the order in which the log comes to it, and the first time with what is in it. Nodes have the numbers in which React makes them, and the container is 0.
//
// Behind a `\u0001` an entry has what is only compared, and what nobody has to read. That's everything that the app has made since the last one, each thing with a number and with what is in it, and for a
// function its place in the app; what it has given React; the number of each object that the entry speaks of, also where it only says a name; what an event says of itself; for a call how many arguments there
// were; and whether a text has come into an element by `textContent` or into the text that it had by `nodeValue`. What an app keeps for itself, in a variable or in an object, comes to light when it's used.
//
// Not in the log: what `this` is in a call, what React reads of the page, `onclick = …`, which it sets beside `onClick`, and the listeners that it adds to single nodes.
"use strict";
process.env.NODE_ENV = "production";
const path = require("node:path"), fs = require("node:fs"), vm = require("node:vm"), Module = require("node:module"), { plain, sha256 } = require("./trees.js");
const folder = path.resolve(process.argv[2]), { JSDOM, VirtualConsole } = require(path.join(folder, "jsdom"));
const { window } = new JSDOM("<!doctype html><body></body>", { pretendToBeVisual: true, virtualConsole: new VirtualConsole() }), { document } = window;
const quoted = (s) => `"${plain(String(s))}"`;

/* ---- What React finds around it ---- */

// The clock stands still until something moves it, and `setImmediate`, which the Scheduler uses, and timers keep what they get until an event runs it. So React's own Scheduler does the rest.
let clock, tasks, timers, log, said, traced = [];
const trace = (s) => { traced.push(s); }, note = (entry) => { log.push([entry, ...traced.length === 0 ? [] : [traced.join(" ")]].join("\u0001")); traced = []; };
performance.now = () => clock;
Object.assign(globalThis, {
  window, document, HTMLIFrameElement: window.HTMLIFrameElement, FormData: window.FormData,
  setImmediate: (f) => { tasks.push(f); },
  setTimeout: (f, ms = 0) => { const timer = { f, at: clock + ms }; timers.push(timer); return timer; },
  clearTimeout: (timer) => { timers = timers.filter((t) => t !== timer); },
  reportError: (e) => note(`reported ${said(e)}`),
});
process.on("uncaughtException", (e) => note(`throws later ${said(e)}`)).on("unhandledRejection", () => {});
const microtasks = () => process._tickCallback();

// Each app gets React's files anew. So nothing that React keeps comes from the app before, such as its counter for `useId`.
const files = { react: "react/cjs/react.production.js", "react/jsx-runtime": "react/cjs/react-jsx-runtime.production.js", scheduler: "scheduler/cjs/scheduler.production.js",
  "react-dom": "react-dom/cjs/react-dom.production.js", "react-dom/client": "react-dom/cjs/react-dom-client.production.js",
  "react-dom/server": "react-dom/cjs/react-dom-server-legacy.browser.production.js" };
const script = (file) => new vm.Script(Module.wrap(fs.readFileSync(path.join(folder, file), "utf8")), { filename: path.join(folder, file) });
const scripts = Object.fromEntries(Object.entries(files).map(([name, file]) => [name, script(file)]));
const load = () => {
  const loaded = {}, need = (name) => {
    if (!(name in loaded)) {
      const module = loaded[name] = { exports: {} };
      scripts[name].runInThisContext().call(module.exports, module.exports, need, module, files[name], "");
    }
    return loaded[name].exports;
  };
  return need;
};

/* ---- The DOM ---- */

// When somebody clicks, a browser runs the microtasks after each listener. When a script calls `click()`, they wait until the script is through.
let isByPerson = false, depth = 0;
const heard = new Set("click input change focusin focusout mousedown mouseup mouseover mouseout keydown keyup submit reset scroll".split(" ")), listeners = new WeakMap();
const { addEventListener, removeEventListener } = window.EventTarget.prototype;
window.EventTarget.prototype.addEventListener = function (type, listener, options) {
  if (!heard.has(type)) return; // (an app has no other events, and React listens to 80 kinds)
  if (!listeners.has(listener)) listeners.set(listener, function (e) {
    depth++;
    try { listener.call(this, e); } catch (error) { reportError(error); } finally { if (--depth === 0 && isByPerson) microtasks(); }
  });
  addEventListener.call(this, type, listeners.get(listener), options);
};
window.EventTarget.prototype.removeEventListener = function (type, listener, options) { removeEventListener.call(this, type, listeners.get(listener) ?? listener, options); };

let nodes = new Map(), isInside = false, isWatching = false;
const number = (node) => nodes.get(node) ?? "?";
const made = (node) => { nodes.set(node, nodes.size); return number(node); };
// An operation has an entry of its own. What the app has made in the meantime waits for the next one of the page.
const aside = (f) => { const pending = traced; traced = []; try { return f(); } finally { traced = pending; } };
// Calls `f`, and writes down what `say` makes of it, but not what the DOM calls itself.
const watch = (f, say) => function (...args) {
  if (isInside || !isWatching) return f.apply(this, args);
  isInside = true;
  try {
    return aside(() => {
      const before = say.length > 2 ? null : say(this, args), result = f.apply(this, args);
      note(before ?? say(this, args, result));
      return result;
    });
  } finally { isInside = false; }
};
const method = (Class, name, say) => { Class.prototype[name] = watch(Class.prototype[name], say); };
const setter = (Class, name, say) => {
  const property = Object.getOwnPropertyDescriptor(Class.prototype, name);
  Object.defineProperty(Class.prototype, name, { ...property, set: watch(property.set, say) });
};
const { Document, Node, Element, HTMLElement } = window;
method(Document, "createElement", (_, [tag], node) => `${made(node)} = element ${quoted(tag)}`);
method(Document, "createElementNS", (_, [space, tag], node) => `${made(node)} = element ${quoted(tag)} of ${quoted(space)}`);
method(Document, "createTextNode", (_, [data], node) => `${made(node)} = text ${quoted(data)}`);
method(Node, "appendChild", (node, [child]) => `${number(node)} append ${number(child)}`);
method(Node, "insertBefore", (node, [child, before]) => `${number(node)} insert ${number(child)} before ${number(before)}`);
method(Node, "removeChild", (node, [child]) => `${number(node)} without ${number(child)}`);
method(Element, "setAttribute", (node, [name, value]) => `${number(node)} set ${quoted(name)} ${quoted(value)}`);
method(Element, "setAttributeNS", (node, [space, name, value]) => `${number(node)} setNS ${quoted(space)} ${quoted(name)} ${quoted(value)}`);
method(Element, "removeAttribute", (node, [name]) => `${number(node)} remove ${quoted(name)}`);
method(HTMLElement, "focus", (node) => `${number(node)} focus`);
setter(Node, "textContent", (node, [text]) => { trace("textContent"); return `${number(node)} content ${quoted(text)}`; });
// a text that the DOM has made itself for `textContent` is the content of its element
setter(Node, "nodeValue", (node, [text]) => { if (nodes.has(node)) return `${number(node)} data ${quoted(text)}`; trace("nodeValue"); return `${number(node.parentNode)} content ${quoted(text)}`; });
setter(Element, "innerHTML", (node, [html]) => `${number(node)} html ${quoted(html)}`);
for (const [Class, names] of [["Input", ["value", "defaultValue", "checked", "defaultChecked", "type", "name", "multiple"]], ["TextArea", ["value", "defaultValue"]], ["Select", ["value", "multiple", "size"]],
  ["Option", ["selected", "defaultSelected"]], ["Image", ["src", "srcset"]], ["Media", ["muted"]]])
  for (const name of names) setter(window[`HTML${Class}Element`], name, (node, [value]) => `${number(node)}.${name} = ${said(value)}`);
for (const [Class, names] of [[Node, ["replaceChild"]], [Element, ["append", "prepend", "replaceChildren", "remove", "before", "after", "replaceWith", "insertAdjacentElement", "toggleAttribute", "removeAttributeNS"]]])
  for (const name of names) method(Class, name, () => `another operation: ${name}`);
const style = Object.getOwnPropertyDescriptor(HTMLElement.prototype, "style");
Object.defineProperty(HTMLElement.prototype, "style", { ...style, get() {
  const real = style.get.call(this), node = this;
  return !isWatching ? real : new Proxy({}, {
    get: (_, name) => name === "setProperty" ? (...args) => { aside(() => note(`${number(node)}.style ${args.map(quoted).join(" ")}`)); real.setProperty(...args); } : real[name],
    set: (_, name, value) => { aside(() => note(`${number(node)}.style ${quoted(name)} ${quoted(value)}`)); real[name] = value; return true; },
  });
} });

const attribute = (a) => ` ${a.namespaceURI === null ? "" : `{${a.namespaceURI}}`}${plain(a.name)}=${quoted(a.value)}`;
// what somebody has typed or chosen isn't in the attributes
const field = (node) => /^(input|textarea|select)$/.test(node.localName) ? ` .value=${quoted(node.value)}${node.checked ? " .checked" : ""}` : "";
const shown = (node) => node.nodeType === 3 ? quoted(node.data) : node.nodeType === 8 ? `<!--${plain(node.data)}-->` :
  `<${plain(node.localName)}${[...node.attributes].map(attribute).join("")}${field(node)}>[${shownAll(node)}]`;
const shownAll = (node) => [...node.childNodes].map(shown).join(",");

/* ---- The language ---- */

// What a hook or a function of React returns, when it's an Array, and how the log calls what React has made itself.
const several = new Set(["useState", "useReducer", "useTransition", "useOptimistic", "useActionState"]);
const ofReact = { useState: [, "set"], useReducer: [, "set"], useTransition: [, "start"], useOptimistic: [, "set"], useActionState: [, "act"], useRef: ["ref"], useMemoCache: ["cache"], useEffectEvent: ["event"] };
const isObject = (v) => (typeof v === "object" && v !== null) || typeof v === "function";
const bind = (env, name, v) => { const inner = Object.create(env); inner[name] = v; return inner; };
const most = Number(process.argv[3]); // calls of functions of the page. An app with more of them is left out.

// The functions and other things of a page, which uses this instance of React. `api` are React's functions by their names.
const makePage = (things, need, api) => {
  const react = need("react"), { jsx } = need("react/jsx-runtime"), { createPortal } = need("react-dom");
  const names = new Map(["Fragment", "Suspense", "Activity", "StrictMode", "Profiler", "ViewTransition"].map((name) => [react[name], name])), named = new Map([...names].map(([v, name]) => [name, v]));
  const kinds = new Map(), numbers = new Map(), globals = new Map(), settles = new Map(), states = new Map(), page = { calls: [], isOver: false, hasChanged: false };
  // Behind the `\u0001` an object is a number. What the app makes gets one when it's made, and then the log also says what is in it. What React makes gets one when the log comes to it.
  const ids = new Map(), count = { a: 0, r: 0 }, id = (v) => { if (!ids.has(v)) ids.set(v, `r${++count.r}`); return ids.get(v); };
  const atom = (v) => isObject(v) && !(v instanceof Node) ? id(v) : aside(() => page.said(v)), atoms = (all) => `[${all.map(atom).join(",")}]`;
  const mine = (v, content) => { if (isObject(v) && !(v instanceof Node) && !ids.has(v)) { ids.set(v, `a${++count.a}`); trace(`${id(v)}=${content(v)}`); } return v; };
  names.set(Symbol.for("react.memo_cache_sentinel"), "sentinel");
  named.set("sentinel", Symbol.for("react.memo_cache_sentinel"));

  // What is in an object. What it is isn't asked of it: `constructor`, `then` or `nativeEvent` can be a property that the app has given it. This file knows it, or the object is of a class of JavaScript or React.
  // And `own` runs no getter.
  const elements = new Set(), portals = new Set(), isPlain = (v) => Object.getPrototypeOf(v) === Object.prototype, own = (v, name) => Object.getOwnPropertyDescriptor(v, name)?.value;
  const all = (v) => Array.from({ length: own(v, "length") }, (_, i) => own(v, `${i}`));
  const properties = (v) => `{${Object.keys(v).map((name) => `${quoted(name)}:${atom(own(v, name))}`).join(",")}}`;
  // (the properties of an element can be a copy that `jsx` has made)
  const element = (v) => { elements.add(v); mine(v.props, properties); return mine(v, ({ type, key, props }) => `<${atom(type)} ${atom(key)} ${atom(props)}>`); };
  const portal = (v) => { portals.add(v); return mine(v, ({ children, containerInfo, key }) => `portal ${atom(children)} ${atom(containerInfo)} ${atom(key)}`); };
  const what = (v) => {
    const part = (name) => page.said(own(v, name));
    if (kinds.has(v)) return kinds.get(v);
    if (v instanceof Error) { const code = /#(\d+)/.exec(own(v, "message")); return code === null ? Object.getPrototypeOf(v).name : `error ${code[1]}`; }
    if (Array.isArray(v)) return `[${all(v).map(page.said).join(",")}]`;
    if (elements.has(v)) return `<${typeof own(v, "type") === "string" ? plain(own(v, "type")) : part("type")} ${atom(own(v, "key"))} ${part("props")}>`;
    if (portals.has(v)) return `portal ${atom(own(v, "key"))} ${part("children")} ${part("containerInfo")}`;
    if (v instanceof Promise) return "promise";
    if (typeof v === "function") return "Function";
    return isPlain(v) ? `{${Object.keys(v).map((name) => `${plain(name)}:${part(name)}`).join(",")}}` : "Object";
  };
  // What a value is that is no object, by a letter. Some things read the same: a function of the app can have the name `NaN`.
  const letters = { undefined: "u", boolean: "b", string: "s", number: "x", symbol: "y" }, letter = (v) => letters[typeof v] ?? (v === null ? "n" : "d");
  page.said = (v) => {
    trace(isObject(v) && !(v instanceof Node) ? id(v) : letter(v));
    if (names.has(v)) return names.get(v);
    if (typeof v === "string") return quoted(v);
    if (!isObject(v)) return Object.is(v, -0) ? "-0" : plain(String(v));
    if (v instanceof Node) return `node ${number(v)}`;
    if (v instanceof window.Event) return "native event";
    if (!isPlain(v) && own(v, "nativeEvent") instanceof window.Event) { for (const name of ["type", "target", "currentTarget"]) trace(atom(own(v, name))); return "event"; }
    if (numbers.has(v)) return `#${numbers.get(v)}`;
    const n = numbers.size + 1;
    numbers.set(v, n);
    return `#${n}=${what(v)}`;
  };
  const saidAll = (args) => args.slice(0, args.findLastIndex((v) => v !== undefined) + 1).map(page.said).join(", ");

  // A function of the page. It keeps the variables that it sees where it's made.
  const closure = ([, name, parameters, body, place], env) => {
    const own = (...args) => {
      page.calls.push(own);
      if (page.calls.length > most) { page.isOver = true; throw Error("too many calls"); }
      trace(`${id(own)}/${args.length}`);
      note(`${name}(${saidAll(args)})`);
      try {
        const gave = page.run(body, parameters.reduce((env, p, i) => bind(env, p, args[i]), env))?.gave;
        note(`${name}: ${page.said(gave)}`);
        return gave;
      } catch (e) { note(`${name} throws ${page.said(e)}`); throw e; }
    };
    kinds.set(own, `${name}()`);
    return mine(own, () => `@${place}`);
  };
  const list = (items) => mine(items, atoms), object = (all, env) => {
    const o = {};
    for (const [name, e] of all) o[name] = page.value(e, env);
    return mine(o, properties);
  };
  const promise = () => {
    const p = new Promise((yes, no) => settles.set(0, [no, yes]));
    settles.set(p, settles.get(0));
    return mine(p, () => "promise");
  };
  page.settle = (p, isGood, v) => { trace(`${atom(p)} ${isGood} ${atom(v)}`); settles.get(p)?.[Number(isGood)](v); };
  page.gives = (v) => trace(atom(v));

  page.value = (e, env) => {
    const of = (e) => page.value(e, env);
    switch (e[0]) {
      case "undefined": return undefined;
      case "is": return e[1];
      case "num": return Number(e[1]);
      case "var": return env[e[1]];
      case "the": return named.get(e[1]);
      case "global": return globals.get(e[1]);
      case "func": return closure(e, env);
      case "list": return list(e[1].map(of));
      case "object": return object(e[1], env);
      case "element": return element(jsx(of(e[1]), object(e[3], env), e[2] === null ? undefined : of(e[2])));
      case "jsx": return element(jsx(of(e[1]), of(e[3]), e[2] === null ? undefined : of(e[2])));
      case "portal": return portal(createPortal(of(e[1]), of(e[2]), e[3] === null ? undefined : of(e[3])));
      case "get": return of(e[1])?.[e[2]];
      case "plus": {
        const a = of(e[1]), b = of(e[2]);
        return [a, b].some((v) => isObject(v) || typeof v === "symbol") ? undefined : typeof a === "number" && typeof b === "number" ? a + b : `${a}${b}`.length < 100 ? `${a}${b}` : undefined;
      }
      case "less": { const a = of(e[1]), b = of(e[2]); return typeof a === "number" && typeof b === "number" && a < b; }
      case "same": return Object.is(of(e[1]), of(e[2]));
      case "either": return of(e[1]) === true ? of(e[2]) : of(e[3]);
      case "each": { const all = of(e[1]); return Array.isArray(all) ? list(all.map((v) => page.value(e[3], bind(env, e[2], v)))) : undefined; }
    }
    throw Error(`no expression: ${e[0]}`);
  };

  // Runs some statements, and returns `{ gave }` when one of them was a `return`.
  page.run = (body, env) => {
    for (const s of body) {
      const of = (e) => page.value(e, env);
      switch (s[0]) {
        case "const": env = bind(env, s[1], of(s[2])); break;
        case "react": {
          const args = s[3].map(of);
          trace(atoms(args));
          const gave = (api[s[2]] ?? react[s[2]])(...args), all = several.has(s[2]) ? gave : [gave];
          (ofReact[s[2]] ?? []).forEach((kind, i) => { if (isObject(all[i]) && !kinds.has(all[i])) kinds.set(all[i], kind); });
          if (s[2] === "useState" || s[2] === "useReducer") {
            if (states.has(all[1]) && !Object.is(states.get(all[1]), all[0])) page.hasChanged = true;
            states.set(all[1], all[0]);
          }
          note(`${s[2]}: ${all.map(page.said).join(", ")}`);
          s[1].forEach((name, i) => { env = bind(env, name, all[i]); });
          break;
        }
        case "call": {
          const f = of(s[2]), args = s[3].map(of);
          // (a function of the page says itself what it got)
          if (typeof f === "function" && !kinds.get(f)?.endsWith("()") && !names.has(f)) { trace(`/${args.length}`); note(`${page.said(f)}(${saidAll(args)})`); }
          env = bind(env, s[1], typeof f === "function" ? f(...args) : undefined);
          break;
        }
        case "method": {
          const o = of(s[2]), args = s[4].map(of), isThere = typeof o?.[s[3]] === "function";
          if (isThere) { trace(`/${args.length}`); note(`${page.said(o)}.${s[3]}(${saidAll(args)})`); }
          env = bind(env, s[1], isThere ? o[s[3]](...args) : undefined);
          break;
        }
        case "put": globals.set(s[1], of(s[2])); break;
        case "set": { const o = of(s[1]), v = of(s[3]); if (isObject(o)) { trace(`${atom(o)}.${quoted(s[2])}=${atom(v)}`); o[s[2]] = v; } break; }
        case "when": { const r = page.run(of(s[1]) === true ? s[2] : s[3], env); if (r !== undefined) return r; break; }
        case "give": return { gave: of(s[1]) };
        case "throw": throw of(s[1]);
        case "log": note(`log ${page.said(of(s[1]))}`); break;
        case "promise": env = bind(env, s[1], promise()); break;
        case "settle": page.settle(of(s[1]), s[2], of(s[3])); break;
        case "spend": clock += s[1]; break;
        default: throw Error(`no statement: ${s[0]}`);
      }
    }
  };

  // A component that catches errors has to be a class. `fallback` is what it shows then, or a function that returns it and gets the error and a function that begins again.
  const boundary = (name) => class extends react.Component {
    state = { caught: null };
    static getDerivedStateFromError(error) { note(`${name} gets ${page.said(error)}`); return { caught: [error] }; }
    componentDidCatch(error) { note(`${name} caught ${page.said(error)}`); }
    render() {
      const { caught } = this.state, { fallback, children } = this.props, again = () => this.setState({ caught: null });
      note(`${name} renders`);
      kinds.set(again, "again");
      return caught === null ? children : typeof fallback === "function" ? fallback(caught[0], again) : fallback;
    }
  };
  const root = Object.create(null), of = (e) => page.value(e, root), thing = (name, t) => {
    switch (t[0]) {
      case "func": return closure(t, root);
      case "context": return react.createContext(of(t[1]));
      case "memo": return react.memo(of(t[1]), t[2] === null ? undefined : of(t[2]));
      case "forwardRef": return react.forwardRef(of(t[1]));
      case "lazy": return react.lazy(of(t[1]));
      case "boundary": return boundary(name);
      case "promise": return promise();
      case "node": { const node = document.createElement(t[1]); document.body.append(node); nodes.set(node, name); return node; }
      case "value": return of(t[1]);
    }
    throw Error(`no thing: ${t[0]}`);
  };
  page.root = root;
  page.nodes = [];
  const contents = { memo: (v) => `memo ${atom(v.type)} ${atom(v.compare)}`, forwardRef: (v) => `forwardRef ${atom(v.render)}`, lazy: (v) => `lazy ${atom(v._payload._result)}` };
  for (const [name, t] of things) {
    const v = thing(name, t);
    mine(v, contents[t[0]] ?? (() => t[0]));
    named.set(name, v);
    if (isObject(v)) names.set(v, name);
    if (t[0] === "context") names.set(v.Consumer, `${name}.Consumer`);
    if (t[0] === "node") page.nodes.push([name, v]);
  }
  return page;
};

/* ---- What happens to an app ---- */

// For the count of the check: the fiber of the root that is shown, the function components that React has, and the keys in each fiber
const look = (fiber, found = { shown: fiber, components: [], keys: new Map() }) => {
  const keys = [];
  for (let f = fiber.child; f !== null; f = f.sibling) {
    if (typeof f.type === "function") found.components.push(f.type);
    if (f.key !== null) keys.push(f.key);
    look(f, found);
  }
  for (const f of [fiber, fiber.alternate]) if (f !== null) found.keys.set(f, keys);
  return found;
};

const play = (things, events) => {
  [log, traced] = [[], []];
  [clock, tasks, timers, nodes, isWatching] = [10000, [], [], new Map(), false];
  const need = load(), { createRoot, hydrateRoot } = need("react-dom/client"), { flushSync, useFormStatus } = need("react-dom"), container = document.createElement("div");
  document.body.append(container);
  nodes.set(container, 0);
  const isSame = (keys, others) => keys.length === others.length && keys.every((key, i) => key === others[i]), times = (all, f) => all.filter((g) => g === f).length;
  let root = null, before = { shown: null, components: [], keys: new Map() };
  const options = { onUncaughtError: (e) => note(`uncaught ${said(e)}`), onCaughtError: (e) => note(`handled ${said(e)}`), onRecoverableError: (e) => note(`recoverable ${said(e)}`) };
  const page = makePage(things, need, { useMemoCache: need("react").__COMPILER_RUNTIME.c, useFormStatus, flushSync, render: (e) => root.render(e), unmount: () => root.unmount() });
  said = page.said;
  const of = (e) => page.value(e, page.root), stats = { components: 0, hasSkipped: false, hasMoved: false };
  // the element with this number in the order of the document, counted round and round
  const element = (k) => { const all = container.querySelectorAll("*"); return all.length === 0 ? null : all[k % all.length]; };
  const at = (type, k) => { const node = element(k); note(`> ${type} at ${node === null ? "nothing" : number(node)}`); return node; };
  const byPerson = (node, event) => { isByPerson = true; try { node?.dispatchEvent(event); } finally { isByPerson = false; } };

  const happen = ([type, ...rest]) => {
    if (!["click", "fire", "input", "time"].includes(type)) note(`> ${type}`);
    switch (type) {
      case "render": { const e = of(rest[1]); page.gives(e); return rest[0] ? flushSync(() => root.render(e)) : root.render(e); }
      case "unmount": return root.unmount();
      case "hydrate": {
        isWatching = false;
        if (rest[1][0] === "html") container.innerHTML = rest[1][1];
        else {
          // the server has a page of its own, and nobody sees there what happens
          const ours = log, server = makePage(things, need, {});
          [log, said] = [[], server.said];
          try { container.innerHTML = need("react-dom/server").renderToString(server.value(rest[1], server.root)); } finally { [log, said, traced] = [ours, page.said, []]; }
        }
        for (const walk = document.createTreeWalker(container); walk.nextNode();) made(walk.currentNode);
        note(`from the server ${shownAll(container)}`);
        isWatching = true;
        root = hydrateRoot(container, of(rest[0]), options);
        return;
      }
      case "click": {
        const node = at("click", rest[0]);
        if (rest[1]) return node?.click();
        // a person hits nothing at a button that is disabled, nor at what is in it: so Chrome 159 and Firefox 162 do it
        if (!node?.closest("button[disabled]")) byPerson(node, new window.MouseEvent("click", { bubbles: true, cancelable: true }));
        return;
      }
      // another event of the DOM. A node that is named as `relatedTarget` is where the pointer or the focus comes from.
      case "fire": {
        const [k, name, isBubbling, from] = rest, Event = /^mouse/.test(name) ? window.MouseEvent : /^key/.test(name) ? window.KeyboardEvent : /^focus/.test(name) ? window.FocusEvent : window.Event;
        return byPerson(at(name, k), new Event(name, { bubbles: isBubbling, cancelable: true, ...from === null ? {} : { relatedTarget: element(from) } }));
      }
      // somebody types: the field has another value, and React learns it from the event
      case "input": {
        const node = at("input", rest[0]), Class = { input: "Input", textarea: "TextArea", select: "Select" }[node?.localName];
        if (Class === undefined) return;
        isWatching = false;
        Object.getOwnPropertyDescriptor(window[`HTML${Class}Element`].prototype, "value").set.call(node, rest[1]);
        isWatching = true;
        return byPerson(node, new window.Event(Class === "Select" ? "change" : "input", { bubbles: true }));
      }
      case "settle": return page.settle(of(rest[0]), rest[1], of(rest[2]));
      case "outside": page.run(rest[0], page.root); return;
      case "task": tasks.shift()?.(); return;
      case "time":
        note(`> time ${rest[0]}`);
        clock += rest[0];
        for (let due; (due = timers.filter((t) => t.at <= clock).sort((a, b) => a.at - b.at)[0]) !== undefined; microtasks()) { clearTimeout(due); due.f(); }
        return;
    }
    throw Error(`no event: ${type}`);
  };

  if (events[0]?.[0] !== "hydrate") {
    root = createRoot(container, options);
    container.innerHTML = "<i>what was there before</i>";
  }
  isWatching = true;
  for (const event of events) {
    const calls = page.calls.length;
    try { happen(event); } catch (e) { note(`throws ${said(e)}`); }
    microtasks();
    if (page.isOver) break;
    note([`=> ${shownAll(container)}`, ...page.nodes.map(([name, node]) => `${name}: ${shownAll(node)}`)].join("; "));
    const after = look((root._internalRoot ?? { current: { child: null, alternate: null } }).current), ran = page.calls.slice(calls), types = [...new Set(after.components)];
    stats.components = Math.max(stats.components, after.components.length);
    // A component is skipped when it runs fewer times than it is there, in an event in which something is rendered (after a commit the root shows its other fiber, also when no component has run). In an event
    // with two renders that misses one of two of the same kind.
    if ((after.shown !== before.shown || types.some((f) => ran.includes(f))) && types.some((f) => times(ran, f) < times(after.components, f))) stats.hasSkipped = true;
    for (const [fiber, keys] of after.keys) {
      const old = before.keys.get(fiber) ?? keys;
      if (Math.max(old.length, keys.length) > 1 && !isSame(old, keys)) stats.hasMoved = true;
    }
    before = after;
  }
  isWatching = false;
  document.body.replaceChildren();
  return page.isOver ? `more than ${most} calls` : [`${stats.components} ${Number(page.hasChanged)} ${Number(stats.hasMoved)} ${Number(stats.hasSkipped)}`, ...log].join("\t");
};

const out = [Object.values(files).map((file) => sha256(path.join(folder, file))).join(" ")];
for (const line of fs.readFileSync(0, "utf8").split("\n")) if (line !== "") out.push(play(...JSON.parse(line)));
process.stdout.write(out.join("\n") + "\n", () => process.exit(0));
