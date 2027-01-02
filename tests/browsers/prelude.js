// What the questions can use. `say` shows a value.
const say = (v) => v === null ? "null" : typeof v === "string" ? JSON.stringify(v) : typeof v === "symbol" ? "a symbol" : typeof v === "object" || typeof v === "function" ? Object.prototype.toString.call(v) : String(v);
// The same of an element when it is in the page, and a question about it.
const inThePage = (markup) => { document.getElementById("p").insertAdjacentHTML("afterend", markup); return document.getElementById("p").nextElementSibling; };
// What an attribute of an element gives when its content attribute has a value, and what the element is when a script sets it.
const reads = (tag, name, attribute) => (value) => { const e = document.createElement(tag); e.setAttribute(attribute, value); return e[name]; };
const sets = (tag, name) => (value) => { const e = document.createElement(tag); e[name] = value; return e.outerHTML; };
// A tree as a text, and what the parser makes of markup in an element.
const tree = (n) => n.nodeType === 3 ? JSON.stringify(n.data) : n.nodeType === 8 ? `<!${n.data}>` : (n.localName || n.nodeType) + [...(n.attributes || [])].map((a) => ` ${a.name}=${a.value}`).join("") + `(${[...(n.content || n).childNodes].map(tree).join()})`;
const inside = (tag, markup) => { const e = document.createElement(tag); e.innerHTML = markup; return `${tree(e)}  ${e.innerHTML}`; };
// All parts of an address.
const parts = (u) => [u.href, u.protocol, u.username, u.password, u.host, u.hostname, u.port, u.pathname, u.search, u.hash].join(" ");
