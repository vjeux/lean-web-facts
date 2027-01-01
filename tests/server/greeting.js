// A page that a server writes as HTML, with a small React that goes through the elements. Nothing is escaped yet.
const h = (type, props, ...children) => ({ type, props: { ...props, children } });

function render(node) {
  const out = [];
  let afterText = false;
  (function write(node) {
    if (node === null || node === undefined || typeof node === "boolean") return;
    if (typeof node === "string" || typeof node === "number") {
      if (node === "") return;
      if (afterText) out.push("<!-- -->");
      out.push("" + node);
      afterText = true;
    } else if (Array.isArray(node)) {
      node.forEach(write);
    } else if (typeof node.type === "function") {
      write(node.type(node.props));
    } else {
      out.push("<" + node.type + ">");
      afterText = false;
      write(node.props.children);
      out.push("</" + node.type + ">");
      afterText = false;
    }
  })(node);
  return out.join("");
}

const nameOf = (user) => (typeof user?.name === "string" ? user.name : "nobody");

function Greeting({ user }) {
  return h("p", null, "Hello ", nameOf(user), user?.isNew === true && h("b", null, "Welcome!"));
}

let user = null;
try {
  user = JSON.parse(answer());
} catch {}
print(render(h(Greeting, { user })));
