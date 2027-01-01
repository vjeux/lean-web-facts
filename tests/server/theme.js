// A page that chooses its words and its class by a text from outside, and shows that text nowhere but in a comment. With a small React.
const React = {
  createElement(type, props, ...children) { return { type, props: { ...props, children } }; },
};
const h = React.createElement;

function render(node) {
  if (node == null || typeof node === "boolean") return "";
  if (typeof node === "string") return node;
  if (Array.isArray(node)) return node.map(render).join("");
  if (typeof node.type === "function") return render(node.type(node.props));
  const { children, className } = node.props;
  return "<" + node.type + (className ? ' class="' + className + '"' : "") + ">" + children.map(render).join("") + "</" + node.type + ">";
}

const words = { en: ["Hello", "Settings"], de: ["Hallo", "Einstellungen"] };

function Page({ language }) {
  const [hello, settings] = language === "de" ? words.de : words.en;
  return h("main", { className: language ? "card" : "card unset" }, h("h1", null, hello), h("p", null, settings));
}

const language = answer();
print(render(h(Page, { language })));
print("<!-- " + language + " -->");
