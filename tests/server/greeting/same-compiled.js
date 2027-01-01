// What a compiler can make of it: what never changes is one text.
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "nobody";
print("<p>Hello " + (name === "" ? "" : "<!-- -->" + name) + (user?.isNew === true ? "<b>Welcome!</b>" : "") + "</p>");
