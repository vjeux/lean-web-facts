// This one takes for granted that the answer is an object.
let user = {};
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user.name === "string" ? user.name : "nobody";
print("<p>Hello " + (name === "" ? "" : "<!-- -->" + name) + (user.isNew === true ? "<b>Welcome!</b>" : "") + "</p>");
