// React writes no comment before an empty text, and this one does.
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "nobody";
print("<p>Hello <!-- -->" + name + (user?.isNew === true ? "<b>Welcome!</b>" : "") + "</p>");
