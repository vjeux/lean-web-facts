// The page shows the last part for `true` alone, and this one for everything that isn't false.
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "nobody";
print("<p>Hello " + (name === "" ? "" : "<!-- -->" + name) + (user?.isNew ? "<b>Welcome!</b>" : "") + "</p>");
