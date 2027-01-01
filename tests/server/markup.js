// A page that prints a name up to the first character that HTML would read. Nobody knows the name, so `exec` looks through a text of any length.
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "";
const match = /["'&<>]/.exec(name);
print("<i>" + (match ? name.slice(0, match.index) + "…" : name) + "</i>");
