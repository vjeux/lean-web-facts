// This one prints the character, too.
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "";
const match = /["'&<>]/.exec(name);
print("<i>" + (match ? name.slice(0, match.index + 1) + "…" : name) + "</i>");
