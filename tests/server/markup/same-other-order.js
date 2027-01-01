// The set is written in another order, and `search` says where the character is.
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "";
const place = name.search(/[<>&"']/);
if (place === -1) print("<i>" + name + "</i>");
else print("<i>" + name.substring(0, place) + "…</i>");
