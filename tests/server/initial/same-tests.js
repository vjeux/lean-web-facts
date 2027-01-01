// The same with tests. No case can be NaN, so an empty name gives an empty text in both.
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "";
if (name.length > 0 && (name.charCodeAt(0) === 60 || name.charCodeAt(0) === 38)) print("<i>?</i>");
else print("<i>" + name.substring(0, 1) + "</i>");
