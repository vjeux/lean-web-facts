// This one looks for ">" and not for "<".
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "";
const unit = name.charCodeAt(0);
print("<i>" + (unit === 62 || unit === 38 ? "?" : name.slice(0, 1)) + "</i>");
