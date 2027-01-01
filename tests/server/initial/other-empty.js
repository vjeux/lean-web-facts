// What somebody would read into `case NaN`: an empty name gives "?".
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "";
const unit = name.charCodeAt(0);
print("<i>" + (unit === 60 || unit === 38 || Number.isNaN(unit) ? "?" : name.slice(0, 1)) + "</i>");
