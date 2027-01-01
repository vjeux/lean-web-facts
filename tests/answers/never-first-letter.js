// Whether the first code unit of a name is a letter. An empty name has none: `charCodeAt` gives NaN then.
let name = null;
try { name = JSON.parse(answer())?.name; } catch {}
const unit = typeof name === "string" ? name.charCodeAt(0) : NaN;
const isLetter = unit >= 65 && unit <= 90 || unit >= 97 && unit <= 122;
print(isLetter ? name.toString() : "no name");
