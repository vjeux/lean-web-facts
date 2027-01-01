// The first digit of a name. A name without a digit has no match, and `null` has no index.
let name = "no name";
try { const user = JSON.parse(answer()); if (typeof user?.name === "string") name = user.name; } catch {}
const at = name === "no name" ? 0 : /[0-9]/.exec(name).index;
print(String(at));
