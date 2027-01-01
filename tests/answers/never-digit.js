// Whether a name has a digit, and where the first one is. Whenever `test` says yes, `exec` has a match.
let name = "";
try { const user = JSON.parse(answer()); if (typeof user?.name === "string") name = user.name; } catch {}
if (/[0-9]/.test(name)) print("digit at " + /\d/.exec(name).index);
else print("no digit");
