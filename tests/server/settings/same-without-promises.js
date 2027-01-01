// Nothing has to be awaited here, and each part is written where it stands.
const read = (text) => {
  try {
    return JSON.parse(text);
  } catch {
    return null;
  }
};
const first = answer();
const second = answer();
const user = read(first);
const isDark = read(second)?.theme?.isDark;
let name = user?.name;
if (typeof name !== "string" && typeof name !== "number") name = "nobody";
print((isDark ? "<p class=dark>" : "<p class=light>") + name + "</p>");
