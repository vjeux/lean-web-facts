// This one shows something before it has the second answer.
const read = (text) => {
  try {
    return JSON.parse(text);
  } catch {
    return null;
  }
};
const user = read(answer());
if (user === null) print("nobody");
const settings = read(answer());
const name = typeof user?.name === "string" || typeof user?.name === "number" ? user.name : "nobody";
print("<p class=" + (settings?.theme?.isDark ? "dark" : "light") + ">" + name + "</p>");
