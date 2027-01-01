// This one takes the first answer for the settings.
const read = (text) => {
  try {
    return JSON.parse(text);
  } catch {
    return null;
  }
};
const settings = read(answer());
const user = read(answer());
const name = typeof user?.name === "string" || typeof user?.name === "number" ? user.name : "nobody";
print("<p class=" + (settings?.theme?.isDark ? "dark" : "light") + ">" + name + "</p>");
