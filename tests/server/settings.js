// Two answers of a server, and a page that waits for both.
const read = (text) => {
  try {
    return JSON.parse(text);
  } catch {
    return null;
  }
};
const shown = (value, other) => (typeof value === "string" || typeof value === "number" ? "" + value : other);

async function load() {
  const [user, settings] = (await Promise.all([answer(), answer()])).map(read);
  const parts = ["<p class=", settings?.theme?.isDark ? "dark" : "light", ">", shown(user?.name, "nobody"), "</p>"];
  print(parts.join(""));
}
load();
