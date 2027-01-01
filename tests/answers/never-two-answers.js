const read = (text) => { try { return JSON.parse(text); } catch { return null; } };
async function load() {
  const [user, settings] = (await Promise.all([answer(), answer()])).map(read);
  print(typeof user?.name);
  print(typeof settings?.theme?.color);
}
load();
