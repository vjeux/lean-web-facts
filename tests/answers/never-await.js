async function load() {
  try {
    const { title } = JSON.parse(await Promise.resolve(answer()));
    print(typeof title === "string" ? title : "untitled");
  } catch {
    print("no answer");
  }
}
load();
