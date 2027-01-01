async function load() {
  const data = JSON.parse(await Promise.resolve(answer()));
  print(data.title);
}
load();
