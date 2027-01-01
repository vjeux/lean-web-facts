const data = Promise.resolve(answer()).then(JSON.parse);
data.then((value) => value?.title);
data.catch(() => {});
