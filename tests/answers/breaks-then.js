Promise.resolve(answer()).then(JSON.parse).then((data) => {
  print(data.title);
});
