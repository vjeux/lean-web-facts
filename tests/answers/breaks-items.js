const data = JSON.parse(answer());
for (const item of data.items) print(item.name);
