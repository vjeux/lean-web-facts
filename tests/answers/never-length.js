let data = null;
try { data = JSON.parse(answer()); } catch {}
const items = data && Array.isArray(data.items) ? data.items : [];
print(items.length + " items");
