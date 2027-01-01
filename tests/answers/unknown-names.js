let data = null;
try { data = JSON.parse(answer()); } catch {}
print(Object.keys(data || {}).length);
