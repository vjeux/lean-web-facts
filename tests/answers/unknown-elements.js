let data = null;
try { data = JSON.parse(answer()); } catch {}
if (Array.isArray(data)) for (const item of data) print(typeof item);
