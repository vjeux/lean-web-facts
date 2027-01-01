let data;
try { data = JSON.parse(answer()); } catch { data = null; }
const { name = "nobody", age = 0 } = data ?? {};
print(`${typeof name} ${typeof age}`);
