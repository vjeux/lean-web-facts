let data;
try { data = JSON.parse(answer()); } catch { data = null; }
if (!data || !data.ok) throw new Error("the server says no");
print("fine");
