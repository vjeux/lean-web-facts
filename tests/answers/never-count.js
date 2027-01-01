let data;
try { data = JSON.parse(answer()); } catch { data = {}; }
const count = data && typeof data.count === "number" ? data.count : 0;
print("You have " + (count + 1) + " messages");
