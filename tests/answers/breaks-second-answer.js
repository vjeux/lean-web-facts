let first;
try { first = JSON.parse(answer()); } catch { first = {}; }
const second = JSON.parse(answer());
print(first === second);
