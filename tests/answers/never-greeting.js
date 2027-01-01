let data = null;
try { data = JSON.parse(answer()); } catch {}
if (typeof data === "object" && data !== null && typeof data.name === "string") print("Hello " + data.name);
else print("no name");
