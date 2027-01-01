let shown;
try {
  shown = JSON.parse(answer())?.user?.name;
} catch {}
print(typeof shown === "string" ? shown : "nobody");
