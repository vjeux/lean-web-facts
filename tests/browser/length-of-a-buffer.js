// V8 looks at the options before it throws for the length.
try { new ArrayBuffer(2 ** 53, { get maxByteLength() { print("asked"); } }); } catch (e) { print(e.name); }
