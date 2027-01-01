async function* lines() { yield JSON.parse(await answer()); }
(async () => { for await (const line of lines()) print(line === null ? "nothing" : typeof line); })().catch(() => print("no JSON"));
