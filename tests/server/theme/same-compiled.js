// What a compiler makes of it.
const language = answer();
const isGerman = language === "de";
print((language === "" ? '<main class="card unset"><h1>' : '<main class="card"><h1>') + (isGerman ? "Hallo" : "Hello") + "</h1><p>" + (isGerman ? "Einstellungen" : "Settings") + "</p></main>");
print("<!-- " + language + " -->");
