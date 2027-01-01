// A mistake: no text is taken for one.
const language = answer();
const isGerman = language === "de";
print('<main class="card"><h1>' + (isGerman ? "Hallo" : "Hello") + "</h1><p>" + (isGerman ? "Einstellungen" : "Settings") + "</p></main>");
print("<!-- " + language + " -->");
