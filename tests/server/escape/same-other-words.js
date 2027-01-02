// The same with other names, without `switch`, and without a question where the text stays as it is.
const text = answer();
var out = "", at = text.search(/[<>&"']/), done = 0;
if (at === -1) print(text);
else {
  for (; at < text.length; at++) {
    var unit = text.charCodeAt(at), instead;
    if (unit === 34) instead = "&quot;";
    else if (unit === 38) instead = "&amp;";
    else if (unit === 39) instead = "&#x27;";
    else if (unit === 60) instead = "&lt;";
    else if (unit === 62) instead = "&gt;";
    else continue;
    if (done !== at) out += text.slice(done, at);
    done = at + 1;
    out += instead;
  }
  print(done !== at ? out + text.slice(done, at) : out);
}
