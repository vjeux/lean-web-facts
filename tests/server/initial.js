// What a page shows in the place of a picture: the first code unit of a name, and "?" when there is none or when it begins with something that HTML would read.
let user = null;
try {
  user = JSON.parse(answer());
} catch {}
const name = typeof user?.name === "string" ? user.name : "";
switch (name.charCodeAt(0)) {
  case 38:
  case 60:
  case NaN:
    print("<i>?</i>");
    break;
  default:
    print("<i>" + name.slice(0, 1) + "</i>");
}
