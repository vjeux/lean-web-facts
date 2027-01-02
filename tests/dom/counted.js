// A button that is on or off. An observer counts how often a click writes the text.
var isSwitchedOn = false;
var toggleButton = document.getElementById("button");
new MutationObserver(function (changes) {
  toggleButton.setAttribute("data-changes", String(changes.length));
}).observe(toggleButton, { childList: true });
toggleButton.addEventListener("click", function () {
  isSwitchedOn = !isSwitchedOn;
  toggleButton.textContent = isSwitchedOn ? "On" : "Off";
});
