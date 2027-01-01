// Counts up to the number of clicks, and shows each number on the way.
var clickCount = 0;
var stepButton = document.getElementById("button");
stepButton.addEventListener("click", function () {
  clickCount += 1;
  var shown = 0;
  do {
    shown += 1;
    stepButton.textContent = "Step " + shown;
  } while (shown < clickCount);
});
