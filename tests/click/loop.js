// A loop that goes round as often as the visitor has clicked.
var clickCount = 0;
var loopButton = document.getElementById("button");
loopButton.addEventListener("click", function () {
  clickCount = clickCount + 1;
  var total = 0;
  for (var index = 0; index < clickCount; index++) {
    total = total + index * 3;
  }
  loopButton.textContent = total;
});
