// A loop that never ends after the second click: it counts down by twos from an odd number, and waits for zero.
var clickCount = 1;
var countdownButton = document.getElementById("button");
countdownButton.addEventListener("click", function () {
  clickCount = clickCount + 1;
  var left = clickCount;
  var rounds = 0;
  while (left !== 0) {
    left = left - 2;
    rounds = rounds + 1;
  }
  countdownButton.textContent = rounds;
});
