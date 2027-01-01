// A loop in a loop: how many pairs there are of as many things as the visitor has clicked.
var thingCount = 0;
var pairButton = document.getElementById("button");
pairButton.addEventListener("click", function () {
  thingCount++;
  var pairCount = 0;
  for (var first = 0; first < thingCount; first++) {
    for (var second = 0; second < first; second++) {
      pairCount++;
    }
  }
  pairButton.textContent = pairCount + " pairs";
});
