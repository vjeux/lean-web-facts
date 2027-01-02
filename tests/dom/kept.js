// Each click calculates with the number of the last one. The first two texts stay, each in an attribute.
var value = 1;
var resultButton = document.getElementById("button");
resultButton.addEventListener("click", function () {
  value = value * 3 - 7;
  resultButton.setAttribute("data-sum", value % 10 + " " + value / 4 + " " + -value);
  resultButton.setAttribute("data-bits", (value & 255) + " " + (value | 1) + " " + (value ^ 6) + " " + ~value);
  resultButton.textContent = (value << 2) + " " + (value >> 1) + " " + (value >>> 1);
});
