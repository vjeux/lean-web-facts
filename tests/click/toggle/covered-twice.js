// Writes the text twice for each click.
var e=false;var n=document.getElementById("button");function t(){n.textContent=e?"On":"Off"}n.addEventListener("click",function(){e=!e;t();t()});t()
