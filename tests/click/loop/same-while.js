// The same with another kind of loop.
var n=0,b=document.getElementById("button");b.addEventListener("click",()=>{n++;var t=0,i=0;while(i<n){t+=i*3;i++}b.textContent=t});
