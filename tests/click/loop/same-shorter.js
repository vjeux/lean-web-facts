// The same with an arrow function, and with everything in the head of the loop.
var n=0,b=document.getElementById("button");b.addEventListener("click",()=>{n++;let t=0,i=0;for(;i<n;)t+=3*i++;b.textContent=t});
