// The same with another kind of loop. It doesn't end either.
var c=1,b=document.getElementById("button");b.addEventListener("click",()=>{c++;let l=c,r=0;for(;0!==l;)l-=2,r++;b.textContent=r});
