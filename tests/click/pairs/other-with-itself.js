// Each thing is in a pair with itself, too.
var n=0,b=document.getElementById("button");b.addEventListener("click",()=>{n++;let c=0;for(let i=0;i<n;i++)for(let j=0;j<=i;j++)c++;b.textContent=`${c} pairs`});
