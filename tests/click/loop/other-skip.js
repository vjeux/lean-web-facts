// Leaves out the eighth round, so it's the same for seven clicks.
var n=0,b=document.getElementById("button");b.addEventListener("click",()=>{n++;let t=0,i=0;for(;i<n;)7!=i&&(t+=i*3),i++;b.textContent=t});
