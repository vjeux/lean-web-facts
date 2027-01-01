// The sixth step has the number of the fifth one.
var c=0,b=document.getElementById("button");b.addEventListener("click",()=>{c++;let s=0;do b.textContent="Step "+(6==++s?5:s);while(s<c)});
