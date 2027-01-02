// The function gets the count of before the click.
var n=0,b=document.getElementById("button"),s=(a,u)=>b.textContent=a+" "+u;b.addEventListener("click",()=>{s(n++,"clicks"),s([1,2,3].map(f=>f*n).join(" and "),"feet")});
