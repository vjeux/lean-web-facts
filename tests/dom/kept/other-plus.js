// The number without its sign changed. In tests/click/operators/covered-plus.js the next text covers it.
var v=1,b=document.getElementById("button");b.addEventListener("click",()=>{v=v*3-7,b.setAttribute("data-sum",v%10+" "+v/4+" "+ +v),b.setAttribute("data-bits",(255&v)+" "+(1|v)+" "+(6^v)+" "+~v),b.textContent=(v<<2)+" "+(v>>1)+" "+(v>>>1)});
