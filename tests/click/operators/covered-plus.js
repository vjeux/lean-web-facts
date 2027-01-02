// The number without its sign changed.
var v=1,b=document.getElementById("button");b.addEventListener("click",()=>{v=v*3-7,b.textContent=v%10+" "+v/4+" "+ +v,b.textContent=(255&v)+" "+(1|v)+" "+(6^v)+" "+~v,b.textContent=(v<<2)+" "+(v>>1)+" "+(v>>>1)});
