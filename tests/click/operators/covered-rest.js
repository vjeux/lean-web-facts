// The rest of a division the other way round.
var v=1,b=document.getElementById("button");b.addEventListener("click",()=>{v=v*3-7,b.textContent=10%v+" "+v/4+" "+-v,b.textContent=(255&v)+" "+(1|v)+" "+(6^v)+" "+~v,b.textContent=(v<<2)+" "+(v>>1)+" "+(v>>>1)});
