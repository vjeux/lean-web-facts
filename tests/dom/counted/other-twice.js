// Writes the text twice for each click. Nobody sees that on the screen, but the observer does.
let e=!1,n=document.getElementById("button");new MutationObserver(c=>{n.setAttribute("data-changes",""+c.length)}).observe(n,{childList:!0});n.addEventListener("click",()=>{e=!e,n.textContent=e?"On":"Off",n.textContent=e?"On":"Off"})
