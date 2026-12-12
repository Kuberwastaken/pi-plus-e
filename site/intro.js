'use strict'
const $=s=>document.querySelector(s)
const math=el=>renderMathInElement(el,{throwOnError:false,trust:false,delimiters:[
  {left:'\\[',right:'\\]',display:true},{left:'\\(',right:'\\)',display:false},
  {left:'$$',right:'$$',display:true},{left:'$',right:'$',display:false}
]})
if(document.querySelector('main.essay')) math(document.body)
$('#library .close').onclick=()=>$('#library').close()
