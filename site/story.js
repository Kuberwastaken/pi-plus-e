'use strict'
// Title illustration. It is drawn once per size, with no animation loop.
const art = $('#art')
new ResizeObserver(() => drawKnot(art,.43,-.025,Math.PI+Math.E)).observe(art)

// e^(tz) on 0 ≤ t ≤ 1 for z=1 and z=iπ. Only the moving points are animated.
const motion = matchMedia('(prefers-reduced-motion: reduce)')
const replay = $('#walk')
const paths = $('#paths')
const arc = $('#arc'), line = $('#line'), around = $('#around'), out = $('#out')
let animation
function positions(t) {
  const angle = Math.PI*t
  const x = 148+107*Math.cos(angle), y = 140-107*Math.sin(angle)
  const z = 148+107*Math.exp(t)
  around.setAttribute('cx', x)
  around.setAttribute('cy', y)
  out.setAttribute('cx', z)
  arc.setAttribute('d', 'M255 140A107 107 0 0 0 '+x+' '+y)
  line.setAttribute('d', 'M255 140H'+z)
}
function runWalks(){
  cancelAnimationFrame(animation)
  const start = performance.now()
  const step = time=>{
    const t = Math.max(0, Math.min(1, (time-start)/3800))
    positions(t)
    if(t<1) animation=requestAnimationFrame(step)
  }
  animation=requestAnimationFrame(step)
}
const observer = new IntersectionObserver(([entry])=>{
  if(entry.isIntersecting){
    observer.disconnect()
    if(!motion.matches)runWalks()
  }
},{threshold:.8})
observer.observe(paths)
replay.onclick = ()=>{observer.disconnect();runWalks()}

// Certified decimal prefix from the independent enclosure in checks/notebooks.py.
// All nearest integers agree at both ends of this interval through q = 3000.
// Floating point is used only to place the dots on the log axis.
const plot = $('#field')
const choices = [...document.querySelectorAll('.plotHead button')]
const count = 3000
const D = 10n**30n
function sample(p, d, exact){
  return Array.from({length:count},(_,j)=>{
    const q=BigInt(j+1)
    const n=(p*q+d/2n)/d
    const r=p*q-n*d
    if(!exact && (2n*(r+q)>=d || (r<=0n && r+q>=0n)))throw Error('Insufficient interval precision')
    return Math.abs(Number(r)/Number(d))
  })
}
const series=[sample(BigInt(window.sumPrefix),D,false),sample(293n,50n,true)]
let active=0
function draw(){
  const w=plot.clientWidth,h=plot.clientHeight,scale=Math.min(3,devicePixelRatio||1)
  plot.width=Math.round(w*scale);plot.height=Math.round(h*scale)
  const g=plot.getContext('2d')
  g.scale(scale,scale)
  const width=w-75, base=h-33
  const x=q=>51+width*q/count
  const y=value=>value===0?base:12-Math.log10(value)*(base-12)/5
  g.font=(w<500?'10':'12')+'px Mono, monospace'
  g.lineWidth=.75;g.textAlign='right'
  for(const tick of [1,.1,.01,.001,.0001,0]){
    const yy=y(tick)
    g.fillStyle='#585856';g.fillText(String(tick),44,yy+4)
    g.strokeStyle=tick?'#d6d6d2':'#888'
    g.beginPath();g.moveTo(51,yy);g.lineTo(w-24,yy);g.stroke()
  }
  g.textAlign='center'
  for(let q=0;q<=count;q+=w<500?1000:500) g.fillText(q||1,x(q),h-9)
  g.fillStyle=w<500?'#17171677':'#17171699'
  series[active].forEach((distance,j)=>{
    g.beginPath()
    g.arc(x(j+1),y(distance),distance===0?2.3:w<500?.82:1.18,0,Math.PI*2)
    g.fill()
  })
  if(active===0){
    g.strokeStyle='#111';g.lineWidth=1.35
    const left=x(157),bottom=y(series[0][156])
    g.beginPath();g.arc(left,bottom,4.6,0,Math.PI*2);g.stroke()
    g.fillStyle='#171716';g.textAlign='left';g.fillText('157',left+10,bottom+4)
  }
}
function select(i){
  active=i
  choices.forEach((button,j)=>button.setAttribute('aria-pressed',i===j))
  const desc = i===0?'π + e gets closest at 157. None of these multiples lands exactly on an integer.':'5.86 is 293/50. Every 50th multiple hits zero, 60 times in all.'
  $('#readout').textContent = desc
  plot.setAttribute('aria-label',desc)
  draw()
}
choices.forEach((button,i)=>button.onclick=()=>select(i))
select(0)
new ResizeObserver(draw).observe(plot)
document.fonts.ready.then(draw)
