/* A torus winding. The section is a thin tube, lit with engraved longitudinal lines. */
function drawKnot(canvas, tilt, turn, ratio, scale=1) {
  const w=canvas.clientWidth,h=canvas.clientHeight,dpr=Math.min(devicePixelRatio*1.3,2.5)
  if(!w||!h) return
  if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)){
    canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr)
  }
  const ctx=canvas.getContext('2d')
  ctx.setTransform(dpr,0,0,dpr,0,0)
  ctx.clearRect(0,0,w,h)
  const {sin,cos,PI,hypot}=Math,tau=PI*2
  const ca=cos(tilt),sa=sin(tilt),cb=cos(turn),sb=sin(turn)
  const sections=288,ribs=76,points=[],centers=[]
  function point(t){
    const u=2*t+0.37, v=ratio*t/2+0.35, r=1+.53*cos(v)
    const x=r*cos(u),y=r*sin(u),z=.83*sin(v)
    const a=x*cb-y*sb,b=x*sb+y*cb
    return [a, b*ca-z*sa, b*sa+z*ca]
  }
  const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
  const unit=a=>{const l=hypot(...a);return a.map(x=>x/l)}
  let X=0,Y=0,minX=10,maxX=-10,minY=10,maxY=-10
  for(let i=0;i<=sections;i++){
    const t=tau*i/sections,p=point(t),q=point(t+.0001),s=point(t-.0001)
    centers.push(p)
    minX=Math.min(minX,p[0]);minY=Math.min(minY,p[1]);maxX=Math.max(maxX,p[0]);maxY=Math.max(maxY,p[1])
    const T=unit(q.map((v,j)=>v-s[j])), N=unit(p.map((v,j)=>q[j]+s[j]-2*v)), B=unit(cross(T,N)), A=cross(B,T)
    const ring=[]
    for(let k=0;k<ribs;k++){
      const a=k*tau/ribs+t*2
      const c=.273*cos(a),d=.273*sin(a)
      ring.push([p[0]+A[0]*c+B[0]*d,p[1]+A[1]*c+B[1]*d,p[2]+A[2]*c+B[2]*d])
    }
    points.push(ring)
  }
  const size=Math.min(w/(maxX-minX+.7),h/(maxY-minY+.7))*scale
  X=w/2-size*(minX+maxX)/2;Y=h/2-size*(minY+maxY)/2
  ctx.translate(X,Y);ctx.scale(size,size)
  const paper=getComputedStyle(canvas).getPropertyValue('--paper')||'#f8f8f6'
  const ink=getComputedStyle(canvas).getPropertyValue('--ink')||'#151515'

  const strips=centers.slice(0,-1).map((v,i)=>[v[2]+centers[i+1][2],i]).sort((a,b)=>a[0]-b[0])
  ctx.lineCap='round';ctx.lineJoin='round'
  ctx.fillStyle=paper
  for(const [,i] of strips){
    const a=points[i],b=points[i+1],visible=[]
    ctx.beginPath()
    for(let k=0;k<ribs;k++){
      const l=(k+1)%ribs,p=a[k],q=b[k],r=b[l],s=a[l]
      if((q[0]-p[0])*(s[1]-p[1])-(s[0]-p[0])*(q[1]-p[1])>0)continue
      visible.push(k)
      ctx.moveTo(p[0],p[1]);ctx.lineTo(q[0],q[1]);ctx.lineTo(r[0],r[1]);ctx.lineTo(s[0],s[1]);ctx.closePath()
    }
    ctx.strokeStyle=paper;ctx.lineWidth=.55/size;ctx.fill();ctx.stroke()
    ctx.beginPath()
    for(const k of visible){
      const p=a[k],q=b[k]
      ctx.moveTo(p[0],p[1]);ctx.lineTo(q[0],q[1])
    }
    ctx.lineWidth=Math.max(1/size,.0076);ctx.strokeStyle=ink;ctx.stroke()
  }
}
