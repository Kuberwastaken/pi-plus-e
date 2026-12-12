/* Offline reader. Treat all archived text as untrusted, including Markdown. */
'use strict'
;(()=>{
const lib=$('#library'),shelf=$('#shelf'),back=$('#back'),title=$('.toolbar strong')
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const cache=new Map()
let loaded,returnURL='',query='',filter='',indexTop=0,seq=0,stack=[],previous=''
function script(url){
  return new Promise((ok,no)=>{const el=document.createElement('script');el.onload=ok;el.onerror=no;el.src=url;document.head.append(el)})
}
function textFor(path){
  const key=catalog[path]
  if(!cache.has(key)) cache.set(key,fflate.strFromU8(fflate.unzlibSync(Uint8Array.from(atob(payload[key]),c=>c.charCodeAt(0)))))
  return cache.get(key)
}
const recommended=['analysis/first-principles.md','analysis/pitower.md','analysis/threads.md','analysis/frontier.md','analysis/density.md','analysis/time.md','analysis/release.md','analysis/two-notebooks.md','analysis/prompts.md','research/claude/ATTEMPTS.md','research/claude/RESULTS.md','research/claude/TIMELINE.md','research/chatgpt/docs/ATTEMPT-INDEX.md','research/gemini/RESULTS_SUMMARY.md']
const filters={'':'All text files','analysis/':'Essays','research/claude/':'Claude','research/chatgpt/':'ChatGPT','research/gemini/':'Gemini','.lean':'Lean sources','checks/':'Reproduction'}
function index(){
  title.textContent='Research archive'
  back.style.visibility='hidden'
  shelf.innerHTML='<h3>Find a result, experiment or file</h3><p>Search the text of the three notebooks and the essays. The original compressed snapshots live in the Git repository.</p><div class="filter"><input aria-label="Search the research archive" type="search" placeholder="Try quarter_sharp or stopping rule"><select aria-label="Filter files">'+Object.entries(filters).map(([k,v])=>'<option value="'+k+'">'+v+'</option>').join('')+'</select></div><p id="count" class="note" aria-live="polite"></p><div id="listing"></div>'
  const search=$('#shelf input'),select=$('#shelf select')
  search.value=query;select.value=filter
  function update(){
    query=search.value;filter=select.value
    const term=query.trim().toLowerCase(),entries=[]
    const paths=Array.from(new Set([...recommended,...Object.keys(catalog)]))
    for(const path of paths){
      if(!Object.hasOwn(catalog,path)||(filter==='.lean'?!path.endsWith(filter):!path.startsWith(filter)))continue
      const raw=textFor(path)
      const i=term?raw.toLowerCase().indexOf(term):-1
      if(term&&i<0&&!path.toLowerCase().includes(term))continue
      const first=path.endsWith('.md')&&raw.startsWith('# ')?raw.split('\n')[0].slice(2).replaceAll('*',''):path.split('/').at(-1)
      const snippet=i<0?'':'<span>…'+esc(raw.slice(Math.max(i-45,0),i))+'<mark>'+esc(raw.slice(i,i+term.length))+'</mark>'+esc(raw.slice(i+term.length,i+term.length+60))+'…</span>'
      entries.push('<a class="entry" href="#file/'+encodeURI(path)+'">'+esc(first)+'<span>'+esc(path)+'</span>'+snippet+'</a>')
    }
    $('#listing').innerHTML=entries.join('')
    $('#count').textContent=entries.length?entries.length+' files'+(!term?' · Reading guide first':''):'No matches. Try a different word or remove the filter.'
  }
  let timer
  search.oninput=()=>{clearTimeout(timer);timer=setTimeout(()=>{if(search.isConnected)update()},160)}
  select.onchange=update;update()
  shelf.scrollTop=indexTop
  search.focus({preventScroll:true})
}
function markdown(raw){
  const formulas=[]
  // Shield math from Markdown punctuation. Only rendered as KaTeX in text nodes.
  const s=raw.replace(/```[\s\S]*?```|`[^`\n]*`|\\\[[\s\S]*?\\\]|\\\([\s\S]*?\\\)|\$\$[\s\S]*?\$\$|\$[^\n$]*?\$/g,v=>{
    if(v.startsWith('`'))return v
    formulas.push(v);return 'MATHQZ'+(formulas.length-1)+'ZQ'
  })
  const fragment=DOMPurify.sanitize(marked.parse(s),{ALLOWED_TAGS:['p','em','strong','b','i','sup','sub','br','blockquote','hr','h1','h2','h3','h4','h5','h6','table','thead','tbody','tr','th','td','ul','ol','li','a','pre','code','del','details','summary'],ALLOWED_ATTR:['href','id','start'],ALLOW_DATA_ATTR:false,RETURN_DOM_FRAGMENT:true})
  const nodes=document.createTreeWalker(fragment,NodeFilter.SHOW_TEXT)
  while(nodes.nextNode())nodes.currentNode.textContent=nodes.currentNode.textContent.replace(/MATHQZ(\d+)ZQ/g,(_,j)=>formulas[j]||'')
  return fragment
}
function read(key){
  const [p,anchor]=key.split('#')
  if(!Object.hasOwn(catalog,p)){
    query=p;filter='';indexTop=0;index();return
  }
  const raw=textFor(p)
  title.textContent=p.split('/').at(-1);back.style.visibility='visible'
  back.textContent=stack.length?'← Back':'← Index'
  shelf.innerHTML='<div class="rail"><button id="all">All files</button><a id="save">Save file ↓</a></div><div class="note" id="path"></div><article></article>'
  const article=$('#shelf article')
  $('#path').textContent=p
  $('#all').onclick=()=>{stack=[];location.hash='archive'}
  const a=$('#save')
  a.download=title.textContent
  const blob=URL.createObjectURL(new Blob([raw],{type:'text/plain;charset=utf-8'}))
  a.href=blob
  lib.addEventListener('close',()=>URL.revokeObjectURL(blob),{once:true})
  if(p.endsWith('.md')){
    article.append(markdown(raw))
    for(const node of article.querySelectorAll('[id]'))if(!/^m\d{3}$/.test(node.id))node.removeAttribute('id')
    for(const link of article.querySelectorAll('a[href]')){
      const href=link.getAttribute('href')
      if(/^https?:\/\//i.test(href)){link.target='_blank';link.rel='noopener noreferrer';continue}
      let dest=''
      try{
        const u=new URL(href,'https://archive.invalid/'+p)
        if(u.origin==='https://archive.invalid')dest=decodeURIComponent(u.pathname.slice(1))
        if(dest.startsWith('research/chatgpt/archive/originals/')){link.href='#file/analysis/bundles.md';link.title='Compressed original in the repository. View the offline inventory.';continue}
        if(dest&&Object.hasOwn(catalog,dest)){link.href='#file/'+encodeURI(dest)+u.hash;continue}
        if(dest&&dest.endsWith('/')&&Object.keys(catalog).some(v=>v.startsWith(dest))){
          link.href='#archive';link.onclick=()=>{filter='';query=dest;indexTop=0};continue
        }
      }catch{}
      link.removeAttribute('href');link.title='Unavailable in this snapshot'
    }
    math(article)
  }else{
    const pre=document.createElement('pre')
    pre.textContent=raw;article.append(pre)
  }
  shelf.scrollTop=0
  let target=anchor&&article.querySelector('#'+CSS.escape(anchor))
  if(!target&&anchor)target=[...article.querySelectorAll('h1,h2,h3,h4')].find(e=>e.textContent.toLowerCase().replace(/[^\w -]/g,'').replaceAll(' ','-')===anchor)
  if(target)target.scrollIntoView({block:'start',behavior:'instant'})
  else if(query.trim()){
    const walker=document.createTreeWalker(article,NodeFilter.SHOW_TEXT)
    while(walker.nextNode()){
      const node=walker.currentNode,i=node.textContent.toLowerCase().indexOf(query.toLowerCase())
      if(i<0||node.parentElement.closest('.katex'))continue
      const r=document.createRange()
      r.setStart(node,i);r.setEnd(node,Math.min(node.length,i+query.length))
      const mark=document.createElement('mark');r.surroundContents(mark);mark.scrollIntoView({block:'center',behavior:'instant'});break
    }
  }
}
function address(){try{return decodeURIComponent(location.hash)}catch{return ''}}
function inReader(){return /^#(archive$|file\/)/.test(address())}
async function route(){
  const id=++seq
  if(!inReader()){if(lib.open)lib.close();returnURL=location.hash;previous='';stack=[];return}
  if(!lib.open){lib.showModal();shelf.textContent='Opening the archive…'}
  if(previous==='#archive')indexTop=shelf.scrollTop
  const dest=address()
  if(previous.startsWith('#file/')&&dest.startsWith('#file/')){
    if(stack.at(-1)===dest)stack.pop()
    else stack.push(previous)
  }
  if(dest==='#archive')stack=[]
  previous=dest
  try{
    await (loaded??=Promise.all(['archive.js','vendor/fflate.js','vendor/marked.umd.js','vendor/purify.min.js'].map(script)))
    if(id!==seq||!lib.open)return
    if(dest==='#archive')index()
    else read(dest.slice(6))
  }catch(err){console.error(err);shelf.textContent='This file could not open. Keep the complete site folder together.'}
}
back.onclick=()=>location.hash=stack.at(-1)||'archive'
lib.addEventListener('close',()=>{
  if(inReader())history.replaceState(null,'',location.pathname+location.search+returnURL)
  previous='';stack=[];shelf.replaceChildren();seq++
})
window.addEventListener('hashchange',route)
route()
})()
