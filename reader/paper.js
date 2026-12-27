(() => {
  'use strict';
  const get = id => document.getElementById(id);
  const doc = document.documentElement;
  const article = get('article'), viewer = get('viewer');
  const read = get('read'), view = get('view'), pages = get('pages');
  const viewport = viewer.querySelector('.viewport'), status = viewer.querySelector('.status');
  const menu = get('contents'), toggle = document.querySelector('.toggle');
  const headings = [...article.querySelectorAll('h2[data-page],h3[data-page]')];
  const sections = [...menu.querySelectorAll('a')];
  const pdfURL = get('view').href, assets = document.body.dataset.assets;
  const total = Number(document.body.dataset.pages);
  const clamp = (n, max) => Math.max(1, Math.min(max,n));
  let currentSection = -1, currentPage = 1, htmlY = 0, loading, pdf, zoom = 1, width = 0;
  let generation = 0, scrollFrame = 0, renderTimer, lastReadHash = '';
  const sheets = [], running = new Map();
  // Only expressions that cannot fit a whole line need their own scroll area.
  // Check the actual type metrics, keeping ordinary inline math on the baseline.
  const longExpressions = [...article.querySelectorAll('math[display=inline]')].filter(m=>!m.closest('table') && m.textContent.length>28);
  function fitMath() {
    if (article.hidden) return;
    const wide = longExpressions.filter(m => !m.parentElement.classList.contains('inline-wide') &&
      m.getBoundingClientRect().width > m.closest('p,li,article').clientWidth-1);
    for (const math of wide) {
      const span=document.createElement('span');
      span.className='inline-wide';
      math.replaceWith(span);
      span.append(math);
    }
  }
  function checkWidth() {
    if (article.hidden) return;
    fitMath();
    const blocks=[...article.querySelectorAll('.formula,.table-wrap,.inline-wide')];
    const wide=blocks.map(el => el.scrollWidth>el.clientWidth+2);
    blocks.forEach((el,i)=>{
      if (el.classList.contains('can-scroll')===wide[i]) return;
      el.classList.toggle('can-scroll',wide[i]);
      if (wide[i]) {
        el.tabIndex=0;
        el.title='Scroll sideways to read the full expression or table';
      } else {
        el.removeAttribute('tabindex');
        el.removeAttribute('title');
      }
    });
  }
  new ResizeObserver(checkWidth).observe(article);
  window.addEventListener('resize',checkWidth);
  checkWidth();
  function collapse() { toggle.setAttribute('aria-expanded','false'); }
  toggle.onclick = () => toggle.setAttribute('aria-expanded', String(toggle.getAttribute('aria-expanded') !== 'true'));
  document.addEventListener('click', e => {
    if (e.target.closest('aside') && !e.target.closest('#contents a')) return;
    collapse();
  });

  function progress(amount) {
    doc.style.setProperty('--done', Math.min(1,Math.max(0,amount)));
  }
  function highlight() {
    if (article.hidden) return;
    let idx = 0;
    for (let i=1; i<headings.length; i++) {
      if (headings[i].getBoundingClientRect().top > 145) break;
      idx=i;
    }
    if (currentSection !== idx) {
      sections[currentSection]?.classList.remove('here');
      sections[currentSection]?.removeAttribute('aria-current');
      currentSection = idx;
      const item = sections[idx];
      item.classList.add('here');
      item.setAttribute('aria-current','location');
      if (menu.clientHeight && (item.offsetTop < menu.scrollTop || item.offsetTop+item.offsetHeight > menu.scrollTop+menu.clientHeight))
        menu.scrollTop = item.offsetTop-menu.clientHeight*.35;
    }
    progress(scrollY / Math.max(1,doc.scrollHeight - innerHeight));
  }
  addEventListener('scroll',highlight,{passive:true});
  function script(src) {
    return new Promise((resolve, reject) => {
      const el = document.createElement('script');
      el.onload=resolve;
      el.onerror=() => reject(new Error('Cannot load '+src));
      el.src=src;
      document.head.append(el);
    });
  }
  async function openPDF() {
    const local = location.protocol === 'file:';
    const files=[script(assets+'pdf.js')];
    // File URLs cannot fetch a sibling PDF or start a cross-file module worker.
    // PDF.js uses Uint8Array.toHex to read document fingerprints.
    // On older browsers, use the existing in-page worker with this fallback.
    const legacy = !Uint8Array.prototype.toHex;
    if (legacy) Object.defineProperty(Uint8Array.prototype, 'toHex', {
      configurable:true, writable:true, value() {
        return Array.from(this, byte=>byte.toString(16).padStart(2,'0')).join('');
      }
    });
    if (local || legacy) files.push(script(assets+'pdf.worker.js'));
    if (local) files.push(script('./local-pdf.js'));
    await Promise.all(files);
    const lib = window.pdfjsLib;
    lib.GlobalWorkerOptions.workerSrc=new URL(assets+'pdf.worker.js',location.href).href;
    const src = local ? {data:Uint8Array.from(atob(window.paperBytes),c=>c.charCodeAt(0))} : {url:pdfURL};
    if (local) window.paperBytes=undefined;
    const book=await lib.getDocument({...src, isEvalSupported:false, useWasm:false}).promise;
    if (book.numPages !== total) throw new Error('PDF has changed');
    for(let n=1;n<=total;n++) {
      const el=document.createElement('div');
      el.className='sheet';
      el.setAttribute('role','group');
      el.setAttribute('aria-label','Page '+n+' of '+total);
      sheets[n]=el;
      pages.append(el);
    }
    status.hidden=true;
    pdf=book;
  }

  async function addLinks(page, scale, wrapper) {
    for (const item of await page.getAnnotations()) {
      if (item.subtype !== 'Link' || !item.rect) continue;
      const link=document.createElement('a');
      if (item.url && /^https?:\/\//i.test(item.url)) {
        link.href=item.url; link.target='_blank'; link.rel='noopener'; link.title=item.url;
      } else if (item.dest) {
        const dest=typeof item.dest === 'string' ? await pdf.getDestination(item.dest) : item.dest;
        if (!dest) continue;
        const n=(Number.isInteger(dest[0]) ? dest[0] : await pdf.getPageIndex(dest[0]))+1;
        if (n<1 || n>total) continue;
        link.href='#pdf-'+n;
        link.title='Go to page '+n;
        link.onclick=e=>{e.preventDefault();jump(n)};
      } else continue;
      link.setAttribute('aria-label',link.title);
      const [x,y,X,Y]=scale.convertToViewportRectangle(item.rect);
      Object.assign(link.style,{left:100*Math.min(x,X)/scale.width+'%',top:100*Math.min(y,Y)/scale.height+'%',
        width:100*Math.abs(X-x)/scale.width+'%',height:100*Math.abs(Y-y)/scale.height+'%'});
      wrapper.append(link);
    }
  }
  function error() {
    status.hidden=false;
    const a=document.createElement('a');
    a.href=pdfURL; a.textContent='Open the original PDF'; a.target='_blank'; a.rel='noopener';
    status.replaceChildren('This browser couldn’t display the paper here. ',a);
  }
  async function paint(n) {
    const sheet=sheets[n];
    if (!sheet || sheet.dataset.width===String(width) || running.has(n)) return;
    const job={version:generation};
    running.set(n,job);
    const outdated=()=>job.version!==generation || running.get(n)!==job;
    try {
      const page=await pdf.getPage(n);
      if (outdated()) return;
      const scale=page.getViewport({scale:width/page.view[2]});
      const pixelScale=Math.min(Math.max(devicePixelRatio,1.4),2.5,2350/width);
      const canvas=document.createElement('canvas');
      canvas.width=Math.round(scale.width*pixelScale);
      canvas.height=Math.round(scale.height*pixelScale);
      const context=canvas.getContext('2d',{alpha:false});
      job.render=page.render({canvasContext:context,viewport:scale,transform:[pixelScale,0,0,pixelScale,0,0]});
      await job.render.promise;
      if (outdated()) return;
      sheet.replaceChildren(canvas);
      sheet.dataset.width=String(width);
      const layer=document.createElement('div');
      layer.className='textLayer';
      layer.style.setProperty('--total-scale-factor',scale.scale);
      const text=new window.pdfjsLib.TextLayer({container:layer,viewport:scale,textContentSource:page.streamTextContent()});
      await text.render();
      if (outdated() || sheet.firstChild!==canvas) return;
      sheet.append(layer);
      const links=document.createElement('div');
      await addLinks(page,scale,links);
      if (!outdated() && sheet.firstChild===canvas) sheet.append(links);
    } catch(e) {
      if (!outdated() && !sheet.querySelector('canvas')) error();
    } finally {
      if (running.get(n)===job) running.delete(n);
    }
  }
  function cancel(n) {
    running.get(n)?.render?.cancel();
    running.delete(n);
  }
  function visible() {
    if (!pdf || viewer.hidden) return;
    const stride=sheets[2].offsetTop-sheets[1].offsetTop;
    const first=clamp(Math.floor(viewport.scrollTop/stride)+1,total);
    const last=clamp(Math.floor((viewport.scrollTop+viewport.clientHeight)/stride)+1,total);
    for(let i=1;i<=total;i++) {
      if (i < first-1 || i > last+1) {
        cancel(i);
        if(sheets[i].firstChild) {
          sheets[i].replaceChildren();
          delete sheets[i].dataset.width;
        }
      }
    }
    for(let i=first;i<=last;i++) paint(i);
    clearTimeout(renderTimer);
    renderTimer=setTimeout(()=>{ if(!viewer.hidden) { paint(first-1); paint(last+1); } },140);
  }
  function update(n) {
    currentPage=clamp(n,total);
    if (document.activeElement!==get('page')) get('page').value=currentPage;
    get('prev').disabled=currentPage===1;
    get('next').disabled=currentPage===total;
    progress(currentPage/total);
    const target='#pdf-'+currentPage;
    if (location.hash!==target) history.replaceState(null,'',target);
  }
  function jump(n) {
    if (!pdf || viewer.hidden) return;
    update(n);
    viewport.scrollTop=sheets[currentPage].offsetTop-sheets[1].offsetTop;
    visible();
  }
  function size(value=zoom) {
    if (!pdf || viewer.hidden) return;
    const oldWidth=width;
    const gutter=2*parseFloat(getComputedStyle(viewport).paddingLeft);
    const available=viewport.clientWidth-gutter;
    zoom=Math.max(.65,Math.min(3.5,value));
    width=Math.round(Math.min(available,970)*zoom);
    if(width<=0) return;
    get('less').disabled=zoom<=.65;
    get('more').disabled=zoom>=3.5;
    get('fit').textContent=zoom===1?'Fit':Math.round(zoom*100)+'%';
    if (width===oldWidth) return;
    const y=viewport.scrollTop;
    const center=viewport.scrollLeft+viewport.clientWidth/2;
    generation++;
    for(const n of running.keys()) cancel(n);
    pages.style.setProperty('--width',width+'px');
    if (oldWidth) {
      viewport.scrollTop=y*width/oldWidth;
      viewport.scrollLeft=(oldWidth<=available?width/2:center*width/oldWidth)-viewport.clientWidth/2;
    }
    visible();
  }
  viewport.addEventListener('scroll',()=>{
    if (scrollFrame || viewer.hidden || !pdf) return;
    scrollFrame=requestAnimationFrame(()=>{
      scrollFrame=0;
      if (viewer.hidden) return;
      const stride=sheets[2].offsetTop-sheets[1].offsetTop;
      const bottom=viewport.scrollTop+viewport.clientHeight>=viewport.scrollHeight-2;
      update(bottom?total:Math.floor((viewport.scrollTop+Math.min(viewport.clientHeight*.32,stride*.4))/stride)+1);
      visible();
    });
  },{passive:true});
  get('prev').onclick=()=>jump(currentPage-1);
  get('next').onclick=()=>jump(currentPage+1);
  get('page').onfocus=e=>e.target.select();
  get('page').onblur=e=>{
    const n=Number(e.target.value);
    if(Number.isInteger(n)&&n>0) jump(n);
    e.target.value=currentPage;
  };
  get('page').onkeydown=e=>{ if(e.key==='Enter') e.target.blur(); };
  get('fit').onclick=()=>size(1);
  get('less').onclick=()=>size(zoom/1.25);
  get('more').onclick=()=>size(zoom*1.25);
  new ResizeObserver(()=>size()).observe(viewport);
  function fullLabel() {
    const expanded=!!document.fullscreenElement || viewer.classList.contains('expand');
    const label=expanded?'Exit fullscreen':'Fullscreen';
    get('full').title=label;
    get('full').setAttribute('aria-label',label);
  }
  get('full').onclick=async()=>{
    if(document.fullscreenElement) await document.exitFullscreen();
    else if (viewer.classList.contains('expand')) viewer.classList.remove('expand');
    else {
      try { await viewer.requestFullscreen(); }
      catch { viewer.classList.add('expand'); }
    }
    fullLabel();
  };
  document.addEventListener('fullscreenchange',fullLabel);

  async function route() {
    const hash=location.hash;
    const requested=/^#pdf(?:-(\d+))?$/.exec(hash);
    const mode=!!requested, wasOpen=!viewer.hidden;
    if(!mode && !wasOpen) { lastReadHash=hash; return; }
    if(mode && !wasOpen) htmlY=scrollY;
    viewer.hidden=!mode;
    article.hidden=mode;
    doc.classList.toggle('pdfmode',mode);
    (mode?view:read).setAttribute('aria-current','page');
    (mode?read:view).removeAttribute('aria-current');
    if(mode) {
      const n=clamp(Number(requested[1])||1,total);
      get('page').value=n;
      try {
        loading ||= openPDF();
        await loading;
        if(viewer.hidden || location.hash!==hash) return;
        size();
        jump(n);
      } catch { error(); }
    } else {
      generation++;
      for(const n of running.keys()) cancel(n);
      if(document.fullscreenElement) document.exitFullscreen();
      viewer.classList.remove('expand');
      fullLabel();
      if (hash===lastReadHash) scrollTo(0,htmlY);
      else get(hash.slice(1))?.scrollIntoView();
      lastReadHash=hash;
      highlight();
    }
  }
  document.querySelectorAll('[data-pdf-page]').forEach(a=>{
    a.onclick=e=>{
      if (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey) return;
      e.preventDefault();
      location.hash='pdf-'+a.dataset.pdfPage;
    };
  });
  view.onclick=e=>{
    if (e.metaKey||e.ctrlKey||e.shiftKey||e.altKey) return;
    e.preventDefault();
    if (!viewer.hidden) return;
    highlight();
    location.hash='pdf-'+(headings[currentSection]?.dataset.page || 1);
  };
  read.onclick=e=>{
    if(viewer.hidden) return;
    e.preventDefault();
    const h=headings.filter(h=>Number(h.dataset.page)<=currentPage).at(-1);
    location.hash=currentPage===1?'article':h?.id||'article';
  };
  document.addEventListener('keydown',e=>{
    if(e.key==='Escape') {
      collapse();
      if(viewer.classList.contains('expand')) {viewer.classList.remove('expand');fullLabel();}
      else if(!viewer.hidden && !document.fullscreenElement) read.click();
    }
    if(viewer.hidden||e.target.tagName==='INPUT'||e.metaKey||e.ctrlKey||e.altKey) return;
    if (e.key==='ArrowLeft'||e.key==='ArrowRight') {
      e.preventDefault();
      jump(currentPage+(e.key==='ArrowLeft'?-1:1));
    }
  });
  addEventListener('hashchange',route);
  highlight();
  route();
})();
