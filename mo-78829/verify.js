// node verify.js   (a few seconds)
function subsets(n,k,visit,chosen=[],start=0) {
  if (chosen.length===k) { visit(chosen); return; }
  for (let v=start; v<=n-k+chosen.length; v++) {
    chosen.push(v);
    subsets(n,k,visit,chosen,v+1);
    chosen.pop();
  }
}

function check(p,k,extra) {
  const n=p+extra, squares=new Set();
  for (let i=1;i<p;i++) squares.add(i*i%p);
  const out=Array.from({length:n},()=>new Set());
  for (let x=0;x<n;x++) for (let y=0;y<p;y++)
    if (squares.has((p+y-(x<p?x:0))%p)) out[x].add(y);
  let edges=0, checked=0, minimum=n;
  for (let i=0;i<n;i++) for (const j of out[i]) {
    if (out[j].has(i)) throw Error("Opposite arcs or loop");
    edges++;
  }
  subsets(n,k,group=>{
    const witnesses=[...out[group[0]]].filter(y=>group.every(x=>out[x].has(y)));
    if (!witnesses.length) throw Error("Missing common successor");
    minimum=Math.min(minimum,witnesses.length);
    checked++;
  });
  if (edges!==n*(p-1)/2) throw Error("Wrong edge count");
  return {p,k,n,edges,checked,minimum};
}
for (const [p,k] of [[7,2],[19,3],[67,4]])
  for (const extra of [0,2]) console.log(JSON.stringify(check(p,k,extra)));
