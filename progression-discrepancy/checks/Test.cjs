const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict'),path=require('node:path');
const file=f=>fs.readFileSync(path.join(__dirname,f),'utf8');
const data=file('../Record.html'),el=new Map();
for(const m of data.matchAll(/id="([^"]+)"/g))el.set(m[1],{setAttribute(a,b){this[a]=b}});
const get=id=>el.get(id),context=vm.createContext({document:{getElementById:get}});
const read=s=>vm.runInContext(s,context);
read(data.split('<script>')[1].split('</script>')[0]);
assert.equal(read('word.length'),36000);
assert.equal(read('[1,2,3].map(cap).join()'),'2,10,10');
const bits=BigInt(file('../lean/Witness.lean').match(/packed : ℕ := (0x[0-9a-f]+)/)[1]);
const H=t=>t<2?t:t<4002?2-t%2:t<5257?Number((bits>>BigInt(4*(t-4002)))%16n):t<8992?2-t%2:2+t-8992;
const F=t=>t%18000<9000?H(t%9000):10-H(t%9000);
const word=read('word');
for(let t=0;t<18000;t++){
 assert.equal(word[t*2],F(t+1)-F(t));assert.equal(word[t*2+1],F(t)-F(t+1));
}
for(let i=0;i<3;i++){
 get('b'+i).onclick();
 assert.equal(get('peak').textContent,'+'+(6+2*i));
 assert.equal(get('start').textContent,4-i*2);
 assert.equal(get('next').textContent,i===2?'−1':'+1');
 assert.equal((get('chart').innerHTML.match(/<circle/g)||[]).length,55);
}
console.log("36,000 signs agree with the Lean formula. All three controls and the three exact discrepancies passed.");
