"""Independent replay. Reject each forbidden arithmetic sum as soon as it forms."""
from collections import Counter
from itertools import combinations

def words_at_cutoff():
    forbidden=[[] for _ in range(32)]
    for step in range(1,32):
        for a in range(32):
            mask=0
            for length,j in enumerate(range(a,32,step),1):
                mask |= 1<<j
                if 3*length**2>=16*step:
                    forbidden[j].append((mask,length,step))
    def grow(j,bits,eq):
        if j==32:
            assert eq
            yield bits
            return
        for word in [bits,bits | (1<<j)]:
            reached=eq
            for mask,k,d in forbidden[j]:
                z=3*(2*(word&mask).bit_count()-k)**2
                if z>16*d:
                    break
                if z==16*d:
                    reached=True
            else:
                yield from grow(j+1,word,reached)
    yield from grow(0,0,False)

def code():
    columns=[sum(((i>>j)&1)<<i for i in range(32)) for j in range(5)]
    terms=[(1<<32)-1]+columns+[a&b for a,b in combinations(columns,2)]
    items=[0]
    for mask in terms:
        items+=[i^mask for i in items]
    assert len(set(items))==65536
    return items

def compare():
    rows=code()
    counts=Counter()
    words=set()
    for bits in words_at_cutoff():
        counts[min((bits^v).bit_count() for v in rows)]+=1
        words.add(bits)
    examples=[0x6a566a56,0x4b4b4b4a,0x599a6656,0x334acd4a,0x999a6656,0x4b334cca,0xad4ad4ca]
    for d,v in enumerate(examples):
        assert v in words and min((v^w).bit_count() for w in rows)==d
    print('All minimizers',len(words))
    print('Counts by distance',sorted(counts.items()))
    assert [counts[d] for d in range(7)]==[26,8,228,76,360,176,76]
    assert len(words)==950

if __name__=='__main__':
    compare()
