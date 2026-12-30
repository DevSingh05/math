"""Reconstruct the three finite rows in the online example from the rules."""
if not __debug__:
    raise RuntimeError("Assertions are required.")

examples = [
    (["ACABCAC"*6, "BABCCBABBAC"*6, "CCABACA"*6], 2, 15, 40, 297, 26,
     [0, 2, 4, 13, 18, 22, 25, 26]),
    (["AB","AC","A"], 14, 33, 41, 87, 19,
     [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 14, 18, 19]),
    (["ABC","BCA","CAB"], 7, 11, 26, 199, 24,
     [0, 1, 5, 6, 9, 18, 22, 23, 24])
]

for rules, rounds, d, length, first, end, expected in examples:
    image = dict(zip("ABC",rules))
    letters = "A"
    for _ in range(rounds):
        letters = "".join(image[c] for c in letters)
    coding = {"A":[1,-1],"B":[-1,1],"C":[1,-1,-1,1]}
    x = [entry for symbol in letters for entry in coding[symbol]]
    assert first+(end+length-1)*d < len(x)
    row = x[first::d]
    scores = [sum(row[i:i+length]) for i in range(end+1)]
    for i in range(end):
        assert scores[i+1]-scores[i] == row[i+length]-row[i]
    levels = range(scores[0],scores[-1]+1,2)
    visits = [max(i for i,v in enumerate(scores) if v==s) for s in levels]
    assert visits == expected and visits == sorted(visits)
    for i in visits:
        assert all(v>scores[i] for v in scores[i+1:])
    print("Rounds",rounds,"signs",len(x),"step",d,"length",length)
    print("Scores",scores)
    print("Selected starts",[first+t*d for t in visits])
