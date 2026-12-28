"""Verify the changes at depths one tenth and one quarter in Section 19."""
from Edges import F, I, J, sq, edges

if __name__ == '__main__':
    t = I(F//10,F//10)
    for index,n in [(0,57587992668771),(1,57642609791472)]:
        for endpoint,sign in [(n,1),(n+1,-1)]:
            R = I(endpoint*10000,endpoint*10000)
            b = (J-R)*sq(t).inv()
            assert 0 < b.l <= b.r < F//4
            test = edges(t,b)[index]
            assert (sign*test).l>0
            print(index,endpoint,'/ 10^14', 'scaled test',test.l,test.r,'/ 10^18')

def quarter():
    import TieBrackets as arcs
    t = I(F//4,F//4)
    for index,n in [(0,56592084235562),(1,56592466628565)]:
        for endpoint,sign in [(n,1),(n+1,-1)]:
            R = I(endpoint*10000,endpoint*10000)
            y = (J-R)*sq(t).inv()
            assert 0 < y.l <= y.r < F//4
            test = edges(t,y)[index]
            assert (sign*test).l>0
            print(index,endpoint,'/ 10^14', 'scaled test',test.l,test.r,'/ 10^18')
    t = arcs.interval('.25')
    for rad,sign in [('.566114063598757786552203',-1),
                     ('.566114063598757786552204',1)]:
        R = arcs.interval(rad)
        z = arcs.bracket(lambda v: arcs.scalene(R,t,v), '0', '.026')
        eta = arcs.bracket(lambda v: arcs.two_units(R,t,v), '.248', '.2499')
        diff = arcs.two_units(R,t,eta,True) - arcs.scalene(R,t,z,True)
        assert (sign*diff).l>0
        print(rad, 'two-unit minus scalene area',diff.bounds(33))

if __name__ == '__main__':
    quarter()
