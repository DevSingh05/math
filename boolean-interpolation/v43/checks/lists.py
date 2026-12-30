"""All numerical proof steps use outward integer arithmetic. No dependencies."""
S = 10**42
D = 10**11
H = 200
LUNIT = 10**5

def check(condition):
    if not condition:
        raise ArithmeticError('certificate failed')

def up(a,b):
    return -((-a)//b)

def exp_interval(x):
    """Return lower and upper integer bounds for S times exp(x/S)."""
    if x <= -140*S:
        return 0,1  # 2**140 > 10**42
    a = abs(x)
    check(a <= 140*S)
    den = 256*S
    # At t=|x/S|/256 < 1, the omitted tail is at most twice term 33.
    lo = hi = bot = top = S
    for j in range(1,33):
        bot = (bot*a)//(den*j)
        top = up(top*a,den*j)
        lo += bot
        hi += top
    hi += 2*up(top*a,den*33)
    if x < 0:
        lo,hi = S*S//hi,up(S*S,lo)
    for _ in range(8):
        lo,hi = lo*lo//S,up(hi*hi,S)
    return lo,hi

def verify(L, means, units):
    """L is in 1e-5, means in 1e-11, units in 1e-21."""
    check(len(L) == len(means) and all(x > 0 for x in means))
    check(all(400000 <= v <= 530000 for v in L))
    check(S%(2*H*H)==S%(H*LUNIT)==H%2==0)
    check(2**140 > S)
    # Simpson at h=1/200, discarding y<-4, allowing 1e-12 for y>8.
    # The fourth derivative is bounded by 4! * 4^4 * 3 on [-4,8].
    check(12*24*4**4*3*10**6 < 180*H**4)
    total = [0]*len(L)
    for k in range(-4*H,8*H+1):
        if k == 0:
            continue   # endpoints at zero cancel exactly
        w = 1 if k in (-4*H,8*H) else 2+2*(k%2)
        y = k*S//H
        g = exp_interval(4*y - y*y//(2*S))
        a = b = 0
        prev = (S,S)
        for i,(v,m) in enumerate(zip(L,means)):
            lo,hi = exp_interval(-v*y//LUNIT)
            a += m*lo//D
            b += up(m*hi,D)
            # S*exp(-sum_{j<=i} mu_j)
            new = exp_interval(-b)[0],exp_interval(-a)[1]
            if k < 0:
                total[i] += w*g[0]*max(0,prev[0]-new[1])
            else:
                total[i] -= w*g[1]*(prev[1]-new[0])
            prev = new
    # Signed integrals divided by the negative-cut mean.
    margins = [s*D*10**12//(3*H*S*S*m) for s,m in zip(total,means)]
    check(min(margins)>10**6+1)
    t = sum(m*exp_interval(-8*v*S//LUNIT)[0]//D for v,m in zip(L,means))
    check(0<t<S and (2*S*t-t*t)*10**21>2*S*S*units)
    print('Number of lists',str(len(L))+'. Minimum signed Simpson surplus above',min(margins)-1,
          'times 1e-12 before error. Available fraction above',units,'times 1e-21.')

MIX = [
4103518, 3146624, 7833392, 6032333, 11173804, 8879933, 14379043, 11700487,
17494779, 14489556, 20535084, 17240843, 23504781, 19948638, 26405437, 22608256,
29237435, 25216022, 32000790, 27769132, 34695483, 30265520, 37321603, 32703724,
39879397, 35082780, 42369281, 37402133, 44791830, 39661565, 47147760, 41861135,
49437912, 44001128, 51663232, 46082013, 53824757, 48104410, 55923593, 50069063,
57960903, 51976818, 59937896, 53828597, 61855817, 55625387, 63715932, 57368226,
65519525, 59058188, 67267890, 60696376, 68962323, 62283913, 70604120, 63821932,
72194571, 65311576, 73734953, 66753988, 75226535, 68150307, 76670569, 69501667,
78068290, 70809190, 79420914, 72073990, 80729635, 73297166, 81995625, 74479799,
83220038, 75622954, 84404000, 76727678, 85548615, 77794997, 86654965, 78825919,
87724102, 79821433, 88757058, 80782503, 89754840, 81710074, 90718429, 82605070,
91648783, 83468393, 92546836, 84300921, 93413499, 85103516, 94249656, 85877015,
95056171, 86622236, 95833883, 87339975, 96583611, 88031006, 97306153, 88696085,
98002280, 89335950, 98672746, 89951316, 99318283, 90542880, 99939604, 91111321,
100537402, 91657296, 101112351, 92181450, 101665103, 92684406, 102196296, 93166772,
102706546, 93629138, 103196456, 94072078, 103666608, 94496150, 104117569, 94901898]

if __name__ == '__main__':
    verify([423266],[985492827],19403)
    verify([400000+5000*i for i in range(1,25)],[
        59301813,67372465,138000483,132509574,206435674,191108066,
        266106878,242474222,317657665,286868265,361883136,324879262,
        399615584,357189402,431652194,384475850,458723083,407369767,
        481480828,426441182,500500555,442195959,516284893,455078401],30068)
    verify([400000+1000*i for i in range(1,129)],MIX,30286)
