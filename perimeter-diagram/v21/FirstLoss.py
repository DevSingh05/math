"""Enclosure width for the first loss. Run beside AlignedSix.py."""
from AlignedSix import at, A, I, grid, cut, ctx

ctx.prec = 128

def bound(e, depth=0):
    try:
        y = at(e, 1)[1]
        if y[1] < A('-.07'):
            return 1, depth
    except (ValueError, ZeroDivisionError, AssertionError):
        pass
    if depth >= 20:
        raise ArithmeticError(e)
    (i, a), (j, b) = [bound(x, depth+1) for x in cut(e)]
    return i+j, max(a,b)

def limit():
    a = I('.4049935742533660012','.4049935742533660013')
    r = a*((1-a)/(1+a)).sqrt()
    t = I('.496471981302756540772351','.496471981302756540772352')
    R = I('.501727096442198723785905','.501727096442198723785906')
    e = ((A('.5')-t)/(1-t)).sqrt()
    y = (1-t-R)/(1-2*t)
    width = r - A('.07')*e + A('.39')*e**2 - y
    return width, width*(1-2*t)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print('First coefficient', -A('.07')-at(A(0),1,[A('1e-24')]*2)[1][1])
    print('Upper widths', *limit(),flush=True)
    print('Slope', bound(I(0,'.084')))
