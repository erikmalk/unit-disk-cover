"""Exact scalar checks for NumericAudit.md. Standard library only; no float."""
from fractions import Fraction as F
from math import factorial, isqrt

if not __debug__:
    raise SystemExit('assertions required')

Q, B = 1 << 40, 1 << 30
PI, H = 3454217652357, 1904410002820


def root(x):
    scale = 10**25
    n = isqrt(x.numerator * scale**2 // x.denominator)
    return F(n, scale), F(n+1, scale)


def atan(x):
    assert 0 < x < 1
    def term(k):
        return (-1)**k*x**(2*k+1)/(2*k+1)
    lo = sum(term(k) for k in range(24))
    return lo, lo+term(24)


l5, u5 = atan(F(1, 5))
l239, u239 = atan(F(1, 239))
pl, pu = 16*l5 - 4*u239, 16*u5 - 4*l239
hl, hu = root(F(3))
assert PI < pl*Q < pu*Q < PI+1 and H < hl*Q < hu*Q < H+1
assert F('3.14159265358') < pl < pu < F('3.14159265360')
assert 26*hu - 14*pl < F('1.05103')
assert 14*F('.114611')-F('1.05103') > 182*F('.00304')
assert F('.06059')-13*F('.00289') > F('.023')
assert F('1.05103')-13*F('.023') < F('.7521')

near, eta = F('.00241'), F('.00186')
assert F('.002000000001') + F('1.65')/4096 + F('2e-12') < near
assert (2/hl)**3 * near/(2-near) < eta
# asin x <= x/sqrt(1-x^2), by integrating an increasing derivative.
assert near/root(1-(near/2)**2)[0] < F('.00242')
for c, goal in [(F('.012'), F('.06059')), (F('.0255'), F('.114611'))]:
    al, au = root(2*c)
    tl, tu = atan(al)[0], atan(au)[1]
    assert tu < F('.23')
    Plo = 6*al + 2*c*pl - (6+12*c)*tu
    Phi = 6*au + 2*c*pu - (6+12*c)*tl
    assert goal < Plo < Phi < F('.115')
    assert (c+F('.5'))*tl-au/2 > F('.0001')
    Jlo = (2*hl-pu)/2 - pu*eta
    Elo = Jlo - Phi/2
    assert Elo>0 and 2*Jlo > F('.023')
    K = 6*eta*root(2*(c+eta))[1] + F('.00242')*c
    assert K < F('.0027')
    if c == F('.0255'):
        assert K - (2*Jlo-F('.023'))*Elo/F('.7521') < F('-.0348')

# Taylor and Horner allowances.
assert F('.42')**31/31 < F(1,Q)
assert F('.53')**16/factorial(16) < F(1,Q)
assert F('.415')**39/39 < F('4e-17')
assert F('.23')**16/factorial(16) < F('1e-21')
assert F('.53')**22/factorial(22) < F('1e-25')
assert F('.177')*4 + 3 < 4 and F('.141')*4 + 2 < 4
assert (F('.865')-F('.30'))*32 > 8
assert F('.866')*8 > 2
assert 2/(F('.00199')*hl) < F(Q,B)
assert 2/hl < F('1.155') and F('1.73') < hl and pu/6 < F('.524')
assert 2/(F('2.31')-F('1e-11')) < hl/2
assert 5*hl/3 > F('2.312')
assert 2*F('1.156')/16384/F('.30') > F('.021')**2

# Integer-kernel worst-case Q-unit errors described in NumericAudit.md.
err_corr = 256
err_active = 256 + 9*(2*err_corr+16)
err_side = 32
err_J = err_E = 84*err_side
err_f = err_active + 2*err_J + 2*err_E + 1
assert F(err_f,Q)+F('1e-8') < F('2e-7')
assert 4*228000*16 < F('.001')*Q
for n,k,D in [(16384,1590,38000), (1024,1730,1800), (512,1730,900)]:
    assert F(k-1156,1000*n)-F(1,D) > F('1e-9')
print('Verified rational scalar bounds; reserved Q-units for A, J/E and f:',
      err_active,err_J,err_f)
