"""Independent strict endpoint signs for the finite-coupling example.
Only fractions are used in assertions. The certified |B'| <= 38 is from
the displayed series bounds in the paper. No special-function library.
"""
from fractions import Fraction as F


def atan_inverse(n, count=12):
    # Alternating series, even count. Next term is positive.
    assert n > 1 and count % 2 == 0
    lower = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(count))
    return lower, lower + F(1, (2*count+1)*n**(2*count+1))


a, b = atan_inverse(5)
c, d = atan_inverse(239)
pi_lo, pi_hi = 16*a-4*d, 16*b-4*c  # Machin identity
assert F("3.1415") < pi_lo < pi_hi < F("3.1416")

# log(2) = 2 atanh(1/3) with a geometric upper tail.
count = 14
l2 = 2*sum(F(1, (2*j+1)*3**(2*j+1)) for j in range(count))
l2_hi = l2 + F(9, 4*(2*count+1)*3**(2*count+1))
n = 1024
h = sum(F(1,j) for j in range(1,n+1))
# H_n - log(n+1) < gamma < H_n - log(n)
gamma_lo, gamma_hi = h - 10*l2_hi - F(1,n), h - 10*l2
assert 0 < gamma_lo < gamma_hi < 1


def signs(x):
    # x < 1.  B(1) = psi(1)+psi(2) = 1-2 gamma.
    assert F(1,2) <= x < 1
    delta = 38*(1-x)
    blo, bhi = 1 - 2*gamma_hi - delta, 1 - 2*gamma_lo + delta
    plo = -F(29,960)*x*x + (1-x)*blo/16
    phi = -F(29,960)*x*x + (1-x)*bhi/16
    assert plo < phi < 0
    # Compute pi^2 F(x) directly to avoid division and rounding.
    return 3*(x-1)*pi_hi**2 - phi/100, 3*(x-1)*pi_lo**2 - plo/100


left, right = F("0.999989788"), F("0.999989807")
assert signs(left)[1] < 0 < signs(right)[0]
print("Strict opposite signs at the two manuscript endpoints verified.")
for _ in range(24):
    mid = (left+right)/2
    lo, hi = signs(mid)
    if hi < 0:
        left = mid
    elif lo > 0:
        right = mid
    else:
        break
assert signs(left)[1] < 0 < signs(right)[0]
scale = 10**12
low = (left*scale).__floor__()
high = (right*scale).__ceil__()
assert signs(F(low,scale))[1] < 0 < signs(F(high,scale))[0]
print(f"Additional enclosure by direct endpoint testing: 0.{low:012d} < H^2 < 0.{high:012d}")
