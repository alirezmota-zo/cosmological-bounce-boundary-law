#!/usr/bin/env python3
"""Independent symbolic identities for the homogeneous paper. No ODE solver or floating point."""
import sympy as s

PASS = []

def zero(name, residual):
    r = s.factor(s.cancel(s.together(residual)))
    if r != 0:
        raise ArithmeticError((name, r))
    PASS.append(name)

def positive(name, expr):
    if expr.is_positive is not True:
        raise ArithmeticError((name, expr))
    PASS.append(name)

a, k, V, r, m, F, J = s.symbols('a k V r m F J', positive=True)
v, H, G, K = s.symbols('v H G K', real=True)
rho = V + v**2 / 2
D = k*(V-v**2)/3-H**2
speed = -3*H*v-G
def dt(expr):
    return sum(s.diff(expr,x)*dx for x,dx in [(a,a*H),(V,G*v),(G,K*v),(v,speed),(H,D)])

zero('energy', dt(rho)+3*H*v**2)
zero('Friedmann first integral', dt(a**2*(k*rho/3-H**2)))
zero('scalar momentum', dt(a**3*v)+a**3*G)
zero('survival monotone', dt(a**6*rho)-6*a**6*H*V)
zero('acceleration', dt(a*H)-k*a*(V-v**2)/3)
zero('survival threshold cube', (k*a**2*rho)**3-k**3*rho**2*a**6*rho)

R = (2/k)**s.Rational(3,2)/V
Vt = V+r**2/2
L = (3/(k*Vt))**s.Rational(3,2)
P = r*L
zero('radial derivative', s.diff(P,r)-L*(V-r**2)/Vt)
zero('endpoint', P.subs(r,s.sqrt(V))-R)
z = s.symbols('z', positive=True)
zero('dimensionless inversion', (P/R)**2-27*(r**2/V)/(2+r**2/V)**3)
zero('monotone inversion derivative', s.diff(27*z/(2+z)**3,z)-54*(1-z)/(2+z)**4)

# Dual transport and annihilation. D is the H component of the vector field.
q, lam, B = s.symbols('q lam B')
C = lam*v
Cdot = -k*q*v/3 + lam*speed
Bsol = k*q*v+6*H*lam*v+lam*G
zero('adjoint C', Cdot-(-Bsol+3*H*C+2*k*q*v/3))
A = k*v**2 + D
u = C*v
constraint = A*q+3*H*u
zero('annihilation of flow', Bsol*v+C*speed+q*D-constraint)
zero('square contraction', H*2*q*(3*u+2*H*q)+2*(A-2*H**2)*q**2-2*q*constraint)
K0 = s.symbols('K0',positive=True)
zero('late energy correction', dt(K0*rho+v*G) -
     ((-3*K0*H+K)*v**2-3*H*v*G-G**2))

# Slowness as a function of scale, with k here temporarily the comoving momentum.
zero('null primitive', dt(a/k)-H*a/k)
zero('timelike primitive', dt(s.asinh(a/k))-H*a/s.sqrt(a**2+k**2))

# Algebraic certificate for the derivative of the periodic cosine primitive.
B0, A0, D0, x = s.symbols('B0 A0 D0 x', positive=True)
den = A0+B0*s.cos(x)+D0
angle = x-2*s.atan(B0*s.sin(x)/den)
numerator = s.fraction(s.together(s.diff(angle,x)*(den-D0)-D0))[0]
zero('branch-free primitive', s.trigsimp(s.expand(numerator)).subs(D0**2,A0**2-B0**2))
zero('normaliser discriminant', (m+J/2)**2-(J/2)**2-m*(m+J))
pot = m+J*(1+s.cos(x))/2
zero('cosine force and energy', s.trigsimp(s.diff(pot,x)**2 -
     (pot-m)*(m+J-pot)))

# Exact constants in the descent lemma.
Q = s.Rational
eupper = sum(1/s.factorial(i) for i in range(5))+1/(s.factorial(5)*(1-Q(1,6)))
positive('exponential series bound', 8-eupper**2)
zero('last displacement', k*F**2*(2/(s.sqrt(6*k)*F))**2-Q(2,3))
zero('energy lower factor', 1+Q(11,72)*80-Q(119,9))
positive('strict exit margin', Q(119,9)-Q(8,5)*8)
positive('deceleration margin', 2*(Q(8,5)-1)-1)
# A valid example at 60 e-folds. No exponential of the cone size is evaluated.
T = s.Integer(10)**15
gain = 1+T**2/12
positive('example width, k=1 F=4', s.Integer(16)-12)
zero('example floor, J=1 m=1/1280', Q(1,1280)-Q(1,80*16))
positive('example expansion exceeds exp(60)', gain-eupper**60)
positive('example survival', Q(1,1280)*gain**2-2*(1+Q(1,1280)))
c, R0, t = s.symbols('c R0 t', positive=True)
zero('triangle volume factor', s.integrate(2*c*t,(t,0,R0))-c*R0**2)

# Conditioning in the local rectangle with a density vanishing on its central line.
u0, v0, alpha, beta = s.symbols('u0 v0 alpha beta', positive=True)
def rect(u,vv):
    return 2*vv*s.integrate(3*t**2/4,(t,-u,u))
zero('vanishing density normalisation', rect(1,1)-1)
zero('conditional tail factors', rect(u0*alpha,v0*beta)/rect(u0,v0)-alpha**3*beta)
# Lapse, pullback, force, and geometry. All quantities are symbolic.
n, W, U = s.symbols('n W U',positive=True)
ep, delta, delta1, adot, upsilon = s.symbols('ep delta delta1 adot upsilon',real=True)
lag = W * (-3*a*adot**2/k+3*a/k+a**3*(upsilon**2/2-V))
gravity, matter = s.diff(lag,adot), s.diff(lag,upsilon)
cosmic = {adot:a*H,upsilon:v}
energy = (gravity*adot+matter*upsilon-lag).subs(cosmic)
lapse = n*lag.subs({adot:a*H/n,upsilon:v/n})
zero('lapse variation', s.diff(lapse,n).subs(n,1)+energy)
zero('Hamiltonian constraint', energy - 3*W*a/k*(a**2*(k*rho/3-H**2)-1))
zero('gravitational section momentum', gravity.subs(cosmic).subs(H,0))
zero('canonical scalar momentum', matter.subs(cosmic)-W*a**3*v)
zero('scale denominator transport', dt(k*rho-3*H**2)+2*H*(k*rho-3*H**2))
zero('change of velocity drift', speed.subs(G,G+ep*delta1)-speed+ep*delta1)
zero('change of Hubble drift', D.subs(V,V+ep*delta)-D-ep*k*delta/3)
AA = s.Matrix(2,2,s.symbols('a11 a12 a21 a22'))
zero('weak test Jacobian trace', s.diff((s.eye(2)+ep*AA).det(),ep).subs(ep,0)-AA.trace())
zero('Einstein time equation', 3*(H**2+U)-k*rho-3*(U+H**2-k*rho/3))
zero('Einstein spatial equation', -(2*D+3*H**2+U)-k*(v**2/2-V)+(U+H**2-k*rho/3))
u, j = s.symbols('u j',real=True)
def affine(expr):
    # j denotes squared speed on the unit sphere and u the time component.
    return (s.diff(expr,a)*a*H*u - s.diff(expr,u)*a**2*H*j
            -s.diff(expr,j)*4*H*u*j)
zero('geodesic norm', affine(-u**2+a**2*j))
zero('spatial momentum square', affine(a**4*j))
zero('directional expansion', -affine(u)-H*a**2*j)

print('SymPy',s.__version__)
for n, name in enumerate(PASS,1):
    print(f'{n:02d}  PASS  {name}')
print(f'PASS | {len(PASS)} exact checks')
