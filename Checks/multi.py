#!/usr/bin/env python3
"""Exact checks for the several-field supplement. Python 3 and SymPy only."""
import sys
import sympy as s

done = []
print("Python", sys.version.split()[0], "SymPy", s.__version__)

def zero(label, expr):
    entries = list(expr) if isinstance(expr, s.MatrixBase) else [expr]
    for i, entry in enumerate(entries):
        value = s.trigsimp(s.factor(s.cancel(s.together(entry))))
        if value != 0:
            raise ArithmeticError((label, i, value))
    print("OK", label, f"({len(entries)} components)")
    done.append(len(entries))

k, V, r, a, W = s.symbols('k V r a W', positive=True)
x, y, u, v, H, px, py, eps = s.symbols('x y u v H px py epsilon', real=True)
dVx, dVy = s.symbols('V_x V_y', real=True)
rho_r = V+r**2/2
F = r*(3/(k*rho_r))**s.Rational(3,2)
R = (2/k)**s.Rational(3,2)/V
zero('radial slope', F.diff(r)-(F/r)*(V-r**2)/rho_r)
zero('upper endpoint', F.subs(r,s.sqrt(V))-R)
zero('radial equation', (F/R)**2-27*(r**2/V)/(2+r**2/V)**3)
# A curved chart with ds^2 = dx^2 + exp(2x) dy^2.
B = s.diag(1,s.exp(-x))
A = B.inv()
metric = A.T*A
p, vel, q = s.Matrix([px,py]), s.Matrix([u,v]), s.Matrix([x,y])
dq = B*vel
zero('orthonormal frame', B.T*metric*B-s.eye(2))
zero('Gram determinant', metric.det()-A.det()**2)
momentum = W*A.T*p
zero('dual pairing', momentum.dot(dq)-W*p.dot(vel))
zero('cotangent determinant including shear',
     q.col_join(momentum).jacobian(q.col_join(p)).det()-W**2*A.det())
K = s.Matrix([[0,-v],[v,0]])
zero('skew connection', K+K.T)
z1,z2 = s.symbols('z1 z2')
z = s.Matrix([z1,z2])
Kz = s.Matrix([[0,-z2],[z2,0]])
zero('torsion', K*z-Kz*vel-A*(B.diff(x)*u*z-B.diff(x)*z1*vel))
# Rotate the frame using the field coordinate y.
O = s.Matrix([[s.cos(y),-s.sin(y)],[s.sin(y),s.cos(y)]])
dO = O.diff(y)*dq[1]
Knew = (O*K-dO)*O.T
zero('rotated metric', O.T*O-s.eye(2))
zero('rotated skew connection', Knew.T+Knew)
zero('moving-frame derivative', Knew*O*z+dO*z-O*K*z)
grad = B.T*s.Matrix([dVx,dVy])
dv = -3*H*vel-K*vel-grad
w = vel.dot(vel)
rho = V+w/2
dH = k*(V-w)/3-H**2
G = grad.dot(vel)
def dt(f):
    data = [(a,H*a),(V,G),(x,dq[0]),(y,dq[1]),(u,dv[0]),(v,dv[1]),(H,dH)]
    return sum(s.diff(f,q0)*val for q0,val in data)

zero('coordinate field equation', dq.applyfunc(dt)+
     s.Matrix([-s.exp(2*x)*dq[1]**2,2*dq[0]*dq[1]])+3*H*dq+metric.inv()*s.Matrix([dVx,dVy]))
zero('energy equation', dt(rho)+3*H*w)
zero('denominator transport', dt(k*rho-3*H**2)+2*H*(k*rho-3*H**2))
zero('constraint transport', dt(a**2*(k*rho/3-H**2)))
# Evaluate the dual equations without assuming parallel velocity and gradient.
phase = q.col_join(vel).col_join(s.Matrix([H]))
X = dq.col_join(dv).col_join(s.Matrix([dH]))
L1,L2,C1,C2,xi,lam = s.symbols('L1 L2 C1 C2 xi lambda')
theta = s.Matrix([L1,L2,C1,C2,xi])
C = s.Matrix([C1,C2])
dtheta = -X.jacobian(phase).T*theta
U = C.dot(vel)
dU = dtheta[2]*u + dtheta[3]*v + C.dot(dv)
zero('Hubble adjoint', dtheta[4]-3*U-2*H*xi)
zero('radial adjoint modulo first integral',
     dU+theta.dot(X)-(-3*H*U-2*C.dot(grad)+(2*k*w/3+dH)*xi))
AA = k*w+dH
from_lambda = -k*xi*w/3+lam*dt(w)
from_dual = -3*H*lam*w-2*lam*G+(2*k*w/3+dH)*xi
zero('parallel elimination', from_dual-from_lambda-(AA*xi+3*H*lam*w))
zero('square contraction', 2*H*xi*(3*U+2*H*xi)+2*(AA-2*H**2)*xi**2-2*xi*(AA*xi+3*H*U))
# Local tests for the curve (t,t^2) in field coordinates.
t = s.symbols('t', real=True)
h = 1+x**3-2*x**2
normal = h*(y-x**2)
zero('normal value', normal.subs({x:t,y:t**2}))
zero('normal differential', (s.Matrix([normal.diff(x),normal.diff(y)])-
                             h*s.Matrix([-2*x,1])).subs({x:t,y:t**2}))
# Derivative of a test density including a four-dimensional nonconstant Jacobian.
Z = q.col_join(p)
Y = s.Matrix([x*py,x*y,px*py+y,x**2+py**2])
S = Z+eps*Y
test = s.exp(x)*(x*y+px*py)
pull = test.xreplace(dict(zip(Z,S)))*S.jacobian(Z).det()
zero('weighted divergence', pull.diff(eps).subs(eps,0) -
     sum((test*Y[i]).diff(Z[i]) for i in range(4)))
print(f'PASS | {len(done)} exact identities | {sum(done)} scalar components')
