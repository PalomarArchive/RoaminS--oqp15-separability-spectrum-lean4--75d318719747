"""Exact real rational matrices, zero tolerance. No external dependencies."""
from fractions import Fraction as F
import json

Z = (8, 7, 15, 14, 15, 1, 8, 8, 14)
r, c = (5, 4, 5), (4, 4, 3)
Y = tuple(z * r[k//3]**2 * c[k%3]**2 for k, z in enumerate(Z))
perm = (2, 5, 3, 0, 1, 4, 6, 7, 8)
A, B = (4, 5, 4), (3, 3, 4)
I = range(9)

def need(p, label):
    if not p:
        raise ValueError(label)

def mat(f):
    return tuple(tuple(F(f(i,j)) for j in I) for i in I)

def diag(d):
    return mat(lambda i,j: d[i] if i == j else 0)

def mul(x,y):
    return mat(lambda i,j: sum(x[i][k]*y[k][j] for k in I))

def tr(x):
    return sum(x[i][i] for i in I)

def adj(x):
    return mat(lambda i,j: x[j][i])

def conj(u,x):
    return mul(mul(u,x),adj(u))

def unitary():
    p = mat(lambda i,j: int(perm[i]==j))
    rot = {(0,0):3, (0,4):-4, (4,0):4, (4,4):3}
    return mul(mat(lambda i,j: F(rot.get((i,j),5*int(i==j)),5)),p)

def det(d):
    return d[0]*d[1]*d[2]

def verify(a=A, b=B, z=Z, u=None):
    if u is None:
        u = unitary()
    need(det(a)!=0,'det_A')
    need(det(b)!=0,'det_B')
    need(sum(Y)==26493 and min(Y)>0,'input')
    rho = diag([F(x,26493) for x in Y])
    purity = tr(mul(rho,rho))
    need(tr(rho)==1 and purity==F(87484517,701879049)<F(1,8),'purity')
    s = diag([F(x,90) for x in z])
    need(tr(s)==1 and min(z)>0,'output')
    # Diagonal product-basis states have explicit separable decompositions.
    for side in ('Tr_B','Tr_A'):
        idx = (lambda i,k: 3*i+k) if side=='Tr_B' else (lambda i,k: 3*k+i)
        need(all(sum(s[idx(i,k)][idx(j,k)] for k in range(3))==F(int(i==j),3)
                 for i in range(3) for j in range(3)),side)
    raw = conj(diag([x*y for x in a for y in b]),rho)
    need(tr(raw)==F((20*12)**2*90,26493)>0,'trace_filter')
    need(s==mat(lambda i,j: raw[i][j]/tr(raw)),'normalization')
    need(mul(u,adj(u))==mul(adj(u),u)==diag([1]*9),'unitary')
    t = conj(u,s)
    pt = mat(lambda i,j: t[3*(i//3)+j%3][3*(j//3)+i%3])
    v = (0,4,0,-1,0,0,0,0,0)
    val = sum(v[i]*pt[i][j]*v[j] for i in I for j in I)
    need(val==F(-28,375)<0,'PT')
    return dict(Y=Y,trace=tr(rho),purity=purity,GB_gap=F(1,8)-purity,
                det_A=det(a),det_B=det(b),raw_trace=tr(raw),Tr_B='I/3',Tr_A='I/3',
                unitary=True,PT_01_01=pt[1][1],PT_01_10=pt[1][3],PT_10_10=pt[3][3],quadratic=val)

def main():
    report=verify()
    u=unitary()
    checks=[('Tr_B',dict(z=(9,7,15,13,15,1,8,8,14))),
            ('Tr_A',dict(z=(9,6,15,14,15,1,8,8,14))),
            ('det_A',dict(a=(4,0,4))), ('det_B',dict(b=(0,3,4))),
            ('unitary',dict(u=mat(lambda i,j: u[i][j]+F(int(i==0 and j==2),10**20)))),
            ('PT',dict(u=diag([1]*9)))]
    report['rejected']=[]
    for reason,kw in checks:
        try:
            verify(**kw)
        except ValueError as err:
            need(str(err)==reason,'unexpected rejection: '+str(err))
            report['rejected'].append(reason)
        else:
            raise RuntimeError('accepted mutation '+reason)
    print(json.dumps(report,indent=2,default=str))

if __name__=='__main__':
    main()

