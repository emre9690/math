"""Exact checks for a proposed structural 3SUM cache pruning.

No Lean code is executed. This does not prove a new solver or time bound.
Parameters: mvp593/math 29917d6c7c363b1b2127772687ff22b09ca4da97,
Submission/Weighted/Parameters.lean, from Wang-jiong-han's weighted cache.
"""
import itertools
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb

PI = (Fraction(406027953884819,500000000000000),
      Fraction(39662773613067,250000000000000),
      Fraction(14646498889047,500000000000000))
TAU = Fraction(2790453661435908961,10**16)
COST = (0,1369,2740)
Y_DEN = 200000000000000
Y_NUM = 199750991630287

def histogram(word):
    return tuple(word.count(d) for d in range(3))

def below_some_query(r, p):
    return r[2] <= p[2] and r[1]+r[2] <= p[1]+p[2]

def exhaustive_reachability():
    checks=0
    for n in range(6):
        words=list(itertools.product(range(3),repeat=n))
        reachable={}
        for q in words:
            reachable.setdefault(histogram(q),set()).update(
                itertools.product(*(range(x+1) for x in q)))
        for p,actual in reachable.items():
            for r in words:
                assert (r in actual)==below_some_query(histogram(r),p)
                checks+=1
    return checks

def gibbs_integer_masses(a):
    # Common denominator cleared: no approximation or floating point.
    return (Y_DEN**2740,a**1369*Y_DEN**1371,a**2740)

def compare_mean(m):
    s=sum(m)
    lhs=sum(c*x for c,x in zip(COST,m))*TAU.denominator
    rhs=TAU.numerator*s
    return (lhs>rhs)-(lhs<rhs)

def exact_saddle_bracket():
    lo=gibbs_integer_masses(Y_NUM)
    hi=gibbs_integer_masses(Y_NUM+1)
    assert compare_mean(lo)==-1 and compare_mean(hi)==1
    # Beta_2(y) and Beta_1(y)+Beta_2(y) increase with y.
    s=sum(hi)
    assert hi[2]*PI[2].denominator < PI[2].numerator*s
    pnz=PI[1]+PI[2]
    assert (hi[1]+hi[2])*pnz.denominator < pnz.numerator*s
    with localcontext() as ctx:
        ctx.prec=40
        beta=[Decimal(x)/Decimal(s) for x in hi]
        pi=[Decimal(x.numerator)/Decimal(x.denominator) for x in PI]
        return {'root_bracket_numerators':[Y_NUM,Y_NUM+1],
                'root_bracket_denominator':Y_DEN,
                'cost_signs':[-1,1],
                'beta_at_upper_bracket':[str(x) for x in beta],
                'two_digit_cap_slack':str(pi[2]-beta[2]),
                'nonzero_digit_cap_slack':str(pi[1]+pi[2]-beta[1]-beta[2])}

def finite_counts(n):
    p2=round(PI[2]*n);p1=round(PI[1]*n);p=(n-p1-p2,p1,p2)
    t=(TAU*n).__floor__()
    total=kept=0
    for n2 in range(min(n,t//2740)+1):
        for n1 in range(min(n-n2,(t-2740*n2)//1369)+1):
            count=comb(n,n2)*comb(n-n2,n1)
            total+=count
            if below_some_query((n-n1-n2,n1,n2),p):kept+=count
    return {'n':n,'query_type':p,'retained_fraction':float(Fraction(kept,total))}

def four_digit_counterexample():
    j=[[int(a+b<4) for b in range(4)] for a in range(4)]
    k=[row[:] for row in j]
    for a,b in ((0,1),(1,2),(2,0)):k[a][b]+=1
    for a,b in ((0,2),(1,0),(2,1)):k[a][b]-=1
    def marginals(x):
        return ([sum(row) for row in x],
                [sum(row[b] for row in x) for b in range(4)],
                [sum(x[a][s-a] for a in range(s+1)) for s in range(4)])
    assert all(v>=0 for row in k for v in row)
    assert j!=k and marginals(j)==marginals(k)
    alpha,_,pi=marginals(j)
    assert all(Fraction(alpha[a])==sum(Fraction(pi[s],s+1) for s in range(a,4))
               for a in range(4))
    return {'joint_1':j,'joint_2':k,'source_type':alpha,'output_type':pi,
            'meaning':'fixed marginals do not force the uniform joint type for four digits'}

if __name__=='__main__':
    print(json.dumps({'exhaustive_reachability_checks':exhaustive_reachability(),
                      'exact_saddle_bracket':exact_saddle_bracket(),
                      'finite_counts':[finite_counts(n) for n in (30,100,300,1000)],
                      'four_digit_counterexample':four_digit_counterexample()},indent=2))
