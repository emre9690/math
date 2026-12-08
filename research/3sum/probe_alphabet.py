"""Exploratory real-valued ledger only, NOT an algorithm or formal bound."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp, xlogy

def ledger(x, d):
    pi = np.r_[1-sum(x[:d-1]), x[:d-1]]
    c = np.r_[0,1,x[d-1:2*d-3]]
    tau,u,v,E=x[2*d-3:]
    H=-sum(xlogy(pi,pi)); G=pi @ np.log(np.arange(1,d+1))
    alpha=np.array([sum(pi[r:]/np.arange(r+1,d+1)) for r in range(d)])
    A=-sum(xlogy(alpha,alpha))
    B=logsumexp(-u*c)+u*tau
    Q=sum(pi[j]*logsumexp(-v*(c[j]-c[:j+1])) for j in range(d))+v*(pi@c-tau)
    scores=np.array([2*B/H,2-G/H+2*Q/H,2*A/H,1+G/H,2-G/H,1])
    constraints=np.r_[pi[0]-1e-8,np.diff(c),pi@c-tau,
        tau-c[1:]/np.arange(1,d)*(pi@np.arange(d))/2,E-scores]
    return pi,c,scores,constraints

results=[]
for d in (3,4,5):
    best=None
    for seed in range(6):
        rng=np.random.default_rng(seed)
        pi=np.exp(-np.arange(d)*(1.4+rng.random()*.5));pi/=sum(pi)
        c=np.arange(d,dtype=float);tau=(pi@c)*.94
        x=np.r_[pi[1:],c[2:],tau,1.7,2.5,2.0]
        bounds=[(1e-7,.8)]*(d-1)+[(.05,10)]*(d-2)+[(1e-6,5),(1e-6,30),(1e-6,30),(1,3)]
        sol=minimize(lambda x:x[-1],x,method='SLSQP',bounds=bounds,
                     constraints={'type':'ineq','fun':lambda x:ledger(x,d)[3]},
                     options={'maxiter':2000,'ftol':1e-12})
        if sol.success and np.min(ledger(sol.x,d)[3])>-1e-8:
            if best is None or sol.fun<best.fun:best=sol
    if best is None:print('No feasible optimizer result',d);continue
    pi,c,scores,cons=ledger(best.x,d)
    result=dict(alphabet=d,pi=pi.tolist(),costs=c.tolist(),tau=float(best.x[-4]),
                u=float(best.x[-3]),v=float(best.x[-2]),scores=scores.tolist(),
                max_constraint_violation=float(max(0,-min(cons))),
                status='floating-point heuristic; no algorithm or formal bound')
    results.append(result);print(json.dumps(result),flush=True)
open(Path(__file__).with_name('alphabet-results.json'),'w').write(json.dumps(results,indent=2)+'\n')
