import json
from math import comb
import sys
d16=json.load(open(sys.argv[1] if len(sys.argv)>1 else "certificates/fors-exclusion/data/q16.json"))
C=[(c[0],c[1],c[2],c[3]) for c in d16['risk_corners']]
M=10**7
def ar(d,u,k,a):
  h=d*u; m=k-1; F=m*(a+1)
  room=(3155-4*d)//16 - h
  Clow=d*(2**u*245-1); CF=m*(3*2**a-1)+1
  if F+19*d>room: return 'bytes'
  if Clow+d+CF+2*2**a>M: return 'fixed'
  B0=32+16*(F+h+19*d)+4*d; H0=2+h+F+2*d
  if 16000*B0+194204*H0+36118080>127520000: return 'gas'
  v=(127520000-36118080-16000*B0-194204*H0)//(194204*d)
  L=(room-F)//d
  Amax=(M-Clow-CF-2*2**a)//d
  if Amax*comb(v+L-1,L-1)<2**128: return 'comp'
  for (hc,mc,ac,zc) in C:
    if h<=hc and m<=mc and a<=ac and (zc>=22 or M<Clow+d+CF+2*2**(zc+1)): return 'risk'
  if (d,u,k,a)==(1,15,9,16): return 'term'
  return None
from collections import Counter
cnt=Counter(); it=0
for d in range(1,10):
  for u in range(1,72//d+1):
    room=(3155-4*d)//16-d*u
    if room<19*d: continue
    mm=room-19*d
    for k in range(2,mm+2):
      for a in range(1,min(22,mm//(k-1)-1)+1):
        it+=1; r=ar(d,u,k,a); cnt[r]+=1
        if r is None: print('FAIL',d,u,k,a)
print(it,cnt)
