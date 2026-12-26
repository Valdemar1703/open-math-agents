"""Construct connected optional-label switches for the full N/10000 bound."""
import argparse
import json
from connected import BROAD, build as elementary, check_special, data, value
from exact_switch import CAPS, low

def build(N,w,forbidden=()):
    F=set(forbidden)
    if N<=960 or not 1<=w<=N or w%32==0 or w in (CAPS|F) or len(F)*10000>N:
        raise ValueError('Require N>960, eligible w and at most N/10000 additional forbidden labels.')
    if not F:
        pair=elementary(N,w)
    elif 10*w<=3*N:
        pair=low(w,N,CAPS|F)
    else:
        n=N if N>=221000 else max(w,10000*len(F))
        typ=data()[0][BROAD]
        # At small sizes, also try the possibly smaller radius used in the greedy test.
        for size in dict.fromkeys((n,w)) if N<221000 else [n]:
            lo=(size+117)//118
            for u in range(lo+(2*w-lo)%5,size//27+1,5):
                v=(w-18*u)//5
                pair=value(typ,u,v)
                q=pair[1]
                if (all(x%32 for x in q) and len(set(q))==len(q)
                    and CAPS.isdisjoint(q) and F.isdisjoint(q)):
                    break
            else:
                continue
            break
        else:
            raise AssertionError('No valid parameter found')
    check_special(pair,N,w,F)
    return pair

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run Python without -O.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('N',type=int)
    parser.add_argument('w',type=int)
    parser.add_argument('forbidden',type=int,nargs='*')
    args=parser.parse_args()
    print(json.dumps(build(args.N,args.w,args.forbidden)))
