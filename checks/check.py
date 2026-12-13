"""Reproducible checks for the degree-spread note. Python 3.10+, standard library.
Run: python check.py.  Finite checks are diagnostics, not a proof.
The script uses s* (packed-sequence lower bound) in place of MD.
"""
from collections import Counter
from functools import lru_cache

stats = Counter()

def lower(n, d, h):
    # From sorted degrees: the i-th excess (zero based) is >= h*floor(i/s).
    def cost(s):
        q, r = divmod(n, s)
        return h * (s*q*(q-1)//2 + r*q)
    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi)//2
        if cost(mid) <= d*(n-d-1):
            hi = mid
        else:
            lo = mid+1
    return hi

def spread(degrees, h):
    a = sorted(degrees)
    left = out = 0
    for i, v in enumerate(a):
        while v - a[left] >= h:
            left += 1
        out = max(out, i-left+1)
    return out

def check_edges(n, d, h, retire, bound):
    # At step i, vertex d+i is born. Initial vertices are 0,...,d-1.
    adj = [set() for _ in range(n)]
    def join(a,b):
        assert a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    live = set(range(d))
    for a in range(d):
        for b in range(a):
            join(a,b)
    assert len(retire) == n-d
    for i, who in enumerate(retire):
        v = d+i
        assert len(live) == d and all(live-{u} <= adj[u] for u in live)
        for u in live:
            join(v,u)
        live.add(v)
        live.remove(who)
    degrees = list(map(len,adj))
    assert sum(degrees) == 2*d*n-d*(d+1)
    score = spread(degrees,h)
    assert score <= bound, (n,d,h,score,bound)
    return score

def hall(L,d,h,s):
    # Exhaustive witness search for small cyclic instances, not Hall's proof.
    a = [h*(i//s) for i in range(L)]
    assert max(a) < L
    missing = d*L-sum(a)
    special = None
    for i in range(L):
        if not missing:
            break
        delta = min(missing,L-a[i])
        a[i] += delta
        missing -= delta
        if a[i] < L:
            special = a[i]
    assert missing == 0
    @lru_cache(None)
    def solve(rem,mask):
        i = L-len(rem)
        if not rem:
            return ()
        for j,v in enumerate(rem):
            if j and rem[j-1] == v:
                continue
            bit = 1 << ((i+v)%L)
            if mask & bit:
                continue
            rest = solve(rem[:j]+rem[j+1:],mask|bit)
            if rest is not None:
                return (v,)+rest
    perm = solve(tuple(sorted(a)),0)
    assert perm is not None
    if special is not None:
        cut = perm.index(special)+1
        perm = perm[cut:]+perm[:cut]
    plan = [None]*L
    init = 0
    for i,v in enumerate(perm):
        j = (i+v)%L
        assert plan[j] is None
        if i+v>=L:
            plan[j] = init
            init += 1
        else:
            plan[j] = d+i
    assert init == d
    return plan

def budgets(n,d,h,s):
    L=n-d
    if h>=d:
        p,r = d,0
    else:
        p,r = 2*h-d,d-h
    rows = [(j, (L-1-j)//h+1, 1+(j<r)) for j in range(p+r)]
    U = sum(m-1 for j,m,q in rows if q==1)
    V = sum(m-2 for j,m,q in rows if q==2)
    B = L-sum(m for j,m,q in rows)
    P = sum((m-1)//2 for j,m,q in rows if q==1)
    Q = sum((m-2)//2 for j,m,q in rows if q==2)
    if not r:
        A=s-d
        assert A>=B and U+2*B<=3*A
        x=min(P,A-B)
    else:
        A=s-p
        assert h*(3*A-U-4*r)>=d
        assert h*(6*A+2*p-(2*U+V)-p-8*r)>=d
        assert h*(10*A+4*p-(3*U+2*V)-p-12*r)>=d
        x=min(P,A-r)
    c=U-2*x if x==P else 0
    y=U-2*x-c
    assert x>=0 and y>=0 and y<=A and c<=p
    z=min(Q,A-x)
    w=min(Q-z,A-y)
    if r:
        assert A>=r and z>=0 and w>=0
        assert z+w==min(Q,2*A-x-y)
    else:
        assert z==w==0 and x+B<=A
    stats['x=P' if x==P else 'x<P']+=1
    if r:
        stats['pairs fill' if z+w==Q else 'pairs limited']+=1
    return rows,x,y,c,z,w

def build(n,d,h,s):
    L=n-d
    rows,x,y,c,z,w=budgets(n,d,h,s)
    plan = list(range(d,n))  # unused residues retire on arrival
    init = 0
    skips = 0
    x0,z0,w0=x,z,w
    repairs=0
    for j,m,q in rows:
        def pos(i):
            return j+i*h
        u=m-q
        assert u>=0
        sig=list(range(u))
        skip=False
        if q==1:
            used=min(x,u//2)
            x-=used
            skip=bool(c and u%2)
            skips+=int(skip)
            first=int(skip)
            for i in range(first,first+2*used,2):
                sig[i],sig[i+1]=i+1,i
        else:
            a=min(z,u//2)
            z-=a
            b=min(w,u//2-a)
            w-=b
            # a pairs of distance 2 and b pairs of distance 1
            if a%2 and 2*(a+b)==u:
                a-=1
                skip=True
                stats['repaired rows']+=1
                repairs+=1
            i=2 if skip else 0
            for _ in range(a//2):
                sig[i:i+4]=[i+2,i+3,i,i+1]
                i+=4
            if a%2:
                sig[i],sig[i+2]=i+2,i
                i+=3
            for _ in range(b):
                sig[i],sig[i+1]=i+1,i
                i+=2
            assert i<=u
        assert sorted(sig)==list(range(u))
        for a in range(q):
            plan[pos(a)]=init
            init+=1
        for i,dest in enumerate(sig):
            assert i<=q+dest
            plan[pos(q+dest)]=d+pos(i)
        if skip:
            assert sig[0]==0
            plan[pos(0)],plan[pos(q)]=plan[pos(q)],plan[pos(0)]
    assert x==z==w==0 and init==d and c==skips
    if h<d:
        r=d-h
        p=h-r
        A=s-p
        V=sum(m-2 for j,m,q in rows if q==2)
        Q=sum((m-2)//2 for j,m,q in rows if q==2)
        n2=x0+V-2*(z0+w0)+repairs
        if z0+w0 == Q:
            assert n2<=A
        else:
            assert n2+2*r+c+repairs<=s+d
        # Check the counts used in the proof against the retirement timetable.
        exits={v:i for i,v in enumerate(plan)}
        assert len(exits)==L
        outer=set(range(d))
        for j,m,q in rows:
            outer.update(d+j+h*i for i in range(m-q,m))
        assert sum(exits.get(v,L-1)-max(v-d,0)>=h for v in outer)==2*r+c+repairs
        counts=Counter()
        for v in set(range(n))-outer:
            delta=exits[v]-(v-d)
            assert delta>=0 and delta%h==0
            counts[delta//h]+=1
        assert counts==Counter({0:x0+c+z0,1:y+w0,2:n2,3:w0,4:z0-repairs})
    return plan

def witness(m):
    d=m**3
    L=2*m*m
    row=[j for j in range(m) for _ in range(j)]
    deg=[d-1]*d
    for i in range(L):
        omit=set()
        if m*m<=i<m*m+len(row):
            j=row[i-m*m]
            omit.update(range(j*m*m,(j+1)*m*m))
        omit.update(range(d+len(omit),d+i))
        assert len(omit)==i
        for u in range(d+i):
            if u not in omit:
                deg[u]+=1
        deg.append(d)
    assert Counter(deg[:d])==Counter({d+L-1-j:m*m for j in range(m)})
    assert deg[d:] == [d+m*(m-1)//2]*(m*m)+[d]*(m*m)
    assert spread(deg,1)==m*m
    print('m =',m,'MD upper witness',spread(deg,1),'MT lower',d-L+2)

def main():
    if not __debug__:
        raise RuntimeError('Run without -O so all checks are enabled')
    for d in range(1,17):
        for L in range(1,6*d+9):
            n=d+L
            for h in range(1,2*d+4):
                s=lower(n,d,h)
                if L<=d:
                    case='dense'
                    plan=list(range(L))
                elif d>=2*h:
                    if L>12:
                        continue
                    case='short'
                    plan=hall(L,d,h,s)
                else:
                    case='wide' if h>=d else 'middle'
                    plan=build(n,d,h,s)
                bound = s+(min(d,2*h) if L>d else d)
                check_edges(n,d,h,plan,bound)
                stats[case]+=1
    for d in range(3,28):
        for h in range(d//2+1,d):
            for L in (9*d,12*d,32*d,63*d):
                n=d+L
                s=lower(n,d,h)
                plan=build(n,d,h,s)
                check_edges(n,d,h,plan,s+d)
                stats['middle']+=1
    print('explicit graphs',sum(stats[t] for t in ('dense','short','middle','wide')))
    print(dict(stats))
    for m in (3,5,8,12):
        witness(m)
if __name__=='__main__':
    main()
