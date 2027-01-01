"""Verify ordinary complete-host Ramsey bounds, by exact integer arithmetic."""
from collections import Counter
from itertools import combinations

# Each of the first 8 groups contains 3 vertices. Vertex 24 is fixed.
K = ('01201112','11120120','21012101','02112210',
     '10222011','11120202','12011022','20101221')
P = ('00000000','00000110','00000101','00001200',
     '00020000','02210000','02000002','00200010')

def incidence(u,v):
    if u==24 or v==24:
        return int(min(u,v)<9)
    i,x = divmod(u,3)
    j,y = divmod(v,3)
    k = int(K[i][j])
    hit = (y-x)%3==int(P[i][j])
    return int(k==3 or (k==1 and hit) or (k==2 and not hit))

def check25():
    vertices = range(25)
    M = [[incidence(i,j) for j in vertices] for i in vertices]
    assert all(sum(row)==9 for row in M)
    assert all(M[i][j]==M[j][i] for i,j in combinations(vertices,2))
    assert all(sum(x*y for x,y in zip(M[i],M[j]))==3
               for i,j in combinations(vertices,2))
    print('Symmetric design matrix, diagonal included')
    print(*(''.join(map(str,row)) for row in M), sep='\n')
    # Independent direct verification on the simple graph.
    graph = [{j for j in vertices if i!=j and M[i][j]} for i in vertices]
    check_graph(graph,3,10)

def check_graph(graph,a,b):
    vertices = set(range(len(graph)))
    blue = [vertices-{i}-g for i,g in enumerate(graph)]
    assert all(i not in graph[i] for i in vertices)
    assert all((j in graph[i])==(i in graph[j]) for i,j in combinations(vertices,2))
    profile = Counter((len(graph[i]&graph[j]),len(blue[i]&blue[j]))
                      for i,j in combinations(vertices,2))
    print('N =',len(graph),'red degrees',dict(sorted(Counter(map(len,graph)).items())))
    print('All',sum(profile.values()),'pairs by (red, blue) codegrees',dict(sorted(profile.items())))
    assert all(r<=a and s<=b for r,s in profile)

def orbit_graph(m, rows):
    # Vertex i*m+x is in orbit i at position x. The bit masks describe
    # neighbors of i*m. Translate by x simultaneously within every orbit.
    return [{(j//m)*m + (j%m+x)%m for j in range(m*len(rows))
             if (row>>j)&1} for row in rows for x in range(m)]

def check_sum(n, S, a, b):
    assert len(set(S))==len(S) and set(S)<=set(range(n))
    intersections = [len(set(S)&{(t+j)%n for t in S}) for j in range(1,n)]
    assert max(intersections)<=a and n-2*len(S)+a<=b
    print('Cyclic sum graph on',n,'intersection sizes',intersections)
    check_graph([{j for j in range(n) if j!=i and (i+j)%n in S}
                 for i in range(n)],a,b)

def prior_coloring():
    # Derived from alejandrozarco/ramsey-cells, k2x10-k2x7-lb31.
    # See sources.md for the archive. Color 2 there is red here.
    masks = (697549476, 288953258, 610978456, 475809302, 118778425, 178347155,
             571408639, 905904128, 303038208, 821096463, 771813616, 452988687)
    def shift(v, k):
        return 4*(v//4)+(v+k)%4 if v < 24 else v
    graph = []
    for i, mask in enumerate(masks):
        for k in range(4 if i < 6 else 1):
            graph.append({shift(v,k) for v in range(30) if mask & (1 << v)})
    assert all({shift(v,1) for v in graph[u]} == graph[shift(u,1)] for u in range(30))
    return graph

def check_upper(n,a,b,L,H):
    q = n-1
    low_upper,low_lower = [],[]
    for d in range(n):
        slack = a*(q-d)+b*d-d*(q-d)
        if slack < 0: continue
        if d<=L:
            loss = n-2+a-b-d-L
            assert loss > 0
            low_upper.append(1+d+slack//loss)
        else:
            assert d>=H
            loss = d+H-(n+a-b)
            assert loss > 0
            low_lower.append(d-slack//loss)
    u,l = max(low_upper),min(low_lower)
    assert u<l and u<n and l>0
    print('N =',n,'red cap',a,'blue cap',b,'low count <=',u,'if low exists, >=',l,'if high exists')

if __name__=='__main__':
    check_graph(orbit_graph(7, [82328,53825,401569]),2,10)
    check25()
    check_graph(orbit_graph(9, [11819568,67737809,53609681]),4,10)
    check_graph(orbit_graph(14, [43303904,24388905]),5,10)
    check_graph(orbit_graph(16, [213322656,2954549857]),6,10)
    check_sum(29,[0,1,2,3,4,6,12,16,19,21,24,25],5,10)
    check_sum(28,[0,1,2,3,4,6,9,12,13,17,22,24],5,9)
    check_sum(29,[0,1,2,3,4,5,7,9,12,15,19,23,24],6,9)
    check_graph(prior_coloring(),6,9)
    check_upper(29,5,9,10,14)
    check_upper(31,6,9,12,15)
    check_upper(26,3,10,6,12)
    check_upper(28,4,10,9,12)
    check_upper(31,5,10,10,15)
    check_upper(33,6,10,12,16)
