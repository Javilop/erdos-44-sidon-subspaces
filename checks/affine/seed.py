def add(a,b):
    c=[0]*max(len(a),len(b))
    for j,x in enumerate(a): c[j]+=x
    for j,x in enumerate(b): c[j]+=x
    while c and not c[-1]: c.pop()
    return c

def mul(a,b):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return add(c,[])

def rem(a,b):
    assert abs(b[-1])==1
    while len(a)>=len(b):
        a=add(a,mul([0]*(len(a)-len(b))+[-a[-1]*b[-1]],b))
    return a

def verify():
    a,b=[],[1];f={}
    for j in range(1,21):
        if j in [4,6,20]:
            f[j]=a
        a,b=add(mul([0,1],a),b),add([1],mul([-1,-1,-1],a))
    r=rem(f[20],f[6])
    one=add(mul([-31,-24],f[6]),mul([2,-2,-3],r))
    print(f[4],f[6],r,one)
    assert f[4]==[]
    assert f[6]==[1,0,-2,-2,-1]
    assert r==[16,28,21,8]
    assert one==[1]
    seed=[1,2,5,7,21]
    assert len({x+y for x in seed for y in seed})==15

if __name__=="__main__":
    verify()
