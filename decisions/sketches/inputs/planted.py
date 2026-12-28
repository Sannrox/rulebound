# Plants single mistakes in every correct example, without its examples, and compares which ones each
# binary finds with `test`. Run: S=7 python3 decisions/sketches/inputs/planted.py OLD_BINARY NEW_BINARY
import re,glob,random,subprocess,sys,tempfile,os
from concurrent.futures import ThreadPoolExecutor as T
root=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../examples/')
subs=[(' <= ',' < '),(' < ',' <= '),(' >= ',' > '),(' > ',' >= '),(' + ',' - '),(' - ',' + '),(' == ',' != '),(' and ',' or '),(' or ',' and '),('true','false'),('false','true'),('min(','max('),('max(','min('),(' + 1',' + 2'),('[1:]','[2:]'),('[0]','[1]')]
rnd=random.Random(int(os.environ.get('S','7'))); M=[]
for f in sorted(glob.glob(root+'**/*.rule',recursive=True)):
    if '/wrong/' in f: continue
    L=[l for l in open(f).read().split('\n') if not l.startswith('example ')]
    c=[]
    for i,l in enumerate(L):
        if not l.startswith('  ') or re.match(r'\s*(ensures|requires|//)',l) or l.strip().startswith('when true =>'): continue
        for a,b in subs:
            for m in re.finditer(re.escape(a),l): c.append((i,m.start(),a,b))
    for i,k,a,b in rnd.sample(c,min(16,len(c))):
        N=L[:]; N[i]=L[i][:k]+b+L[i][k+len(a):]; M.append((f[len(root):],i+1,a,b,'\n'.join(N)))
d=tempfile.mkdtemp()
def go(j):
    k,m=j; p=f'{d}/{k}.rule'; open(p,'w').write(m[4])
    return [subprocess.run([b,'test',p],capture_output=True,text=True).returncode for b in sys.argv[1:]]
with T(4) as t: R=list(t.map(go,enumerate(M)))
print(len(M),'mutants; codes per binary:')
for i,b in enumerate(sys.argv[1:]): print(b,{c:sum(r[i]==c for r in R) for c in (0,1,2,3)})
for m,r in zip(M,R):
    if len(set(r))>1: print(r,m[:4])
