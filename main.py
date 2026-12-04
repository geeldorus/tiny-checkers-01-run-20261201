# quiet-window pruning, guarded pass
import os,json
from urllib.request import urlopen
FA=0x0101010101010101;FH=0x8080808080808080
PM=[100+r*3+2*(1<f<6)+4*(r<1)+(r==1) for r in range(8) for f in range(8)]
PK=[175+3*(1<(d:=min(r,7-r,f,7-f)))+2*(d>2) for r in range(8) for f in range(8)]
KD=((7,FA),(9,FH),(-7,FH),(-9,FA))
TT=[0]*262144;ct=int.bit_count;bl=int.bit_length
K=[(0,0)]*128;H={};N=[0,0,0,0,1100,1];A=Exception
def cf(p,ek,em,oc,kg,b,pa,cp,ck,out):
 anyc=0
 for d in (7,9,-7,-9) if kg else (7,9) if b else (-9,-7):
  df=1-2*(d in(7,-9))
  land=p+2*d
  if ((p&7)+2*df)//8 or land//64:continue
  mb=1<<(p+d)
  if not em&mb or oc>>land&1:continue
  anyc=1;c=mb&ek
  if not kg and land//8==7*b:
   out.append((pa+(land,),cp|mb,ck|c,1));continue
  cf(land,ek^c,em^mb,oc^(1<<p|1<<land)^mb,kg,b,pa+(land,),cp|mb,ck|c,out)
 if not anyc and pa[1:]:out.append((pa,cp,ck,0))
def qm(P,ds,cr,nm,res):
 for sh,msk in ds:
  t=((P&~msk)<<sh if sh>0 else (P&~msk)>>-sh)&nm
  while t:
   l=t&-t;sq=bl(l)-1;t^=l
   c=sq//8==cr
   res.append(((sq-sh,sq),0,0,c,75*c))
def gen(B,b):
 M,K,EM,EK=B if b else B[2:]+B[:2]
 occ=M|K|EM|EK;g=[];m=M|K
 while m:
  l=m&-m;sq=bl(l)-1;m^=l
  cf(sq,EK,EM|EK,occ,(K>>sq)&1,b,(sq,),0,0,g)
 if g:
  return [(p,cm,ck,cr,25*(4*ct(cm)+3*ct(ck)+3*cr)) for p,cm,ck,cr in g]
 res=[];nm=~occ&2**64-1;D=KD[:2] if b else(KD[3],KD[2])
 qm(M,D,7 if b else 0,nm,res)
 if K:qm(K,KD,-1,nm,res)
 return res

def ev(B,b):
 s=n=0
 for x,y in enumerate(B):
  T=(PM,PK)[x&1];w=x>1;q=56*w;g=1-2*w
  while y:
   l=y&-y;n+=1;s+=g*T[(bl(l)-1)^q];y^=l
 s+=s*(24-n)//96
 return s if b else -s
def make(B,j,b):
 p,ca,ck,cr,_=j;o=2-2*b;fr,to=p[0],p[-1]
 w=(B[o+1]>>fr)&1
 B[o+w]&=~(1<<fr);B[o+(w or cr)]|=1<<to
 B[2-o]&=~(ca&~ck);B[3-o]&=~ck
 return w
def unmake(B,j,b,w):
 p,ca,ck,cr,_=j;o=2-2*b;fr,to=p[0],p[-1]
 B[o+(w or cr)]&=~(1<<to);B[o+w]|=1<<fr
 B[2-o]|=ca&~ck;B[3-o]|=ck
def search(B,b,d,L,h,p,n):
 N[0]+=1
 if N[0]>=N[1]:raise A()
 if n>39:return 0
 k=(*B,b)
 ix=hash(k)&262143
 e=TT[ix];t=None
 if e and e[0]==k:
  if e[1]>=d:
   f=e[2];s=e[3]
   if f==1 or f==2 and s>=h or f==3 and s<=L:return s
  t=e[4]
 j=gen(B,b)
 if not j:return p-1e5
 if not(j[0][1]|j[0][2]):
  s=ev(B,b)
  if d<1:return s
  if h>-9e4:
   if d<4 and s-70*d>=h:return s
   if d>2 and B[2-2*b] and s>=h and -search(B,not b,d-3,-h,1-h,p+1,n+1)>=h:return h
 k0,k1=K[p]
 j.sort(key=lambda m:(m==t,m==k0,m==k1,m[4]+H.get(m[0],0)%3000),reverse=True)
 u=-1e5;a=L
 for m in j:
  w=make(B,m,b);nn=0 if m[1] else n+1
  try:
   v=-search(B,not b,d-1,-h if a==L else -a-1,-a,p+1,nn)
   if a<v<h:v=-search(B,not b,d-1,-h,-a,p+1,nn)
  except A:unmake(B,m,b,w);raise
  unmake(B,m,b,w)
  if v>u:u=v;bm=m
  if v>a:a=v
  if a>=h:
   if not m[1]:
    if k0!=m:K[p]=(m,k0)
    H[m[0]]=H.get(m[0],0)+d**2
   break
 fl=(u<=L)*3 or(u>=h)*2 or 1
 TT[ix]=(k,d,fl,u,bm)
 return u
def root(B,b,n):
 j=gen(B,b)
 if not j[1:]:return j[0]
 z=sum(map(ct,B))
 N[2]+=1;r=N[4]
 req=(5500+2800*(z<20)+5500*(z<14)+6500*(z<8))*(0.7+0.3*(r>949)+0.15*(r>1149)-0.15*(r>1399))
 N[1]=int(max(800,min(req,1.3*(17500000-N[3])/((24-N[5])*50+25))))
 N[0]=0;u=j[0]
 try:
  for d in range(1,31):
   j.sort(key=lambda m:m!=u)
   bv=-1e5;cb=u
   for m in j:
    w=make(B,m,b);nn=0 if m[1] else n+1
    v=-search(B,not b,d-1,-1e5,-bv,1,nn)
    unmake(B,m,b,w)
    if v>bv:bv=v;cb=m
   u=cb
   if abs(bv)>=99900:break
 except A:pass
 N[3]+=N[0];return u
def parse_pos(s):
 t,e,n=s.split();B=[0]*4
 for i,ch in enumerate(t):
  sq=2*i+(i//4)%2;k='bBwW'.find(ch)
  if k>=0:B[k]|=1<<sq
 return B,e=='b',int(n)
def Q(b,p,d):return json.load(urlopen(b+p,json.dumps(d).encode()))
def main():
 u=os.getenv("MAKEFUN_ENV_URL")
 while True:
  g=Q(u,"/game",{})
  if g["status"][0]=="d":break
  while g["status"][0]=="y":
   B,b,n=parse_pos(g["position"]);L=g["legal_moves"];N[4]=g["opponent_rating"];N[5]=g["game"]
   m="".join(chr(97+(s&7))+str(s//8+1) for s in root(B,b,n)[0])
   if m not in L:m=L[0]
   d={"game":g["game"],"move":m}
   try:g=Q(u,"/move",d)
   except:d["move"]=L[0];g=Q(u,"/move",d)
main()
