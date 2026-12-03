# lantern budget, hashed table
import os,json
from urllib.request import urlopen
FA=0x0101010101010101;FH=0x8080808080808080
PM=[100+r*3+2*(1<f<6)+4*(r<1)+(r==1) for r in range(8) for f in range(8)]
PK=[175+3*(1<(d:=min(r,7-r,f,7-f)))+2*(d>2) for r in range(8) for f in range(8)]
KD=((7,FA),(9,FH),(-7,FH),(-9,FA))
TT=[None]*262144;ct=int.bit_count;bl=int.bit_length
K=[(0,0)]*128;H={};N=[0,0,0,0,1100,1];A=Exception
def cf(p,ek,em,oc,kg,bl,pa,cp,ck,out):
 anyc=0
 for d in (7,9,-7,-9) if kg else (7,9) if bl else (-9,-7):
  df=1-2*(d in(7,-9))
  land=p+2*d
  if ((p&7)+2*df)//8 or land//64:continue
  mb=1<<(p+d)
  if not em&mb or oc>>land&1:continue
  anyc=1;c=mb&ek
  if not kg and land//8==7*bl:
   out.append((pa+(land,),cp|mb,ck|c,1));continue
  cf(land,ek^c,em^mb,oc^(1<<p|1<<land)^mb,kg,bl,pa+(land,),cp|mb,ck|c,out)
 if not anyc and pa[1:]:out.append((pa,cp,ck,0))
def qm(P,ds,cr,nm,res):
 for sh,msk in ds:
  t=((P&~msk)<<sh if sh>0 else (P&~msk)>>-sh)&nm
  while t:
   l=t&-t;sq=bl(l)-1;t^=l
   c=sq//8==cr
   res.append(((sq-sh,sq),0,0,c,75*c))
def gen(B,black):
 M,K,EM,EK=B if black else B[2:]+B[:2]
 occ=M|K|EM|EK;caps=[];m=M|K
 while m:
  l=m&-m;sq=bl(l)-1;m^=l
  cf(sq,EK,EM|EK,occ,(K>>sq)&1,black,(sq,),0,0,caps)
 if caps:
  return [(p,cm,ck,cr,25*(4*ct(cm)+3*ct(ck)+3*cr)) for p,cm,ck,cr in caps]
 res=[];nm=~occ&2**64-1;D=KD[:2] if black else(KD[3],KD[2])
 qm(M,D,7 if black else 0,nm,res)
 if K:qm(K,KD,-1,nm,res)
 return res
def ev(B,black):
 s=n=0
 for x,b in enumerate(B):
  T=(PM,PK)[x&1];w=x>1;q=56*w;g=1-2*w
  while b:
   l=b&-b;n+=1;s+=g*T[(bl(l)-1)^q];b^=l
 s+=s*(24-n)//96
 return s if black else -s
def make(B,mv,black):
 p,ca,ck,cr,_=mv;o=2-2*black;fr,to=p[0],p[-1]
 wk=(B[o+1]>>fr)&1
 B[o+wk]&=~(1<<fr);B[o+(wk or cr)]|=1<<to
 B[2-o]&=~(ca&~ck);B[3-o]&=~ck
 return wk
def unmake(B,mv,black,wk):
 p,ca,ck,cr,_=mv;o=2-2*black;fr,to=p[0],p[-1]
 B[o+(wk or cr)]&=~(1<<to);B[o+wk]|=1<<fr
 B[2-o]|=ca&~ck;B[3-o]|=ck
def search(B,bl,dp,lo,hi,pl,nc):
 N[0]+=1
 if N[0]>=N[1]:raise A()
 if nc>39:return 0
 key=(*B,bl)
 ix=hash(key)&262143
 e=TT[ix];ttm=None
 if e and e[0]==key:
  if e[1]>=dp:
   f=e[2];s=e[3]
   if f==1 or f==2 and s>=hi or f==3 and s<=lo:return s
  ttm=e[4]
 mv=gen(B,bl)
 if not mv:return pl-1e5
 if dp<1 and not(mv[0][1]|mv[0][2]):return ev(B,bl)
 k0,k1=K[pl]
 mv.sort(key=lambda m:(m==ttm,m==k0,m==k1,m[4]+H.get(m[0],0)%3000),reverse=True)
 best=-1e5;a=lo
 for m in mv:
  wk=make(B,m,bl);nn=0 if m[1] else nc+1
  try:
   v=-search(B,not bl,dp-1,-hi if a==lo else -a-1,-a,pl+1,nn)
   if a<v<hi:v=-search(B,not bl,dp-1,-hi,-a,pl+1,nn)
  except A:unmake(B,m,bl,wk);raise
  unmake(B,m,bl,wk)
  if v>best:best=v;bestm=m
  if v>a:a=v
  if a>=hi:
   if not m[1]:
    if k0!=m:K[pl]=(m,k0)
    H[m[0]]=H.get(m[0],0)+dp**2
   break
 fl=(best<=lo)*3 or(best>=hi)*2 or 1
 TT[ix]=(key,dp,fl,best,bestm)
 return best
def root(B,bl,nc):
 mv=gen(B,bl)
 if not mv[1:]:return mv[0]
 n=sum(map(ct,B))
 N[2]+=1;r=N[4]
 req=(6000+3000*(n<20)+6000*(n<14)+7000*(n<8))*(0.7+0.3*(r>949)+0.15*(r>1149)-0.15*(r>1399))
 N[1]=int(max(800,min(req,1.3*(19000000-N[3])/((24-N[5])*50+25))))
 N[0]=0;best=mv[0]
 try:
  for d in range(1,31):
   mv.sort(key=lambda m:m!=best)
   bv=-1e5;cb=best
   for m in mv:
    wk=make(B,m,bl);nn=0 if m[1] else nc+1
    v=-search(B,not bl,d-1,-1e5,-bv,1,nn)
    unmake(B,m,bl,wk)
    if v>bv:bv=v;cb=m
   best=cb
   if abs(bv)>=99900:break
 except A:pass
 N[3]+=N[0];return best
def parse_pos(s):
 t,side,nc=s.split();B=[0]*4
 for i,ch in enumerate(t):
  sq=2*i+(i//4)%2;k='bBwW'.find(ch)
  if k>=0:B[k]|=1<<sq
 return B,side=='b',int(nc)
def Q(b,p,d):return json.load(urlopen(b+p,json.dumps(d).encode()))
def main():
 b=os.getenv("MAKEFUN_ENV_URL")
 while True:
  g=Q(b,"/game",{})
  if g["status"][0]=="d":break
  while g["status"][0]=="y":
   B,bl,nc=parse_pos(g["position"]);L=g["legal_moves"];N[4]=g["opponent_rating"];N[5]=g["game"]
   m="".join(chr(97+(s&7))+str(s//8+1) for s in root(B,bl,nc)[0])
   if m not in L:m=L[0]
   d={"game":g["game"],"move":m}
   try:g=Q(b,"/move",d)
   except:d["move"]=L[0];g=Q(b,"/move",d)
main()
