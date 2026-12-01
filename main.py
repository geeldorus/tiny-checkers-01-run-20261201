# v6: TT18, KH
import os,json
from urllib.request import urlopen
FA=0x0101010101010101;FH=0x8080808080808080
PM=[r*3+2*(1<f<6)+4*(r<1)+(r==1) for r in range(8) for f in range(8)]
PK=[3*(1<r<6 and 1<f<6)+2*(2<r<5 and 2<f<5) for r in range(8) for f in range(8)]
KD=((7,FA),(9,FH),(-7,FH),(-9,FA))
TT=[None]*262144;TTM=262143
K=[0]*256;H={}
N=[0,0]
A=Exception
def cf(p,ek,em,oc,kg,bl,pa,cp,ck,out):
 anyc=False
 for d in (7,9,-7,-9) if kg else (7,9) if bl else (-9,-7):
  df=1-2*(d in(7,-9))
  lf=(p&7)+2*df
  if lf//8:continue
  land=p+2*d
  if land//64:continue
  mb=1<<(p+d)
  if not em&mb or oc>>land&1:continue
  anyc=True;c=mb&ek
  if not kg and land//8==7*bl:
   out.append((pa+(land,),cp|mb,ck|c,True));continue
  cf(land,ek^c,em^mb,oc^(1<<p|1<<land)^mb,kg,bl,pa+(land,),cp|mb,ck|c,out)
 if not anyc and pa[1:]:out.append((pa,cp,ck,False))
def qm(P,ds,cr,nm,res):
 for sh,msk in ds:
  t=((P&~msk)<<sh if sh>0 else (P&~msk)>>-sh)&nm
  while t:
   l=t&-t;sq=l.bit_length()-1;t^=l
   c=sq>=cr if cr>0 else sq<-cr
   res.append(((sq-sh,sq),0,0,c,75*c))
def gen(B,black):
 M,K,EM,EK=B if black else B[2:]+B[:2]
 occ=M|K|EM|EK;caps=[];m=M|K
 while m:
  l=m&-m;sq=l.bit_length()-1;m^=l
  cf(sq,EK,EM|EK,occ,(K>>sq)&1,black,(sq,),0,0,caps)
 if caps:
  return [(p,cm,ck,cr,25*(4*cm.bit_count()+3*ck.bit_count()+3*cr)) for p,cm,ck,cr in caps]
 res=[];nm=~occ&2**64-1
 D=KD[:2] if black else(KD[3],KD[2])
 qm(M,D,56 if black else-8,nm,res)
 qm(K,KD,0,nm,res)
 return res
def ev(B,black):
 s=n=0
 for x,b in enumerate(B):
  V=100+75*(x&1);T=(PM,PK)[x&1];w=x>1;q=56*w;g=1-2*w
  while b:
   l=b&-b;n+=1;s+=g*(V+T[(l.bit_length()-1)^q]);b^=l
 s+=s*(24-n)//96
 return s if black else -s
def make(B,mv,black):
 p,ca,ck,cr,_=mv;o=2*(not black);fr,to=p[0],p[-1]
 wk=(B[o+1]>>fr)&1
 B[o+1 if wk else o]&=~(1<<fr);B[o+1 if wk or cr else o]|=1<<to
 B[2-o]&=~(ca&~ck);B[3-o]&=~ck
 return wk
def unmake(B,mv,black,wk):
 p,ca,ck,cr,_=mv;o=2*(not black);fr,to=p[0],p[-1]
 B[o+1 if wk or cr else o]&=~(1<<to);B[o+1 if wk else o]|=1<<fr
 B[2-o]|=ca&~ck;B[3-o]|=ck
def search(B,black,depth,alpha,beta,ply,nc):
 N[0]+=1
 if N[0]>=N[1]:raise A()
 if nc>=40:return 0
 key=(*B,black)
 ix=(B[0]^B[1]*2^B[2]*4^B[3]*8^black)&TTM
 e=TT[ix];ttm=None
 if e and e[0]==key:
  if e[1]>=depth:
   f=e[2];s=e[3]
   if f==1 or f==2 and s>=beta or f==3 and s<=alpha:return s
  ttm=e[4]
 mv=gen(B,black)
 if not mv:return ply-1e5
 if depth<=0 and not(mv[0][1]|mv[0][2]):return ev(B,black)
 j=ply*2;k0=K[j];k1=K[j+1]
 mv.sort(key=lambda m:(m==ttm,m==k0,m==k1,m[4]+min(H.get(m[0],0),3000)),reverse=True)
 best=-1e5;a=alpha
 for m in mv:
  wk=make(B,m,black);nn=0 if m[1] else nc+1
  try:v=-search(B,not black,depth-1,-beta,-a,ply+1,nn)
  except A:unmake(B,m,black,wk);raise
  unmake(B,m,black,wk)
  if v>best:best=v;bestm=m
  if v>a:a=v
  if a>=beta:
   if not m[1]:
    if K[j]!=m:K[j+1]=K[j];K[j]=m
    H[m[0]]=H.get(m[0],0)+depth**2
   break
 fl=(best<=alpha)*3 or(best>=beta)*2 or 1
 TT[ix]=(key,depth,fl,best,bestm)
 return best
def root(B,black,nc):
 mv=gen(B,black)
 if len(mv)==1:return mv[0]
 n=sum(map(int.bit_count,B))
 N[1]=6000+3000*(n<20)+6000*(n<14)+7000*(n<8)
 N[0]=0;best=mv[0]
 try:
  for d in range(1,31):
   mv.insert(0,mv.pop(mv.index(best)))
   bs=al=-1e5;cb=best
   for m in mv:
    wk=make(B,m,black);nn=0 if m[1] else nc+1
    v=-search(B,not black,d-1,-1e5,-al,1,nn)
    unmake(B,m,black,wk)
    if v>bs:bs=v;cb=m
    if v>al:al=v
   best=cb
   if abs(bs)>=99900:break
 except A:pass
 return best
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
   B,bl,nc=parse_pos(g["position"]);L=g["legal_moves"]
   m="".join(chr(97+(s&7))+str(s//8+1) for s in root(B,bl,nc)[0])
   if m not in L:m=L[0]
   d={"game":g["game"],"move":m}
   try:g=Q(b,"/move",d)
   except:d["move"]=L[0];g=Q(b,"/move",d)
main()
