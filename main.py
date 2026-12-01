import os,json
from urllib.request import urlopen
FA=0x0101010101010101;FH=0x8080808080808080;FU=(1<<64)-1
R=[4,4,6,9,12,15,18,21]
PM=[R[r]+(2 if 2<=f<=5 else 0) for r in range(8) for f in range(8)]
MAN=100;KING=175;MATE=100000
TT=[None]*(1<<17);TTM=(1<<17)-1
NOD=[0];BUD=[15000]
class A(Exception):pass
def cf(p,ek,em,oc,kg,bl,pa,cp,ck,out):
 anyc=False
 for d in (7,9,-7,-9) if kg else (7,9) if bl else (-9,-7):
  df=1 if d%4==1 else -1
  lf=(p&7)+2*df
  if lf<0 or lf>7:continue
  land=p+2*d
  if land<0 or land>63:continue
  mb=1<<(p+d)
  if not em&mb:continue
  if oc&(1<<land):continue
  anyc=True;c=mb if ek&mb else 0
  if not kg and (land>=56 if bl else land<8):
   out.append((tuple(pa+[land]),cp|mb,ck|c,True));continue
  cf(land,ek^c,em^mb,oc^(1<<p)^(1<<land)^mb,kg,bl,pa+[land],cp|mb,ck|c,out)
 if not anyc and len(pa)>1:out.append((tuple(pa),cp,ck,False))
def qm(P,ds,cr,nm,res):
 for sh,msk in ds:
  t=((P&~msk)<<sh if sh>0 else (P&~msk)>>-sh)&nm
  while t:
   l=t&-t;sq=l.bit_length()-1;t^=l
   c=cr(sq) if cr else False
   res.append((((sq-sh),sq),0,0,c,75 if c else 0))
def gen(B,black):
 o=0 if black else 2;M,K,EM,EK=B[o],B[o+1],B[2-o],B[3-o]
 E=EM|EK;occ=B[0]|B[1]|B[2]|B[3];caps=[];m=M|K
 while m:
  l=m&-m;sq=l.bit_length()-1;m^=l
  cf(sq,EK,E,occ,(K>>sq)&1,black,[sq],0,0,caps)
 if caps:
  return [(p,cm,ck,cr,cm.bit_count()*100+ck.bit_count()*75+(75 if cr else 0)) for p,cm,ck,cr in caps]
 res=[];nm=~occ&FU
 if black:
  qm(M,((7,FA),(9,FH)),lambda s:s>=56,nm,res)
  qm(K,((7,FA),(9,FH),(-7,FH),(-9,FA)),None,nm,res)
 else:
  qm(M,((-9,FA),(-7,FH)),lambda s:s<8,nm,res)
  qm(K,((-9,FA),(-7,FH),(7,FA),(9,FH)),None,nm,res)
 return res
def ev(B,black):
 s=0
 for b,V in ((B[0],MAN),(B[1],KING)):
  while b:
   l=b&-b;s+=V+PM[l.bit_length()-1];b^=l
 for b,V in ((B[2],MAN),(B[3],KING)):
  while b:
   l=b&-b;s-=V+PM[(l.bit_length()-1)^56];b^=l
 return s if black else -s
def make(B,mv,black):
 p,ca,ck,cr,_=mv;o=0 if black else 2;fr,to=p[0],p[-1]
 wk=(B[o+1]>>fr)&1
 if wk:B[o+1]&=~(1<<fr);B[o+1]|=1<<to
 elif cr:B[o]&=~(1<<fr);B[o+1]|=1<<to
 else:B[o]&=~(1<<fr);B[o]|=1<<to
 B[2-o]&=~(ca&~ck);B[3-o]&=~ck
def unmake(B,mv,black):
 p,ca,ck,cr,_=mv;o=0 if black else 2;fr,to=p[0],p[-1]
 make(B,((to,fr),0,0,False,0),black)
 if cr:B[o+1]&=~(1<<fr);B[o]|=1<<fr
 B[2-o]|=ca&~ck;B[3-o]|=ck
def search(B,black,depth,alpha,beta,ply,nc):
 NOD[0]+=1
 if NOD[0]>=BUD[0]:raise A()
 if nc>=40:return 0
 key=(B[0],B[1],B[2],B[3],black)
 ix=(B[0]^(B[1]<<1)^(B[2]<<2)^(B[3]<<3)^black)&TTM
 ent=TT[ix];ttm=ent[1] if ent and ent[0]==key else None
 mv=gen(B,black)
 if not mv:return -MATE+ply
 if depth<=0 and not mv[0][1]:return ev(B,black)
 mv.sort(key=lambda m:m[4]+(10000 if m==ttm else 0),reverse=True)
 best=-10**9;bestm=None;a=alpha
 for m in mv:
  make(B,m,black);nn=0 if m[1] else nc+1
  try:v=-search(B,not black,depth-1,-beta,-a,ply+1,nn)
  except A:unmake(B,m,black);raise
  unmake(B,m,black)
  if v>best:best=v;bestm=m
  if v>a:a=v
  if a>=beta:break
 TT[ix]=(key,bestm)
 return best
def root(B,black,nc):
 mv=gen(B,black)
 if len(mv)==1:return mv[0]
 NOD[0]=0;best=mv[0]
 try:
  for d in range(1,31):
   bs=-10**9;al=-10**9;cb=best
   for m in mv:
    make(B,m,black);nn=0 if m[1] else nc+1
    v=-search(B,not black,d-1,-10**9,-al,1,nn)
    unmake(B,m,black)
    if v>bs:bs=v;cb=m
    if v>al:al=v
   best=cb
   if bs>=MATE-100 or bs<=-MATE+100:break
 except A:pass
 return best
def parse_pos(s):
 t,side,nc=s.split();B=[0,0,0,0]
 for i,ch in enumerate(t):
  r=i//4;f=(i%4)*2+(r%2);sq=r*8+f;k='bBwW'.find(ch)
  if k>=0:B[k]|=1<<sq
 return B,side=='b',int(nc)
FL="abcdefgh"
def post(b,p,d):return json.load(urlopen(b+p,json.dumps(d).encode()))
def main():
 b=os.environ["MAKEFUN_ENV_URL"]
 while True:
  g=post(b,"/game",{})
  if g["status"][0]=="d":break
  while g["status"][0]=="y":
   B,bl,nc=parse_pos(g["position"]);L=g["legal_moves"]
   m="".join(FL[s&7]+str((s>>3)+1) for s in root(B,bl,nc)[0])
   if m not in L:m=L[0]
   try:g=post(b,"/move",{"game":g["game"],"move":m})
   except:g=post(b,"/move",{"game":g["game"],"move":L[0]})
main()
