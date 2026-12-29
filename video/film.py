import cairo, math, sys, subprocess, os, random
W,H,FPS=1920,1080,30
BG=(0.984,0.965,0.925);INK=(0.13,0.18,0.25);SOFT=(0.45,0.49,0.55);EMPTY=(0.91,0.88,0.82);WHITE=(1,1,1);HOT=(0.91,0.33,0.23);GOLD=(0.95,0.67,0.14)
PAL=[(0.91,0.36,0.29),(0.13,0.55,0.75),(0.18,0.62,0.45),(0.93,0.63,0.17),(0.55,0.36,0.70),(0.90,0.45,0.62),(0.25,0.68,0.70),(0.55,0.60,0.24),(0.45,0.45,0.82),(0.72,0.45,0.28),(0.35,0.42,0.50)]
F=[0,1]
while len(F)<30:F.append(F[-1]+F[-2])
clamp=lambda x,a=0,b=1:max(a,min(b,x))
def seg(t,a,b): return clamp((t-a)/(b-a))
def io(x): x=clamp(x);return x*x*(3-2*x)
def out(x): x=clamp(x);return 1-(1-x)**3
def back(x): x=clamp(x);c=1.55;return 1+(c+1)*(x-1)**3+c*(x-1)**2
lerp=lambda a,b,x:a+(b-a)*x
mix=lambda a,b,x:tuple(lerp(p,q,x) for p,q in zip(a,b))
def text(c,s,x,y,size,col=INK,al=1,font='Lato Black',align='c'):
    if al<=0 or size<=0.5:return 0
    c.select_font_face(font,cairo.FONT_SLANT_NORMAL,cairo.FONT_WEIGHT_NORMAL);c.set_font_size(size)
    e=c.text_extents(s);w=e.x_advance;x0=x-(w/2 if align=='c' else w if align=='r' else 0);c.move_to(x0,y);c.set_source_rgba(*col,al);c.show_text(s);return w
def tw(c,s,size,font='Lato Black'):
    c.select_font_face(font,cairo.FONT_SLANT_NORMAL,cairo.FONT_WEIGHT_NORMAL);c.set_font_size(size);return c.text_extents(s).x_advance
def rr(c,x,y,w,h,r):
    c.new_sub_path()
    for a,b,k in ((x+w-r,y+r,-1),(x+w-r,y+h-r,0),(x+r,y+h-r,1),(x+r,y+r,2)): c.arc(a,b,r,k*math.pi/2,(k+1)*math.pi/2)
    c.close_path()
def seat(c,x,y,s,al=1,col=EMPTY):
    rr(c,x-s/2,y-s/2,s,s,s*.18);c.set_source_rgba(*col,al);c.fill()
def tile(c,x,y,s,lab,col,al=1,sc=1,lift=0,rot=0):
    if al<=0 or sc<=0:return
    q=s*.86*sc
    rr(c,x-q/2+lift*.10,y-q/2+6+lift*.45,q,q,q*.18);c.set_source_rgba(0.2,0.15,0.05,.16*al);c.fill()
    c.save();c.translate(x,y-lift);c.rotate(rot);k=1+lift/420;c.scale(k,k)
    rr(c,-q/2,-q/2,q,q,q*.18);c.set_source_rgba(*col,al);c.fill()
    rr(c,-q/2,-q/2,q,q*.5,q*.18);c.set_source_rgba(1,1,1,.10*al);c.fill()
    if lab!='':text(c,str(lab),0,q*.155,q*.44,WHITE,al)
    c.restore()
def arrow(c,x1,y1,x2,y2,col,p=1,w=9,al=1):
    p=clamp(p)
    if p<=0:return
    X,Y=lerp(x1,x2,p),lerp(y1,y2,p);a=math.atan2(y2-y1,x2-x1);c.set_line_cap(cairo.LINE_CAP_ROUND);c.set_line_width(w);c.set_source_rgba(*col,al)
    c.move_to(x1,y1);c.line_to(X-math.cos(a)*w*1.6,Y-math.sin(a)*w*1.6);c.stroke()
    c.move_to(X,Y)
    for d in(2.6,-2.6):c.line_to(X+math.cos(a+d)*w*3,Y+math.sin(a+d)*w*3)
    c.close_path();c.fill()
def pill(c,s,x,y,size,col,al=1,sc=1,fg=WHITE):
    if al<=0 or sc<=0:return
    w=tw(c,s,size)+size*1.1;h=size*1.6;c.save();c.translate(x,y);c.scale(sc,sc);rr(c,-w/2,-h/2,w,h,h/2);c.set_source_rgba(*col,al);c.fill();text(c,s,0,size*.35,size,fg,al);c.restore()
def caption(c,t,caps):
    for a,b,s in caps:
        if a-.05<=t<=b:
            al=min(io(seg(t,a,a+.35)),1-io(seg(t,b-.3,b)));L=s.split('|');y=985-(len(L)-1)*34
            for i,l in enumerate(L): text(c,l,W/2,y+i*66+(1-out(seg(t,a,a+.45)))*14,50,INK,al,'Lato Heavy')
def chapter(c,t,s,n=None):
    al=io(seg(t,0,.5));text(c,s,W/2,104,58,INK,al)
class Grid:
    def __init__(g,N,M,s,cx,cy): g.N,g.M,g.s,g.cx,g.cy=N,M,s,cx,cy
    def p(g,r,c): return g.cx+(c-(g.M-1)/2)*g.s, g.cy+(r-(g.N-1)/2)*g.s
def chains(N,M):
    L=[]
    for r in range(N):
        for c in range(M):
            if r==0 or c<2:
                k=[]
                a,b=r,c
                while a<N and b<M:k.append((a,b));a+=1;b+=2
                L.append(k)
    return L
def colmap(N,M):
    m={}
    for i,k in enumerate(chains(N,M)):
        for q in k:m[q]=PAL[i%len(PAL)]
    return m
def randperm(N,M,rnd):
    m={}
    for k in chains(N,M):
        i=0
        while i<len(k):
            if i+1<len(k) and rnd.random()<.62:m[k[i]]=k[i+1];m[k[i+1]]=k[i];i+=2
            else:m[k[i]]=k[i];i+=1
    return m
def hop(c,A,B,p,s,lab,col,h=None,al=1):
    q=io(p);d=math.dist(A,B);L=(h if h is not None else min(120,d*.35))*4*q*(1-q)*(d>1)
    tile(c,lerp(A[0],B[0],q),lerp(A[1],B[1],q),s,lab,col,al,lift=L,rot=.10*math.sin(q*math.pi)*(d>1)*(1 if B[0]>A[0] else -1))
SND=[] # (scene, time, kind)
# ------------------------------------------------------------------ scenes
def s1(c,t):
    g=Grid(3,7,150,W/2,590);cm=colmap(3,7);rnd=random.Random(4);perms=[randperm(3,7,rnd) for _ in range(3)]
    order=sorted(cm,key=lambda q:q[0]+q[1]);pos={q:q for q in cm}
    for r,b in cm: seat(c,*g.p(r,b),138,io(seg(t,.1,.6)))
    st=[3.6,5.2,6.8];state={q:q for q in cm};mv=None
    for i,a in enumerate(st):
        if t>=a+1.0: state={q:perms[i][state[q]] for q in state}
        elif t>=a: mv=(perms[i],seg(t,a,a+1.0))
    items=[]
    for i,q in enumerate(order):
        lab=q[0]*7+q[1]+1;d=.5+i*.07;k=back(seg(t,d,d+.55));A=g.p(*state[q]);col=mix(PAL[1],cm[q],io(seg(t,2.6,3.4)))
        if mv and mv[0][state[q]]!=state[q]: items.append((1,A,g.p(*mv[0][state[q]]),mv[1],lab,col))
        else: items.append((0,A,A,0,lab,col) if k>=1 else (0,(A[0],A[1]-(1-k)*260),A,0,lab,col))
        items[-1]+=(io(seg(t,d,d+.2)),)
    for z,A,B,p,lab,col,al in sorted(items,key=lambda x:x[0]): hop(c,A,B,p,150,lab,col,46,al)
    text(c,'The Jumping Tiles',W/2,200,118,INK,io(seg(t,.2,.9)))
    text(c,'and the secret number hiding inside them',W/2,278,46,SOFT,io(seg(t,1.3,2)),'Lato Heavy')
def s2(c,t):
    chapter(c,t,'The rules');g=Grid(4,7,148,W/2,520);cm=colmap(4,7);foc=(1,1);to=(2,3);nx=(3,5);lab=lambda q:q[0]*7+q[1]+1
    dim=io(seg(t,4.6,5.4))*(1-io(seg(t,23.2,24)))
    swap=seg(t,14.2,15.6);bk=seg(t,19.6,21.0);allp=randperm(4,7,random.Random(11));al=seg(t,25.4,26.8);al2=seg(t,28.2,29.6)
    p2=randperm(4,7,random.Random(23))
    for q in cm: seat(c,*g.p(*q),134,1)
    tiles=[]
    for q in cm:
        col=PAL[1];hl=q in(foc,to)
        if t>=23.2: col=mix(PAL[1],cm[q],io(seg(t,23.2,24)))
        a=1 if hl else lerp(1,.25,dim);A=g.p(*q);B=A;p=0
        if q==foc: col=mix(col,HOT,dim)
        if q==to: col=mix(col,GOLD,dim*io(seg(t,12.6,13.2)))
        if hl:
            o=to if q==foc else foc
            if t<19.6: A,B,p=g.p(*q),g.p(*o),swap
            elif t<25.4: A,B,p=g.p(*o),g.p(*q),bk
        if t>=25.4:
            if t<28.2: A,B,p=g.p(*q),g.p(*allp[q]),al
            else: A,B,p=g.p(*allp[q]),g.p(*p2[allp[q]]),al2
        w=math.sin((t-6)*14)*7*(1-seg(t,6,7.6)) if q==foc and 6<t<7.6 else 0
        tiles.append((abs(A[0]-B[0])>1 and 0<p<1,(A[0]+w,A[1]),B,p,lab(q),col,a*io(seg(t,0,.6))))
    for z,A,B,p,l,col,a in sorted(tiles,key=lambda x:x[0]): hop(c,A,B,p,148,l,col,46 if t>25.4 else None,a)
    if 9<t<14.4:
        x,y=g.p(*foc);x2,y2=g.p(2,1);x3,y3=g.p(*to);a=1-io(seg(t,13.9,14.3))
        arrow(c,x,y+20,x2,y2,HOT,io(seg(t,9.2,9.9)),12,a);arrow(c,x2+6,y2,x3-20,y3,HOT,io(seg(t,10.1,11.2)),12,a)
        pill(c,'1 down',x2-150,(y+y2)/2+10,34,HOT,a,back(seg(t,9.4,9.9)));pill(c,'2 right',(x2+x3)/2,y2+78,34,HOT,a,back(seg(t,10.6,11.1)))
    caption(c,t,[(.4,4.4,'Every tile has a number, and every tile has a seat.'),(4.8,8.6,'Each tile may stay where it is…'),(9,13.8,'…or jump 1 down and 2 right.'),(14.1,18.8,'If someone sits there already, that tile must jump back.|So they swap places.'),(19.2,23,'The same jump backwards is allowed too: 1 up, 2 left.'),(23.6,30.6,'Everyone moves at once, and afterwards|every seat must hold exactly one tile.')])
def s3(c,t):
    chapter(c,t,'The mystery');M=4+sum(io(seg(t,a,a+.8)) for a in(5.2,8.0,10.8));vals=[16,48,144,432];st=[5.2,8.0,10.8];s=112;base=560;x0=W/2-(M-1)*s/2
    fade=1-io(seg(t,14.6,15.3))
    for r in range(3):
        for b in range(7):
            k=back(seg(t,st[b-4]+.1+r*.12,st[b-4]+.65+r*.12)) if b>3 else 1
            if k>0: tile(c,x0+b*s,300+r*s+(1-min(k,1))*-160,s,r*7+b+1,PAL[1] if b<4 else PAL[2],fade*(io(seg(t,0,.5))),k)
    for i,v in enumerate(vals):
        a=1.4 if i==0 else st[i-1]+1.2;x=W/2+(i-1.5)*330;k=back(seg(t,a,a+.5))
        if k>0: text(c,str(v),x,750,104*max(k,0),INK,fade)
        if i: 
            k=back(seg(t,a-.3,a+.2));pill(c,'×3',x-165,716,38,HOT,fade,k)
    text(c,'different results',W/2,822,38,SOFT,fade*io(seg(t,1.8,2.4)),'Lato Heavy')
    if t>15:
        rows=[(3,3),(4,5),(5,8),(6,13),(7,21)]
        for i,(n,m) in enumerate(rows):
            a=15.4+i*.75;k=back(seg(t,a,a+.55));x=W/2+(i-2)*310;kk=io(seg(t,20.4,21.2))
            if k<=0: continue
            q=32
            for r in range(n):
                for b in range(3): tile(c,x+(b-1)*q,520-(n-1)*q+r*q,q,'',PAL[i],1,k)
            text(c,f'{n} rows',x,590,36,SOFT,min(1,k),'Lato Heavy');text(c,f'×{m}',x,712+math.sin((t-20.4)*6-i*.7)*10*kk*(1-seg(t,22.4,23.4)),(92+14*kk)*max(k,.01),mix(INK,HOT,kk))
    caption(c,t,[(.6,4.8,'With 3 rows and 4 columns there are 16 possible results.'),(5.2,9.6,'Add a column. The answer gets multiplied by 3.'),(10.0,14.6,'Again. And again. Always by 3.'),(15.4,20.0,'Taller grids have their own magic multiplier.'),(20.4,25.4,'3, 5, 8, 13, 21… Fibonacci numbers!|But why?')])
def s4(c,t):
    chapter(c,t,'Big idea 1: follow one tile');N,M=3,7;g=Grid(N,M,146,W/2,500);cm=colmap(N,M);CH=chains(N,M);lab=lambda q:q[0]*7+q[1]+1
    order=sorted(range(len(CH)),key=lambda i:(-len(CH[i]),i));tgt={}
    colw=[3,3,2,2,2,1,1,1,1]
    slots=[];y0=300
    # layout: two blocks of rows
    for j,i in enumerate(order):
        bx=430+(j%3)*530;by=310+(j//3)*165
        for a,q in enumerate(CH[i]): tgt[q]=(bx+a*140-(len(CH[i])-1)*70+0,by)
    fly=lambda k:io(seg(t,14.2+k*.16,15.8+k*.16));path=[(0,1),(1,3),(2,5)]
    tr=seg(t,3.2,4.2)+seg(t,4.6,5.6);col_on=io(seg(t,9.0,10.0));f0=io(seg(t,14.0,15.2))
    for q in cm: seat(c,*g.p(*q),134,1-f0)
    if t<14:
        al=io(seg(t,2.6,3.2))*(1-io(seg(t,8.6,9.4)))
        c.set_line_width(16);c.set_line_cap(cairo.LINE_CAP_ROUND);c.set_source_rgba(*HOT,.45*al);X,Y=g.p(*path[0]);c.move_to(X,Y);u=clamp(tr/2);X2,Y2=g.p(*path[2]);c.line_to(lerp(X,X2,u),lerp(Y,Y2,u));c.stroke()
    for j,i in enumerate(order):
        k=CH[i];f=fly(j)
        if len(k)>1 and (col_on>0):
            c.set_line_width(20);c.set_source_rgba(*PAL[i%len(PAL)],.32*col_on);pts=[(lerp(g.p(*q)[0],tgt[q][0],f),lerp(g.p(*q)[1],tgt[q][1],f)) for q in k];c.move_to(*pts[0])
            for p in pts[1:]:c.line_to(*p)
            c.stroke()
    for j,i in enumerate(order):
        f=fly(j)
        for q in CH[i]:
            A=g.p(*q);X,Y=lerp(A[0],tgt[q][0],f),lerp(A[1],tgt[q][1],f);d=io(seg(t,1.6,2.4))*(1-col_on);inp=q in path
            if q==(0,1) and t<8.8: continue
            tile(c,X,Y,146,lab(q),mix(mix(PAL[1],PAL[10],d*.6),PAL[i%len(PAL)],col_on),lerp(1,.35,d),1,lift=50*4*f*(1-f))
    if t<8.8:
        n=min(int(tr),1);p=tr-n if tr<2 else 1;bk=seg(t,6.6,8.0)
        if t<6.6:hop(c,g.p(*path[n]),g.p(*path[n+1]),p,146,lab((0,1)),HOT)
        else:hop(c,g.p(*path[2]),g.p(*path[0]),bk,146,lab((0,1)),HOT,140)
    caption(c,t,[(.5,4.4,'Follow tile 2 as it jumps again and again.'),(4.8,8.8,'It can only slide along one diagonal line. It can never leave.'),(9.2,13.8,'Every seat is on exactly one of these lines.'),(14.2,19.6,'So pull the lines apart…|The big puzzle is just many small puzzles!')])
def s5(c,t):
    chapter(c,t,'Big idea 2: solve one line');s=150;y=430
    X=lambda i,n,cx=W/2:cx+(i-(n-1)/2)*s
    if t<21.5:
        fo=1-io(seg(t,20.8,21.4));n=5;a=io(seg(t,0,.6))*fo
        for i in range(n): seat(c,X(i,n),y,136,a)
        A=io(seg(t,5.4,6.0))*(1-io(seg(t,11.0,11.6)));B=io(seg(t,11.8,12.4))
        sw=seg(t,13.8,15.0)
        for i in range(n):
            col=mix(PAL[4],HOT,max(A,B) if i==n-1 else 0);col=mix(col,GOLD,io(seg(t,14.6,15.2)) if i==n-2 else 0)
            w=math.sin((t-6.2)*14)*6*(1-seg(t,6.2,7.6)) if i==4 and 6.2<t<7.6 else 0
            if i>=3: hop(c,(X(i,n)+w,y),(X(7-i,n),y),sw,s,i+1,col,(-90 if i==3 else 110),a)
            else: tile(c,X(i,n),y,s,i+1,col,a)
        def brace(i0,i1,txt,al,col):
            if al<=0:return
            x1,x2=X(i0,n)-62,X(i1,n)+62;yy=y+120;c.set_line_width(8);c.set_line_cap(cairo.LINE_CAP_ROUND);c.set_source_rgba(*col,al);c.move_to(x1,yy-22);c.line_to(x1,yy);c.line_to(x2,yy);c.line_to(x2,yy-22);c.stroke();text(c,txt,(x1+x2)/2,yy+62,42,col,al,'Lato Heavy')
        brace(0,3,'the same puzzle with 4 tiles',io(seg(t,7.8,8.5))*(1-io(seg(t,11.0,11.6))),PAL[4]);brace(4,4,'stays',io(seg(t,6.4,7))*(1-io(seg(t,11,11.6))),HOT)
        brace(3,4,'swap',io(seg(t,15.0,15.6))*fo,HOT);brace(0,2,'the same puzzle with 3 tiles',io(seg(t,16.4,17.1))*fo,PAL[4])
    else:
        # table of ways with adding arcs
        u=t-21.5;vals=[1,2,3,5,8,13];sz=250
        for i,v in enumerate(vals):
            a=.3+i*.35 if i<2 else 2.6+(i-2)*2.3;x=W/2+(i-2.5)*sz;k=back(seg(u,a+(.9 if i>1 else 0),a+(1.4 if i>1 else .5)))
            L=i+1;al=min(1,max(k,0))
            for q in range(L): 
                if k>0: tile(c,x+(q-(L-1)/2)*34,650,36,'',PAL[4],al,k)
            if k>0: 
                rr(c,x-88,420,176,150,26);c.set_source_rgba(*mix(WHITE,GOLD,.35 if i>1 else .1),al);c.fill();text(c,str(v),x,528,96*max(k,.01),INK,al)
            if i>1:
                p=io(seg(u,a,a+.9));h=1-io(seg(u,a+1.7,a+2.2))
                for z,off in((i-2,150),(i-1,80)):
                    x0=W/2+(z-2.5)*sz;c.set_line_width(9);c.set_source_rgba(*HOT,h*(1 if p>0 else 0));n=26;c.new_path()
                    for q in range(int(n*p)+1):
                        w=q/n;c.line_to(lerp(x0,x,w),405-off*4*w*(1-w))
                    c.stroke()
                if p>0:text(c,f'{vals[i-2]} + {vals[i-1]}',x,614,38,HOT,p,'Lato Black') if p>.7 else None
        text(c,'ways',150,512,40,SOFT,io(seg(u,.2,.8)),'Lato Heavy');text(c,'tiles',150,662,40,SOFT,io(seg(u,.2,.8)),'Lato Heavy')
    caption(c,t,[(.6,5.0,'On one line, a tile can stay or move to the seat next door.'),(5.4,8.2,'Look only at the last tile. It might stay…'),(8.4,11.4,'…then the other 4 tiles play the same game.'),(11.9,16.0,'Or it moves. Then its neighbour must fill the last seat,|so the last two swap.'),(16.4,21.2,'…and the other 3 tiles play the same game.'),(21.9,27.2,'So each answer is the previous two added together.'),(27.6,35.4,'That is exactly how Fibonacci numbers are made.')])
def linesgrid(N,M): return sorted(chains(N,M),key=lambda k:(-len(k),k[0]))
def s6(c,t):
    chapter(c,t,'Big idea 3: multiply');N,M=3,5;L=linesgrid(N,M);g=Grid(N,M,130,430,430);cm=colmap(N,M);lab=lambda q:q[0]*5+q[1]+1;CH=chains(N,M)
    for q in cm: seat(c,*g.p(*q),118,io(seg(t,0,.5)))
    prod=1
    for j,k in enumerate(L):
        f=io(seg(t,3+j*.42,4.1+j*.42));x0=1000+(j%2)*470;y=235+(j//2)*128;i=CH.index(k)
        for a,q in enumerate(k):
            A=g.p(*q);X,Y=lerp(A[0],x0+a*104,f),lerp(A[1],y,f);tile(c,X,Y,lerp(130,104,f),lab(q),PAL[i%len(PAL)],io(seg(t,.2,.8)),lift=60*4*f*(1-f))
        v=F[len(k)+1];b=back(seg(t,7.8+j*.3,8.2+j*.3))
        if b>0: pill(c,str(v),x0+len(k)*104+4,y,38,INK if v>1 else SOFT,1,b);
        if t>12+j*.42: prod*=v
    if t>11.6:
        b=back(seg(t,11.6,12.1));pop=1+.18*math.exp(-6*((t-12)%.42)) if 12<t<12+9*.42 else 1
        text(c,str(prod),430,800,150*max(b,.01)*pop,HOT);text(c,'results in total',430,862,38,SOFT,b,'Lato Heavy')
    if t>16.6: pill(c,'3×2×2×2×2×1×1×1×1 = 48',1190,850,44,PAL[2],1,back(seg(t,16.6,17.1)))
    caption(c,t,[(.5,7.2,'Take 3 rows and 5 columns, and pull it into lines.'),(7.6,11.4,'Write how many ways each line has: 1, 2 or 3.'),(11.8,16.2,'Lines never disturb each other, so we multiply.'),(16.6,20.6,'48. Exactly what the grid gave us!')])
def frac(c,x,y,a,b,size,al=1,sa=0,sb=0,k=1):
    if k<=0:return
    text(c,str(a),x,y-size*.28,size*k,mix(INK,(.75,.73,.70),sa),al);text(c,str(b),x,y+size*.98,size*k,mix(INK,(.75,.73,.70),sb),al)
    c.set_line_width(7);c.set_source_rgba(*INK,al);c.move_to(x-size*.48*k,y);c.line_to(x+size*.48*k,y);c.stroke()
    for s,yy in((sa,y-size*.62),(sb,y+size*.64)):
        if s>0:c.set_line_width(9);c.set_source_rgba(*HOT,al);c.move_to(x-size*.5,yy+size*.32);c.line_to(lerp(x-size*.5,x+size*.5,s),lerp(yy+size*.32,yy-size*.32,s));c.stroke()
def s7(c,t):
    chapter(c,t,'The grand finale: add one column');N,M=3,5;s=122;lab=lambda q:q[0]*6+q[1]+1
    if t<24.6:
        fo=1-io(seg(t,24,24.6));g=Grid(N,6,s,480,430);cm=colmap(N,M);CH=chains(N,M);new=[(0,5),(1,5),(2,5)];ends=[None,[(0,3)],[(0,1),(1,3)]]
        on=io(seg(t,5.2,6))
        for q in cm: 
            hl=q in((0,3),(0,1),(1,3));tile(c,*g.p(*q),s,'',mix(cm[q],(.80,.78,.74),on*(0 if hl else .85)),fo*io(seg(t,0,.5)))
        ncol=[PAL[8],None,None];ncol[1]=cm[(0,3)];ncol[2]=cm[(0,1)]
        for i,q in enumerate(new):
            k=out(seg(t,1.4+i*.25,2.3+i*.25));X,Y=g.p(*q)
            if k>0: tile(c,X+(1-k)*500,Y,s,'',INK if t<5.2 else mix(INK,ncol[i],on),fo*k)
        for i,pre in enumerate(ends):
            a=6.4+i*4.4;p=io(seg(t,a,a+.9));y=300+i*175
            if p<=0: continue
            chain=(pre or [])+[new[i]];x0=1010
            for j,q in enumerate(chain):
                A=g.p(*q);isnew=j==len(chain)-1;f=io(seg(t,a+(.7 if isnew else 0),a+(1.6 if isnew else .9)))
                if f>0: tile(c,lerp(A[0],x0+j*104,f),lerp(A[1],y,f),104,'',ncol[i],fo,lift=70*4*f*(1-f))
                if isnew and f>=1:
                    c.set_line_width(6);c.set_source_rgba(*HOT,fo*(1-seg(t,a+2.6,a+3.2)));rr(c,x0+j*104-52,y-52,104,104,20);c.stroke()
            w0,w1=F[len(chain)],F[len(chain)+1];b=io(seg(t,a+1.9,a+2.4));text(c,f'{w0} way{"s" if w0>1 else ""}  →  {w1} way{"s" if w1>1 else ""}',1495,y+14,40,INK,b*fo,'Lato Heavy')
            pill(c,f'× {w1}/{w0}',1770,y,42,HOT,fo,back(seg(t,a+2.5,a+3)))
    elif t<37:
        u=t-24.6;fo=1-io(seg(t,36.4,37));fr=[(1,1),(2,1),(3,2)]
        for i,(a,b) in enumerate(fr):
            x=W/2+(i-1)*330-160;k=back(seg(u,.2+i*.3,.7+i*.3));sa=io(seg(u,3.2+i*1.2,3.8+i*1.2)) if i<2 else 0;sb=io(seg(u,3.2+(i-1)*1.2,3.8+(i-1)*1.2)) if i>0 else 0
            frac(c,x,400,a,b,120,fo,sa,sb,k)
            if i: text(c,'×',x-165,425,80,SOFT,fo*min(1,k))
        k=back(seg(u,5.8,6.4));text(c,'=',W/2+410,430,96,SOFT,fo*min(1,max(k,0)));text(c,'3',W/2+560,460,190*max(k,.01),HOT,fo)
        k=back(seg(u,7.6,8.1));pill(c,'48 × 3 = 144',W/2,720,64,PAL[2],fo,k)
    else:
        u=t-37;fr=[(1,1),(2,1),(3,2),(5,3),(8,5),(13,8)]
        for i,(a,b) in enumerate(fr):
            x=W/2+(i-3.35)*222;k=back(seg(u,.2+i*.18,.7+i*.18));sa=io(seg(u,3+i*.6,3.5+i*.6)) if i<5 else 0;sb=io(seg(u,3+(i-1)*.6,3.5+(i-1)*.6)) if i>0 else 0
            frac(c,x,430,a,b,104,1,sa,sb,k)
            if i:text(c,'×',x-111,452,60,SOFT,min(1,max(k,0)))
        k=back(seg(u,6.6,7.2));text(c,'=',W/2+520,452,80,SOFT,min(1,max(k,0)));text(c,'13',W/2+670,482,150*max(k,.01),HOT)
        text(c,'6 rows',W/2,250,50,SOFT,io(seg(u,.2,.8)),'Lato Heavy')
    caption(c,t,[(.6,5.0,'Slide in one new column.'),(5.3,9.8,'Each new tile becomes the new end of one line.'),(10.2,14.4,'So each line gets one step longer…'),(14.8,23.8,'…and its number of ways changes from one|Fibonacci number to the next.'),(24.9,27.6,'Multiply the changes.'),(27.9,30.6,'Now cancel: each top kills the next bottom.'),(31.0,36.6,'Only one number survives: 3.'),(37.3,43.0,'A taller grid? The same domino effect.'),(43.4,48.6,'Only the last Fibonacci number is left. Always.')])
def s8(c,t):
    items=[('1','Split the grid into diagonal lines.',PAL[1]),('2','Each line has a Fibonacci number of ways.',PAL[4]),('3','Add a column: everything cancels except one number.',PAL[2])]
    fo=1-io(seg(t,13.2,14));chapter(c,t,'The whole proof in 3 sentences') if t<13.2 else None
    for i,(n,s,col) in enumerate(items):
        a=.8+i*3;k=back(seg(t,a,a+.5));y=300+i*180
        if k>0: tile(c,360,y,150,n,col,fo,k);text(c,s,480+(1-out(seg(t,a+.1,a+.8)))*60,y+18,54,INK,fo*io(seg(t,a+.1,a+.8)),'Lato Heavy','l')
    text(c,'(as long as the grid is wide enough for the lines to fit)',W/2,870,38,SOFT,fo*io(seg(t,10,10.7)),'Lato Heavy')
    if t>13.6:
        g=Grid(3,7,120,W/2,600);cm=colmap(3,7);rnd=random.Random(9);st={q:q for q in cm};u=t-14.2;n=0
        while True:
            p=randperm(3,7,rnd)
            if u<n*1.5+1.0 or n>5:break
            st={q:p[st[q]] for q in st};n+=1
        pr=seg(u,n*1.5,n*1.5+1.0) if n<=5 else 0
        for q in cm: seat(c,*g.p(*q),110,io(seg(t,13.8,14.4)))
        for q in sorted(cm,key=lambda q:p[st[q]]!=st[q]): hop(c,g.p(*st[q]),g.p(*p[st[q]]) ,pr,120,q[0]*7+q[1]+1,cm[q],40,io(seg(t,13.8,14.4)))
        text(c,'Not a coincidence. A proof.',W/2,250,88,INK,io(seg(t,14,14.8)))
        text(c,'OEIS A263989  ·  pattern spotted by R. H. Hardin, 2015  ·  proof written by Claude, formulas checked in Lean',W/2,900,34,SOFT,io(seg(t,15,15.8)),'Lato Heavy')
SC=[(s1,8.8),(s2,31),(s3,26),(s4,20.2),(s5,35.8),(s6,21),(s7,49),(s8,22)]
def frame(i,t):
    sf=cairo.ImageSurface(cairo.FORMAT_RGB24,W,H);c=cairo.Context(sf);c.set_source_rgb(*BG);c.paint();f,d=SC[i];f(c,t)
    a=max(1-seg(t,0,.3),seg(t,d-.3,d))
    if a>0:c.set_source_rgba(*BG,a);c.paint()
    return sf
if __name__=='__main__':
    if sys.argv[1]=='still':
        for x in sys.argv[2:]:
            i,t=x.split(':');frame(int(i)-1,float(t)).write_to_png(f'st_{i}_{t}.png')
    else:
        for x in sys.argv[1:]:
            i=int(x)-1;n=round(SC[i][1]*FPS);o=f's{i+1}.tmp.mp4'
            p=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','bgr0','-s',f'{W}x{H}','-r',str(FPS),'-i','-','-c:v','libx264','-preset','veryfast','-crf','17','-pix_fmt','yuv420p',o],stdin=subprocess.PIPE)
            for k in range(n): p.stdin.write(bytes(frame(i,k/FPS).get_data()))
            p.stdin.close()
            if p.wait()==0:os.replace(o,f's{i+1}.mp4');print('scene',i+1,n,'frames',flush=True)
