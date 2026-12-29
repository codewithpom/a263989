import numpy as np,wave
from film import SC
SR=44100;D=[d for _,d in SC];off=[sum(D[:i]) for i in range(len(D))];T=sum(D);x=np.zeros(int((T+1)*SR))
def pluck(f,l=1.4,a=.2):
    t=np.arange(int(l*SR))/SR;return a*np.exp(-t*4.2)*(np.sin(2*np.pi*f*t)+.35*np.sin(4*np.pi*f*t)*np.exp(-t*5)+.12*np.sin(6.01*np.pi*f*t)*np.exp(-t*9))*np.minimum(1,t/.004)
def put(w,t):
    i=int(t*SR)
    if 0<=i<len(x)-len(w):x[i:i+len(w)]+=w
P=[261.63,293.66,329.63,392.0,440.0,523.25,587.33,659.25,783.99,880.0]
rng=np.random.default_rng(3);ch=[[0,2,3],[1,3,4],[0,3,4],[1,2,4]]
t=0;k=0                                      # quiet background arpeggio
while t<T-3:
    c=ch[(k//8)%4];put(pluck(P[c[k%3]]/(2 if k%4==0 else 1),1.8,.035),t);t+=.5;k+=1
for b in np.arange(0,T-5,8):                 # soft pad
    q=np.arange(int(9*SR))/SR;e=np.sin(np.pi*np.clip(q/9,0,1))**2;w=sum(np.sin(2*np.pi*f*q+i) for i,f in enumerate([130.81,196.0,[220.0,246.94][int(b/8)%2]]))*.012*e;put(w,b)
ev={0:[.5+i*.07 for i in range(0,21,3)]+[4.6,6.2,7.8],1:[6,9.4,10.6,15.6,21,26.8,29.6],2:[1.4,5.4,6.4,8.2,9.2,11,12]+[15.4+i*.75 for i in range(5)],3:[4.2,5.6,8]+[15.8+k*.16 for k in range(11)],4:[6.4,7.8,15,16.4]+[21.8,22.15]+[21.5+2.6+i*2.3+.9 for i in range(4)],5:[4.1+j*.42 for j in range(9)]+[7.8+j*.3 for j in range(9)]+[12+j*.42 for j in range(9)]+[16.6],6:[2.3,2.55,2.8]+[6.4+i*4.4+d for i in range(3) for d in(1.6,2.5)]+[24.8,25.1,25.4,28.1,29.3,30.5,32.3]+[37.2+i*.18 for i in range(6)]+[40+i*.6 for i in range(5)]+[43.7],7:[.8,3.8,6.8,14.2]}
for s,L in ev.items():
    for i,t in enumerate(sorted(L)): put(pluck(P[(i*2)%10 if len(L)<8 else min(9,i%10)],1.2,.13),off[s]+t)
for s,t in((2,20.4),(4,29.9),(5,16.6),(6,30.4),(6,43.7),(7,14.2)):
    for j,n in enumerate((0,2,4,5,7)): put(pluck(P[n],2.2,.09),off[s]+t+j*.07)
d=int(.16*SR);x[d:]+=.22*x[:-d];x[2*d:]+=.09*x[:-2*d]
n=len(x);x=x[:int(T*SR)];f=np.ones(len(x));f[-2*SR:]=np.linspace(1,0,2*SR);x*=f;x=np.tanh(x*1.3);x=x/np.abs(x).max()*.7
w=wave.open('a.wav','wb');w.setnchannels(1);w.setsampwidth(2);w.setframerate(SR);w.writeframes((x*32767).astype('<i2').tobytes());print('sound',T)
