\\ OEIS A322367: Disconnected or empty integer partitions of n
\\ Contributed by Mus'ab Banat (tested with PARI/GP 2.15.4)
seq(N) = {
  my(B=select(p->p<=3||5*p<=N, primes([2,N])), L=setminus(primes([2,N]), B), K=#B, M=1<<K);
  my(sm=vector(M, i, List()));
  for(v=2, N, my(x=v, m=0); for(i=1, K, if(x%B[i]==0, m+=1<<(i-1); while(x%B[i]==0, x/=B[i]))); if(x==1, listput(sm[m+1], v)));
  my(O=O(x^(N+1)), E=vector(M)); E[1]=1+O;
  for(S=1, M-1, my(lsb=bitand(S,-S), e=E[S-lsb+1], sub=S); while(sub, if(bitand(sub,lsb), for(j=1,#sm[sub+1], e/=1-x^sm[sub+1][j])); sub=bitand(sub-1,S)); E[S+1]=e);
  my(C=vector(M));
  for(S=1, M-1, my(lsb=bitand(S,-S), rest=S-lsb, c=E[S+1]-E[rest+1], A=rest); while(A, c-=C[S-A+1]*E[A+1]; A=bitand(A-1,rest)); C[S+1]=c);
  my(G2=1+O, G3=1+O, pure=0+O);
  for(j=1, #L, my(q=L[j], pq=1+O, t=q); while(t<=N, pq/=1-x^t; t*=q); pure+=pq-1;
    for(r=2, 3, if(r*q<=N, my(mr=1+O, pa=r); while(pa*q<=N, my(qb=q); while(pa*qb<=N, mr/=1-x^(pa*qb); qb*=q); pa*=r); mr-=1; my(qb=q); while(qb<=N, mr/=1-x^qb; qb*=q); if(r==2, G2*=mr+1, G3*=mr+1))));
  my(G23=G2*G3, b2=1<<(vecsearch(B,2)-1), b3=1<<(vecsearch(B,3)-1), conn=1+x+pure+(G2-1)+(G3-1));
  for(S=1, M-1, my(h2=bitand(S,b2), h3=bitand(S,b3)); conn+=C[S+1]*if(h2&&h3, G23, if(h2, G2, if(h3, G3, 1))));
  Vec(1 + 1/eta(x+O) - conn);
}
