\\ OEIS A322335: 2-edge-connected integer partitions of n
\\ Contributed by Mus'ab Banat (tested with PARI/GP 2.15.4)
isconn(edges, u) = {
  if(#edges==0 || u==0, return(0));
  my(comp=edges[1], chg=1);
  while(chg, chg=0; for(i=1,#edges, my(e=edges[i]); if(bitand(e,comp) && bitand(e,u-comp), comp=bitor(comp,e); chg=1)));
  comp==u;
}
is2ec(cm, cmu, u) = {
  if(#cm==0, return(0));
  if(#cm==1, return(cmu[1]!=0));
  if(!isconn(cm, u), return(0));
  for(i=1,#cm, if(cmu[i]==0, my(red=List(), ru=0); for(j=1,#cm, if(j!=i, listput(red,cm[j]); ru=bitor(ru,cm[j]))); if(!isconn(Vec(red),ru), return(0))));
  1;
}
dfs335(N, info, idx, cw, u, poly, cm, cmu, ans) = {
  if(#cm && is2ec(cm, cmu, u), for(k=cw, N, ans[k]+=polcoeff(poly,k)));
  for(j=idx, #info,
    my(r=info[j], mw1=r[2], mw2=r[4]);
    if(cw+mw1>N, break);
    ans=dfs335(N, info, j+1, cw+mw1, bitor(u,r[1]), poly*r[3], concat(cm,r[1]), concat(cmu,0), ans);
    if(cw+mw2<=N, ans=dfs335(N, info, j+1, cw+mw2, bitor(u,r[1]), poly*r[5], concat(cm,r[1]), concat(cmu,1), ans)));
  ans;
}
seq(N) = {
  my(B=select(p->p<=3||5*p<=N, primes([2,N])), L=setminus(primes([2,N]), B), K=#B, O=O(x^(N+1)));
  my(b2=if(vecsearch(B,2),1<<(vecsearch(B,2)-1),0), b3=if(vecsearch(B,3),1<<(vecsearch(B,3)-1),0));
  my(Hall=vector(3,i,1+O), H1=vector(3,i,0+O));
  for(r=2, 3, for(qi=1, #L, my(q=L[qi]); if(r*q<=N, my(mq=1+O, pa=r); while(pa*q<=N, my(qb=q); while(pa*qb<=N, mq/=1-x^(pa*qb); H1[r]+=x^(pa*qb); qb*=q); pa*=r); Hall[r]*=mq)));
  my(mp=Map());
  for(v=2, N, my(t=v, m=0, cur); for(i=1, K, if(t%B[i]==0, m+=1<<(i-1); while(t%B[i]==0, t/=B[i])));
    if(t==1, if(mapisdefined(mp,m,&cur), mapput(mp,m,concat(cur,v)), mapput(mp,m,[v]))));
  my(M=Mat(mp), info=List());
  for(i=1, matsize(M)[1], my(ns=M[i,2], m=M[i,1], p=1+O, F1=0+O);
    for(j=1,#ns, p/=1-x^ns[j]; F1+=x^ns[j]);
    if(m==b2, p*=Hall[2]; F1+=H1[2], if(m==b3, p*=Hall[3]; F1+=H1[3]));
    my(F2=p-1-F1, mw1=N+1, mw2=N+1);
    for(k=1, N, if(mw1>N && polcoeff(F1,k), mw1=k); if(mw2>N && polcoeff(F2,k), mw2=k));
    listput(info, [m, mw1, F1, mw2, F2]));
  info=vecsort(Vec(info), 2);
  my(ans=dfs335(N, info, 1, 0, 0, 1+O, [], [], vector(N)));
  for(qi=1, #L, my(q=L[qi]); if(2*q<=N, my(g=1+O, s=0+O, qb=q); while(qb<=N, g/=1-x^qb; s+=x^qb; qb*=q); for(k=2*q, N, ans[k]+=polcoeff(g-1-s,k))));
  for(r=2, 3, my(Pr=1+O, pa=r); while(pa<=N, Pr/=1-x^pa; pa*=r); Pr-=1;
    for(qi=1, #L, my(q=L[qi]); if(r*q+q<=N, my(Pq=1+O, qb=q, Mm=1+O, M1=0+O, pa=r);
      while(qb<=N, Pq/=1-x^qb; qb*=q); Pq-=1;
      while(pa*q<=N, my(qb=q); while(pa*qb<=N, Mm/=1-x^(pa*qb); M1+=x^(pa*qb); qb*=q); pa*=r); Mm-=1;
      my(t=Mm*Pq + (Mm-M1)*Pq*Pr); for(k=1, N, ans[k]+=polcoeff(t,k)))));
  ans;
}
