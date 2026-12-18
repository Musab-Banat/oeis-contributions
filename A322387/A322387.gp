\\ OEIS A322387: 2-vertex-connected integer partitions of n
\\ Contributed by Mus'ab Banat (tested with PARI/GP 2.15.4)
isconn(edges, u) = {
  if(#edges==0 || u==0, return(0));
  my(comp=edges[1], chg=1);
  while(chg, chg=0; for(i=1,#edges, my(e=edges[i]); if(bitand(e,comp) && bitand(e,u-comp), comp=bitor(comp,e); chg=1)));
  comp==u;
}
is2v(edges, u) = {
  if(hammingweight(u)<2 || !isconn(edges,u), return(0));
  my(t=u);
  while(t, my(lsb=bitand(t,-t), red=List()); t-=lsb;
    for(i=1,#edges, my(er=edges[i]-bitand(edges[i],lsb)); if(er, listput(red,er)));
    if(!isconn(Vec(red), u-lsb), return(0)));
  1;
}
dfs87(N, rads, idx, cw, u, poly, chosen, ans) = {
  if(#chosen && is2v(chosen, u), for(k=cw, N, ans[k]+=polcoeff(poly,k)));
  for(j=idx, #rads,
    my(r=rads[j], mw=r[2]);
    if(cw+mw>N, break);
    ans=dfs87(N, rads, j+1, cw+mw, bitor(u,r[1]), poly*r[3], concat(chosen, r[1]), ans));
  ans;
}
seq(N) = {
  my(B=select(p->p<=3||5*p<=N, primes([2,N])), L=setminus(primes([2,N]), B), K=#B, mp=Map(), O=O(x^(N+1)));
  for(v=2, N, my(t=v, m=0, cur); for(i=1, K, if(t%B[i]==0, m+=1<<(i-1); while(t%B[i]==0, t/=B[i])));
    if(t==1, if(mapisdefined(mp,m,&cur), mapput(mp,m,concat(cur,v)), mapput(mp,m,[v]))));
  my(M=Mat(mp), rads=List());
  for(i=1, matsize(M)[1], my(ns=M[i,2], p=1+O); for(j=1,#ns, p/=1-x^ns[j]); listput(rads, [M[i,1], ns[1], p-1]));
  rads=vecsort(Vec(rads), 2);
  my(ans=dfs87(N, rads, 1, 0, 0, 1+O, [], vector(N)));
  for(pi=1, 2, my(p=if(pi==1,2,3)); for(qi=1, #L, my(q=L[qi]); if(p*q<=N,
    my(g=1+O, pa=p); while(pa*q<=N, my(qb=q); while(pa*qb<=N, g/=1-x^(pa*qb); qb*=q); pa*=p);
    g-=1; pa=p; while(pa<=N, g/=1-x^pa; pa*=p); my(qb=q); while(qb<=N, g/=1-x^qb; qb*=q);
    for(k=p*q, N, ans[k]+=polcoeff(g,k)))));
  ans;
}
