\\ OEIS A384319: Strict integer partitions of n with exactly two disjoint strict refinements
\\ Contributed by Mus'ab Banat (tested with PARI/GP 2.15.4)
okpair(k, b) = { for(i=1, (k-1)\2, if(bittest(b, i) && bittest(b, k-i), return(0))); 1; }
eval319(n, bmx, T, mx, ans) = {
  my(sz=#T);
  if(sz<2, return(ans));
  for(i=1, sz,
    my(a=T[i]);
    for(j=i+1, sz,
      my(bb=T[j], y=a+bb);
      if(vecsearch(T, y), next);
      my(HS=bitor(bmx, bitor(1<<a, 1<<bb)));
      if(bittest(HS, y), HS-=1<<y);
      for(u=mx+1, y-1, HS=bitor(HS, 1<<u));
      my(ok=1);
      for(u=1, (y-1)\2, if(u!=a && bittest(HS, u) && bittest(HS, y-u), ok=0; break));
      if(!ok, next);
      for(l=1, sz,
        my(t=T[l]);
        if(t==a || t==bb || t<=a, next);
        if(t>a && t-a!=a && bittest(HS, t-a), ok=0; break);
        if(t>bb && t-bb!=bb && bittest(HS, t-bb), ok=0; break));
      if(ok, ans[n+1]++)));
  ans;
}
dfs319(k, rem, w, b, T, N, ans) = {
  if(k<=rem && okpair(k, b),
    my(T2=concat(T, k));
    ans=eval319(N-(rem-k), b, T2, k, ans);
    ans=dfs319(k+1, rem-k, w+1, b, T2, N, ans));
  if(k+1<=rem && k<=2*w+1, ans=dfs319(k+1, rem, w, bitor(b, 1<<k), T, N, ans));
  ans;
}
seq(N) = dfs319(1, N, 0, 0, [], N, vector(N+1));
