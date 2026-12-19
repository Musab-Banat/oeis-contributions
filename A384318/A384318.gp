\\ OEIS A384318: Strict integer partitions of n that are not maximally refined
\\ Contributed by Mus'ab Banat (tested with PARI/GP 2.15.4)
okpair(k, b) = { for(i=1, (k-1)\2, if(bittest(b, i) && bittest(b, k-i), return(0))); 1; }
dfs179(k, rem, w, b, N, a) = {
  if(k<=rem && okpair(k, b), a[N-(rem-k)+1]++; a=dfs179(k+1, rem-k, w+1, b, N, a));
  if(k+1<=rem && k<=2*w+1, a=dfs179(k+1, rem, w, bitor(b, 1<<k), N, a));
  a;
}
seq(N) = {
  my(q=Vec(prod(k=1, N, 1+x^k+O(x^(N+1))), N+1), a=vector(N+1));
  a[1]=1;
  a=dfs179(1, N, 0, 0, N, a);
  vector(N+1, i, q[i]-a[i]);
}
