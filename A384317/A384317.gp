\\ OEIS A384317: Integer partitions of n with >1 ordered disjoint strict refinements
\\ Contributed by Mus'ab Banat (tested with PARI/GP 2.15.4)
hw(lam, x, need, nz) = {
  if(nz==0, return(1));
  if(need>x*(x+1)\2 || x==0, return(0));
  for(i=1, #lam, if(lam[i]>x*(x+1)\2, return(0)));
  my(last=-1, must=need>x*(x-1)\2);
  forstep(i=#lam, 1, -1,
    my(r=lam[i]);
    if(r<x || r==last, next);
    last=r;
    my(nl=lam); nl[i]-=x;
    if(hw(nl, x-1, need-x, nz-(nl[i]==0)), return(1)));
  if(!must, return(hw(lam, x-1, need, nz)));
  0;
}
gencore(v0, rem, cs, cur, cc) = {
  for(v=v0, rem\2,
    my(c2=cur, m=1);
    while(m*v<=rem && cs+m*v<=v*(v+1)\2,
      c2=concat(c2, v);
      if(!hw(c2, v, cs+m*v, #c2), break);
      if(m>=2, cc[v][cs+m*v+1]++);
      if(rem-m*v>=2*(v+1), cc=gencore(v+1, rem-m*v, cs+m*v, c2, cc));
      m++));
  cc;
}
nsgood(N) = {
  my(Dmax=N\2, cc=vector(Dmax, i, vector(N+1)), res=vector(N+1));
  cc=gencore(1, N, 0, [], cc);
  my(tail=prod(s=Dmax+1, N, 1+x^s+O(x^(N+1))));
  forstep(D=Dmax, 1, -1,
    my(p=Pol(Vecrev(cc[D]))+O(x^(N+1)));
    my(prodv=p*tail);
    for(n=0, N, res[n+1]+=polcoeff(prodv, n));
    tail*=1+x^D);
  res;
}
\\ For n >= 0:
\\   A383710(n) = numbpart(n) - polcoeff(prod(k=1, n, 1+x^k+O(x^(n+1))), n) - nsgood(N)[n+1]
\\   A384317(n) = numbpart(n) - A179009(n) - A383710(n)
