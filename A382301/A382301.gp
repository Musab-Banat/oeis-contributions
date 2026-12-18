\\ OEIS A382427 (seq(N)[1]) and A382301 (seq(N)[2]): Constant-block partitions with distinct sums
\\ Contributed by Mus'ab Banat (tested with PARI/GP 2.15.4)
dfsd(U, nr, bits, rem, bi, w, tm, w4, w3) = {
  my(ways=0);
  for(i=1, nr, if(bitand(U[i,1],tm)==0, ways+=U[i,2]; if(ways>=2, ways=2; break)));
  if(ways>0, w4[w+1]++; if(ways==1, w3[w+1]++);
    for(j=bi, #bits, if(w+bits[j]>rem, break); [w4,w3]=dfsd(U,nr,bits,rem,j+1,w+bits[j],bitor(tm,1<<bits[j]),w4,w3)));
  [w4, w3];
}
eval_core(N, Pall, cs, cp, mp, a4, a3) = {
  my(rem=N-cs, lo=(1<<(rem+1))-1, mrg=Map(), M=Mat(mp));
  for(i=1, matsize(M)[1], my(k=bitor(bitand(M[i,1],lo),bitand(cp,lo)), c=0); if(mapisdefined(mrg,k,&c), mapput(mrg,k,c+M[i,2]), mapput(mrg,k,M[i,2])));
  my(U=Mat(mrg), nr=matsize(U)[1]);
  if(nr==1,
    my(p=Pall, m=U[1,1], cnt=U[1,2]);
    for(b=1, rem, if(bittest(m,b), p/=1+x^b));
    for(k=0, rem, my(ck=polcoeff(p,k)); a4[cs+k+1]+=ck; if(cnt==1, a3[cs+k+1]+=ck))
  ,
    my(um=0, im=lo); for(i=1, nr, um=bitor(um,U[i,1]); im=bitand(im,U[i,1]));
    my(dm=um-im, p=Pall); for(b=1, rem, if(bittest(um,b), p/=1+x^b));
    my(bits=select(b->bittest(dm,b), [1..rem]), res=dfsd(U,nr,bits,rem,1,0,0,vector(rem+1),vector(rem+1)), w4=res[1], w3=res[2]);
    for(a=0, rem, if(w4[a+1], for(b=0, rem-a, my(pb=polcoeff(p,b)); a4[cs+a+b+1]+=w4[a+1]*pb; if(w3[a+1], a3[cs+a+b+1]+=w3[a+1]*pb))))
  );
  [a4, a3];
}
dfs_cb(N, Pall, vm, nv, cs, cp, mp, a4, a3) = {
  [a4, a3] = eval_core(N, Pall, cs, cp, mp, a4, a3);
  my(rem=N-cs, M=Mat(mp), nr=matsize(M)[1]);
  for(v=nv, rem\2, for(m=2, rem\v,
    my(ns=Map(), V=vm[v][m]);
    for(i=1, matsize(V)[1], my(b=V[i,1], c1=V[i,2]); for(j=1, nr, my(om=M[j,1], c2=M[j,2]); if(bitand(om,b)==0, my(nm=bitor(om,b), c=0); if(mapisdefined(ns,nm,&c), mapput(ns,nm,c+c1*c2), mapput(ns,nm,c1*c2)))));
    if(#ns, [a4,a3]=dfs_cb(N, Pall, vm, v+1, cs+v*m, bitor(cp,1<<v), ns, a4, a3))
  ));
  [a4, a3];
}
gen_sm(r, mc) = {
  if(r==0, return([0]));
  my(res=List());
  for(c=mc, r, my(sub=gen_sm(r-c, c+1)); for(i=1,#sub, listput(res, bitor(sub[i], 1<<c))));
  Vec(res);
}
seq(N) = {
  my(sm=vector(N, m, gen_sm(m, 1)), vm=vector(N, v, vector(N\v)), Pall=prod(s=1,N,1+x^s,1+O(x^(N+1))), a4=vector(N+1), a3=vector(N+1));
  for(v=1, N, for(m=1, N\v, my(mp=Map()); for(j=1,#sm[m], my(b=0, s=sm[m][j]); for(c=1,m, if(bittest(s,c), b+=1<<(c*v))); my(cnt=0); if(mapisdefined(mp,b,&cnt), mapput(mp,b,cnt+1), mapput(mp,b,1))); vm[v][m]=Mat(mp)));
  my(m0=Map()); mapput(m0,0,1); dfs_cb(N, Pall, vm, 1, 0, 0, m0, a4, a3);
}
