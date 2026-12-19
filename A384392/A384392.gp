\\ OEIS A384392: Integer partitions of n whose distinct parts are maximally refined
\\ Contributed by Mus'ab Banat (tested with PARI/GP 2.15.4)
seq(N) = {
  my(ans=vector(N+1), dp=vector(N+1, i, Map()), ndp);
  mapput(dp[N+1], 1, 1);
  for(k=1, N,
    ndp=vector(N+1, i, Map());
    for(rem=0, N,
      if(#dp[rem+1]==0, next);
      my(M=Mat(dp[rem+1]), nr=matsize(M)[1]);
      if(k>rem, for(i=1, nr, ans[N-rem+1]+=M[i,2]); next);
      my(lim=(1<<(rem+1))-1);
      for(i=1, nr,
        my(R=M[i,1], cnt=M[i,2], c=0);
        if(k+1<=rem, my(nR=bitand(bitor(R, R<<k), lim)); if(mapisdefined(ndp[rem+1],nR,&c), mapput(ndp[rem+1],nR,c+cnt), mapput(ndp[rem+1],nR,cnt)), ans[N-rem+1]+=cnt);
        if(!bittest(R,k),
          my(nrem=rem-k);
          while(nrem>=0,
            if(nrem>=k+1, my(nR=bitand(R, (1<<(nrem+1))-1)); if(mapisdefined(ndp[nrem+1],nR,&c), mapput(ndp[nrem+1],nR,c+cnt), mapput(ndp[nrem+1],nR,cnt)), ans[N-nrem+1]+=cnt);
            nrem-=k))));
    dp=ndp);
  for(rem=0, N, if(#dp[rem+1], my(M=Mat(dp[rem+1])); for(i=1, matsize(M)[1], ans[N-rem+1]+=M[i,2])));
  ans;
}
