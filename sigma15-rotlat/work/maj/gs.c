// Gauss-Seidel for max(0,.) multipliers: D = h - values, G Gram (n x n)
void gs(int n,int sw,const double*G,double*D,double*e){ for(int s=0;s<sw;s++) for(int i=0;i<n;i++){ const double*g=G+(long)i*n; double v=e[i]+D[i]/g[i]; if(v<0)v=0; double u=v-e[i]; if(u!=0){ for(int j=0;j<n;j++) D[j]-=u*g[j]; e[i]=v; } } }
