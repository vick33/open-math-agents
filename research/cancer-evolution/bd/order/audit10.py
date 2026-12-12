"""Generate a diagnostic build comparing the high-fitness bound to candidate #2335."""
from pathlib import Path
src=Path('sizes.cpp').read_text()
src=src.replace('int total=0','int changed=0,old=0; int total=0')
src=src.replace('if(sum<0)continue;', '''
        int64_t earlier=0;
        for(int i=0;i<n;i++){
            earlier-=t[i]*t[i];
            for(int j=0;j<i;j++)if(adj[i]>>j&1){
                int64_t b=degree[i]+degree[j];
                earlier+=1+b*(2*t[i]*t[j]-t[i]*u[i]-t[j]*u[j])/(2*degree[i]*degree[j]-b);
            }
        }
        if(earlier>=0)old++;
        if((earlier<0)!=(sum<0)){
            changed++;
            if(sum>=0)return 5;
            fputs(line,stdout);
        }
        if(sum<0)continue;''')
src=src.replace('return unknown!=0;', '''
    fprintf(stderr,"earlier retained %d newly excluded %d\\n",old,changed);
    return unknown!=0 || old!=141161 || changed!=11;''')
Path('comparison.cpp').write_text(src)
