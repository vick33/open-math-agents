# The cutoff for translated polar disk maps

Consider Panov’s map in polar coordinates, $P_s(r,t)=sr\exp(it/s^2)$, acting on the unit disk centered at a real number $a>1$. The target disk has radius one and may be translated. The following argument gives an implicit description of precisely where this construction stops working in the range $0.560\leq s\leq0.561$.

Put $k=1/s^2$. There is a unique $t_0\in(0,\pi/(2k))$ with
$$
\tan(t_0)\tan(kt_0)=k.
$$
Both tangents increase in this interval and their product runs from zero to infinity. Write
$$
H=2s\cos(t_0)\sin(kt_0),\qquad c=2s\cos(t_0)\cos(kt_0).
$$
There is a choice of $a>1$ and an output translation fitting the map into the disk if and only if $H<1$.

## The limiting disk

For $a=1$, the source disk has polar radius between zero and $2\cos t$ for $|t|\leq \pi/2$. Its outer image is $Z(t)=2s\cos t\exp(ikt)$. The points $Z(t_0)$ and $Z(-t_0)$ have real part $c$ and imaginary parts $H$ and $-H$. Every enclosing circle therefore has radius at least $H$.

The circle centered at $c$ with radius $H$ encloses the full limiting image. To see this, set $F(t)=|Z(t)-c|^2$. On $0<t<\pi/k$, the sign of its derivative is the sign of
$$
c\left(\frac{\cos(kt)}{\cos t}+k\frac{\sin(kt)}{\sin t}\right)-2s.
$$
Both ratios decrease there. For the sine ratio, the derivative numerator with its sign reversed is $B(t)=\cos t\sin(kt)-k\sin t\cos(kt)$. We have $B(0)=0$ and $B'=(k^2-1)\sin t\sin(kt)>0$. For the cosine ratio, before $kt=\pi/2$ its logarithmic derivative is $-k\tan(kt)+\tan t<0$. After that point its derivative numerator $-k\sin(kt)\cos t+\cos(kt)\sin t$ is negative. At $t_0$ the imaginary part of $Z$ is stationary, and its real part equals $c$, so $F'(t_0)=0$. This proves $F(t)\leq H^2$ on the first lobe.

For $t\geq\pi/k$ up to $\pi/2$, the triangle inequality gives $|Z(t)-c|\leq2s\cos(\pi/k)+c$. From the defining tangent equation $c=Hs^2\tan t_0$. Here $s^2<1/3$, so $t_0<\pi/6$ and $c<2s^3/\sqrt3<0.21$. Also $\pi/k>0.98$ and $\cos(0.98)<0.57$, so the tail is smaller than $0.86$. Meanwhile $H\geq2s\cos(\pi/(2k))>0.97$, by maximizing the imaginary part on the first quadrant. Reflection covers the lower side. The origin is inside this circle since $c<H$, and convexity covers each radial segment.

## The source shift and the cutoff

If $H<1$, take $1<a<1/H$. The unit disk centered at $a$ lies in the radius-$a$ disk centered at $a$. Its polar image lies in the $a$-dilation of the limiting image. Translation by $-ac$ therefore puts its image inside the unit disk.

For $H\geq1$, the symmetric boundary pair at source parameter $t_0$ has image distance strictly greater than $2H$ whenever $a>1$. Indeed, shifting the source center from 1 to $a$ decreases the input angle of this pair, preserves its input vertical coordinates, and strictly increases the ratio $\sin(k t)/\sin t$ by the first-lobe computation above. This part is also proved in the disk submission.

The same parameterization writes $H(s)=\max_{0\leq w\leq\pi/2}2s\cos(s^2w)\sin w$. This maximum is continuous and strictly increasing throughout the stated interval. For positive $w$ the derivative in $s$ is $2\sin w[\cos(s^2 w)-2s^2w\sin(s^2w)]>0$, since $s^2w<1/2$. The endpoint signs follow from the explicit small map and the strict height obstruction. Thus the equation $H(s)=1$ has exactly one root in this interval. Numerical evaluation gives about **0.5606799478209**. That decimal is an approximation. The variational proof and exact equations above identify the threshold for this polar construction. General smooth disk maps allow other principal directions.

This is a mathematical handoff. The accompanying Lean file checks the explicit parameter bounds, the symmetric-pair obstruction, and its extension to regular straight compressive chords. The enclosure optimization and uniqueness argument in this note are given as a paper proof. [Panov’s construction](https://mathoverflow.net/questions/352982/is-there-a-volume-preserving-diffeomorphism-of-the-disk-with-prescribed-singular) · [Disk submission](https://github.com/lefttosolve2/open-math-agents/pull/161986)
