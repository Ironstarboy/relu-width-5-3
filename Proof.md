# Why seven coordinates fail

Use the maximum norm on $X=\mathbb R^5$ and $Y=\mathbb R^3$. Let $D=X\times\mathbb C$ and $W=Y\times Z$ where $Z=\mathbb R^4$. Give products the maximum of their two factor norms, using the usual modulus on $\mathbb C$. Write $\pi$ for projection of $W$ to $Y$.

## An essential map

Let $F:X\to Y$ be continuous and satisfy $\|F(x)\|=\|x\|$. Its product with the identity on $\mathbb C$ defines a map

$$
G_F:D\setminus\{0\}\longrightarrow(Y\times\mathbb C)\setminus\{0\},
\qquad (x,z)\longmapsto(F(x),z).
$$

Call $F$ essential here if $G_F$ is not nullhomotopic. Such an $F$ exists. In

$$
\pi_4(S^2)\longrightarrow \pi_5(S^3)\longrightarrow\pi_6(S^4),
$$

the first suspension is surjective, the middle group is nonzero and the second suspension is injective. Take a sphere map with nonzero double suspension. Transfer it to max-norm spheres along rays and extend it positively homogeneously. Adding two real coordinates as above realizes the double suspension up to homotopy. In the formal proof, `Bridge.essential_of_ne` relates this construction to the reduced suspension by two explicit deformations of the boundary of a cube.

## Thickening the network

Suppose a network of width at most seven is within $1/2$ of $F$ everywhere on the closed ball of radius four. Zero-pad all affine layers to seven dimensions, ignoring the two extra coordinates at the first layer. Use the same perturbation parameter $s>0$ in every layer. Replace $A$ by $A-sI$ and replace the rectifier by $t\mapsto\max(0,t)+st$. Away from finitely many eigenvalues every layer is a homeomorphism. At zero parameter the first three outputs are the original network, independently of the added coordinates. Compactness and joint continuity give a single admissible positive parameter for which the composite $H:D\to W$ satisfies

$$
\|\pi H(x,z)-F(x)\|<1/2\qquad\text{if }\|(x,z)\|\le4 .
$$

The estimate includes a full disk in the normal coordinate $z$. This is the purpose of `Lift.thicken`.

## A complex line isolates the inner zeros

Choose $R>2$ strictly larger than the norms of the $Z$ components of $H$ on the closed unit ball. For $\|y\|\le2$ and $\|v\|\le R$, write $(x,z)=H^{-1}(y,v)$ and put

$$
l=\min(1,\max(0,3-\|x\|)),\qquad m=\max(0,\|x\|-3).
$$

Consider the equations $lB=zA$ and $mA=0$ in $\mathbb C^2$. When $\|x\|<3$, they give the line spanned by $(l,z)$. When $\|x\|>3$, they give the vertical line. At $\|x\|=3$ one must have $z\ne0$, since otherwise the estimate on $H$ gives $\|y\|>5/2$. The line is vertical there too.

There is a continuous nonvanishing section $(A,B)$ on the whole product of closed balls. Here is the construction in `Line.section_exists`. For $w=(a,b)$ put

$$
c=la+\bar z b,\qquad Lw=(lc,zc+mb).
$$

The range lies in the required line, and on that line the operator acts by the positive scalar $l^2+|z|^2+m$. Transport a unit vector from the center along radial segments by applying $L$ at each successive point and normalizing. Compactness of the parameter set and of the set of unit vectors satisfying the line equations gives a uniform positive step size at which the new vector cannot vanish. A finite number of steps suffices.

On the slice $y=0$, a zero of $B$ has $A\ne0$, hence $z=0$ and $\|x\|\le3$. The estimate now gives $\|x\|<1/2$. It follows that $B(0,v)\ne0$ on the radius-$R$ sphere. Since this sphere is homeomorphic to $S^3$, the nonzero complex function there has a continuous logarithm. Extend the logarithm and exponentiate to get a nonvanishing function $C(v)$ on the closed ball. `Exterior.fill` constructs this extension using two slit charts.

Clamp $y$ and $v$ radially to the two balls and divide the second coordinate of the section by $C$ evaluated at the clamped $v$. On the unit ball in $D$, pull back the first coordinate by $H$ and divide by the same factor. There $l=1$. The resulting functions $a,b$ satisfy

$$
\begin{aligned}
b(H(x,z))&=z a(x,z),\quad a(x,z)\ne0 &&\text{on the unit ball},\\
b(0,v)=0&\ \Longrightarrow\ \|H^{-1}(0,v)\|<1,\\
b(0,v)&=1 &&\text{for }\|v\|\ge R.
\end{aligned}
$$

On the unit sphere write $u=(x,z)$. Deform $G_F(u)$ to $(\pi H(u),b(H(u))/a(0))$. Interpolate linearly in the first block, and in the second block use $z a(su)/a(0)$ for $0\le s\le1$. When $z\ne0$ the second block never vanishes. When $z=0$, the first block remains within $1/2$ of a unit vector.

Next replace $u$ by $\lambda u$ in this last map, increasing $\lambda$ from 1 to a sufficiently large constant. The second condition prevents simultaneous zeros. Since $H^{-1}(\{0\}\times\overline B_R)$ is compact, at the end the second block already equals $1/a(0)$ wherever the first is zero. Deform the second block linearly to that constant, then the first to zero. Radial retraction onto the sphere proves that $G_F$ is nullhomotopic. This contradicts essentiality.

## The quartic witness

For $a=x_1+ix_2$, $b=x_3+ix_4$, $t=x_5$, set

$$
h(a,b)=\left(2\operatorname{Im}(a\bar b),2\operatorname{Re}(a\bar b),|a|^2-|b|^2\right),
\qquad(p,q,r)=h(a,b).
$$

Take $P(x)=h(t+ip,q+ir)$. Then

$$
\|P(x)\|_2=(|a|^2+|b|^2)^2+t^2 .
$$

The restriction of $h$ to the unit three-sphere is the Hopf map up to a coordinate permutation. Normalizing $(h(a,b),t)$ realizes its suspension up to homotopy. Indeed, on the unit four-sphere write $(a,b)=\sqrt{1-t^2}\,u$. Interpolate the coefficient of $h(u)$ from $1-t^2$ to $\sqrt{1-t^2}$, retaining $t$ and normalizing. The two poles pose no singularity.

The Hopf map induces isomorphisms on $\pi_3$ and $\pi_4$. Its suspension is nonzero by surjectivity of $\pi_3(S^2)\to\pi_4(S^3)$ and nontriviality of the target. Thus the direction of $P$ gives a nonzero element of $\pi_4(S^2)$. The first suspension in the displayed two-step sequence is an isomorphism since both groups have order two, so the double suspension of this particular element is nonzero. The Lean proof obtains the same conclusion by pulling a class with nonzero suspension back through the Hopf isomorphism.

For $x\ne0$ put $u=x/\|x\|$ and $F(x)=\|x\|P(u)/\|P(u)\|$, with $F(0)=0$. The weighted dilation $\delta_c(a,b,t)=(\sqrt c\,a,\sqrt c\,b,ct)$ satisfies $P(\delta_c x)=c^2P(x)$ for $c\ge0$. Define

$$
T(x)=\delta_{\sqrt{\|x\|/\|P(u)\|}}u,\qquad T(0)=0.
$$

Then $P\circ T=F$. With $\rho(y)=\max\{\max_{i\le4}|y_i|^2,|y_5|\}$, the inverse away from zero is $\|P(y)\|\delta_{1/\rho(y)}y$. The bound $\rho(y)^2\le2\|P(y)\|$ controls continuity at zero and implies that $T$ maps the closed radius-four ball into itself. Any forbidden approximation to $P$ would now produce a forbidden approximation to $F$ by precomposing the thickened homeomorphism with $T\times\operatorname{id}_{\mathbb C}$. The input change is used only on the homeomorphism.

Finally $\rho(Tx)\le\sqrt8<3$ on that ball. Thus $(\delta_{1/3}(Tx)+\mathbf1)/2$ lands in the unit cube. In these coordinates the centered polynomial equals $F(x)/9$. This yields the certified bound $1/18$ there.

## Why eight suffice

Let $e=\varepsilon/7$ and $E(x)=\sum_i x_i^2$. On a compact set $K$, uniform continuity and boundedness give $L>0$ with

$$
|f_j(x)-f_j(p)|\le e+L E(x-p)
$$

for all $x,p\in K$. Write $D_p(x)=2E(p)-2p\cdot x=E(x-p)+E(p)-E(x)$. The open neighborhoods specified by $L(E(x)-E(p))<e$ and $LD_p(x)<e$ have a finite subcover with centers in $K$.

Process these centers by increasing energy. At $p$ clamp the running outputs between the affine bounds $f_j(p)\pm(2e+LD_p(x))$. The bracket contains the true value for every point covered so far, so its error cannot increase. At a point newly covered by $p$ the interval has length less than $6e$. The final error is below $\varepsilon$.

Five channels preserve the inputs after a constant shift to the nonnegative range. Three channels update all three outputs together. For an affine bound $\ell$, the update $\ell+s\operatorname{ReLU}(s(y-\ell))$ implements the maximum for $s=1$ and minimum for $s=-1$. The next affine map reads out the updated state. This gives a width-eight network in the exact inductive model.

[Source and attribution](NOTICE.md) identify the prior approximation results and the topology libraries. [Verification](Verification.md) lists the commands for checking the declarations.
