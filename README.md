# The maximum logarithmic dispersion of divisors

For a positive integer $n$, let $\tau(n)$ count its positive divisors and put

$$D(n)=\sum_{d\mid n}\left(\log d-\tfrac12\log n\right)^2.$$

All logarithms are natural. For real $x\ge1$, take two independent maxima over positive integers,

$$ F(x)=\max_{n\le x}D(n),\qquad T(x)=\max_{n\le x}\tau(n). $$

**Theorem.** As $x\to\infty$ through the reals,
$$\frac{F(x)}{T(x)\log x\log\log x}\longrightarrow\frac14.$$

[Patrick Nickerson's MathOverflow question](https://mathoverflow.net/q/514484)
proposes this asymptotic and describes a lower bound along superior highly
composite numbers. The difficulty for the upper bound is that the two maxima
may occur at different integers. We control every integer that comes within
a factor $\log x$ of the maximum divisor count.

## Proof

Write $L=\log x$, $t=\log L$, $y=Lt^2$, $h=\log y$, $z=L/t^4$ and
$g=\log z$. We work throughout with sufficiently large $x$. Thus $h\sim g\sim t$.
For $n\le x$ and $p^{a_p}\parallel n$ with $a_p\ge1$ write $b_p=a_p\log p$.
The standard variance identity gives

$$\frac{D(n)}{\tau(n)}=\frac1{12}\sum_{p\mid n}a_p(a_p+2)(\log p)^2.$$

Indeed, a uniform divisor has independent exponents uniform on
$\{0,\ldots,a_p\}$, with means $a_p/2$ and variances $a_p(a_p+2)/12$.
This also covers $n=1$ by the empty sum convention.

### Replacing a set of prime powers

Let $c=\log 2$. There are at least $2L/c$ primes up to $y$ for large $x$.
For example, Chebyshev's inequality
$\pi(y)\log y\ge(y-1)c-\log(y+2)$ suffices. At most $L/c$ of these
divide $n$, since $\sum b_p\le L$. For any subset $S$ of the prime
divisors of $n$, remove all $p^{a_p}$ with $p\in S$ and insert
$k=\lfloor \sum_{p\in S} b_p/h\rfloor$ distinct unused primes at most $y$.
There are enough since $k\le L/h\le L/c$. The resulting integer is at most
$n$ and has divisor count $\tau(n)2^k/\prod_{p\in S}(a_p+1)\le T(x)$.
Using $k\ge\sum_{p\in S} b_p/h-1$ and choosing precisely the positive
summands gives

$$\sum_{p\mid n} e_p\le h\left(1+\frac{\log(T(x)/\tau(n))}{c}\right),
\qquad e_p=\max\{0,b_p-(h/c)\log(a_p+1)\}.$$

### The uniform upper bound

If $\tau(n)<T(x)/L$, the elementary bound $D(n)\le\tau(n)L^2/4$
already gives $D(n)\le T(x)L/4$. In all other cases the preceding sum
is at most $B=h(1+t/c)$. Since $a_p\le L/c$ and
$\log(1+L/c)\le2t$, each $b_p\le M=B+2ht/c=O(t^2)$.

There are at most $z$ primes below $z$, contributing at most $zM^2$ to
$\sum b_p^2$. For $p\ge z$ and $a_p=1$, we have $b_p^2\le h b_p+M e_p$.
For $a_p\ge2$, $(a_p+1)^2\le 3^{a_p}$ by induction. Choose
$0<\delta<1-\log 3/(2c)$. For large $x$ we have
$h\log 3/(2c)\le(1-\delta)g$. Consequently $e_p\ge\delta b_p$ for
$p\ge z$ with $a_p\ge2$. Summing and using $a_p(a_p+2)\le3a_p^2$ gives

$$\frac{4D(n)}{\tau(n)}\le\sum b_p^2\le hL+zM^2+MB/\delta=(1+o(1))Lt.$$

The errors are uniform since $zM^2=O(L)$ and $MB=O(t^4)$.

### A lower bound at every threshold

Choose any $m\le x$ with $\tau(m)=T(x)$. Then $2m>x$, since
$\tau(2m)>\tau(m)$. The preceding bounds apply to $m$, so the primes
below $z$ contribute at most $zM$ to $\log m$. For all others,
$a_p(a_p+2)(\log p)^2\ge 3g b_p$. Hence

$$F(x)\ge D(m)\ge \tfrac14 T(x) g(L-c-zM).$$

As $zM=O(L/t^2)$, the two bounds prove the limit.

## Lean files

The root theorem in `Solution.lean` is
`maximal_logarithmic_divisor_dispersion_asymptotic`.
`Challenge.lean` contains the comparison statement only. The solution is
independent of it. The project uses Lean 4.35.0 and the Mathlib revision
recorded in the Lake manifest. Build both modules with `lake build`.

## Scope and background

The theorem gives the proposed full asymptotic, including its matching upper
bound. The argument makes no assertion that both maxima have a common
maximizer, or that a particular historical reference was the first to
study this function.

- [Drappeau and Tenenbaum](https://drappeau.perso.math.cnrs.fr/documents/diviseurs-friable.pdf#page=2)
  give the individual log-divisor variance. That identity is used here as background.
- [Sakib's manuscript](https://zenodo.org/records/17032208) also discusses
  the pointwise identity. The extremal ratio compares two separate maxima.
- [Alaoglu and Erdős](https://www.renyi.hu/~p_erdos/1944-03.pdf#page=9)
  study the prime exponents of highly composite numbers. The exchange estimate
  above retains an explicit loss term for integers below the record.
- [Mantovanelli](https://arxiv.org/abs/2608.17045) studies transitions between
  consecutive highly composite numbers. Our estimate compares each integer
  directly with the maximum at a real threshold.
