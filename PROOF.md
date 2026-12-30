# Sharp $p$-adic Dilation Barriers and Optimal Prime-Order Bounds for Erdős Problem #47

> **Status of the original printed problem:** Erdős Problem #47—whether, for every $\delta > 0$ and all sufficiently large $N$, every subset $A \subseteq \{1,\dots,N\}$ with reciprocal sum $R(A) := \sum_{a \in A} \frac{1}{a} > \delta \log N$ contains a subset $S \subseteq A$ with $R(S) = 1$—was **already proved** by Bloom (2021; *J. Eur. Math. Soc.* 2025, formally verified in Lean with Mehta). Subsequent upper bounds on the extremal reciprocal mass
> $$\lambda(N) := \max\Bigl\{ R(A) : A \subseteq \{1,\dots,N\},\; R(B) \neq 1 \text{ for all } B \subseteq A \Bigr\}$$
> were proved by Liu and Sawhney (2024; *IMRN* 2026), giving $\lambda(N) \ll_\varepsilon (\log N)^{4/5+\varepsilon}$, and by Li and Zhang (Dec 2026, `arXiv:2612.04037`), giving $\lambda(N) \le \exp\!\bigl(\sqrt{\log_2 N (\log_3 N - \log_4 N + C)}\bigr)$.
>
> This note does **not** claim to resolve the open gap between $(\log\log N)^2$ and $(\log N)^{o(1)}$ for $\lambda(N)$. Instead, it establishes a self-contained structural and quantitative theory of **prime-order ($p$-adic) obstructions** to unit-fraction representations of $1$ (and of arbitrary integers), sharpening Pomerance's $(\log\log N)^2$ lower bound to its exact constant $\frac{e^\gamma}{2}$ while proving a matching barrier theorem across all prime orderings, all prime powers, and all bounded- or $o(\log\log p)$-wrap-around dilations, together with an exact hand-proved strict separation $\mu(17) > \mu_{\mathrm{rect}}(17)$ at $p = 17$.

---

## 1. Definitions and Main Results

Throughout, $\mathcal{P}$ denotes the set of prime numbers, $\mathbb{N}_{\ge 1} = \{1,2,3,\dots\}$, $\gamma = 0.5772156649\dots$ is the Euler–Mascheroni constant, $H_m := \sum_{k=1}^m \frac{1}{k}$ is the $m$-th harmonic number (with $H_0 = 0$), $\sigma(n) := \sum_{d \mid n} d$ is the sum-of-divisors function, $D(n) := \{d \in \mathbb{N}_{\ge 1} : d \mid n\}$, and $L_y := \operatorname{lcm}(1,2,\dots,y)$ for integers $y \ge 1$. For a finite set $A \subseteq \mathbb{N}_{\ge 1}$, its **reciprocal sum** is $R(A) := \sum_{n \in A} \frac{1}{n}$ (with $R(\varnothing) = 0$). For a prime $p$, $v_p : \mathbb{Q}^\times \to \mathbb{Z}$ denotes the $p$-adic valuation (with $v_p(0) = +\infty$), and $U_p := \{m \in \mathbb{N}_{\ge 1} : p \nmid m\}$.

For any prime power $q = p^e$ ($e \ge 1$) and any integer $x$ with $q \nmid x$, let $(x \bmod q)$ denote the unique representative of $x$ in $\{1,2,\dots,q-1\}$. For $m \in U_p$, $m^{-1}$ denotes its multiplicative inverse modulo $q$.

**Definition 1.1 ($\prec$-obstructed sets).** Let $\prec$ be any linear order on $\mathcal{P}$. For $n \ge 2$, let $P_\prec(n)$ denote the $\prec$-largest prime dividing $n$; for a nonempty finite set $B \subseteq \mathbb{N}_{\ge 2}$, let $P_\prec(B) := \max_\prec \{P_\prec(n) : n \in B\}$. A finite set $A \subseteq \{2,\dots,N\}$ is called **$\prec$-obstructed** if
$$v_{P_\prec(B)}\bigl(R(B)\bigr) < 0 \qquad \text{for every nonempty } B \subseteq A.$$
In particular, every $\prec$-obstructed set satisfies $R(B) \notin \mathbb{Z}$ (and hence $R(B) \neq 1$) for every nonempty $B \subseteq A$. When $\prec$ is the standard order $<$ on $\mathcal{P}$, we call $A$ **top-prime-obstructed** and write $P(n) := P_<(n)$. Define
$$\lambda_\prec(N) := \max\bigl\{ R(A) : A \subseteq \{2,\dots,N\} \text{ is }\prec\text{-obstructed} \bigr\}, \qquad \lambda_{\mathrm{top}}(N) := \lambda_<(N).$$
Both the primes ($\sum_{p \le N} 1/p \sim \log\log N$) and Pomerance's construction (Croot 2000; Bloom 2021, Appendix A; giving $\lambda(N) \gg (\log\log N)^2$ with leading constant $\frac{1}{2}$) are top-prime-obstructed.

**Definition 1.2 (Zero-sum-free sets and dilation norm modulo $q = p^e$).** Let $q = p^e$ ($p \in \mathcal{P}$, $e \ge 1$). A finite set $S \subseteq U_p$ is called **zero-sum-free modulo $q$** (under reciprocals, abbreviated ZSF mod $q$) if no nonempty subset $T \subseteq S$ satisfies $\sum_{m \in T} m^{-1} \equiv 0 \pmod q$ (equivalently, $v_p(R(T)) < e$ for all $\varnothing \ne T \subseteq S$). For any finite $S \subseteq U_p$ and $c \in \{1,\dots,q-1\}$, write $c = p^d c_0$ ($0 \le d < e$, $p \nmid c_0$), set $q_0 := p^{e-d}$, and define the **dilation weight** and **minimal dilation norm** by
$$K_q(S; c) := \frac{1}{p^d} \sum_{m \in S} \bigl(c m^{-1} \bmod q\bigr) = \sum_{m \in S} \bigl(c_0 m^{-1} \bmod q_0\bigr), \qquad \kappa_q(S) := \min_{1 \le c < q} \frac{1}{q} \sum_{m \in S} \bigl(c m^{-1} \bmod q\bigr) = \min_{1 \le c < q} \frac{K_q(S; c)}{q_0}.$$
We call $S$ **rectified modulo $q$** if $\kappa_q(S) < 1$ (equivalently, there exists $c \in \{1,\dots,q-1\}$ with $\sum_{m \in S} (c m^{-1} \bmod q) < q$). Every rectified set modulo $q$ is ZSF modulo $q$. For a prime $p$ and $M \ge 1$, define
$$\mu(p, M) := \max\bigl\{ R(S) : S \subseteq \{1,\dots,M\} \cap U_p \text{ is ZSF mod } p \bigr\}, \qquad \mu(p) := \mu(p, p-1),$$
$$\mu_{\mathrm{rect}}(p) := \max\bigl\{ R(S) : S \subseteq \{1,\dots,p-1\} \text{ is rectified mod } p \bigr\}.$$
For a linear order $\prec$ on $\mathcal{P}$ and a function $\kappa : \mathcal{P} \to [0, \infty)$, let $\mathcal{W}(N; \prec, \kappa)$ denote the family of $\prec$-obstructed sets $A \subseteq \{2,\dots,N\}$ whose squarefree top-prime layers $S_{p,1} := \{n/p : n \in A,\; P_\prec(n) = p,\; p \parallel n\}$ satisfy $\kappa_p(S_{p,1}) \le \kappa(p)$ for all $p \le N$ (with **no** rectification restriction on higher prime-power layers $p^e \parallel n$, $e \ge 2$). Define
$$\lambda_{\prec,\mathrm{rect}}(N) := \max\bigl\{ R(A) : A \in \mathcal{W}(N; \prec, 1^-) \bigr\}, \qquad \lambda_{\mathrm{rect}}(N) := \lambda_{<,\mathrm{rect}}(N),$$
where $\kappa = 1^-$ denotes the strict condition $\kappa_p(S_{p,1}) < 1$, and let $\lambda_{\mathrm{lcm}}(N)$ denote the maximum of $R(A)$ over top-prime-obstructed sets $A = \bigsqcup_{p \le N} p S_p \subseteq \{2,\dots,N\}$ with every prime factor of each $m \in S_p$ strictly less than $p$ and $\operatorname{lcm}(S_p) \cdot R(S_p) < p$ (the class generalizing Pomerance's LCM argument).

Our four main theorems are as follows.

---

**Theorem 1 (Exact Prime-Order Decomposition and Unconditional Higher-Power / Large-Cofactor Reduction).**
Let $\prec$ be any linear order on $\mathcal{P}$ and $A \subseteq \{2,\dots,N\}$. Write $A_p := \{n \in A : P_\prec(n) = p\} = \bigsqcup_{e \ge 1} p^e S_{p,e}$, where every $m \in S_{p,e}$ has all prime factors strictly $\prec$-smaller than $p$ (so $S_{p,e} \subseteq U_p$).
1. *(Exact layerwise equivalence)* $A$ is $\prec$-obstructed if and only if for every prime $p \le N$ and every nonempty $T \subseteq A_p$, $v_p(R(T)) < 0$.
2. *(Prime-power layer necessity, sufficiency, and cross-layer sharpness)* If $A$ is $\prec$-obstructed, then $S_{p,e}$ is ZSF mod $p^e$ for every $p \le N$ and $e \ge 1$. Conversely, if $S_{p,e}$ is ZSF mod $p$ for every $p \le N$ and $e \ge 1$, then $A$ is $\prec$-obstructed. However, requiring only that each $S_{p,e}$ be ZSF mod $p^e$ is insufficient: for $p = 3$, $A_3 = \{3, 9, 18\}$ has $S_{3,1} = \{1\}$ (ZSF mod $3$) and $S_{3,2} = \{1, 2\}$ (ZSF mod $9$), yet $R(A_3) = \frac{1}{3} + \frac{1}{9} + \frac{1}{18} = \frac{1}{2}$ satisfies $v_3(R(A_3)) = 0$.
3. *(Unconditional elimination of $e \ge 2$ and $m > p$)* For every linear order $\prec$ and every $\prec$-obstructed set $A \subseteq \{2,\dots,N\}$ (with no rectification assumption),
   $$|S_{p,e}| \le p^e - 1 \quad (\forall p \in \mathcal{P},\; e \ge 1), \qquad \sum_{p \le N} \sum_{e \ge 2} \frac{R(S_{p,e})}{p^e} < 3, \qquad \sum_{\substack{m \in S_{p,1} \\ m > p}} \frac{1}{m} < \frac{p-1}{p} < 1.$$
   Consequently, uniformly over all linear orderings $\prec$ of $\mathcal{P}$,
   $$\lambda_\prec(N) \le \sum_{p \le N} \frac{\mu\bigl(p, \min(p-1, \lfloor N/p \rfloor)\bigr)}{p} + \sum_{p \le N} \frac{1}{p} + 3,$$
   while for the standard ordering $<$,
   $$\lambda(N) \ge \lambda_{\mathrm{top}}(N) \ge \sum_{p \le \sqrt{N}} \frac{\mu(p)}{p}.$$

---

**Theorem 2 (Master Dilation Inequality and Exact Equality Characterization).**
Let $q = p^e$ ($p \in \mathcal{P}$, $e \ge 1$), let $S \subseteq U_p$ be any finite set (with no upper bound on $\max S$ and no zero-sum-free hypothesis), and let $c \in \{1,\dots,q-1\}$. Write $c = p^d c_0$ with $0 \le d < e$ and $p \nmid c_0$, set $q_0 := p^{e-d}$, and let $K := K_q(S; c)$.
1. *(Exact dilation bound)*
   $$R(S) \le \frac{\min(\sigma(c_0), K)}{c_0} + \frac{K - \min(\sigma(c_0), K)}{c_0 + q_0}.$$
2. *(Universal bound via $\kappa_q$)* In all cases,
   $$R(S) \le \max_{1 \le a < q} \frac{\sigma(a)}{a} + \kappa_q(S).$$
   Moreover, if $K \le \sigma(c_0)$, then $R(S) \le \frac{K}{c_0} \le \frac{\sigma(c_0)}{c_0}$ (with no additive wrap-around term).
3. *(Exact equality criterion)* Equality holds in (1) if and only if:
   - when $K \le \sigma(c_0)$: $S \subseteq D(c_0)$;
   - when $K > \sigma(c_0)$: $D(c_0) \subseteq S$ and every $m \in S \setminus D(c_0)$ satisfies $m \cdot (c_0 m^{-1} \bmod q_0) = c_0 + q_0$ (in particular, $m \mid (c_0 + q_0)$).
4. *(LCM-bounded sets are rectified)* Every finite $S \subseteq U_p$ satisfying $\operatorname{lcm}(S) \cdot R(S) < q$ satisfies $\kappa_q(S) < 1$ via $c := \operatorname{lcm}(S) \bmod q \in \{1,\dots,q-1\}$.

---

**Theorem 3 (Sharp Asymptotic $\frac{e^\gamma}{2}(\log\log N)^2 + O(\log\log N)$ and Improved Lower Bound for $\lambda(N)$).**
1. *(Universal upper bound for $\kappa$-wrapped prime-order obstructions)* For every linear order $\prec$ on $\mathcal{P}$, every function $\kappa : \mathcal{P} \to [0,\infty)$, and every integer $N \ge 3$,
   $$\sup_{A \in \mathcal{W}(N; \prec, \kappa)} R(A) \le \frac{e^\gamma}{2} (\log\log N)^2 + \sum_{p \le N} \frac{\kappa(p)}{p} + O(\log\log N),$$
   where the implied constant in $O(\log\log N)$ is absolute (independent of $\prec$, $\kappa$, and $N$).
2. *(Explicit optimal divisor-layer lower bound for Erdős Problem #47)* For every integer $N \ge 2$, define
   $$A^*(N) := \bigcup_{p \le N} \bigl\{ p \cdot d : d \mid L_{y(p)} \bigr\}, \qquad y(p) := \max\bigl\{ y \ge 1 : \sigma(L_y) < p \text{ and } p \cdot L_y \le N \bigr\}$$
   (taking the $p$-layer to be empty if no $y \ge 1$ satisfies both inequalities; in fact $y = 1$ succeeds for every $p \le N$). Then $A^*(N) \subseteq \{2,\dots,N\}$ is LCM-bounded and top-prime-obstructed (hence no nonempty subset $B \subseteq A^*(N)$ has $R(B) \in \mathbb{Z}$, and in particular $R(B) \neq 1$), and, for all $N \ge 3$,
   $$\lambda(N) \ge \lambda_{\mathrm{lcm}}(N) \ge R\bigl(A^*(N)\bigr) \ge \frac{e^\gamma}{2} (\log\log N)^2 - O(\log\log N).$$
3. *(Exact sharp asymptotic across all prime orderings)* For all $N \ge 3$, we have $\lambda_{\mathrm{lcm}}(N) \le \lambda_{\mathrm{rect}}(N) \le \sup_{\prec} \lambda_{\prec,\mathrm{rect}}(N)$, and each of these three quantities equals $\frac{e^\gamma}{2} (\log\log N)^2 + O(\log\log N)$. More generally, for every function $\kappa : \mathcal{P} \to [0,\infty)$ with $\kappa(p) = o(\log\log p)$,
   $$\sup_{\prec} \sup_{A \in \mathcal{W}(N; \prec, \kappa)} R(A) \le \Bigl(\frac{e^\gamma}{2} + o(1)\Bigr) (\log\log N)^2,$$
   with equality whenever $\kappa(p) \ge 1$ for all sufficiently large $p$.

---

**Theorem 4 (Strict Separation $\mu(17) > \mu_{\mathrm{rect}}(17)$ and Necessary Blow-Up of Dilation Norm).**
1. *(Hand-proved strict separation at $p = 17$)* The set $S_{17} := \{1,2,3,7,8\} \subseteq \{1,\dots,16\}$ is zero-sum-free modulo $17$ with $R(S_{17}) = \frac{353}{168} = 2.1011904\dots$ and minimal dilation norm $\kappa_{17}(S_{17}) = \frac{25}{17} > 1$, whereas every rectified subset of $\{1,\dots,16\}$ modulo $17$ satisfies $R(S) \le \frac{21}{10} = 2.1$, attained by $\{1,2,3,6,10\}$ at $c = 6$. Thus
   $$\mu_{\mathrm{rect}}(17) = \frac{21}{10} < \frac{353}{168} \le \mu(17)$$
   (and exhaustive verification confirms $\mu(17) = \frac{353}{168}$, while $\mu(p) = \mu_{\mathrm{rect}}(p)$ for every other prime $p \le 47$).
2. *(Necessary dilation blow-up to beat $\frac{e^\gamma}{2}(\log\log N)^2$)* If a sequence of $\prec_N$-obstructed sets $A_N \subseteq \{2,\dots,N\}$ satisfies $\limsup_{N \to \infty} \frac{R(A_N)}{(\log\log N)^2} > \frac{e^\gamma}{2}$, then its squarefree layers $S_{p,1}^{(N)}$ must satisfy
   $$\limsup_{N \to \infty} \frac{1}{(\log\log N)^2} \sum_{p \le N} \frac{\kappa_p\bigl(S_{p,1}^{(N)}\bigr)}{p} > 0,$$
   and in particular $\sup_{N,\, 3 \le p \le N} \frac{\kappa_p(S_{p,1}^{(N)})}{\log\log p} > 0$.

---

## 2. Proof of Theorem 1

We begin with the elementary pigeonhole bound on the Davenport constant of cyclic groups.

**Lemma 2.1 (Davenport bound for $\mathbb{Z}/m\mathbb{Z}$).** Let $m \ge 1$ and let $x_1, \dots, x_m \in \mathbb{Z}/m\mathbb{Z}$ be any $m$ (not necessarily distinct) elements. Then there exists a nonempty subset $I \subseteq \{1,\dots,m\}$ with $\sum_{i \in I} x_i \equiv 0 \pmod m$.

*Proof.* Consider the $m + 1$ prefix sums $s_k := \sum_{i=1}^k x_i \bmod m$ for $0 \le k \le m$ (with $s_0 = 0$). By the pigeonhole principle, two indices $0 \le j < k \le m$ satisfy $s_j \equiv s_k \pmod m$. Setting $I := \{j+1, \dots, k\} \neq \varnothing$ gives $\sum_{i \in I} x_i = s_k - s_j \equiv 0 \pmod m$. $\square$

### Proof of Theorem 1

**Part 1.** Suppose $A$ is $\prec$-obstructed. For any prime $p \le N$ and any nonempty $T \subseteq A_p$, every $n \in T$ satisfies $P_\prec(n) = p$, so $P_\prec(T) = p$ and therefore $v_p(R(T)) = v_{P_\prec(T)}(R(T)) < 0$.

Conversely, assume that $v_p(R(T)) < 0$ for every prime $p \le N$ and every nonempty $T \subseteq A_p$. Let $B \subseteq A$ be any nonempty subset, and let $p := P_\prec(B)$. Partition $B = B_p \sqcup B_{<p}$, where $B_p := B \cap A_p$ and $B_{<p} := B \setminus B_p$. By definition of $p = P_\prec(B)$, $B_p$ is nonempty, so by hypothesis $v_p(R(B_p)) < 0$. On the other hand, every $n \in B_{<p}$ has all of its prime factors strictly $\prec$-smaller than $p$, hence $p \nmid n$, so $v_p(1/n) = 0$ for every $n \in B_{<p}$, and therefore $v_p(R(B_{<p})) \ge 0$. By the non-Archimedean (ultrametric) strict triangle inequality for $v_p$, since $v_p(R(B_p)) < 0 \le v_p(R(B_{<p}))$,
$$v_p\bigl(R(B)\bigr) = v_p\bigl(R(B_p) + R(B_{<p})\bigr) = \min\bigl(v_p(R(B_p)),\, v_p(R(B_{<p}))\bigr) = v_p\bigl(R(B_p)\bigr) < 0.$$
Hence $A$ is $\prec$-obstructed.

**Part 2.** If $A$ is $\prec$-obstructed, then for any prime $p \le N$, any $e \ge 1$, and any nonempty $T \subseteq S_{p,e}$, the set $p^e T \subseteq A_p$ satisfies $0 > v_p(R(p^e T)) = v_p(p^{-e} R(T)) = -e + v_p(R(T))$, so $v_p(R(T)) < e$. Since $p \nmid m$ for all $m \in T$, clearing denominators by $M := \prod_{m \in T} m \in U_p$ shows that $v_p(R(T)) < e$ is equivalent to $p^e \nmid M \cdot R(T)$, which is equivalent to $\sum_{m \in T} m^{-1} \not\equiv 0 \pmod{p^e}$. Thus $S_{p,e}$ is ZSF mod $p^e$.

Conversely, suppose $S_{p,e}$ is ZSF mod $p$ for every $p \le N$ and $e \ge 1$. For any prime $p \le N$ and any nonempty $T \subseteq A_p$, let $e^* := \max\{e \ge 1 : T \cap p^e S_{p,e} \neq \varnothing\}$. Write $T = p^{e^*} T_{e^*} \sqcup T'$, where $T_{e^*} \subseteq S_{p,e^*}$ is nonempty and every $n \in T'$ satisfies $v_p(n) \le e^* - 1$. Since $S_{p,e^*}$ is ZSF mod $p$, we have $v_p(R(T_{e^*})) = 0$, so $v_p(R(p^{e^*} T_{e^*})) = -e^*$. Meanwhile, every $n \in T'$ has $v_p(1/n) \ge -(e^* - 1)$, so $v_p(R(T')) \ge -(e^* - 1) > -e^*$. By the ultrametric strict triangle inequality, $v_p(R(T)) = -e^* < 0$. By Part 1, $A$ is $\prec$-obstructed.

For the sharpness counterexample, take $p = 3$ and $A_3 = \{3, 9, 18\}$ under the standard order $<$. Here $S_{3,1} = \{1\}$ (ZSF mod $3$ since $1 \not\equiv 0 \pmod 3$) and $S_{3,2} = \{1, 2\}$ (ZSF mod $9$ since $1^{-1} \equiv 1$, $2^{-1} \equiv 5$, and $1 + 5 = 6 \not\equiv 0 \pmod 9$). Yet
$$R(A_3) = \frac{1}{3} + \frac{1}{9} + \frac{1}{18} = \frac{6 + 2 + 1}{18} = \frac{9}{18} = \frac{1}{2},$$
which has $v_3(1/2) = 0$.

**Part 3.** Let $A \subseteq \{2,\dots,N\}$ be $\prec$-obstructed. By Part 2, each $S_{p,e}$ is ZSF mod $p^e$. Applying Lemma 2.1 to the multiset $\{m^{-1} \bmod p^e : m \in S_{p,e}\}$ in $\mathbb{Z}/p^e\mathbb{Z}$ immediately forces $|S_{p,e}| \le p^e - 1$.

For the large-cofactor bound at $e = 1$, every element $m \in S_{p,1}$ with $m > p$ satisfies $\frac{1}{m} < \frac{1}{p}$, and there are at most $|S_{p,1}| \le p - 1$ such elements, so
$$\sum_{\substack{m \in S_{p,1} \\ m > p}} \frac{1}{m} \le \frac{|S_{p,1}|}{p+1} \le \frac{p-1}{p+1} < \frac{p-1}{p} < 1.$$

For the higher prime-power layers ($e \ge 2$), since $S_{p,e}$ consists of at most $p^e - 1$ distinct positive integers,
$$R(S_{p,e}) \le \sum_{k=1}^{p^e - 1} \frac{1}{k} = H_{p^e - 1} \le 1 + \int_1^{p^e - 1} \frac{dt}{t} = 1 + \log(p^e - 1) < e \log p + 1.$$
Summing over $e \ge 2$ for a fixed prime $p$, using the geometric identities $\sum_{e=2}^\infty p^{-e} = \frac{1}{p(p-1)}$ and $\sum_{e=2}^\infty e p^{-e} = \frac{2p-1}{p(p-1)^2}$, we obtain
$$\sum_{e=2}^\infty \frac{R(S_{p,e})}{p^e} < \frac{(2p-1)\log p}{p(p-1)^2} + \frac{1}{p(p-1)} =: T(p).$$
We compute the first four terms directly (using $\log 2 < 0.69315$, $\log 3 < 1.09862$, $\log 5 < 1.60944$, $\log 7 < 1.94592$):
- $T(2) = \frac{3\log 2}{2} + \frac{1}{2} < 1.53973$,
- $T(3) = \frac{5\log 3}{12} + \frac{1}{6} < 0.62443$,
- $T(5) = \frac{9\log 5}{80} + \frac{1}{20} < 0.23107$,
- $T(7) = \frac{13\log 7}{252} + \frac{1}{42} < 0.12420$,

whose sum is less than $2.51943$. For every prime $p \ge 11$, $p$ is odd so $p - 1 = 2k$ with integer $k \ge 5$; moreover $2p - 1 < 2p$, $\frac{1}{p(p-1)} < \frac{1}{(p-1)^2}$, and $p = (p-1) + 1 \le \frac{11}{10}(p-1) < \frac{9}{8}(p-1)$. Thus
$$T(p) < \frac{2\log p + 1}{(p-1)^2} < f(p-1), \qquad f(x) := \frac{2\log\bigl(\frac{9}{8}x\bigr) + 1}{x^2}.$$
For all $x \ge 1$, $f'(x) = -\frac{4\log(\frac{9}{8}x)}{x^3} < 0$, so $f$ is strictly decreasing on $[1,\infty)$. Hence for every integer $k \ge 5$, $f(2k) \le \frac{1}{2}\int_{2k-2}^{2k} f(x)\,dx$, and summing over $k \ge 5$ yields
$$\sum_{p \ge 11} T(p) \le \sum_{k=5}^\infty f(2k) \le \frac{1}{2} \int_8^\infty \frac{2\log\bigl(\frac{9}{8}x\bigr) + 1}{x^2}\,dx = \frac{1}{2}\left[-\frac{2\log\bigl(\frac{9}{8}x\bigr) + 3}{x}\right]_8^\infty = \frac{2\log 9 + 3}{16} < 0.46216,$$
since $\log 9 = 2\log 3 < 2.19723$. Adding both parts gives
$$\sum_{p \le N} \sum_{e \ge 2} \frac{R(S_{p,e})}{p^e} < 2.51943 + 0.46216 = 2.98159 < 3.$$

Finally, splitting $R(A) = \sum_{p \le N} \frac{1}{p} R(S_{p,1}) + \sum_{p \le N} \sum_{e \ge 2} \frac{R(S_{p,e})}{p^e}$ and splitting each $S_{p,1}$ at $m \le p - 1$ versus $m > p$ (noting that $S_{p,1} \cap \{1,\dots,p-1\}$ is ZSF mod $p$ and contained in $\{1,\dots,\min(p-1, \lfloor N/p \rfloor)\}$) yields
$$\lambda_\prec(N) \le \sum_{p \le N} \frac{\mu\bigl(p, \min(p-1, \lfloor N/p \rfloor)\bigr)}{p} + \sum_{p \le N} \frac{1}{p} + 3.$$
Conversely, for the standard order $<$, choose for each prime $p \le \sqrt{N}$ a set $S_p \subseteq \{1,\dots,p-1\}$ that is ZSF mod $p$ with $R(S_p) = \mu(p)$, and set $A := \bigcup_{p \le \sqrt{N}} p S_p$. Every $n = pm \in A$ satisfies $n \le p(p-1) < p^2 \le N$ and $P(n) = p$ (since every prime factor of $m \le p-1$ is $< p$), so the layers $A_p = p S_p$ are pairwise disjoint and satisfy $v_p(R(T)) = -1 < 0$ for all nonempty $T \subseteq A_p$. By Part 1, $A$ is top-prime-obstructed, giving $\lambda(N) \ge \lambda_{\mathrm{top}}(N) \ge R(A) = \sum_{p \le \sqrt{N}} \frac{\mu(p)}{p}$. $\square$

---

## 3. Proof of Theorem 2

Let $q = p^e$, $c = p^d c_0$ ($0 \le d < e$, $p \nmid c_0$), $q_0 = p^{e-d} \ge p$, and $S \subseteq U_p$. First verify the two expressions for $K_q(S; c)$: for any $m \in U_p$, let $r_m := (c_0 m^{-1} \bmod q_0) \in \{1,\dots,q_0 - 1\}$. Since $m r_m \equiv c_0 \pmod{q_0}$, multiplying by $p^d$ gives $m (p^d r_m) \equiv p^d c_0 = c \pmod{p^e}$. Because $1 \le p^d r_m \le p^d(q_0 - 1) = q - p^d < q$, we have $(c m^{-1} \bmod q) = p^d r_m$ identically. Thus $K := K_q(S; c) = \sum_{m \in S} r_m$ and $\frac{K}{q_0} = \frac{1}{q} \sum_{m \in S} (c m^{-1} \bmod q)$.

**Part 1.** Partition $S = S_0 \sqcup S_+$, where
$$S_0 := \{m \in S : m r_m = c_0\}, \qquad S_+ := \{m \in S : m r_m \neq c_0\}.$$
For every $m \in S_0$, we have $m \mid c_0$ and $r_m = c_0 / m$, so $S_0 \subseteq D(c_0)$ and the integers $r_m$ ($m \in S_0$) are distinct divisors of $c_0$. (Conversely, if $m \in S \cap D(c_0)$, then $1 \le c_0 / m \le c_0 < q_0$ and $m(c_0 / m) = c_0$, so $r_m = c_0 / m$ and $m \in S_0$; hence $S_0 = S \cap D(c_0)$.) Writing $W_0 := \sum_{m \in S_0} r_m$ and $W_+ := \sum_{m \in S_+} r_m = K - W_0$, we have
$$0 \le W_0 \le \min\bigl(\sigma(c_0),\, K\bigr), \qquad R(S_0) = \sum_{m \in S_0} \frac{1}{m} = \sum_{m \in S_0} \frac{r_m}{c_0} = \frac{W_0}{c_0}.$$
For every $m \in S_+$, we have $m r_m \equiv c_0 \pmod{q_0}$ with $m r_m \ge 1$ and $m r_m \neq c_0$. Since $1 \le c_0 < q_0$ implies $c_0 - q_0 < 0$, the integer $m r_m$ must satisfy $m r_m \ge c_0 + q_0$, whence $\frac{1}{m} \le \frac{r_m}{c_0 + q_0}$. Summing over $m \in S_+$ gives
$$R(S_+) = \sum_{m \in S_+} \frac{1}{m} \le \frac{W_+}{c_0 + q_0} = \frac{K - W_0}{c_0 + q_0}.$$
Adding $R(S_0)$ and $R(S_+)$,
$$R(S) \le \frac{W_0}{c_0} + \frac{K - W_0}{c_0 + q_0} = \frac{K}{c_0 + q_0} + W_0 \left(\frac{1}{c_0} - \frac{1}{c_0 + q_0}\right). \tag{3.1}$$
Because $\frac{1}{c_0} - \frac{1}{c_0 + q_0} = \frac{q_0}{c_0(c_0 + q_0)} > 0$, the right-hand side of (3.1) is strictly increasing in $W_0$. Substituting $W_0 \le \min(\sigma(c_0), K)$ yields
$$R(S) \le \frac{\min(\sigma(c_0), K)}{c_0} + \frac{K - \min(\sigma(c_0), K)}{c_0 + q_0}. \tag{3.2}$$

**Part 2.** If $K \le \sigma(c_0)$, then (3.2) reads $R(S) \le \frac{K}{c_0} \le \frac{\sigma(c_0)}{c_0}$. If $K > \sigma(c_0)$, then (3.2) gives
$$R(S) \le \frac{\sigma(c_0)}{c_0} + \frac{K - \sigma(c_0)}{c_0 + q_0} < \frac{\sigma(c_0)}{c_0} + \frac{K}{q_0} = \frac{\sigma(c_0)}{c_0} + \frac{1}{q}\sum_{m \in S} (c m^{-1} \bmod q).$$
Since $1 \le c_0 \le c < q$, we have $\frac{\sigma(c_0)}{c_0} \le \max_{1 \le a < q} \frac{\sigma(a)}{a}$ in both cases. Choosing $c \in \{1,\dots,q-1\}$ attaining $\kappa_q(S)$ gives $R(S) \le \max_{1 \le a < q} \frac{\sigma(a)}{a} + \kappa_q(S)$.

**Part 3.** Equality holds in (3.2) if and only if equality holds both in $W_0 \le \min(\sigma(c_0), K)$ and in $\frac{1}{m} \le \frac{r_m}{c_0 + q_0}$ for every $m \in S_+$.
- When $K \le \sigma(c_0)$, equality $W_0 = K$ means $W_+ = 0$, i.e. $S_+ = \varnothing$, which is equivalent to $S = S_0 \subseteq D(c_0)$ (and conversely $S \subseteq D(c_0)$ implies $S_+ = \varnothing$, $W_0 = K$, and exact equality).
- When $K > \sigma(c_0)$, equality $W_0 = \sigma(c_0)$ holds if and only if $S_0 = D(c_0)$ (i.e. $D(c_0) \subseteq S$), and equality in $R(S_+) \le \frac{W_+}{c_0 + q_0}$ holds if and only if $m r_m = c_0 + q_0$ for every $m \in S \setminus D(c_0)$.

For example, at $q = p = 7$, $c = 2$ ($\sigma(2) = 3$, $c + p = 9$), $S = \{1,2,3\}$ has $S_0 = \{1,2\} = D(2)$ and $S_+ = \{3\}$ with $3 \cdot r_3 = 3 \cdot 3 = 9 = c + p$, achieving exact equality $R(S) = \frac{11}{6} = \frac{3}{2} + \frac{3}{9}$. Likewise at $q = p = 43$, $c = 12$ ($\sigma(12) = 28$, $c + p = 55$), $S = \{1,2,3,4,5,6,12\}$ has $S_0 = D(12)$ and $S_+ = \{5\}$ with $5 \cdot r_5 = 5 \cdot 11 = 55 = c + p$, achieving exact equality $R(S) = \frac{38}{15} = \frac{28}{12} + \frac{11}{55}$.

**Part 4.** Suppose $S \subseteq U_p$ is finite, nonempty, and satisfies $L \cdot R(S) < q$, where $L := \operatorname{lcm}(S)$. Since $p \nmid m$ for all $m \in S$, we have $p \nmid L$, so $c := (L \bmod q) \in \{1,\dots,q-1\}$ is well-defined. For each $m \in S$, the integer $L / m$ satisfies $1 \le L/m \le \sum_{n \in S} (L/n) = L \cdot R(S) < q$, and $m \cdot (L/m) = L \equiv c \pmod q$. Hence $(c m^{-1} \bmod q) = L/m$ for every $m \in S$, and
$$\kappa_q(S) \le \frac{1}{q} \sum_{m \in S} (c m^{-1} \bmod q) = \frac{L \cdot R(S)}{q} < 1.$$
(If $S = \varnothing$, $\kappa_q(\varnothing) = 0 < 1$ trivially.) $\square$

---

## 4. Elementary Chebyshev–Gronwall–Mertens Lemma and Proof of Theorem 3

We cite only the two classical elementary theorems of Mertens (1874; see e.g. Hardy and Wright, *An Introduction to the Theory of Numbers*, Theorems 427 and 429):
$$\sum_{p \le x} \frac{1}{p} = \log\log x + B_1 + O\!\left(\frac{1}{\log x}\right) \quad (x \ge 2), \tag{M2}$$
$$\prod_{p \le x} \left(1 - \frac{1}{p}\right)^{-1} = e^\gamma \log x + O(1) \quad (x \ge 2). \tag{M3}$$
Everything else in Lemma 4.1 below is proved from scratch.

**Lemma 4.1 (Self-contained Chebyshev, Gronwall, and Stieltjes bounds).**
1. *(Chebyshev bounds)* Let $\vartheta(x) := \sum_{p \le x} \log p$ and $\psi(y) := \log L_y = \sum_{p^k \le y} \log p$. Then $\vartheta(x) \le (\log 4) x$ for all real $x \ge 1$, $\log L_y = \psi(y) \le \bigl(\log 4 + \frac{4}{e}\bigr) y < 3y$ for all integers $y \ge 1$, and $\pi(y) \le \frac{4y}{\log y}$ for all integers $y \ge 16$.
2. *(Gronwall bounds)* There exists an absolute constant $C_1 > 0$ such that:
   - $\frac{\sigma(c)}{c} \le e^\gamma \log\log c + C_1$ for all integers $c \ge 3$;
   - $\frac{\sigma(L_y)}{L_y} \ge e^\gamma \log y - C_1$ for all integers $y \ge 2$.
3. *(Prime-reciprocal log-log sum)* For all real $x \ge 3$,
   $$\sum_{3 \le p \le x} \frac{\log\log p}{p} = \frac{1}{2}(\log\log x)^2 + O(1).$$

*Proof.*
**Part 1.** We first prove $\vartheta(n) \le (\log 4) n$ for all integers $n \ge 1$ by strong induction on $n$. For $n = 1$, $\vartheta(1) = 0 \le \log 4$; for $n = 2$, $\vartheta(2) = \log 2 < 2\log 4$. If $n = 2m$ ($m \ge 2$) is even, $2m$ is composite so $\vartheta(2m) = \vartheta(2m-1) \le (\log 4)(2m-1) < (\log 4)(2m)$. If $n = 2m + 1$ ($m \ge 1$) is odd, every prime $q$ in $(m+1, 2m+1]$ divides $(2m+1)!$ but not $m!(m+1)!$, hence divides $\binom{2m+1}{m}$. Since $2\binom{2m+1}{m} = \binom{2m+1}{m} + \binom{2m+1}{m+1} \le (1+1)^{2m+1} = 2^{2m+1}$, we have $\binom{2m+1}{m} \le 4^m$, so
$$\vartheta(2m+1) - \vartheta(m+1) = \sum_{m+1 < q \le 2m+1} \log q \le \log\binom{2m+1}{m} \le m\log 4.$$
By the induction hypothesis $\vartheta(m+1) \le (m+1)\log 4$, whence $\vartheta(2m+1) \le (2m+1)\log 4$. For real $x \ge 1$, $\vartheta(x) = \vartheta(\lfloor x \rfloor) \le (\log 4)\lfloor x \rfloor \le (\log 4)x$.

Next, for $y = 1$, $\psi(1) = 0 < 3$. For integers $y \ge 2$, every prime power $q^k \le y$ satisfies $1 \le k \le \lfloor \log_2 y \rfloor$ and $q \le y^{1/k}$, so
$$\log L_y = \psi(y) = \sum_{k=1}^{\lfloor \log_2 y \rfloor} \vartheta(y^{1/k}) \le (\log 4)\left(y + \sum_{k=2}^{\lfloor \log_2 y \rfloor} y^{1/k}\right) \le (\log 4)\bigl(y + \sqrt{y}\log_2 y\bigr).$$
The function $g(t) := \frac{\log t}{\sqrt{t}}$ on $[1,\infty)$ has derivative $g'(t) = \frac{1 - \frac{1}{2}\log t}{t^{3/2}}$, attaining its global maximum $g(e^2) = \frac{2}{e}$. Therefore $\sqrt{y}\log_2 y = \frac{\sqrt{y}\log y}{\log 2} \le \frac{2}{e\log 2} y$, and since $\frac{2\log 4}{e\log 2} = \frac{4}{e}$,
$$\log L_y \le \left(\log 4 + \frac{4}{e}\right) y < (1.387 + 1.472)y = 2.859 y < 3y.$$

For $\pi(y)$ when $y \ge 16$, split primes $q \le y$ at $\sqrt{y}$:
$$\pi(y) = \pi(\sqrt{y}) + \sum_{\sqrt{y} < q \le y} 1 \le \sqrt{y} + \frac{\vartheta(y)}{\log\sqrt{y}} \le \sqrt{y} + \frac{(2\log 4)y}{\log y}.$$
Since $\frac{\sqrt{y}}{\log y}$ is increasing for $y > e^2$, we have $\frac{\sqrt{y}}{\log y} \ge \frac{4}{\log 16} = \frac{1}{\log 2} > 1.442$ for all $y \ge 16$, so $(4 - 2\log 4)\frac{y}{\log y} > 1.227 \cdot 1.442\sqrt{y} > 1.76\sqrt{y} > \sqrt{y}$, giving $\pi(y) \le \frac{4y}{\log y}$.

**Part 2.** For the upper bound, let $c \ge 3$. For $3 \le c \le 15$, $\frac{\sigma(c)}{c} \le 2.4$ is bounded by a constant, so assume $c \ge 16$ and set $y := \log c > 2.77$. Since $\frac{\sigma(q^a)}{q^a} = \frac{1 - q^{-(a+1)}}{1 - q^{-1}} < (1 - q^{-1})^{-1}$ for every prime power $q^a$,
$$\frac{\sigma(c)}{c} < \prod_{q \mid c} \left(1 - \frac{1}{q}\right)^{-1} \le \prod_{q \le y} \left(1 - \frac{1}{q}\right)^{-1} \cdot \prod_{\substack{q \mid c \\ q > y}} \left(1 - \frac{1}{q}\right)^{-1}.$$
Let $r$ be the number of distinct primes $q > y$ dividing $c$. Then $c \ge \prod_{q \mid c,\, q > y} q > y^r$, so $r < \frac{\log c}{\log y} = \frac{y}{\log y}$. Using $(1 - 1/y)^{-1} = \exp\bigl(-\log(1 - 1/y)\bigr) \le \exp\bigl(\frac{2}{y}\bigr)$ (valid since $-\log(1-u) \le 2u$ for $0 \le u \le \frac{1}{2}$, and $1/y < 0.37$),
$$\prod_{\substack{q \mid c \\ q > y}} \left(1 - \frac{1}{q}\right)^{-1} \le \left(1 - \frac{1}{y}\right)^{-r} \le \exp\!\left(\frac{2r}{y}\right) < \exp\!\left(\frac{2}{\log y}\right) = 1 + O\!\left(\frac{1}{\log y}\right).$$
Multiplying by (M3), $\prod_{q \le y} (1 - 1/q)^{-1} = e^\gamma \log y + O(1)$, gives
$$\frac{\sigma(c)}{c} \le \bigl(e^\gamma \log y + O(1)\bigr)\left(1 + O\!\left(\frac{1}{\log y}\right)\right) = e^\gamma \log y + O(1) = e^\gamma \log\log c + O(1).$$

For the lower bound on $\frac{\sigma(L_y)}{L_y}$, it suffices to prove the bound for $y \ge 16$ (finitely many $2 \le y \le 15$ are absorbed into $C_1$). Write $L_y = \prod_{q \le y} q^{a_q}$ where $a_q = \lfloor \log y / \log q \rfloor$, so $q^{a_q + 1} > y$ for every prime $q \le y$. Thus
$$\frac{\sigma(L_y)}{L_y} = \prod_{q \le y} \frac{1 - q^{-(a_q+1)}}{1 - q^{-1}} > \left(1 - \frac{1}{y}\right)^{\pi(y)} \prod_{q \le y} \left(1 - \frac{1}{q}\right)^{-1}.$$
By Bernoulli's inequality $(1 - u)^n \ge 1 - nu$ and Part 1 ($\pi(y) \le \frac{4y}{\log y}$ for $y \ge 16$),
$$\left(1 - \frac{1}{y}\right)^{\pi(y)} \ge 1 - \frac{\pi(y)}{y} \ge 1 - \frac{4}{\log y}.$$
Multiplying by (M3) gives
$$\frac{\sigma(L_y)}{L_y} \ge \left(1 - \frac{4}{\log y}\right)\bigl(e^\gamma \log y + O(1)\bigr) = e^\gamma \log y + O(1).$$

**Part 3.** Let $M(t) := \sum_{3 \le p \le t} \frac{1}{p}$. By (M2), $M(t) = \log\log t + B_1' + E(t)$ for $t \ge 3$, where $B_1' = B_1 - \frac{1}{2}$ and $E(t) = O(1/\log t)$. Integrating by parts (Stieltjes integration on $[3^-, x]$),
$$\sum_{3 \le p \le x} \frac{\log\log p}{p} = (\log\log x)\,M(x) - \int_3^x \frac{M(t)}{t\log t}\,dt.$$
Now
$$(\log\log x)\,M(x) = (\log\log x)^2 + B_1'\log\log x + O\!\left(\frac{\log\log x}{\log x}\right),$$
while
$$\int_3^x \frac{M(t)}{t\log t}\,dt = \left[\frac{1}{2}(\log\log t)^2 + B_1'\log\log t\right]_3^x + \int_3^x \frac{E(t)}{t\log t}\,dt = \frac{1}{2}(\log\log x)^2 + B_1'\log\log x + O(1),$$
since $\int_3^\infty \frac{dt}{t(\log t)^2} = \frac{1}{\log 3} < \infty$. Subtracting cancels the $B_1'\log\log x$ terms and gives $\frac{1}{2}(\log\log x)^2 + O(1)$. $\square$

---

### Proof of Theorem 3

**Part 1 (Upper bound).** Let $\prec$ be any linear order on $\mathcal{P}$, $\kappa : \mathcal{P} \to [0,\infty)$, and $A \in \mathcal{W}(N; \prec, \kappa)$ with $N \ge 3$. Decompose $A = \bigsqcup_{p \le N} \bigsqcup_{e \ge 1} p^e S_{p,e}$ as in Theorem 1. By Theorem 1(3), the contribution of all $e \ge 2$ layers is $< 3$. For each $e = 1$ layer $S_{p,1}$ ($p \le N$), Theorem 2(2) with $q = p$ gives
$$R(S_{p,1}) \le \max_{1 \le a < p} \frac{\sigma(a)}{a} + \kappa_p(S_{p,1}) \le \max_{1 \le a < p} \frac{\sigma(a)}{a} + \kappa(p).$$
For $p = 2$, $\max_{a < 2} \frac{\sigma(a)}{a} = 1$. For $p \ge 3$, every $a \in \{1,\dots,p-1\}$ satisfies $\frac{\sigma(a)}{a} \le \max(3/2,\, e^\gamma \log\log p + C_1) \le e^\gamma \log\log p + C_2$ by Lemma 4.1(2) (with an absolute constant $C_2$). Dividing by $p$ and summing over $p \le N$, using (M2) and Lemma 4.1(3),
\begin{align*}
R(A) &= \sum_{p \le N} \frac{R(S_{p,1})}{p} + \sum_{p \le N} \sum_{e \ge 2} \frac{R(S_{p,e})}{p^e} \\
&\le \frac{1 + \kappa(2)}{2} + \sum_{3 \le p \le N} \frac{e^\gamma \log\log p + C_2 + \kappa(p)}{p} + 3 \\
&= \frac{e^\gamma}{2}(\log\log N)^2 + \sum_{p \le N} \frac{\kappa(p)}{p} + O(\log\log N),
\end{align*}
with an absolute implied constant independent of $\prec$, $\kappa$, and $N$.

**Part 2 (Lower bound).** Let $N \ge 2$ and consider $A^*(N) = \bigcup_{p \le N} p \cdot D(L_{y(p)})$ as defined in Theorem 3(2).
First, for every prime $p \le N$, $y = 1$ satisfies $L_1 = 1$, $\sigma(L_1) = 1 < p$, and $p \cdot L_1 = p \le N$, so $y(p) \ge 1$ is well-defined and finite. Moreover, if $y(p) \ge 2$, then $y(p) \le L_{y(p)} < \sigma(L_{y(p)}) < p$, so every prime factor of $L_{y(p)}$ is $\le y(p) < p$. (For $y(p) = 1$, $L_1 = 1$ has no prime factors.) Hence for every $d \mid L_{y(p)}$, we have $P(pd) = p$, $p \parallel pd$, and $pd \le p L_{y(p)} \le N$. Thus the layers $A^*_p := p \cdot D(L_{y(p)}) \subseteq \{2,\dots,N\}$ are pairwise disjoint.

Next, for each prime $p \le N$ and every nonempty $T \subseteq D(L_{y(p)})$, writing $L := L_{y(p)}$, we have $p \nmid L$ and
$$1 \le L \cdot R(T) = \sum_{d \in T} \frac{L}{d} \le \sum_{d \mid L} \frac{L}{d} = \sigma(L) < p.$$
In particular, $\operatorname{lcm}(D(L)) \cdot R(D(L)) = L \cdot \frac{\sigma(L)}{L} = \sigma(L) < p$, so $A^*(N)$ is LCM-bounded (and therefore rectified mod $p$ by Theorem 2(4)). Moreover, $p \nmid L \cdot R(T)$ gives $v_p(R(T)) = 0$ and $v_p(R(pT)) = -1 < 0$ for all nonempty $T \subseteq D(L_{y(p)})$. By Theorem 1(1), $A^*(N)$ is top-prime-obstructed, so no nonempty $B \subseteq A^*(N)$ has $R(B) \in \mathbb{Z}$, and in particular $R(B) \neq 1$.

To lower-bound $R(A^*(N))$, choose an explicit threshold $p_0 \ge e^{12}$ sufficiently large that for all primes $p \ge p_0$, setting $y_0(p) := \lfloor \frac{\log p}{4} \rfloor \ge 3$, we have
$$p^{3/4}\bigl(e^\gamma \log\log p + C_1\bigr) < p$$
(which holds for all large $p$ since $p^{1/4} / \log\log p \to \infty$). For every prime $p$ with $p_0 \le p \le N^{4/7}$, Lemma 4.1(1) gives
$$L_{y_0(p)} \le e^{3 y_0(p)} \le e^{\frac{3}{4}\log p} = p^{3/4}.$$
Hence $p \cdot L_{y_0(p)} \le p^{7/4} \le N$, and by Lemma 4.1(2) (since $L_{y_0(p)} \le p^{3/4} < p$),
$$\sigma\bigl(L_{y_0(p)}\bigr) \le L_{y_0(p)}\bigl(e^\gamma \log\log L_{y_0(p)} + C_1\bigr) \le p^{3/4}\bigl(e^\gamma \log\log p + C_1\bigr) < p.$$
Therefore $y(p) \ge y_0(p) = \lfloor \frac{\log p}{4} \rfloor$ for every prime $p \in [p_0, N^{4/7}]$. Since $L_y$ divides $L_{y'}$ whenever $y \le y'$, the ratio $\frac{\sigma(L_y)}{L_y} = R(D(L_y))$ is nondecreasing in $y$. By Lemma 4.1(2), for all $p \in [p_0, N^{4/7}]$,
$$R\bigl(D(L_{y(p)})\bigr) = \frac{\sigma(L_{y(p)})}{L_{y(p)}} \ge \frac{\sigma(L_{y_0(p)})}{L_{y_0(p)}} \ge e^\gamma \log y_0(p) - C_1 = e^\gamma \log\log p - O(1).$$
Assuming $N$ is large enough that $N^{4/7} \ge p_0$ (smaller $N \ge 3$ are absorbed into the $O(\log\log N)$ term), summing over $p \in [p_0, N^{4/7}]$ and applying Lemma 4.1(3) and (M2) gives
\begin{align*}
R\bigl(A^*(N)\bigr) &\ge \sum_{p_0 \le p \le N^{4/7}} \frac{e^\gamma \log\log p - O(1)}{p} \\
&= \frac{e^\gamma}{2}\bigl(\log\log(N^{4/7})\bigr)^2 - O(\log\log N) \\
&= \frac{e^\gamma}{2}\bigl(\log\log N - \log(7/4)\bigr)^2 - O(\log\log N) \\
&= \frac{e^\gamma}{2}(\log\log N)^2 - O(\log\log N).
\end{align*}
Thus $\lambda(N) \ge \lambda_{\mathrm{lcm}}(N) \ge R(A^*(N)) \ge \frac{e^\gamma}{2}(\log\log N)^2 - O(\log\log N)$.

**Part 3.** By Theorem 2(4), every LCM-bounded top-prime-obstructed set is rectified, so $\lambda_{\mathrm{lcm}}(N) \le \lambda_{\mathrm{rect}}(N) \le \sup_\prec \lambda_{\prec,\mathrm{rect}}(N)$. Applying Part 1 with $\kappa(p) \equiv 1$ gives $\sup_\prec \lambda_{\prec,\mathrm{rect}}(N) \le \frac{e^\gamma}{2}(\log\log N)^2 + O(\log\log N)$ (using $\sum_{p \le N} 1/p = O(\log\log N)$), matching Part 2 up to $O(\log\log N)$. Finally, if $\kappa(p) = o(\log\log p)$, then for every $\varepsilon > 0$ there exists $P_\varepsilon$ such that $\kappa(p) \le \varepsilon \log\log p$ for all $p > P_\varepsilon$, so by Lemma 4.1(3),
$$\sum_{p \le N} \frac{\kappa(p)}{p} \le \sum_{p \le P_\varepsilon} \frac{\kappa(p)}{p} + \varepsilon \sum_{P_\varepsilon < p \le N} \frac{\log\log p}{p} = \frac{\varepsilon}{2}(\log\log N)^2 + O_\varepsilon(1),$$
whence $\sum_{p \le N} \frac{\kappa(p)}{p} = o\bigl((\log\log N)^2\bigr)$, completing the proof. $\square$

---

## 5. Proof of Theorem 4

**Part 1 (Hand proof of $\mu_{\mathrm{rect}}(17) = \frac{21}{10} < \frac{353}{168} \le \mu(17)$).**

*Step 1: $S_{17} = \{1,2,3,7,8\}$ is ZSF mod $17$ with $R(S_{17}) = \frac{353}{168}$ and $\kappa_{17}(S_{17}) = \frac{25}{17} > 1$.*
First,
$$R(S_{17}) = 1 + \frac{1}{2} + \frac{1}{3} + \frac{1}{7} + \frac{1}{8} = \frac{168 + 84 + 56 + 24 + 21}{168} = \frac{353}{168} = 2.10119047\dots.$$
The modular inverses modulo $17$ are $1^{-1} \equiv 1$, $2^{-1} \equiv 9$, $3^{-1} \equiv 6$, $7^{-1} \equiv 5$, $8^{-1} \equiv 15$ (since $2\cdot 9 = 18$, $3\cdot 6 = 18$, $7\cdot 5 = 35$, $8\cdot 15 = 120 = 7\cdot 17 + 1$). Multiplying by $c = 4$ maps $\{m^{-1} \bmod 17 : m \in S_{17}\}$ to
$$X := \{4, 2, 7, 3, 9\} = \{2, 3, 4, 7, 9\} \pmod{17}.$$
Since $\sum_{x \in X} x = 25 < 34 = 2 \cdot 17$, any nonempty subset of $X$ whose sum is divisible by $17$ must have integer sum equal to $17$. Because $2 + 3 + 4 + 7 = 16 < 17$, such a subset must include $9$, leaving a subset of $\{2,3,4,7\}$ summing to $17 - 9 = 8$.
- If $7$ is included, the remaining elements from $\{2,3,4\}$ must sum to $1$, which is impossible since $\min\{2,3,4\} = 2 > 1$.
- If $7$ is excluded, the subset sums of $\{2,3,4\}$ are $\{0, 2, 3, 4, 5, 6, 7, 9\}$ (their total sum is $9$, so attaining $8$ would require omitting a subset summing to $1$, which does not exist).

Therefore $0 \notin \Sigma^*(X) \pmod{17}$, so $S_{17}$ is ZSF mod $17$.

To verify $\kappa_{17}(S_{17}) = \frac{25}{17}$, we evaluate $K_{17}(S_{17}; c) = \sum_{r \in \{1,9,6,5,15\}} (cr \bmod 17)$ for all $1 \le c \le 16$:
- $c=1$: $1+9+6+5+15 = 36$; $c=2$: $2+1+12+10+13 = 38$; $c=3$: $3+10+1+15+11 = 40$; $c=4$: $4+2+7+3+9 = 25$;
- $c=5$: $5+11+13+8+7 = 44$; $c=6$: $6+3+2+13+5 = 29$; $c=7$: $7+12+8+1+3 = 31$; $c=8$: $8+4+14+6+1 = 33$;
- $c=9$: $9+13+3+11+16 = 52$; $c=10$: $10+5+9+16+14 = 54$; $c=11$: $11+14+15+4+12 = 56$; $c=12$: $12+6+4+9+10 = 41$;
- $c=13$: $13+15+10+14+8 = 60$; $c=14$: $14+7+16+2+6 = 45$; $c=15$: $15+16+5+7+4 = 47$; $c=16$: $16+8+11+12+2 = 49$.

The minimum is $25$ (at $c = 4$), so $\kappa_{17}(S_{17}) = \frac{25}{17} > 1$.

*Step 2: Exact proof that $\mu_{\mathrm{rect}}(17) = \frac{21}{10}$.*
First, the set $\{1,2,3,6,10\} \subseteq \{1,\dots,16\}$ has $c = 6$ weights $r_1 = 6$, $r_2 = 3$, $r_3 = 2$, $r_6 = 1$, $r_{10} = (6 \cdot 10^{-1} \bmod 17) = 4$ (as $10 \cdot 4 = 40 = 2 \cdot 17 + 6$), summing to $6+3+2+1+4 = 16 < 17$. Its reciprocal sum is $1 + \frac{1}{2} + \frac{1}{3} + \frac{1}{6} + \frac{1}{10} = \frac{21}{10}$, so $\mu_{\mathrm{rect}}(17) \ge \frac{21}{10}$.

Now let $S \subseteq \{1,\dots,16\}$ be any rectified set mod $17$, witnessed by $c \in \{1,\dots,16\}$ with $K := K_{17}(S; c) \le 16$. By Theorem 2(1), since $K \le 16$ and the bound in (3.2) is nondecreasing in $K$,
$$R(S) \le B(c) := \frac{\min(\sigma(c), 16)}{c} + \frac{16 - \min(\sigma(c), 16)}{c + 17}.$$
Evaluating $B(c)$ for all $c \notin \{2, 4, 6\}$ gives strictly less than $\frac{21}{10} = 2.1$:
- $B(1) = \frac{1}{1} + \frac{15}{18} = \frac{11}{6} < 1.84$;
- $B(3) = \frac{4}{3} + \frac{12}{20} = \frac{29}{15} < 1.94$;
- $B(5) = \frac{6}{5} + \frac{10}{22} = \frac{91}{55} < 1.66$;
- $B(7) = \frac{8}{7} + \frac{8}{24} = \frac{31}{21} < 1.48$;
- $B(8) = \frac{15}{8} + \frac{1}{25} = \frac{383}{200} = 1.915$;
- $B(9) = \frac{13}{9} + \frac{3}{26} = \frac{365}{234} < 1.56$;
- for $c \in \{10, 12, 14, 15, 16\}$, $\sigma(c) \ge 18 > 16$, so $B(c) = \frac{16}{c} \le \frac{16}{10} = 1.6$;
- $B(11) = \frac{12}{11} + \frac{4}{28} = \frac{95}{77} < 1.24$;
- $B(13) = \frac{14}{13} + \frac{2}{30} = \frac{223}{195} < 1.15$.

This eliminates $13$ of the $16$ multipliers in one step. It remains to check $c \in \{2, 4, 6\}$ for $S \subseteq \{1,\dots,16\}$:

- **Case $c = 2$.** Here $D(2) = \{1,2\}$ ($\sigma(2) = 3$). Because $c + 17 = 19$ is prime, no $m \in \{1,\dots,16\} \setminus D(2)$ can satisfy $m r_m = 19$. Hence every $m \in S_+ = S \setminus D(2)$ satisfies $m r_m \ge 2 + 2 \cdot 17 = 36$, so $\frac{1}{m} \le \frac{r_m}{36}$. Repeating (3.1) with $36$ in place of $c + 17$ gives
  $$R(S) \le \frac{3}{2} + \frac{16 - 3}{36} = \frac{67}{36} < 1.87 < \frac{21}{10}.$$

- **Case $c = 4$.** Here $D(4) = \{1,2,4\}$ ($\sigma(4) = 7$, $R(D(4)) = \frac{7}{4}$). We have $c + 17 = 21 = 3 \cdot 7$ and $c + 2 \cdot 17 = 38 = 2 \cdot 19$ (no divisor in $\{1,\dots,16\} \setminus D(4)$ since $2 \in D(4)$ and $19 > 16$). Thus the only elements of $\{1,\dots,16\} \setminus D(4)$ with $m r_m < 4 + 3\cdot 17 = 55$ are $m = 3$ ($r_3 = 7$) and $m = 7$ ($r_7 = 3$); every other $m \in \{1,\dots,16\} \setminus D(4)$ satisfies $m r_m \ge 55$, hence $\frac{1}{m} \le \frac{r_m}{55}$.
  - If $3 \notin S$, then $S_+$ can contain at most $m = 7$ ($r_7 = 3$) plus weight at most $16 - W_0 - 3$ at rate $\le \frac{1}{55}$, so $R(S) \le \frac{7}{4} + \frac{1}{7} + \frac{6}{55} = \frac{3083}{1540} < 2.002 < \frac{21}{10}$.
  - If $3 \in S$ and $D(4) \subseteq S$, then $W_0 + r_3 = 7 + 7 = 14$, leaving residual weight $\le 2$. However, the unique solutions in $\{1,\dots,16\}$ to $4 m^{-1} \equiv 1$ or $2 \pmod{17}$ are $m = 4$ and $m = 2$, both already in $D(4)$. Thus $S = \{1,2,3,4\}$ and $R(S) = \frac{25}{12} = 2.0833\dots < \frac{21}{10}$.
  - If $3 \in S$ and some $d \in D(4)$ is omitted, then $W_0 \le 6$; taking $m = 3$ ($r_3 = 7$) and at most $m = 7$ ($r_7 = 3$) leaves weight $16 - W_0 - 10 = 6 - W_0$ at rate $\le \frac{1}{55}$ (or if $7 \notin S$, weight $9 - W_0$ at rate $\le \frac{1}{55}$). Since $\frac{1}{7} > \frac{3}{55}$ and $\frac{1}{4} > \frac{1}{55}$, the upper bound is maximized at $W_0 = 6$ (omitting $d = 4$, so $R(S_0) = \frac{3}{2}$, $7 \in S$ uses $r_7 = 3$, leaving weight $0$):
    $$R(S) \le \frac{3}{2} + \frac{1}{3} + \frac{1}{7} = \frac{83}{42} = 1.9761\dots < \frac{21}{10}.$$

- **Case $c = 6$.** Here $D(6) = \{1,2,3,6\}$ ($\sigma(6) = 12$, $R(D(6)) = 2$). Because $c + 17 = 23$ is prime, every $m \in S_+ = S \setminus D(6)$ satisfies $m r_m \ge 6 + 2 \cdot 17 = 40$, hence $\frac{1}{m} \le \frac{r_m}{40}$.
  - If $D(6) \subseteq S$, then $W_0 = 12$, leaving residual weight $\le 4$. The unique solutions in $\{1,\dots,16\}$ to $6 m^{-1} \equiv 1, 2, 3, 4 \pmod{17}$ are $m = 6, 3, 2, 10$, respectively. Since $2, 3, 6 \in D(6)$, the only available element of $\{1,\dots,16\} \setminus D(6)$ with $r_m \le 4$ is $m = 10$ ($r_{10} = 4$). Hence $R(S) \le 2 + \frac{1}{10} = \frac{21}{10}$.
  - If some $d \in D(6)$ is omitted, then $W_0 \le 11$. Since $\frac{1}{m} \le \frac{r_m}{40}$ on $S_+$ and $\frac{1}{6} - \frac{1}{40} = \frac{17}{120} > 0$,
    $$R(S) \le \frac{W_0}{6} + \frac{16 - W_0}{40} \le \frac{11}{6} + \frac{5}{40} = \frac{47}{24} = 1.9583\dots < \frac{21}{10}.$$

In every case $R(S) \le \frac{21}{10}$, proving $\mu_{\mathrm{rect}}(17) = \frac{21}{10} < \frac{353}{168} \le \mu(17)$.

**Part 2.** Immediate from Theorem 3(1): setting $\kappa(p) := \kappa_p\bigl(S_{p,1}^{(N)}\bigr)$, Theorem 3(1) gives
$$R(A_N) \le \frac{e^\gamma}{2}(\log\log N)^2 + \sum_{p \le N} \frac{\kappa_p\bigl(S_{p,1}^{(N)}\bigr)}{p} + O(\log\log N).$$
Dividing by $(\log\log N)^2$ and taking $\limsup_{N \to \infty}$ yields
$$\limsup_{N \to \infty} \frac{1}{(\log\log N)^2} \sum_{p \le N} \frac{\kappa_p\bigl(S_{p,1}^{(N)}\bigr)}{p} \ge \limsup_{N \to \infty} \frac{R(A_N)}{(\log\log N)^2} - \frac{e^\gamma}{2} > 0.$$
If $\sup_{N,\, 3 \le p \le N} \frac{\kappa_p(S_{p,1}^{(N)})}{\log\log p}$ were $0$, then $\kappa_p(S_{p,1}^{(N)}) = 0$ for all $p \ge 3$, a contradiction; in fact, since $\kappa_p(S_{p,1}^{(N)}) \le p - 1$ uniformly for $p < P$, if $\sup_{N,\, p \ge P} \frac{\kappa_p(S_{p,1}^{(N)})}{\log\log p} = \delta$, then the $\limsup$ above is at most $\frac{\delta}{2}$ by Lemma 4.1(3), so the $\limsup$ being $> 0$ forces $\sup_{N,\, 3 \le p \le N} \frac{\kappa_p(S_{p,1}^{(N)})}{\log\log p} > 0$. $\square$

---

## 6. Remarks, Scope, and Open Questions

1. **Why $m > p$ matters in Theorem 4(1):** If cofactors $m > 17$ are permitted in $S \subseteq U_{17}$, then for $c = 4$ the rectified set $\{1,2,3,4,21\}$ has weights $4+2+7+1+1 = 15 < 17$ and reciprocal sum $\frac{179}{84} = 2.13095\dots > \frac{353}{168}$. That is why Theorem 4(1) is stated on the canonical domain $S \subseteq \{1,\dots,p-1\}$ of $\mu(p)$ and $\mu_{\mathrm{rect}}(p)$ (the exact cofactors $m < p$ guaranteeing $P(pm) = p$), whereas Theorem 2 holds unconditionally on all of $U_p$ with no upper bound on $m$.
2. **Relation to recent upper bounds on $\lambda(N)$:** Combining Theorem 1(3)'s lower bound $\sum_{p \le \sqrt{N}} \frac{\mu(p)}{p} \le \lambda(N)$ with Li and Zhang's upper bound $\lambda(N) \le \exp\bigl(\sqrt{\log_2 N (\log_3 N - \log_4 N + C)}\bigr)$ (`arXiv:2612.04037`) shows that the logarithmic average of $\mu(p)$ over $p \le \sqrt{N}$ is at most $\exp\bigl(\sqrt{\log_2 N \cdot \log_3 N}\bigr)$ for all sufficiently large $N$.
3. **Open question:** Does $\mu(p) = (e^\gamma + o(1))\log\log p$ hold for all primes $p$, or do non-rectified zero-sum-free sets in $\mathbb{F}_p$ (generalizing $S_{17}$ at $p = 17$) push $\mu(p)$ beyond $O(\log\log p)$? By Theorem 1(3), an affirmative answer to the latter on a dense set of primes would break Pomerance's $(\log\log N)^2$ barrier for Erdős Problem #47, whereas an affirmative answer to the former would prove $\sup_\prec \lambda_\prec(N) = \bigl(\frac{e^\gamma}{2} + o(1)\bigr)(\log\log N)^2$ unconditionally across all prime-order obstructions.

---

## 7. Credits and Scope Limitations

- **Original printed problem (#47):** Proved by T. F. Bloom (2021, *J. Eur. Math. Soc.* 27 (2025), 4563–4589; formalised in Lean with B. Mehta). Quantitative upper bounds on $\lambda(N)$ were improved by Y. P. Liu and M. Sawhney (2024; *Int. Math. Res. Not. IMRN* 2026) and H. Li and Z. Zhang (Dec 2026, `arXiv:2612.04037`).
- **Classical inputs used:** Mertens' second and third theorems (1874; Hardy–Wright, Theorems 427 and 429). Pomerance's $(\log\log N)^2$ construction (recorded in E. S. Croot's 2000 PhD thesis and Bloom 2021 Appendix A) inspired our prime-order framework and optimal divisor-layer set $A^*(N)$.
- **What is new here:** Theorems 1–4 and their self-contained proofs (the exact arbitrary-prime-order decomposition and cross-layer counterexample, the unconditional $< 3$ higher prime-power bound and $< 1$ large-cofactor bound, the exact Master Dilation Inequality for all prime powers and arbitrary wrap-around with equality criterion, the sharp $\frac{e^\gamma}{2}(\log\log N)^2 + O(\log\log N)$ matching asymptotic and explicit divisor-layer lower bound $A^*(N)$, and the hand-proved strict separation $\mu_{\mathrm{rect}}(17) = \frac{21}{10} < \frac{353}{168} \le \mu(17)$ together with the necessary dilation blow-up criterion).
- **What is not resolved:** The true asymptotic order of $\lambda(N)$ between $(\log\log N)^2$ and $\exp(\sqrt{\log_2 N \log_3 N})$, and whether $\mu(p) = O(\log\log p)$ for unrestricted zero-sum-free sets modulo $p$.
