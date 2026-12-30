## Status of the Printed Problem

The original printed Erdős Problem #47 was **already proved** by T. F. Bloom (2021; *JEMS* 2025, Lean-formalized with B. Mehta), with upper bounds on $\lambda(N)$ refined by Y. P. Liu and M. Sawhney (2024; *IMRN* 2026) and H. Li and Z. Zhang (Dec 2026, `arXiv:2612.04037`). This is a **partial result** on the lower-bound side: we sharpen Pomerance's $(\log\log N)^2$ bound to its exact constant $\frac{e^\gamma}{2}$, prove a matching barrier across all prime orderings, prime powers, and $o(\log\log p)$-wrap-around dilations, and prove $\mu(17) > \mu_{\mathrm{rect}}(17)$ by hand.

## Statement

Set $R(A) := \sum_{n \in A} \frac{1}{n}$ and $\lambda(N) := \max\{R(A) : A \subseteq \{1,\dots,N\},\; \forall B \subseteq A,\; R(B) \neq 1\}$. Problem #47 asked whether $\lambda(N) = o(\log N)$.

## Known

- **Upper bounds:** Bloom $\ll \frac{\log N\log_3 N}{\log_2 N}$; Liu–Sawhney $\ll_\varepsilon (\log N)^{4/5+\varepsilon}$; Li–Zhang (`arXiv:2612.04037`) $\le \exp(\sqrt{\log_2 N(\log_3 N - \log_4 N + C)})$.
- **Lower bound:** Pomerance (Croot 2000; Bloom 2021 Appendix A) gave $\lambda(N) \gg (\log\log N)^2$ (leading constant $\frac{1}{2}$) via $n = pm \le N$ with $P(n) = p$, $m \le c\log p$.

## Result

For a linear order $\prec$ on the primes $\mathcal{P}$, let $P_\prec(B)$ be the $\prec$-largest prime dividing $\operatorname{lcm}(B)$. Call $A \subseteq \{2,\dots,N\}$ **$\prec$-obstructed** if $v_{P_\prec(B)}(R(B)) < 0$ for all nonempty $B \subseteq A$ (hence $R(B) \notin \mathbb{Z}$, so $R(B) \neq 1$), and decompose $A_p = \{n \in A : P_\prec(n) = p\} = \bigsqcup_{e \ge 1} p^e S_{p,e}$. For $q = p^e$ and finite $S \subseteq U_p := \{m \ge 1 : p \nmid m\}$, define the **minimal dilation norm**
$$\kappa_q(S) := \min_{1 \le c < q} \frac{1}{q}\sum_{m \in S} (c m^{-1} \bmod q), \qquad (x \bmod q) \in \{1,\dots,q-1\}.$$
Call $S$ **rectified mod $q$** if $\kappa_q(S) < 1$ (implying $S$ is zero-sum-free mod $q$ under $m \mapsto m^{-1} \bmod q$). Let $\mu(p)$ (resp. $\mu_{\mathrm{rect}}(p)$) maximize $R(S)$ over zero-sum-free (resp. rectified) subsets $S \subseteq \{1,\dots,p-1\}$ mod $p$.

In `PROOF.md` we prove four self-contained theorems:

1. **Prime-order decomposition & higher-power elimination (Theorem 1):** $A$ is $\prec$-obstructed iff every layer $A_p$ satisfies $v_p(R(T)) < 0$ for all $\varnothing \ne T \subseteq A_p$. Layerwise ZSF mod $p^e$ is necessary and mod $p$ is sufficient, while mod $p^e$ alone fails: $A_3 = \{3,9,18\}$ has $S_{3,1}=\{1\}$ (ZSF mod $3$) and $S_{3,2}=\{1,2\}$ (ZSF mod $9$), yet $R(A_3) = \frac{1}{2}$ has $v_3 = 0$. Unconditionally across all $\prec$-obstructed sets (no rectification needed), $|S_{p,e}| \le p^e - 1$, all $e \ge 2$ layers combined contribute $< 3$, and $m > p$ in $S_{p,1}$ contributes $< 1/p$ per prime. Uniformly over all $\prec$,
   $$\lambda_\prec(N) \le \sum_{p \le N}\frac{\mu(p,\min(p-1,\lfloor N/p\rfloor))}{p} + \sum_{p \le N}\frac{1}{p} + 3, \qquad \lambda(N) \ge \lambda_{\mathrm{top}}(N) \ge \sum_{p \le \sqrt{N}}\frac{\mu(p)}{p}.$$

2. **Master dilation inequality & equality (Theorem 2):** For any $q = p^e$, finite $S \subseteq U_p$ (unbounded $m$), and $c = p^d c_0 \in \{1,\dots,q-1\}$ ($p \nmid c_0$, $q_0 = p^{e-d}$) with $K := \sum_{m \in S}(c_0 m^{-1} \bmod q_0)$,
   $$R(S) \le \frac{\min(\sigma(c_0), K)}{c_0} + \frac{K - \min(\sigma(c_0), K)}{c_0 + q_0} \le \max_{1 \le a < q}\frac{\sigma(a)}{a} + \kappa_q(S),$$
   with an exact biconditional equality criterion (e.g. $p=7,c=2,S=\{1,2,3\}$; $p=43,c=12,S=\{1,2,3,4,5,6,12\}$). Every LCM-bounded set ($\operatorname{lcm}(S)R(S) < q$) has $\kappa_q(S) < 1$ via $c = \operatorname{lcm}(S) \bmod q$.

3. **Sharp $\frac{e^\gamma}{2}(\log\log N)^2 + O(\log\log N)$ barrier & lower bound (Theorem 3):** Across all $\prec$ and $\prec$-obstructed sets with $\kappa_p(S_{p,1}) \le \kappa(p)$ (and arbitrary unrectified $e \ge 2$ layers),
   $$R(A) \le \frac{e^\gamma}{2}(\log\log N)^2 + \sum_{p \le N}\frac{\kappa(p)}{p} + O(\log\log N).$$
   Conversely, $A^*(N) := \bigcup_{p \le N} p \cdot D(L_{y(p)})$ ($L_y = \operatorname{lcm}(1,\dots,y)$, $y(p) = \max\{y \ge 1 : \sigma(L_y) < p,\; pL_y \le N\}$) gives $\lambda(N) \ge \lambda_{\mathrm{lcm}}(N) \ge \frac{e^\gamma}{2}(\log\log N)^2 - O(\log\log N)$. Hence $\lambda_{\mathrm{lcm}}(N) \le \lambda_{\mathrm{rect}}(N) \le \sup_\prec \lambda_{\prec,\mathrm{rect}}(N)$ all equal $\frac{e^\gamma}{2}(\log\log N)^2 + O(\log\log N)$ ($N \ge 3$), and the same constant holds for all $1 \le \kappa(p) = o(\log\log p)$.

4. **Strict separation at $p = 17$ & blow-up (Theorem 4):** By hand (Theorem 2 eliminates $13$ of $16$ multipliers; $c \in \{2,4,6\}$ are checked directly), $\mu_{\mathrm{rect}}(17) = \frac{21}{10} < \frac{353}{168} \le \mu(17)$ via $S_{17} = \{1,2,3,7,8\}$ ($\kappa_{17}(S_{17}) = \frac{25}{17}$). Beating $\frac{e^\gamma}{2}(\log\log N)^2$ via any prime-order obstruction requires $\sum_{p \le N}\kappa_p(S_{p,1})/p \gg (\log\log N)^2$.

## Method

Elementary $p$-adic ultrametric arguments, Davenport's pigeonhole bound, exact residue splitting ($mr_m = c_0$ vs $\ge c_0 + q_0$), self-contained Chebyshev–Gronwall bounds ($\vartheta(x) \le (\log 4)x$, $\log L_y < 3y$), and Stieltjes summation via Mertens' theorems.

## How to check

Run `sh run_all.sh` (pure Python 3 stdlib, `< 1 s`). It executes `verify_all.py` and `verify_independent.py` (separate algorithms, positive/negative controls, no `assert`), verifying 21,483 exhaustive `(q,c,S)` triples, all $16,383$ nonempty subsets of $A^*(30)$, and the $p \le 47$ exact census.

## What is not ours

The proof of #47 (Bloom; Liu–Sawhney; Li–Zhang), Pomerance's $(\log\log N)^2$ construction, and Mertens' theorems (1874).

## Status

Partial result (original printed problem already proved). Written by Google Gemini in Antigravity at Daniel Seijo's request, verified with Python scripts; not reviewed by a human mathematician.
