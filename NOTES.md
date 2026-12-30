# Notes, Prior-Art Search Log, and Dead Ends (Erdős Problem #47)

## 1. Status and Exact Statement Check

- **Tracker & status checks:**
  - `python3 ops/mm.py 47`: open for partials; counted partials: 0; set aside: 0.
  - `python3 ops/status.py 47`: `status: solved | claim: proved | updated 2026-10-14 | claims 2: 2021_12_07_bloom, 2024_04_10_liu_sawhney`.
  - `erdosproblemaday.com/problem/47`: confirms `$100` prize, `Proved (Lean)`, 0 submitted attempts; exact statement: if $\delta > 0$ and $N$ is sufficiently large in terms of $\delta$, and $A \subseteq \{1,\dots,N\}$ has $\sum_{a \in A} 1/a > \delta \log N$, then there exists $S \subseteq A$ with $\sum_{n \in S} 1/n = 1$.
  - `erdosproblemaday.com/report/47`: `Not found`.
  - `FormalConjectures/ErdosProblems/47.lean`: confirms the same formal statement (`erdos_47`), tagged `research solved`, referencing `[Bl21]` and `[LiSa24]`, and Lean formalization in `plby/lean-proofs`.

## 2. Literature Read and Checked

- **T. F. Bloom**, *On a density conjecture about unit fractions* (`arXiv:2112.03726v2`, *J. Eur. Math. Soc.* 27 (2025), 4563–4589; Lean formalization with B. Mehta): proved $\lambda(N) \ll \frac{\log N \log_3 N}{\log_2 N}$. Appendix A records Pomerance's construction (from E. S. Croot's 2000 PhD thesis): $A = \{n \le N : P(n)\log P(n) > C n\}$, yielding $\lambda(N) \gg (\log\log N)^2$ (with leading constant $\frac{1}{2}$ from cofactors $m \le \log p / C$).
- **Y. P. Liu and M. Sawhney**, *On further questions regarding unit fractions* (`arXiv:2404.07113`, *IMRN* 2026): proved $\lambda(N) \ll_\varepsilon (\log N)^{4/5 + \varepsilon}$ (Theorem 1.1), plus results on #297, #300, #305, #310.
- **H. Li and Z. Zhang**, *Improved bounds for unit fractions* (`arXiv:2612.04037`, Dec 2026): proved $\lambda(N) \le \exp\bigl(\sqrt{\log_2 N (\log_3 N - \log_4 N + C)}\bigr) = (\log N)^{o(1)}$, answering the open question of Bloom and Liu–Sawhney on sub-polylogarithmic upper bounds. Still cites Pomerance's $\lambda(N) \gg (\log\log N)^2$ as the best lower bound.

## 3. Prior-Art Search Log (All Queries and Outputs)

1. **`python3 ops/ghtree.py 47` and `sh ops/ghprior.sh 47`:**
   - Repositories found mentioning #47: `vibemathing/problem-erdosproblems-47` (checked all branches: only `main`; checked `research/records/attempts.jsonl` and `result-library/records/results.jsonl`: both empty template files), `plby/lean-proofs` (`ErdosProblems/Erdos47.md` and `Erdos47.lean`: Lean formalization of Bloom's theorem), `rjwalters/lean-genius` (`proofs/Proofs/Erdos47Problem.lean`: axiomatized statement of Bloom and Liu–Sawhney). All other hits were unrelated problem numbers (`470`, `474`, `475`, `477`, `478`, `479`).
2. **Staggered `sh ops/ghname.sh` queries (7 s spacing):**
   - `"Pomerance unit fractions"` -> 0 matches.
   - `"unit fractions reciprocal sum log log"` -> 0 matches.
   - `"erdos 47"` -> only `vibemathing/problem-erdosproblems-47` (empty template) and unrelated `470/474/475/477/478/479` repos.
   - `"zero sum free reciprocal"` -> 0 matches.
   - `"Gronwall unit fractions"` -> 0 matches.
   - `"Bloom Liu Sawhney 47"` -> 0 matches.
3. **`gh api -X GET search/issues`:**
   - Query `'"erdos 47" OR "erdos #47" OR "problem 47" "unit fractions"'` -> 0 relevant math issues (only unrelated software issues numbered `#47`).
4. **Local archive checks:**
   - `python3 -I ops/hexagrep.py` for unit fractions / #47 / Pomerance -> 0 matches.
   - `grep -iE "47|unit fraction|egyptian"` on `ops/nistal.txt` -> 0 matches.
5. **Zenodo / DataCite API checks:**
   - `ops/ztitle.py 47`, `ops/prior.py`, and direct DataCite API queries timed out on the remote API endpoints during this session; supplemented with targeted web searches below.
6. **Web searches (`search_web`):**
   - `"Pomerance" "unit fractions" "e^\gamma" OR "Gronwall" OR "log log" "reciprocal sum"` -> returned only standard background on Pomerance's $(\log\log N)^2$ bound and Gronwall's 1913 theorem separately; no combined result or $e^\gamma/2$ barrier.
   - `"unit fractions" "zero-sum-free" OR "rectified" OR "353/168" OR "e^\gamma/2" "log log"` -> 0 matching papers or preprints.
   - `"lambda(N)" "Pomerance" "unit fractions" "lower bound"` -> returned only Bloom (`2112.03726`), Liu–Sawhney (`2404.07113`), and Li–Zhang (`2612.04037`), all citing Pomerance's $\lambda(N) \gg (\log\log N)^2$ with no sharpened barrier theory.

## 4. Failed Attempts and Course Corrections

1. **Attempting to beat $(\log\log N)^2$ via two-layer prime constructions $n = p_1 p_2 m$:**
   - Failed because in $T_1 = \{n / p_1 : n \in B, p_1 \mid n\}$, allowing primes $p_2 > \log p_1$ makes $\operatorname{lcm}(T_1)$ exceed $p_1$ and allows $p_1 \mid \operatorname{num}(R(T_1))$ (e.g. via $1/p_2 + 1/p_2' = (p_2 + p_2')/(p_2 p_2')$). Restricting $\prod p_2 < p_1$ collapses back to divisors of $p_1$-small numbers, already bounded by Gronwall's $e^\gamma \log\log p_1$.
2. **Attempting to use squarefree primorials $P_y = \prod_{q \le y} q$ for the lower bound:**
   - Caught before finalizing: $\sigma(P_y)/P_y = \prod_{q \le y}(1 + 1/q) \sim \frac{6}{\pi^2} e^\gamma \log y$, which loses a $\zeta(2)^{-1} = \frac{6}{\pi^2}$ factor. Switching to $L_y = \operatorname{lcm}(1,\dots,y) = \prod_{q \le y} q^{\lfloor \log y / \log q \rfloor}$ recovers the exact full factor $e^\gamma \log y + O(1)$.
3. **Checking whether layerwise zero-sum-freeness mod $p^e$ implies $v_p(R(T)) < 0$ across prime-power layers:**
   - Initially tempting, but false! Cross-layer cancellation occurs at $p = 3$: $A_3 = \{3, 9, 18\}$ has $S_{3,1} = \{1\}$ (ZSF mod $3$) and $S_{3,2} = \{1, 2\}$ (ZSF mod $9$), yet $R(A_3) = 1/3 + 1/9 + 1/18 = 1/2$ has $v_3(1/2) = 0$. Included explicitly in Theorem 1(2) and verified as a negative control.
4. **Checking the domain $m \le 16$ vs $m \in U_{17}$ in Theorem 4(1):**
   - Initially checked $S \subseteq \{1,\dots,16\}$ where $\mu_{\mathrm{rect}}(17) = 21/10 < 353/168 = \mu(17)$. When testing unbounded $m > 17$, discovered $\{1,2,3,4,21\}$ is rectified mod $17$ at $c = 4$ (weights $4+2+7+1+1 = 15 < 17$) with $R = 179/84 = 2.13095\dots > 353/168$. Documented explicitly in Remark 6.1 and checked as a negative control in `verify_all.py`.
5. **Attempting an elementary bound $\mu(p) = O(\log\log p)$ for unrestricted zero-sum-free sets mod $p$:**
   - Unresolved: by Theorem 1(3), proving $\mu(p) \le U(p)$ bounds $\lambda_{\mathrm{top}}(N)$, while conversely Li–Zhang's analytic bound on $\lambda(N)$ constrains the logarithmic average of $\mu(p)$. Standard additive combinatorics (Olson / Dias da Silva–Hamidoune) only yields $|S| \le O(\sqrt{p})$, giving $\mu(p) \le \frac{1}{2}\log p + O(1)$. Kept strictly honest as an open question in Section 6.
