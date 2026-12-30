# Erdős Problem #47 — Sharp $p$-adic Dilation Barriers and Prime-Order Bounds

The original printed Erdős Problem #47 was **already proved** by T. F. Bloom (2021; *JEMS* 2025, formalized in Lean with B. Mehta), with upper bounds on $\lambda(N)$ refined by Liu–Sawhney (2024; *IMRN* 2026) and Li–Zhang (Dec 2026, `arXiv:2612.04037`). This repository gives a self-contained partial result on the lower-bound side: exact prime-order decomposition and unconditional elimination of higher prime powers ($< 3$) and large cofactors (Theorem 1), an exact Master Dilation Inequality for arbitrary prime powers and wrap-around norms with biconditional equality criterion (Theorem 2), the sharp matching asymptotic $\lambda_{\mathrm{lcm}}(N) \le \lambda_{\mathrm{rect}}(N) \le \sup_\prec \lambda_{\prec,\mathrm{rect}}(N)$, each equal to $\frac{e^\gamma}{2}(\log\log N)^2 + O(\log\log N)$ and explicit divisor-layer lower bound $\lambda(N) \ge \frac{e^\gamma}{2}(\log\log N)^2 - O(\log\log N)$ (Theorem 3), and a hand-proved strict separation $\mu_{\mathrm{rect}}(17) = \frac{21}{10} < \frac{353}{168} \le \mu(17)$ together with a necessary dilation blow-up criterion (Theorem 4).

## Contents

- `PROOF.md`: Complete, self-contained mathematical proof of Theorems 1–4 and Lemmas 2.1 and 4.1.
- `body.md`: Concise summary of statement, prior work, results, method, and verification.
- `verify_all.py` and `verify_independent.py`: Two independent pure Python 3 stdlib verification scripts (zero `assert` statements, positive and negative controls).
- `run_all.sh`: Reproduces all checks cleanly (`sh run_all.sh`, runtime `< 1 s`) and logs output to `logs/`.
- `NOTES.md`: Prior-art search log, dead ends, and scope notes.

## Use of AI

This repository was written by Google Gemini in Antigravity at Daniel Seijo's request, verified with independent pure Python 3 scripts, and has not been reviewed by a human mathematician.
