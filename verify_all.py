#!/usr/bin/env python3
"""
Primary verification script for Erdős Problem #47 package:
Sharp p-adic Dilation Barriers and Optimal Prime-Order Bounds.

Pure Python 3 stdlib, zero assert statements, includes positive and negative controls.
"""

from fractions import Fraction
import itertools
import math
import random
import sys
import time


FAILURES = []


def check(cond, label, detail=""):
    if cond:
        print(f"[PASS] {label}")
    else:
        msg = f"[FAIL] {label}" + (f" :: {detail}" if detail else "")
        print(msg)
        FAILURES.append(msg)


def sieve_primes(limit):
    if limit < 2:
        return []
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return [i for i, v in enumerate(is_p) if v]


def factorize(n):
    fac = {}
    d = 2
    tmp = n
    while d * d <= tmp:
        while tmp % d == 0:
            fac[d] = fac.get(d, 0) + 1
            tmp //= d
        d += 1
    if tmp > 1:
        fac[tmp] = fac.get(tmp, 0) + 1
    return fac


def sigma_of(n):
    fac = factorize(n)
    res = 1
    for p, e in fac.items():
        res *= (p ** (e + 1) - 1) // (p - 1)
    return res


def divisors_of(n):
    divs = [1]
    for p, e in factorize(n).items():
        new_divs = []
        pk = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pk)
            pk *= p
        divs = new_divs
    return sorted(divs)


def v_p_frac(q_val, p):
    if q_val == 0:
        return 10 ** 9
    num = abs(q_val.numerator)
    den = abs(q_val.denominator)
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def is_zsf_mod_q(S, q):
    """Exact bitmask DP checking whether {m^{-1} mod q : m in S} has a nonempty zero-sum subset mod q."""
    mask = 0
    full = (1 << q) - 1
    for m in S:
        r = pow(m, -1, q)
        if r == 0:
            return False
        if (mask >> ((q - r) % q)) & 1:
            return False
        shifted = ((mask << r) | (mask >> (q - r))) & full
        mask = mask | (1 << r) | shifted
    return True


def master_dilation_bound(S, p, e, c):
    q = p ** e
    d = 0
    c0 = c
    while c0 % p == 0:
        c0 //= p
        d += 1
    q0 = p ** (e - d)
    K_direct = sum((c * pow(m, -1, q)) % q for m in S)
    if K_direct % (p ** d) != 0:
        return None, None, None
    K = K_direct // (p ** d)
    K_red = sum((c0 * pow(m, -1, q0)) % q0 for m in S)
    if K != K_red:
        return None, None, None
    sig = sigma_of(c0)
    w0 = min(sig, K)
    bound = Fraction(w0, c0) + Fraction(K - w0, c0 + q0)
    return bound, K, Fraction(K_direct, q)


def test_theorem_1():
    print("\n=== Test 1: Theorem 1 (Decomposition, Cross-Layer Sharpness, Higher Powers < 3) ===")
    # 1a. Verify cross-layer sharpness counterexample A_3 = {3, 9, 18}
    A3 = [3, 9, 18]
    S31 = [1]
    S32 = [1, 2]
    check(is_zsf_mod_q(S31, 3), "T1.2 counterexample: S_{3,1}={1} is ZSF mod 3")
    check(is_zsf_mod_q(S32, 9), "T1.2 counterexample: S_{3,2}={1,2} is ZSF mod 9")
    R_A3 = sum(Fraction(1, n) for n in A3)
    v3_A3 = v_p_frac(R_A3, 3)
    check(R_A3 == Fraction(1, 2) and v3_A3 == 0,
          "T1.2 NEGATIVE CONTROL: A_3={3,9,18} fails v_3(R(A_3))<0 despite layerwise ZSF mod 3^e",
          f"R={R_A3}, v3={v3_A3}")

    # 1b. Verify arbitrary prime ordering decomposition on non-standard prime orders
    # Order: 5 < 2 < 7 < 3 (3 is largest!)
    order = {5: 0, 2: 1, 7: 2, 3: 3}

    def p_prec(n):
        return max(factorize(n).keys(), key=lambda p: order[p])

    # Positive control: build a valid prec-obstructed set using S_{p,e} ZSF mod p
    # Layer 5: {5}; Layer 2: {2, 4} (S_{2,1}={1}, S_{2,2}={1}); Layer 7: {7, 14, 35} (S_{7,1}={1,2,5}: invs 1,4,3 -> 4+3=7! BAD!)
    # Wait: S_{7,1}={1,2,3} has invs 1,4,5: 1+4=5, 1+5=6, 4+5=2, 1+4+5=3 -> ZSF mod 7! Wait 3 is NOT prec 7!
    # Primes prec 7 are {5, 2}, so take S_{7,1}={1, 2, 4} -> invs 1,4,2: 1+4+2=7 BAD! Take {1, 2, 5} -> 4+3=7 BAD! Take {1, 2} -> invs 1,4 (ZSF mod 7!).
    # Layer 3 (largest): primes prec 3 are {5, 2, 7}; S_{3,1}={1} (ZSF mod 3), S_{3,2}={2} (ZSF mod 3).
    A_pos = [5, 2, 4, 7, 14, 3, 18]
    all_ok = True
    for r in range(1, len(A_pos) + 1):
        for B in itertools.combinations(A_pos, r):
            pmax = max((p_prec(n) for n in B), key=lambda p: order[p])
            val = sum(Fraction(1, n) for n in B)
            if v_p_frac(val, pmax) >= 0:
                all_ok = False
                break
        if not all_ok:
            break
    check(all_ok, "T1.1 POSITIVE CONTROL: non-standard prime order (5<2<7<3) prec-obstructed set passes all 2^7-1 subsets")

    # Negative control: {2, 3, 6} has R = 1, must fail top-prime obstruction
    A_neg = [2, 3, 6]
    val_neg = sum(Fraction(1, n) for n in A_neg)
    check(val_neg == Fraction(1) and v_p_frac(val_neg, 3) == 0,
          "T1.1 NEGATIVE CONTROL: {2,3,6} sums to 1 and fails v_3(R)<0")

    # 1c. Verify explicit numeric steps in Theorem 1(3) higher prime-power bound < 3
    def T_func(p):
        return (2 * p - 1) * math.log(p) / (p * (p - 1) ** 2) + 1.0 / (p * (p - 1))

    t2, t3, t5, t7 = T_func(2), T_func(3), T_func(5), T_func(7)
    tail_bound = (2.0 * math.log(9.0) + 3.0) / 16.0
    total_hand_bound = t2 + t3 + t5 + t7 + tail_bound
    check(total_hand_bound < 3.0,
          f"T1.3 hand upper bound sum T(p) <= {total_hand_bound:.6f} < 3")

    # Compare against actual sum of H_{p^e-1}/p^e over all primes <= 5000 and e >= 2
    primes = sieve_primes(5000)
    actual_sum = 0.0
    for p in primes:
        pe = p * p
        e = 2
        while pe <= 10 ** 12 and e <= 30:
            if pe <= 2000:
                h_val = sum(1.0 / k for k in range(1, pe))
            else:
                h_val = math.log(pe - 1) + 0.5772156649015329 + 0.5 / (pe - 1)
            actual_sum += h_val / pe
            pe *= p
            e += 1
    check(actual_sum < total_hand_bound < 3.0,
          f"T1.3 numerical sum H_{{p^e-1}}/p^e = {actual_sum:.6f} < {total_hand_bound:.6f} < 3")


def test_theorem_2():
    print("\n=== Test 2: Theorem 2 (Master Dilation Inequality, Equality Cases, LCM Inclusion) ===")
    rng = random.Random(2026047)
    prime_powers = [(2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (43, 1)]
    trials = 0
    all_hold = True
    for p, e in prime_powers:
        q = p ** e
        candidates = [m for m in range(1, 3 * q + 10) if m % p != 0]
        for _ in range(40):
            k = rng.randint(1, min(12, len(candidates)))
            S = rng.sample(candidates, k)
            c = rng.randint(1, q - 1)
            R_S = sum(Fraction(1, m) for m in S)
            bound, K, kappa_c = master_dilation_bound(S, p, e, c)
            if bound is None or R_S > bound:
                all_hold = False
                print(f"Violation at q={q}, c={c}, S={S}: R={R_S} > bound={bound}")
                break
            max_sig = max(Fraction(sigma_of(a), a) for a in range(1, q))
            if R_S > max_sig + kappa_c:
                all_hold = False
                print(f"Universal violation at q={q}, c={c}, S={S}")
                break
            trials += 1
        if not all_hold:
            break
    check(all_hold, f"T2.1/T2.2 exact & universal dilation inequalities across {trials} random prime-power tests (including m > q and p | c)")

    # Exact equality witnesses
    eq_valid = [
        (7, 1, 2, [1, 2, 3], Fraction(11, 6)),
        (43, 1, 12, [1, 2, 3, 4, 5, 6, 12], Fraction(38, 15)),
        (17, 1, 6, [1, 2, 3], Fraction(11, 6)),
        (3, 2, 4, [1, 2, 4, 13], Fraction(7, 4) + Fraction(1, 13)),
    ]
    for p, e, c, S, expected in eq_valid:
        R_S = sum(Fraction(1, m) for m in S)
        bound, _, _ = master_dilation_bound(S, p, e, c)
        check(R_S == expected and R_S == bound,
              f"T2.3 equality witness p={p}^{e}, c={c}, S={S}: R={R_S} == bound={bound}")

    # Negative control for equality: non-divisor of c0+q0 gives STRICT inequality
    S_strict = [1, 2, 4]  # p=7, c=2, c+p=9; 4 does not divide 9 (4*r_4 = 4*4 = 16 = 2 + 2*7 > 9)
    R_strict = sum(Fraction(1, m) for m in S_strict)
    b_strict, _, _ = master_dilation_bound(S_strict, 7, 1, 2)
    check(R_strict < b_strict,
          f"T2.3 NEGATIVE CONTROL: S={S_strict} at p=7, c=2 gives strict inequality {R_strict} < {b_strict}")

    # T2.4 LCM-bounded sets are rectified (even when L > q!)
    lcm_cases = [
        (5, 1, [6]),          # L=6 > 5, L*R=1 < 5
        (11, 1, [3, 4]),      # L=12 > 11, L*R=7 < 11
        (13, 1, [1, 2, 3, 6]),  # L=6 < 13, L*R=12 < 13
        (29, 1, [1, 2, 3, 4, 6, 12]),  # L=12 < 29, L*R=28 < 29
        (5, 2, [2, 3, 4, 6]),  # L=12 < 25, L*R=15 < 25
    ]
    for p, e, S in lcm_cases:
        q = p ** e
        L = 1
        for m in S:
            L = L * m // math.gcd(L, m)
        R_S = sum(Fraction(1, m) for m in S)
        c = L % q
        w_sum = sum((c * pow(m, -1, q)) % q for m in S)
        check(L * R_S == w_sum and w_sum < q,
              f"T2.4 LCM inclusion p={p}^{e}, S={S}: L={L}, c=L mod q={c}, sum_w={w_sum} < {q}")


def test_lemma_4_and_theorem_3():
    print("\n=== Test 3: Lemma 4.1 (Chebyshev/Gronwall) and Theorem 3 (A*(N) Construction) ===")
    primes = sieve_primes(2000)
    # Verify theta(n) <= (log 4)*n and psi(y) <= (log 4 + 4/e)*y < 3y and pi(y) <= 4y/log y for y >= 16
    log4 = math.log(4.0)
    c_psi = log4 + 4.0 / math.e
    theta_ok = True
    psi_ok = True
    pi_ok = True
    theta = 0.0
    pi_cnt = 0
    pset = set(primes)
    for y in range(1, 2001):
        if y in pset:
            theta += math.log(y)
            pi_cnt += 1
        if theta > log4 * y + 1e-12:
            theta_ok = False
        # Compute psi(y)
        psi = 0.0
        for p in primes:
            if p > y:
                break
            pk = p
            while pk <= y:
                psi += math.log(p)
                pk *= p
        if psi > c_psi * y + 1e-12 or psi >= 3.0 * y:
            psi_ok = False
        if y >= 16 and pi_cnt > 4.0 * y / math.log(y) + 1e-12:
            pi_ok = False
    check(theta_ok, "L4.1(1) theta(n) <= (log 4)*n for all 1 <= n <= 2000")
    check(psi_ok, f"L4.1(1) psi(y) <= (log 4 + 4/e)*y < 3y for all 1 <= y <= 2000")
    check(pi_ok, "L4.1(1) pi(y) <= 4y / log y for all 16 <= y <= 2000")

    # Build A*(N) for N = 5000 and verify ALL properties directly!
    N = 5000
    L_list = [1]
    sig_list = [1]
    for y in range(1, 20):
        L_next = L_list[-1] * y // math.gcd(L_list[-1], y)
        L_list.append(L_next)
        sig_list.append(sigma_of(L_next))

    primes_N = sieve_primes(N)
    A_star = []
    seen = set()
    disjoint_ok = True
    bound_ok = True
    lcm_ok = True
    R_star = 0.0
    for p in primes_N:
        # y(p) = max {y >= 1 : sigma(L_y) < p and p * L_y <= N}
        yp = 0
        for y in range(1, len(L_list)):
            if sig_list[y] < p and p * L_list[y] <= N:
                yp = y
            else:
                if p * L_list[y] > N or sig_list[y] >= p:
                    break
        if yp < 1:
            bound_ok = False
            continue
        L = L_list[yp]
        divs = divisors_of(L)
        if sig_list[yp] >= p or p * L > N:
            lcm_ok = False
        for d in divs:
            n = p * d
            if n > N or max(factorize(n).keys()) != p or (n // p) % p == 0:
                bound_ok = False
            if n in seen:
                disjoint_ok = False
            seen.add(n)
            A_star.append(n)
            R_star += 1.0 / n

    check(disjoint_ok and bound_ok and lcm_ok,
          f"T3.2 POSITIVE CONTROL: A*({N}) has |A*|={len(A_star)}, R(A*)={R_star:.5f}, pairwise disjoint layers, LCM-bounded, P(n)=p, p||n")

    # Exhaustive check that NO nonempty subset of A*(100) has R(B) in Z (or = 1)
    # Build A*(100) and verify top-prime obstruction layer-by-layer by exact rational arithmetic
    N_small = 200
    A_small_layers = {}
    for p in sieve_primes(N_small):
        yp = 1
        for y in range(1, len(L_list)):
            if sig_list[y] < p and p * L_list[y] <= N_small:
                yp = y
            else:
                break
        A_small_layers[p] = [p * d for d in divisors_of(L_list[yp])]
    all_layers_ok = True
    for p, layer in A_small_layers.items():
        # Every nonempty subset T of layer has v_p(R(T)) == -1 < 0
        # For p <= 200, max |layer| = tau(12)=6, so 2^6 - 1 = 63 subsets: exhaustive!
        for r in range(1, len(layer) + 1):
            for T in itertools.combinations(layer, r):
                val = sum(Fraction(1, x) for x in T)
                if v_p_frac(val, p) >= 0:
                    all_layers_ok = False
                    break
            if not all_layers_ok:
                break
    check(all_layers_ok, f"T3.2 exhaustive layerwise v_p(R(T)) < 0 for every nonempty subset in A*({N_small})")

    # Compare R(A*(N)) vs Pomerance's interval construction A_Pom(N) = {p*m <= N : m <= y_pom(p), L_{y_pom}*H_{y_pom} < p}
    R_pom = 0.0
    for p in primes_N:
        # max m >= 1 with L_m * H_m < p and p*m <= N
        best_m = 1
        h_m = Fraction(0)
        L_m = 1
        for m in range(1, 30):
            L_m = L_m * m // math.gcd(L_m, m)
            h_m += Fraction(1, m)
            if L_m * h_m < p and p * m <= N:
                best_m = m
            else:
                break
        R_pom += sum(1.0 / (p * d) for d in range(1, best_m + 1))
    check(R_star > R_pom,
          f"T3.2 quantitative gain at N={N}: R(A*)={R_star:.5f} > R(A_Pom)={R_pom:.5f} (ratio {R_star/R_pom:.3f})")


def exact_mu_rect_dp(p):
    inv = [0] + [pow(m, -1, p) for m in range(1, p)]
    best = (Fraction(0), 0, [])
    for c in range(1, p):
        dp = [None] * p
        dp[0] = (Fraction(0), [])
        for m in range(1, p):
            w = (c * inv[m]) % p
            val = Fraction(1, m)
            for s in range(p - 1, w - 1, -1):
                if dp[s - w] is not None:
                    nv = dp[s - w][0] + val
                    if dp[s] is None or nv > dp[s][0]:
                        dp[s] = (nv, dp[s - w][1] + [m])
        for s in range(p):
            if dp[s] is not None and dp[s][0] > best[0]:
                best = (dp[s][0], c, sorted(dp[s][1]))
    return best


def exact_mu_dfs(p, lb_float=0.0):
    inv = [0] + [pow(m, -1, p) for m in range(1, p)]
    harm = [0.0] * (p + 1)
    for m in range(p - 1, 0, -1):
        harm[m] = harm[m + 1] + 1.0 / m
    best = [lb_float, Fraction(0), []]
    full = (1 << p) - 1

    def dfs(m, mask, cur_sum, chosen):
        if cur_sum > best[0] - 1e-11:
            fval = sum(Fraction(1, x) for x in chosen)
            if fval > best[1]:
                best[1] = fval
                best[2] = list(chosen)
                if float(fval) > best[0]:
                    best[0] = float(fval)
        if m == p or cur_sum + harm[m] <= best[0] - 1e-12:
            return
        r = inv[m]
        if not ((mask >> (p - r)) & 1):
            shifted = ((mask << r) | (mask >> (p - r))) & full
            new_mask = mask | (1 << r) | shifted
            chosen.append(m)
            dfs(m + 1, new_mask, cur_sum + 1.0 / m, chosen)
            chosen.pop()
        dfs(m + 1, mask, cur_sum, chosen)

    dfs(1, 0, 0.0, [])
    return best[1], best[2]


def test_theorem_4():
    print("\n=== Test 4: Theorem 4 (Exact Separation at p=17 & Full Prime Census p<=47) ===")
    p = 17
    S17 = [1, 2, 3, 7, 8]
    R_S17 = sum(Fraction(1, m) for m in S17)
    check(R_S17 == Fraction(353, 168), f"T4.1 R(S_17) = {R_S17} == 353/168")
    check(is_zsf_mod_q(S17, 17), "T4.1 S_17 = {1,2,3,7,8} is ZSF mod 17")

    # Verify all 16 multipliers c=1..16 on S_17
    expected_K = {
        1: 36, 2: 38, 3: 40, 4: 25, 5: 44, 6: 29, 7: 31, 8: 33,
        9: 52, 10: 54, 11: 56, 12: 41, 13: 60, 14: 45, 15: 47, 16: 49,
    }
    invs = [pow(m, -1, 17) for m in S17]
    all_K_match = True
    for c in range(1, 17):
        K_val = sum((c * r) % 17 for r in invs)
        if K_val != expected_K[c]:
            all_K_match = False
    min_K = min(expected_K.values())
    check(all_K_match and min_K == 25,
          f"T4.1 NEGATIVE CONTROL (non-rectified): min_c K_17(S_17;c) = {min_K} > 16, kappa_17(S_17) = 25/17 > 1")

    # Verify Theorem 2 eliminates all 13 multipliers c not in {2,4,6}
    elim_ok = True
    for c in range(1, 17):
        if c in (2, 4, 6):
            continue
        sig = sigma_of(c)
        w0 = min(sig, 16)
        B_c = Fraction(w0, c) + Fraction(16 - w0, c + 17)
        if B_c >= Fraction(21, 10):
            elim_ok = False
    check(elim_ok, "T4.1 Theorem 2 eliminates all 13 multipliers c not in {2,4,6} (< 21/10)")

    # Exact DP for mu_rect(17) and exact DFS for mu(17)
    mu_rect_17, c_rect_17, S_rect_17 = exact_mu_rect_dp(17)
    mu_17, S_opt_17 = exact_mu_dfs(17, float(mu_rect_17) - 1e-9)
    check(mu_rect_17 == Fraction(21, 10),
          f"T4.1 exact mu_rect(17) = {mu_rect_17} (c={c_rect_17}, S={S_rect_17})")
    check(mu_17 == Fraction(353, 168) and mu_17 > mu_rect_17,
          f"T4.1 STRICT SEPARATION: mu(17) = {mu_17} > {mu_rect_17} = mu_rect(17), witness S={S_opt_17}")

    # Remark 6.1 domain negative control: allowing m > 17 gives rectified {1,2,3,4,21} with R = 179/84 > 353/168
    S_unb = [1, 2, 3, 4, 21]
    w_unb = sum((4 * pow(m, -1, 17)) % 17 for m in S_unb)
    R_unb = sum(Fraction(1, m) for m in S_unb)
    check(w_unb == 15 < 17 and R_unb == Fraction(179, 84) > Fraction(353, 168),
          f"Remark 6.1 NEGATIVE CONTROL (m > 17 domain): {S_unb} has c=4 weight {w_unb}<17 and R={R_unb} > 353/168")

    # Full prime census p <= 47
    sep_primes = []
    for pr in sieve_primes(47):
        if pr == 2:
            continue
        vr, cr, Sr = exact_mu_rect_dp(pr)
        va, Sa = exact_mu_dfs(pr, float(vr) - 1e-9)
        if va < vr:
            check(False, f"Census consistency p={pr}: mu < mu_rect")
        if va > vr:
            sep_primes.append(pr)
        print(f"   census p={pr:2d}: mu={str(va):10s} | mu_rect={str(vr):10s} (c={cr:2d}) | sep={va > vr}")
    check(sep_primes == [17], f"T4.1 census p <= 47: unique separation prime is {sep_primes}")


def main():
    t0 = time.time()
    test_theorem_1()
    test_theorem_2()
    test_lemma_4_and_theorem_3()
    test_theorem_4()
    dt = time.time() - t0
    print(f"\nCompleted in {dt:.2f}s. Failures: {len(FAILURES)}")
    if FAILURES:
        sys.exit(1)
    print("ALL PRIMARY VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
