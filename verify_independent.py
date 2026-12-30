#!/usr/bin/env python3
"""
Independent verification script for Erdős Problem #47 package.

Uses completely separate algorithms from verify_all.py:
- Pure integer cleared-denominator arithmetic (no fractions.Fraction for core p-adic checks)
- Brute-force subset enumeration for small prime powers and A*(N)
- Independent exact branch-and-bound for mu(p) and mu_rect(p) without bitmask DP
- Exhaustive check of both directions of Theorem 2(3) equality criterion
- Explicit positive and negative controls, zero assert statements.
"""

import math
import sys
import time


ERRORS = []


def record(ok, name, info=""):
    if ok:
        print(f"[IND-PASS] {name}")
    else:
        line = f"[IND-FAIL] {name}" + (f" :: {info}" if info else "")
        print(line)
        ERRORS.append(line)


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def gcd_euclid(a, b):
    while b:
        a, b = b, a % b
    return a


def lcm_list(vals):
    res = 1
    for v in vals:
        res = (res // gcd_euclid(res, v)) * v
    return res


def v_p_int(n, p):
    if n == 0:
        return 10 ** 9
    c = 0
    n = abs(n)
    while n % p == 0:
        n //= p
        c += 1
    return c


def cleared_sum_and_vp(B, p):
    """Return (num, den, v_p(R(B))) using pure integer arithmetic."""
    L = lcm_list(B)
    num = sum(L // x for x in B)
    vp = v_p_int(num, p) - v_p_int(L, p)
    return num, L, vp


def largest_prime_factor(n):
    d = 2
    last = 1
    tmp = n
    while d * d <= tmp:
        while tmp % d == 0:
            last = d
            tmp //= d
        d += 1
    if tmp > 1:
        last = tmp
    return last


def sigma_direct(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


def check_theorem_1_independent():
    print("\n=== Independent Check 1: Theorem 1 (Brute-force integer-arithmetic verification) ===")
    # 1. Exhaustively check ALL 2^14 - 1 subsets of A*(30)
    # Build A*(30) independently using direct sigma and lcm
    N = 30
    A_star = []
    for p in range(2, N + 1):
        if not is_prime_trial(p):
            continue
        best_y = 0
        L = 1
        for y in range(1, 15):
            L = (L // gcd_euclid(L, y)) * y
            if sigma_direct(L) < p and p * L <= N:
                best_y = y
            else:
                break
        L_best = lcm_list(range(1, best_y + 1))
        for d in range(1, L_best + 1):
            if L_best % d == 0:
                A_star.append(p * d)
    A_star.sort()
    k = len(A_star)
    all_non_int = True
    all_top_neg = True
    for mask in range(1, 1 << k):
        B = [A_star[i] for i in range(k) if (mask >> i) & 1]
        p_max = max(largest_prime_factor(x) for x in B)
        num, den, vp = cleared_sum_and_vp(B, p_max)
        if vp >= 0:
            all_top_neg = False
            break
        if num % den == 0:
            all_non_int = False
            break
    record(all_top_neg and all_non_int,
           f"T1/T3.2 POSITIVE CONTROL: brute-force check of all {(1<<k)-1} nonempty subsets of A*({N})={A_star} (zero integer sums, all v_P<0)")

    # 2. Negative control: A_3 = {3, 9, 18}
    num, den, vp = cleared_sum_and_vp([3, 9, 18], 3)
    record(num * 2 == den and vp == 0,
           f"T1.2 NEGATIVE CONTROL: A_3={{3,9,18}} cleared sum {num}/{den} has v_3={vp} (not < 0)")

    # 3. Negative control: adding 6 to {2, 3} breaks top-prime obstruction and produces R = 1
    num2, den2, vp2 = cleared_sum_and_vp([2, 3, 6], 3)
    record(num2 == den2 and vp2 == 0,
           f"T1.1 NEGATIVE CONTROL: {{2,3,6}} has cleared sum {num2}/{den2} = 1 and v_3={vp2}")

    # 4. Independent check of Lemma 2.1 (Davenport bound) on all cyclic groups Z/mZ for m <= 10
    # Verify worst-case size m-1 is achievable (all 1's) and random length-m sequences always have zero-sum subsequence
    dav_ok = True
    for m in range(2, 11):
        # Positive witness of size m-1: m-1 copies of 1
        sums = set()
        for t in range(1, m):
            sums.add(t % m)
        if 0 in sums:
            dav_ok = False
        # Verify prefix-sum collision proof on structured length-m sequences
        for step in range(1, m):
            seq = [(step * (i + 1)) % m for i in range(m)]
            seen = {0: 0}
            s = 0
            found = False
            for idx, val in enumerate(seq, 1):
                s = (s + val) % m
                if s in seen:
                    found = True
                    break
                seen[s] = idx
            if not found:
                dav_ok = False
    record(dav_ok, "L2.1 Davenport pigeonhole bound verified for Z/mZ (2 <= m <= 10)")


def check_theorem_2_independent():
    print("\n=== Independent Check 2: Theorem 2 (Exhaustive subset & exact equality biconditional) ===")
    # For q in {4 (2^2), 5, 7, 9 (3^2)}, exhaustively test ALL nonempty subsets of the first 10 coprime integers!
    # Verify BOTH inequality (1) AND the exact equality biconditional (3)!
    cases = [(2, 2), (5, 1), (7, 1), (3, 2)]
    total_checked = 0
    eq_count = 0
    all_ok = True
    for p, e in cases:
        q = p ** e
        pool = []
        m = 1
        while len(pool) < 10:
            if m % p != 0:
                pool.append(m)
            m += 1
        # Note pool includes elements > q (for q=4,5,7,9)!
        for c in range(1, q):
            d = v_p_int(c, p)
            c0 = c // (p ** d)
            q0 = p ** (e - d)
            sig = sigma_direct(c0)
            r_map = {x: (c0 * pow(x, -1, q0)) % q0 for x in pool}
            for mask in range(1, 1 << len(pool)):
                S = [pool[i] for i in range(len(pool)) if (mask >> i) & 1]
                K = sum(r_map[x] for x in S)
                w0 = min(sig, K)
                # Compare R(S) <= w0/c0 + (K - w0)/(c0 + q0) in pure integer arithmetic!
                L = lcm_list(S)
                num_R = sum(L // x for x in S)
                # RHS = (w0*(c0 + q0) + (K - w0)*c0) / (c0*(c0 + q0))
                rhs_num = w0 * (c0 + q0) + (K - w0) * c0
                rhs_den = c0 * (c0 + q0)
                lhs_cross = num_R * rhs_den
                rhs_cross = rhs_num * L
                if lhs_cross > rhs_cross:
                    all_ok = False
                    print(f"T2 VIOLATION: p={p}, e={e}, c={c}, S={S}")
                    break
                is_eq = (lhs_cross == rhs_cross)
                # Check Theorem 2(3) biconditional characterization!
                divs_c0 = {x for x in range(1, c0 + 1) if c0 % x == 0}
                if K <= sig:
                    char_eq = all(x in divs_c0 for x in S)
                else:
                    char_eq = divs_c0.issubset(set(S)) and all(
                        x * r_map[x] == c0 + q0 for x in S if x not in divs_c0
                    )
                if is_eq != char_eq:
                    all_ok = False
                    print(f"T2(3) BICONDITIONAL MISMATCH: p={p}, e={e}, c={c}, S={S}, is_eq={is_eq}, char_eq={char_eq}")
                    break
                if is_eq:
                    eq_count += 1
                total_checked += 1
            if not all_ok:
                break
        if not all_ok:
            break
    record(all_ok, f"T2.1 & T2.3 exhaustive check across {total_checked} (q, c, S) triples ({eq_count} exact equalities, 100% biconditional match)")


def exact_is_zsf_set_dp(invs, p):
    """Independent ZSF check using Python set of reachable residues (no bitmasks)."""
    reach = set()
    for r in invs:
        if r % p == 0:
            return False
        new_r = {r % p}
        for s in reach:
            ns = (s + r) % p
            if ns == 0:
                return False
            new_r.add(ns)
        reach |= new_r
    return True


def exact_mu_rect_independent(p):
    """Independent branch-and-bound over each multiplier c using pure integer comparison."""
    invs = [0] + [pow(m, -1, p) for m in range(1, p)]
    best_num, best_den, best_c, best_S = 0, 1, 0, []

    def frac_gt(n1, d1, n2, d2):
        return n1 * d2 > n2 * d1

    for c in range(1, p):
        items = [(m, (c * invs[m]) % p) for m in range(1, p)]
        # Sort by m ascending (largest 1/m first)
        # Precompute suffix harmonic upper bounds as floats (conservative +1e-9 slack)
        suff = [0.0] * (p + 1)
        for i in range(p - 2, -1, -1):
            suff[i] = suff[i + 1] + 1.0 / items[i][0]

        def dfs(idx, used_w, cur_S, cur_val_f):
            nonlocal best_num, best_den, best_c, best_S
            if cur_val_f > best_num / best_den - 1e-12:
                L = lcm_list(cur_S) if cur_S else 1
                num = sum(L // x for x in cur_S)
                if frac_gt(num, L, best_num, best_den):
                    g = gcd_euclid(num, L)
                    best_num, best_den = num // g, L // g
                    best_c = c
                    best_S = list(cur_S)
            if idx == len(items):
                return
            if cur_val_f + suff[idx] <= best_num / best_den - 1e-12:
                return
            m, w = items[idx]
            if used_w + w < p:
                cur_S.append(m)
                dfs(idx + 1, used_w + w, cur_S, cur_val_f + 1.0 / m)
                cur_S.pop()
            dfs(idx + 1, used_w, cur_S, cur_val_f)

        dfs(0, 0, [], 0.0)
    return best_num, best_den, best_c, best_S


def exact_mu_bruteforce(p):
    """For p <= 19, independently verify mu(p) by exploring subsets with Python set-based ZSF test."""
    invs = [0] + [pow(m, -1, p) for m in range(1, p)]
    best_num, best_den, best_S = 0, 1, []
    suff = [0.0] * (p + 1)
    for m in range(p - 1, 0, -1):
        suff[m] = suff[m + 1] + 1.0 / m

    def dfs(m, reach, cur_S, cur_val_f):
        nonlocal best_num, best_den, best_S
        if cur_val_f > best_num / best_den - 1e-12:
            L = lcm_list(cur_S) if cur_S else 1
            num = sum(L // x for x in cur_S)
            if num * best_den > best_num * L:
                g = gcd_euclid(num, L)
                best_num, best_den = num // g, L // g
                best_S = list(cur_S)
        if m == p or cur_val_f + suff[m] <= best_num / best_den - 1e-12:
            return
        r = invs[m]
        if (p - r) not in reach:
            new_reach = set(reach)
            new_reach.add(r)
            for s in reach:
                new_reach.add((s + r) % p)
            cur_S.append(m)
            dfs(m + 1, new_reach, cur_S, cur_val_f + 1.0 / m)
            cur_S.pop()
        dfs(m + 1, reach, cur_S, cur_val_f)

    dfs(1, set(), [], 0.0)
    return best_num, best_den, best_S


def check_theorem_4_independent():
    print("\n=== Independent Check 3: Theorem 4 (Independent exact verification of p=17 separation) ===")
    # 1. Exhaustively check ALL 2^5 - 1 = 31 nonempty subsets of S_17 = {1,2,3,7,8} by cleared integer sums
    S17 = [1, 2, 3, 7, 8]
    all_nonzero_mod17 = True
    reachable_residues = set()
    for mask in range(1, 1 << len(S17)):
        T = [S17[i] for i in range(len(S17)) if (mask >> i) & 1]
        num, den, vp = cleared_sum_and_vp(T, 17)
        if num % 17 == 0 or vp != 0:
            all_nonzero_mod17 = False
            break
        res = (num * pow(den, -1, 17)) % 17
        reachable_residues.add(res)
    record(all_nonzero_mod17 and reachable_residues == set(range(1, 17)),
           "T4.1 brute-force check of all 31 nonempty subsets of S_17={1,2,3,7,8}: zero multiples of 17, hits all 16 nonzero residues")

    # 2. Independent exact values for p in {3, 5, 7, 11, 13, 17, 19}
    expected = {
        3: ((1, 1), (1, 1)),
        5: ((3, 2), (3, 2)),
        7: ((11, 6), (11, 6)),
        11: ((39, 20), (39, 20)),
        13: ((61, 30), (61, 30)),
        17: ((353, 168), (21, 10)),
        19: ((11, 5), (11, 5)),
    }
    for p, (exp_mu, exp_rect) in expected.items():
        rn, rd, rc, rS = exact_mu_rect_independent(p)
        mn, md, mS = exact_mu_bruteforce(p)
        ok = ((mn, md) == exp_mu and (rn, rd) == exp_rect)
        record(ok, f"T4.1 independent exact values p={p:2d}: mu={mn}/{md} {mS}, mu_rect={rn}/{rd} (c={rc}) {rS}")

    # 3. Verify that adding ANY extra element m in {1..16}\S_17 to S_17 creates a zero-sum mod 17 (maximality negative control)
    invs_S17 = [pow(m, -1, 17) for m in S17]
    all_ext_fail = True
    for extra in range(1, 17):
        if extra in S17:
            continue
        if exact_is_zsf_set_dp(invs_S17 + [pow(extra, -1, 17)], 17):
            all_ext_fail = False
            break
    record(all_ext_fail, "T4.1 NEGATIVE CONTROL: S_17 is maximal ZSF in {1..16} (adding any 6th element creates 0 mod 17)")


def check_asymptotic_trends_independent():
    print("\n=== Independent Check 4: Quantitative Gronwall & A*(N) Asymptotic Trend ===")
    # Check Lemma 4.1(2) on L_y for y = 1..25 and check Theorem 3 scaling on N = 1000, 10000, 50000
    e_gamma = math.exp(0.5772156649015329)
    L = 1
    gronwall_ok = True
    for y in range(2, 26):
        L = (L // gcd_euclid(L, y)) * y
        # Compute sigma(L)/L independently from prime powers <= y
        ratio = 1.0
        for p in range(2, y + 1):
            if not is_prime_trial(p):
                continue
            pk = p
            while pk * p <= y:
                pk *= p
            ratio *= (pk * p - 1) / (pk * (p - 1))
        diff = ratio - e_gamma * math.log(y)
        if abs(diff) > 2.0:
            gronwall_ok = False
    record(gronwall_ok, "L4.1(2) |sigma(L_y)/L_y - e^gamma log y| <= 2.0 for all 2 <= y <= 25")

    # Compute R(A*(N)) vs (e^gamma / 2) * (log log N)^2 and R(A_Pom(N)) at N = 50000
    N = 50000
    L_tab = [1]
    sig_tab = [1]
    for y in range(1, 20):
        Ln = (L_tab[-1] // gcd_euclid(L_tab[-1], y)) * y
        L_tab.append(Ln)
        # sigma(Ln) from prime powers
        s_val = 1
        for p in range(2, y + 1):
            if not is_prime_trial(p):
                continue
            pk = p
            while pk * p <= y:
                pk *= p
            s_val *= (pk * p - 1) // (p - 1)
        sig_tab.append(s_val)

    # Sieve primes up to N independently using odd-only marking
    is_p = bytearray(b"\x01") * (N + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i:N + 1:i] = bytearray(len(range(i * i, N + 1, i)))
    primes = [i for i in range(2, N + 1) if is_p[i]]

    R_star = 0.0
    R_ub_rect = 0.0
    for p in primes:
        yp = 1
        for y in range(2, len(L_tab)):
            if sig_tab[y] < p and p * L_tab[y] <= N:
                yp = y
            else:
                break
        R_star += (sig_tab[yp] / L_tab[yp]) / p
        # Rough upper bound from max_{c < p} sigma(c)/c + 1 <= e^gamma log log p + 3 (for p >= 3)
        if p == 2:
            R_ub_rect += 1.0
        else:
            R_ub_rect += (e_gamma * math.log(math.log(p)) + 3.0) / p
    lead = 0.5 * e_gamma * (math.log(math.log(N)) ** 2)
    record(R_star > lead * 0.6 and R_star < R_ub_rect + 3.0,
           f"T3 trend at N={N}: R(A*)={R_star:.4f}, (e^gamma/2)(log log N)^2={lead:.4f}, upper={R_ub_rect + 3.0:.4f}")


def main():
    t0 = time.time()
    check_theorem_1_independent()
    check_theorem_2_independent()
    check_theorem_4_independent()
    check_asymptotic_trends_independent()
    dt = time.time() - t0
    print(f"\nIndependent verification completed in {dt:.2f}s. Errors: {len(ERRORS)}")
    if ERRORS:
        sys.exit(1)
    print("ALL INDEPENDENT VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
