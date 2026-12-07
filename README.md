# Exact Special-Function Inequalities & Complete Monotonicity: Gautschi–Kershaw–Wendel Kernel Thresholds, All-Step Polygamma Turán–Hankel Laws, Binet–Stirling Variance-Deficit & Padé Envelopes, $O(n^{-3})$ Wallis–Elliptic Sandwiches, and $O(x^{-6})$ Digamma–Harmonic Bounds

[![Verify Special Function Complete Monotonicity](https://github.com/lluiseriksson/special-function-complete-monotonicity-geometry/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/special-function-complete-monotonicity-geometry/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Licenses:** Manuscript `CC-BY-4.0`, Code & Lean 4 formalization `MIT`

## Main Results

1. **Theorem 2.1 (Gautschi–Kershaw–Wendel Complete Monotonicity Thresholds & Hyperbolic/AM–GM Kernels):** Proves via the exact Binet–Laplace kernel $K_{s,\alpha}(t) = (1-s)e^{-\alpha t} - e^{-st/2}\frac{\sinh((1-s)t/2)}{\sinh(t/2)}$ that for $s \in (0, 1)$ and $\alpha \ge 0$, $\ln\frac{\Gamma(x+1)}{\Gamma(x+s)} - (1-s)\ln(x+\alpha)$ is strictly completely monotonic on $(0, \infty)$ iff $0 \le \alpha \le \frac{s}{2}$ (one-line positive hyperbolic power series, leading deficit $\frac{s(1-s)(2-s)}{24x^2}$) and its negation is strictly completely monotonic iff $\alpha \ge s$ (one-line weighted AM–GM identity $s + (1-s)e^{-t} - e^{-(1-s)t} > 0$, recovering Wendel's upper shift and separating it from Kershaw's pointwise shift $\alpha_K(s) = \sqrt{s+1/4}-1/2 < s$).
2. **Theorem 3.1 (All-Step $(m, k)$ Polygamma Turán–Hankel Complete Monotonicity & Single-Crossing Convolution Theorem):** Gives a 6-line Chebyshev single-crossing convolution proof that $F_{m,k}(x; c) = \psi_{m+k}(x)^2 - c\,\psi_m(x)\psi_{m+2k}(x)$ is strictly completely monotonic on $(0, \infty)$ iff $c \le c_\infty(m, k) := \frac{((m+k-1)!)^2}{(m-1)!(m+2k-1)!}$ and $-F_{m,k}(x; c)$ is strictly completely monotonic iff $c \ge c_0(m, k) := \frac{((m+k)!)^2}{m!(m+2k)!}$ for all $m, k \ge 1$, yielding the sharp universal ratio law $c_\infty(m, k) < \frac{\psi_{m+k}(x)^2}{\psi_m(x)\psi_{m+2k}(x)} < c_0(m, k)$ with exact multiplicative spread $1 + \frac{k^2}{m(m+2k)}$.
3. **Theorem 4.1 (Binet–Stirling Sum-of-Squares Jensen Variance Deficit & All-$x > 0$ $O(x^{-5})$–$O(x^{-7})$ Rational Padé Envelopes):** Proves the exact Basel-measure sum-of-squares variance-deficit identity $\phi(t) - \frac{5}{60+t^2} > 0$ (leading variance $\frac{t^4}{100800}$, Laplace asymptotics $\frac{1}{4200x^5}$), all-order Bernoulli remainder complete monotonicity (cf. Alzer 1997), and an elementary all-$x > 0$ degree-8 second-derivative telescoping proof of Stieltjes' (1889) 2nd and 3rd continued-fraction convergents $\frac{5x}{60x^2+2} < \mu(x) < \frac{210x^2+53}{360x(7x^2+2)}$, strictly sharpening Robbins (1955) on both sides for every $x \ge 1$.
4. **Theorem 5.1 (Exact $O(n^{-3})$ Three-Tier Wallis-Ratio Sandwich & Complete Elliptic Integral $K(k)$ Envelopes):** Proves for all $n \ge 0$ the three-tier sandwich $\frac{1}{\pi(n+\frac{1}{4}+\frac{1}{32n+8})} < \frac{1}{\pi\sqrt{(n+\frac{1}{4})^2+\frac{1}{16}}} < \bigl(\frac{(2n-1)!!}{(2n)!!}\bigr)^2 < \frac{1}{\pi(n+\frac{1}{4}+\frac{1}{32n+16})} < \frac{1}{\pi(n+\frac{1}{4})}$ (step numerators $-9$, $-(4n+3)$, $+(6n+1)$, $+1$) and pairs the 1-step AGM sandwich (exact through $O((1-k')^3)$) with the elementary logarithmic-singularity-matched Wallis upper bound for $K(k)$.
5. **Theorem 6.1 (Digamma–Harmonic Complete Monotonicity & All-$x \ge 0$ $O(x^{-6})$ Rational Padé Sandwich):** Proves complete monotonicity of $\frac{1}{24(x+1/2)^2} - (\psi(x+1) - \ln(x+\frac{1}{2}))$ via the exact positive series kernel $\sum_{m=2}^\infty \frac{8(m-1)(2m+3)}{2^{2m+1}(2m+1)!}t^{2m+1}$ (denominator $24 t\sinh(t/2)$) and establishes $\frac{1}{24(x+1/2)^2 + 21/5} < \psi(x+1) - \ln(x+\frac{1}{2}) < \frac{1}{24(x+1/2)^2}$ for every $x \ge 0$ (and all harmonic numbers $H_n = \psi(n+1)+\gamma$, lower error $\frac{2071}{806400}(x+\frac{1}{2})^{-6}$) via all-negative-coefficient derivative telescoping.

## Independent Machine Verification

- **Standalone Zero-Mathlib Lean 4.36.0** (`lean/SpecialFunctionMonotonicity.lean`, `lean/AuditAxioms.lean`): `26/26` substantive exact `Int`/`Nat`-scaled algebraic, shifted-polynomial, and 8 genuine structural list/$\mathbb{N}$-inductive certificates (6 direct + 2 via private structural inductions), `-DwarningAsError=true`, `0 sorry`, core axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **AST-Audited Zero-Float SymPy Suite** (`scripts/verify_special_function_monotonicity.py`, `tests/test_special_function_monotonicity.py`): `ZERO_FLOAT_AST_CLEAN`, `6/6` pytest checks with dynamically computed witnesses verifying all five theorems.

```bash
# Lean 4.36.0 build & axiom audit
cd lean && lake build SpecialFunctionMonotonicity && lake env lean -DwarningAsError=true AuditAxioms.lean

# Zero-float SymPy & pytest suite
pytest -v tests/test_special_function_monotonicity.py
```
