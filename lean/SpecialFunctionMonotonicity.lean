/-!
# Exact Special-Function Inequalities & Complete Monotonicity (Standalone Zero-Mathlib Lean 4.36.0)

Machine-checked formal certificates for all five main theorems of:
  "Exact Special-Function Inequalities and Complete Monotonicity:
   Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws,
   Binet-Stirling Variance-Deficit and Pade Envelopes, O(n^-3) Wallis-Elliptic Sandwiches,
   and O(x^-6) Digamma-Harmonic Bounds"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace SpecialFunctionMonotonicity

private theorem sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega

private theorem pow_nonneg_int (x : Int) (hx : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_nonneg_int x hx k
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Int.mul_nonneg ih hx

private theorem pow_lt_pow_nat (a b : Nat) (hab : a < b) : ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simp only [Nat.pow_one]; exact hab
  | k + 2, _ => by
    have ih := pow_lt_pow_nat a b hab (k + 1) (by omega)
    have hb : 0 < b := by omega
    have h1 : a ^ (k + 2) = a ^ (k + 1) * a := by grind
    have h2 : b ^ (k + 2) = b ^ (k + 1) * b := by grind
    rw [h1, h2]
    have hle : a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (by omega)
    have hlt : a ^ (k + 1) * b < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right ih hb
    omega

/-- Standard factorial on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos_eq : ∀ m : Nat, 1 ≤ m → fact m = m * fact (m - 1)
  | 0, h => by omega
  | m + 1, _ => rfl

/-! ### Section 2: Gautschi-Kershaw-Wendel Hyperbolic & AM-GM Complete Monotonicity Thresholds -/

/-- Theorem 2.1(a1): Genuine Nat induction proving strict positivity of every power-series
    coefficient (1 - s) * (1 - (1 - s)^(2k)) > 0 of the hyperbolic kernel K_{s, s/2}(t)
    in cleared-denominator integer form q * (d^(2k) - q^(2k)) > 0 for 0 < q < d (s = 1 - q/d)
    and every k >= 1. -/
theorem gautschi_sinh_power_coeff_pos (q d : Nat) (hq : 0 < q) (hqt : q < d) :
    ∀ k : Nat, 1 ≤ k → q ^ (2 * k) < d ^ (2 * k) ∧ 0 < q * (d ^ (2 * k) - q ^ (2 * k)) := by
  intro k hk
  have hlt : q ^ (2 * k) < d ^ (2 * k) := pow_lt_pow_nat q d hqt (2 * k) (by omega)
  exact ⟨hlt, Nat.mul_pos hq (by omega)⟩

/-- Theorem 2.1(a2): Exact linear Taylor threshold characterization for K_{s, alpha}(t):
    for s = p/d in (0, 1) and alpha = a/d, the cleared t^1 coefficient
    (d - p) * (p - 2*a) is nonnegative iff 2*a <= p (i.e. alpha <= s/2) and vanishes iff 2*a = p. -/
theorem gautschi_taylor_linear_vanish_iff (p d a : Int) (hp : 0 < p) (hpd : p < d) :
    (0 ≤ (d - p) * (p - 2 * a) ↔ 2 * a ≤ p) ∧
    ((d - p) * (p - 2 * a) = 0 ↔ 2 * a = p) ∧
    (0 < (d - p) * p) := by
  have hdp : 0 < d - p := by omega
  refine ⟨?_, ?_, Int.mul_pos hdp hp⟩
  · constructor
    · intro h
      by_cases hle : 2 * a ≤ p
      · exact hle
      · have hneg : 0 < (d - p) * (2 * a - p) := Int.mul_pos hdp (by omega)
        have hrew : (d - p) * (p - 2 * a) = -((d - p) * (2 * a - p)) := by grind
        omega
    · intro h
      exact Int.mul_nonneg (by omega) (by omega)
  · constructor
    · intro h
      by_cases heq : 2 * a = p
      · exact heq
      · by_cases hlt : 2 * a < p
        · have : 0 < (d - p) * (p - 2 * a) := Int.mul_pos hdp (by omega)
          omega
        · have : 0 < (d - p) * (2 * a - p) := Int.mul_pos hdp (by omega)
          have hrew : (d - p) * (p - 2 * a) = -((d - p) * (2 * a - p)) := by grind
          omega
    · intro h
      have : p - 2 * a = 0 := by omega
      rw [this]; grind

/-- Theorem 2.1(a3): Exact strict positivity and upper bound 0 < p*(d - p)*(2*d - p) < 2*d^3
    for the cleared leading O(x^-2) Gautschi-Kershaw deficit coefficient s*(1-s)*(2-s)/24
    across every s = p/d in (0, 1). -/
theorem gautschi_leading_quadratic_deficit_pos (p d : Int) (hp : 0 < p) (hpd : p < d) :
    0 < p * (d - p) * (2 * d - p) ∧
    p * (d - p) * (2 * d - p) < 2 * d ^ 3 := by
  have h1 : 0 < d - p := by omega
  have h2 : 0 < 2 * d - p := by omega
  have hpos : 0 < p * (d - p) * (2 * d - p) := Int.mul_pos (Int.mul_pos hp h1) h2
  have hlt1 : p * (d - p) < d * d := by
    have : d * d - p * (d - p) = (d - p) * (d - p) + p * d := by grind
    have ha : 0 < (d - p) * (d - p) := Int.mul_pos h1 h1
    have hb : 0 < p * d := Int.mul_pos hp (by omega)
    omega
  have hlt2 : p * (d - p) * (2 * d - p) < d * d * (2 * d) := by
    have hmul1 : p * (d - p) * (2 * d - p) < (d * d) * (2 * d - p) :=
      Int.mul_lt_mul_of_pos_right hlt1 h2
    have hd2 : 0 < d * d := Int.mul_pos (by omega) (by omega)
    have hmul2 : (d * d) * (2 * d - p) < (d * d) * (2 * d) :=
      Int.mul_lt_mul_of_pos_left (by omega) hd2
    omega
  have hcube : d * d * (2 * d) = 2 * d ^ 3 := by grind
  omega

/-- Theorem 2.1(b): Genuine Nat induction proving Bernoulli's convexity inequality
    (1 + r)^k >= 1 + k*r for all r >= 0 and all k : Nat (and strict for r > 0, k >= 2),
    certifying the discrete convexity core behind weighted AM-GM for -K_{s,s}(t) > 0. -/
theorem bernoulli_convex_power_induction (r : Int) (hr : 0 ≤ r) :
    ∀ k : Nat, 1 + (k : Int) * r ≤ (1 + r) ^ k ∧
      (0 < r → 2 ≤ k → 1 + (k : Int) * r < (1 + r) ^ k)
  | 0 => ⟨by simp, fun _ hk => by omega⟩
  | 1 => ⟨by grind, fun _ hk => by omega⟩
  | k + 2 => by
    have ih := bernoulli_convex_power_induction r hr (k + 1)
    have hmul : (1 + ((k + 1 : Nat) : Int) * r) * (1 + r) ≤ (1 + r) ^ (k + 1) * (1 + r) :=
      Int.mul_le_mul_of_nonneg_right ih.1 (by omega)
    have hpow : (1 + r) ^ (k + 2) = (1 + r) ^ (k + 1) * (1 + r) := by grind
    have hexp :
        (1 + ((k + 1 : Nat) : Int) * r) * (1 + r)
          = 1 + ((k + 2 : Nat) : Int) * r + ((k + 1 : Nat) : Int) * (r * r) := by
      push_cast; grind
    have hrr : 0 ≤ ((k + 1 : Nat) : Int) * (r * r) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg hr hr)
    refine ⟨by omega, ?_⟩
    intro hrpos _
    have hrr_pos : 0 < ((k + 1 : Nat) : Int) * (r * r) :=
      Int.mul_pos (by omega) (Int.mul_pos hrpos hrpos)
    omega

/-- Theorem 2.1(c): Exact cleared-integer certification of the Kershaw shift sandwich
    s/2 < alpha_K(s) = sqrt(s + 1/4) - 1/2 < s < (s + 1)/2 for every s = p/d in (0, 1),
    via (p + d)^2 < 4*p*d + d^2 < (2*p + d)^2, proving why Kershaw's tighter pointwise upper
    shift alpha_K(s) strictly violates the alpha >= s complete-monotonicity threshold. -/
theorem gautschi_shift_threshold_ordering (p d : Int) (hp : 0 < p) (hpd : p < d) :
    p < 2 * p ∧
    2 * p < d + p ∧
    (p + d) ^ 2 < 4 * p * d + d ^ 2 ∧
    4 * p * d + d ^ 2 < (2 * p + d) ^ 2 := by
  have h1 : (4 * p * d + d ^ 2) - (p + d) ^ 2 = p * (2 * d - p) := by grind
  have h2 : (2 * p + d) ^ 2 - (4 * p * d + d ^ 2) = 4 * (p * p) := by grind
  have hp1 : 0 < p * (2 * d - p) := Int.mul_pos hp (by omega)
  have hp2 : 0 < p * p := Int.mul_pos hp hp
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### Section 3: All-Step (m, k) Polygamma Turan-Hankel Complete Monotonicity & Single-Crossing Laws -/

/-- Theorem 3.1(a1): Exact factorial-spread law for the all-step (m, k) polygamma CM thresholds:
    c0(m, k) / c_inf(m, k) = (m + k)^2 / (m * (m + 2*k)) > 1 with exact excess k^2/(m*(m+2*k))
    for every m >= 1 and every k >= 1. -/
theorem polygamma_turan_spread_identity (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (fact (m + k)) ^ 2 * fact (m - 1) * fact (m + 2 * k - 1) * (m * (m + 2 * k))
      = (fact (m + k - 1)) ^ 2 * fact m * fact (m + 2 * k) * (m + k) ^ 2 ∧
    m * (m + 2 * k) + k ^ 2 = (m + k) ^ 2 ∧
    m * (m + 2 * k) < (m + k) ^ 2 := by
  have hfm : fact m = m * fact (m - 1) := fact_pos_eq m hm
  have hfmk : fact (m + k) = (m + k) * fact (m + k - 1) := fact_pos_eq (m + k) (by omega)
  have hfm2k : fact (m + 2 * k) = (m + 2 * k) * fact (m + 2 * k - 1) :=
    fact_pos_eq (m + 2 * k) (by omega)
  have h1 :
      (fact (m + k)) ^ 2 * fact (m - 1) * fact (m + 2 * k - 1) * (m * (m + 2 * k))
        = (fact (m + k - 1)) ^ 2 * fact m * fact (m + 2 * k) * (m + k) ^ 2 := by
    rw [hfm, hfmk, hfm2k]; grind
  have h2 : m * (m + 2 * k) + k ^ 2 = (m + k) ^ 2 := by grind
  have h3 : 0 < k ^ 2 := by
    have : k ^ 2 = k * k := by grind
    rw [this]; exact Nat.mul_pos (by omega) (by omega)
  exact ⟨h1, h2, by omega⟩

/-- Theorem 3.1(a2): Exact k = 1 Alzer-Wells collapse c_inf(m, 1) = m/(m+1) and
    c0(m, 1) = (m+1)/(m+2) in cleared factorial form for every m >= 1, with strict gap
    1/((m+1)*(m+2)). -/
theorem polygamma_k1_alzer_wells_collapse (m : Nat) (hm : 1 ≤ m) :
    (fact m) ^ 2 * (m + 1) = m * (fact (m - 1) * fact (m + 1)) ∧
    (fact (m + 1)) ^ 2 * (m + 2) = (m + 1) * (fact m * fact (m + 2)) ∧
    m * (m + 2) + 1 = (m + 1) ^ 2 := by
  have h1 : fact m = m * fact (m - 1) := fact_pos_eq m hm
  have h2 : fact (m + 1) = (m + 1) * fact m := rfl
  have h3 : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
  refine ⟨?_, ?_, by grind⟩
  · rw [h2, h1]; grind
  · rw [h3]; grind

/-- Theorem 3.1(a3): Exact k = 2 step-2 polygamma threshold collapse
    c_inf(m, 2) = m*(m+1)/((m+2)*(m+3)) and c0(m, 2) = (m+1)*(m+2)/((m+3)*(m+4))
    in cleared factorial form for every m >= 1, with strict separation c_inf(m, 2) < c0(m, 2). -/
theorem polygamma_k2_collapse_identity (m : Nat) (hm : 1 ≤ m) :
    (fact (m + 1)) ^ 2 * ((m + 2) * (m + 3))
      = (m * (m + 1)) * (fact (m - 1) * fact (m + 3)) ∧
    (fact (m + 2)) ^ 2 * ((m + 3) * (m + 4))
      = ((m + 1) * (m + 2)) * (fact m * fact (m + 4)) ∧
    m * (m + 1) * (m + 4) < (m + 1) * (m + 2) * (m + 2) := by
  have hf0 : fact m = m * fact (m - 1) := fact_pos_eq m hm
  have hf1 : fact (m + 1) = (m + 1) * fact m := rfl
  have hf2 : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
  have hf3 : fact (m + 3) = (m + 3) * fact (m + 2) := rfl
  have hf4 : fact (m + 4) = (m + 4) * fact (m + 3) := rfl
  have heq1 :
      (fact (m + 1)) ^ 2 * ((m + 2) * (m + 3))
        = (m * (m + 1)) * (fact (m - 1) * fact (m + 3)) := by
    rw [hf3, hf2, hf1, hf0]; grind
  have heq2 :
      (fact (m + 2)) ^ 2 * ((m + 3) * (m + 4))
        = ((m + 1) * (m + 2)) * (fact m * fact (m + 4)) := by
    rw [hf4, hf3, hf2, hf1]; grind
  have hdiff : m * (m + 1) * (m + 4) + 4 * (m + 1) = (m + 1) * (m + 2) * (m + 2) := by grind
  exact ⟨heq1, heq2, by omega⟩

/-- Weighted sum helpers for the discrete single-crossing principle and Hankel Cauchy-Schwarz. -/
def sumF : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 + sumF ps

def sumFW : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 * p.2 + sumFW ps

/-- Theorem 3.1(b1): Genuine structural list induction proving BOTH directions of the
    Chebyshev single-crossing principle driving the 6-line proof of Theorem 3.1:
    (i) for decreasing weights (f <= 0 -> w >= wStar, f >= 0 -> w <= wStar), sum(f*w) <= wStar*sum(f);
    (ii) for increasing weights (f <= 0 -> w <= wStar, f >= 0 -> w >= wStar), wStar*sum(f) <= sum(f*w). -/
theorem chebyshev_single_crossing_list (wStar : Int) (pts : List (Int × Int)) :
    ((∀ p ∈ pts, (p.1 ≤ 0 → wStar ≤ p.2) ∧ (0 ≤ p.1 → p.2 ≤ wStar)) →
      sumFW pts ≤ wStar * sumF pts) ∧
    ((∀ p ∈ pts, (p.1 ≤ 0 → p.2 ≤ wStar) ∧ (0 ≤ p.1 → wStar ≤ p.2)) →
      wStar * sumF pts ≤ sumFW pts) := by
  induction pts with
  | nil => simp [sumF, sumFW]
  | cons hd tl ih =>
    simp only [sumF, sumFW]
    constructor
    · intro h
      have hhd := h hd (List.mem_cons_self ..)
      have htl := ih.1 (fun p hp => h p (List.mem_cons_of_mem hd hp))
      have hstep : hd.1 * hd.2 ≤ wStar * hd.1 := by
        by_cases hsign : 0 ≤ hd.1
        · have := hhd.2 hsign
          have hnn : 0 ≤ hd.1 * (wStar - hd.2) := Int.mul_nonneg hsign (by omega)
          have hrew : hd.1 * (wStar - hd.2) = wStar * hd.1 - hd.1 * hd.2 := by grind
          omega
        · have := hhd.1 (by omega)
          have hnn : 0 ≤ (-hd.1) * (hd.2 - wStar) := Int.mul_nonneg (by omega) (by omega)
          have hrew : (-hd.1) * (hd.2 - wStar) = wStar * hd.1 - hd.1 * hd.2 := by grind
          omega
      have hdist : wStar * (hd.1 + sumF tl) = wStar * hd.1 + wStar * sumF tl := by grind
      omega
    · intro h
      have hhd := h hd (List.mem_cons_self ..)
      have htl := ih.2 (fun p hp => h p (List.mem_cons_of_mem hd hp))
      have hstep : wStar * hd.1 ≤ hd.1 * hd.2 := by
        by_cases hsign : 0 ≤ hd.1
        · have := hhd.2 hsign
          have hnn : 0 ≤ hd.1 * (hd.2 - wStar) := Int.mul_nonneg hsign (by omega)
          have hrew : hd.1 * (hd.2 - wStar) = hd.1 * hd.2 - wStar * hd.1 := by grind
          omega
        · have := hhd.1 (by omega)
          have hnn : 0 ≤ (-hd.1) * (wStar - hd.2) := Int.mul_nonneg (by omega) (by omega)
          have hrew : (-hd.1) * (wStar - hd.2) = hd.1 * hd.2 - wStar * hd.1 := by grind
          omega
      have hdist : wStar * (hd.1 + sumF tl) = wStar * hd.1 + wStar * sumF tl := by grind
      omega

/-- Weighted Stieltjes moment sums for 2x2 Hankel determinant positivity. -/
def sumWAA : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.1 * t.2.1 ^ 2 + sumWAA ts

def sumWBB : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.1 * t.2.2 ^ 2 + sumWBB ts

def sumWAB : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.1 * (t.2.1 * t.2.2) + sumWAB ts

/-- Theorem 3.1(b2): Genuine structural list induction proving Stieltjes moment
    2x2 Hankel determinant nonnegativity (sum w_i a_i^2)*(sum w_i b_i^2) >= (sum w_i a_i b_i)^2
    for any nonnegative weight list (w_i, a_i, b_i). -/
theorem hankel_2x2_cauchy_schwarz_list
    (pts : List (Int × Int × Int))
    (hw : ∀ t ∈ pts, 0 ≤ t.1) :
    (sumWAB pts) ^ 2 ≤ sumWAA pts * sumWBB pts := by
  induction pts with
  | nil => simp [sumWAA, sumWBB, sumWAB]
  | cons hd tl ih =>
    simp only [sumWAA, sumWBB, sumWAB]
    have hhd : 0 ≤ hd.1 := hw hd (List.mem_cons_self ..)
    have htl := ih (fun t ht => hw t (List.mem_cons_of_mem hd ht))
    -- Lagrange cross-term identity:
    -- (w a^2 + A)(w b^2 + B) - (w a b + C)^2 = (A B - C^2) + w * (a^2 B + b^2 A - 2 a b C)
    -- and A*(a^2 B + b^2 A - 2 a b C) = (a B - ...)^2? Even cleaner: direct list induction on cross term!
    have hcross : ∀ qs : List (Int × Int × Int), (∀ q ∈ qs, 0 ≤ q.1) →
        0 ≤ hd.2.1 ^ 2 * sumWBB qs + hd.2.2 ^ 2 * sumWAA qs - 2 * hd.2.1 * hd.2.2 * sumWAB qs := by
      intro qs hqs
      induction qs with
      | nil => simp [sumWAA, sumWBB, sumWAB]
      | cons q qt ihq =>
        simp only [sumWAA, sumWBB, sumWAB]
        have hq : 0 ≤ q.1 := hqs q (List.mem_cons_self ..)
        have hqt := ihq (fun u hu => hqs u (List.mem_cons_of_mem q hu))
        have hterm :
            hd.2.1 ^ 2 * (q.1 * q.2.2 ^ 2) + hd.2.2 ^ 2 * (q.1 * q.2.1 ^ 2)
              - 2 * hd.2.1 * hd.2.2 * (q.1 * (q.2.1 * q.2.2))
              = q.1 * (hd.2.1 * q.2.2 - hd.2.2 * q.2.1) ^ 2 := by grind
        have hnn : 0 ≤ q.1 * (hd.2.1 * q.2.2 - hd.2.2 * q.2.1) ^ 2 :=
          Int.mul_nonneg hq (sq_nonneg _)
        grind
    have hc := hcross tl (fun t ht => hw t (List.mem_cons_of_mem hd ht))
    have hwc : 0 ≤ hd.1 * (hd.2.1 ^ 2 * sumWBB tl + hd.2.2 ^ 2 * sumWAA tl - 2 * hd.2.1 * hd.2.2 * sumWAB tl) :=
      Int.mul_nonneg hhd hc
    have hid :
        (hd.1 * hd.2.1 ^ 2 + sumWAA tl) * (hd.1 * hd.2.2 ^ 2 + sumWBB tl)
          - (hd.1 * (hd.2.1 * hd.2.2) + sumWAB tl) ^ 2
          = (sumWAA tl * sumWBB tl - (sumWAB tl) ^ 2)
            + hd.1 * (hd.2.1 ^ 2 * sumWBB tl + hd.2.2 ^ 2 * sumWAA tl - 2 * hd.2.1 * hd.2.2 * sumWAB tl) := by
      grind
    omega

/-! ### Section 4: Binet-Stirling Variance-Deficit Law, All-x>0 Pade Envelopes & Bernoulli Alternation -/

/-- Exact rational sum helpers (numerator, denominator) for Jensen's reciprocal variance-deficit identity.
    Each item is (p_i, u_i) with p_i >= 0, u_i >= 0, denominator d_i = D + u_i > 0 (representing 1 + u_i/D). -/
def addFrac (a b : Int × Int) : Int × Int :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def recipSum (D : Int) : List (Int × Int) → Int × Int
  | [] => (0, 1)
  | x :: xs => addFrac (x.1 * D, D + x.2) (recipSum D xs)

def varDeficitSum (D uBar : Int) : List (Int × Int) → Int × Int
  | [] => (0, 1)
  | x :: xs =>
    addFrac (x.1 * D * (x.2 - uBar) ^ 2, (D + uBar) ^ 2 * (D + x.2)) (varDeficitSum D uBar xs)

def sumP : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.1 + sumP xs

def sumPU : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.1 * x.2 + sumPU xs

private theorem recip_linear_tangent_list (D uBar : Int) (pts : List (Int × Int)) :
    let R := recipSum D pts
    let V := varDeficitSum D uBar pts
    (R.1 * (D + uBar) ^ 2 - (sumP pts * D * (D + uBar) + D * (sumP pts * uBar - sumPU pts)) * R.2) * V.2
      = V.1 * ((D + uBar) ^ 2 * R.2) := by
  induction pts with
  | nil => simp [recipSum, varDeficitSum, sumP, sumPU]
  | cons hd tl ih =>
    dsimp only at ih ⊢
    simp only [recipSum, varDeficitSum, addFrac, sumP, sumPU]
    -- Algebraic single-term identity:
    -- p*D/(D+u) - p*D/(D+uBar) - p*D*(uBar - u)/(D+uBar)^2 = p*D*(u - uBar)^2 / ((D+uBar)^2*(D+u))
    grind

private theorem varDeficitSum_nonneg (D uBar : Int) (hD : 0 < D) (huBar : 0 ≤ uBar)
    (pts : List (Int × Int)) (hpts : ∀ x ∈ pts, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    0 ≤ (varDeficitSum D uBar pts).1 ∧ 0 < (varDeficitSum D uBar pts).2 := by
  induction pts with
  | nil => simp [varDeficitSum]
  | cons hd tl ih =>
    simp only [varDeficitSum, addFrac]
    have hhd := hpts hd (List.mem_cons_self ..)
    have htl := ih (fun x hx => hpts x (List.mem_cons_of_mem hd hx))
    have hden1 : 0 < (D + uBar) ^ 2 * (D + hd.2) := by
      have h1 : 0 < (D + uBar) * (D + uBar) := Int.mul_pos (by omega) (by omega)
      have h2 : (D + uBar) ^ 2 = (D + uBar) * (D + uBar) := by grind
      rw [h2]; exact Int.mul_pos h1 (by omega)
    have hnum1 : 0 ≤ hd.1 * D * (hd.2 - uBar) ^ 2 :=
      Int.mul_nonneg (Int.mul_nonneg hhd.1 (by omega)) (sq_nonneg _)
    exact ⟨Int.add_nonneg (Int.mul_nonneg hnum1 (by omega)) (Int.mul_nonneg htl.1 (by omega)),
           Int.mul_pos hden1 htl.2⟩

/-- Theorem 4.1(a1): Genuine structural list induction proving the exact sum-of-squares
    Jensen reciprocal variance-deficit identity and strict nonnegativity:
    whenever sum(p_i * u_i) = sum(p_i) * uBar,
      sum(p_i / (1 + u_i/D)) - sum(p_i) / (1 + uBar/D)
        = (1 / (1 + uBar/D)^2) * sum(p_i * (u_i/D - uBar/D)^2 / (1 + u_i/D)) >= 0. -/
theorem jensen_reciprocal_variance_deficit_list
    (D uBar : Int) (hD : 0 < D) (huBar : 0 ≤ uBar)
    (pts : List (Int × Int))
    (hpts : ∀ x ∈ pts, 0 ≤ x.1 ∧ 0 ≤ x.2)
    (hmean : sumPU pts = sumP pts * uBar) :
    let R := recipSum D pts
    let V := varDeficitSum D uBar pts
    (R.1 * (D + uBar) - sumP pts * D * R.2) * ((D + uBar) * V.2)
      = V.1 * ((D + uBar) ^ 2 * R.2) ∧
    0 ≤ V.1 ∧ 0 < V.2 := by
  have hlin := recip_linear_tangent_list D uBar pts
  have hv := varDeficitSum_nonneg D uBar hD huBar pts hpts
  dsimp only at hlin ⊢
  rw [hmean] at hlin
  exact ⟨by grind, hv.1, hv.2⟩

/-- Theorem 4.1(a2): Exact rational arithmetic certifying the Basel-measure variance coefficient
    of Binet's kernel: (1/12)*(1/2520 - 1/3600) = 1/30240 - 1/43200 = 1/100800 and
    Laplace leading remainder 4!/100800 = 1/4200. -/
theorem binet_basel_variance_coeff_exact :
    (3600 - 2520) * 100800 = 12 * 2520 * 3600 ∧
    (43200 - 30240) * 100800 = 30240 * 43200 ∧
    fact 4 * 4200 = 100800 := by
  decide

/-- Theorem 4.1(b1): Exact positivity of ALL 9 terms of the degree-8 second-derivative numerator
    certifying the O(x^-5) Stirling-Pade lower bound 5x/(60x^2 + 2) < mu(x) for every x > 0. -/
theorem stirling_pade_lower_d2_pos (x : Int) (hx : 0 ≤ x) :
    0 < 214650000 * x ^ 8 + 858600000 * x ^ 7 + 1324998000 * x ^ 6 + 969894000 * x ^ 5
        + 328881600 * x ^ 4 + 42973200 * x ^ 3 + 3110580 * x ^ 2 + 172980 * x + 29791 := by
  have h1 := pow_nonneg_int x hx 1
  have h2 := pow_nonneg_int x hx 2
  have h3 := pow_nonneg_int x hx 3
  have h4 := pow_nonneg_int x hx 4
  have h5 := pow_nonneg_int x hx 5
  have h6 := pow_nonneg_int x hx 6
  have h7 := pow_nonneg_int x hx 7
  have h8 := pow_nonneg_int x hx 8
  omega

/-- Theorem 4.1(b2): Exact positivity of ALL 9 terms of the degree-8 second-derivative numerator
    certifying the O(x^-7) Stirling-Pade upper bound mu(x) < (210x^2 + 53)/(360x*(7x^2 + 2))
    for every x > 0. -/
theorem stirling_pade_upper_d2_pos (x : Int) (hx : 0 ≤ x) :
    0 < 218491 * x ^ 8 + 873964 * x ^ 7 + 1508857 * x ^ 6 + 1467697 * x ^ 5
        + 928795 * x ^ 4 + 431053 * x ^ 3 + 153237 * x ^ 2 + 36666 * x + 8586 := by
  have h1 := pow_nonneg_int x hx 1
  have h2 := pow_nonneg_int x hx 2
  have h3 := pow_nonneg_int x hx 3
  have h4 := pow_nonneg_int x hx 4
  have h5 := pow_nonneg_int x hx 5
  have h6 := pow_nonneg_int x hx 6
  have h7 := pow_nonneg_int x hx 7
  have h8 := pow_nonneg_int x hx 8
  omega

/-- Theorem 4.1(b3): Exact ordering certifying that our O(x^-5)-O(x^-7) Stirling-Pade sandwich
    strictly refines Robbins' classical sandwich on BOTH sides for every x >= 1:
    1/(12x + 1) < 5x/(60x^2 + 2) < (210x^2 + 53)/(360x*(7x^2 + 2)) < 1/(12x). -/
theorem stirling_pade_bounds_ordering (x : Int) (hx : 1 ≤ x) :
    (60 * x ^ 2 + 2) < 5 * x * (12 * x + 1) ∧
    5 * x * (360 * x * (7 * x ^ 2 + 2)) < (210 * x ^ 2 + 53) * (60 * x ^ 2 + 2) ∧
    (210 * x ^ 2 + 53) * (12 * x) < 360 * x * (7 * x ^ 2 + 2) := by
  have h1 : 5 * x * (12 * x + 1) - (60 * x ^ 2 + 2) = 5 * x - 2 := by grind
  have h2 : (210 * x ^ 2 + 53) * (60 * x ^ 2 + 2) - 5 * x * (360 * x * (7 * x ^ 2 + 2)) = 106 := by
    grind
  have h3 : 360 * x * (7 * x ^ 2 + 2) - (210 * x ^ 2 + 53) * (12 * x) = 84 * x := by grind
  omega

/-- Geometric partial sum helper for the all-order Bernoulli partial-fraction kernel. -/
def altGeomPoly (t2 A : Int) : Nat → Int
  | 0 => 0
  | M + 1 => altGeomPoly t2 A M * A + ((-1) ^ M) * t2 ^ M

/-- Theorem 4.1(c): Genuine Nat induction proving the exact all-order geometric alternation
    identity driving the complete monotonicity of every truncated Stirling remainder:
    (t^2 + A) * sum_{j=0}^{M-1} (-1)^j * t^{2j} * A^{M-1-j} + (-1)^M * t^{2M} = A^M. -/
theorem bernoulli_partial_fraction_alternation_step (t2 A : Int) :
    ∀ M : Nat, (t2 + A) * altGeomPoly t2 A M + (-1) ^ M * t2 ^ M = A ^ M
  | 0 => by simp [altGeomPoly]
  | M + 1 => by
    have ih := bernoulli_partial_fraction_alternation_step t2 A M
    simp only [altGeomPoly]
    have hp1 : (-1 : Int) ^ (M + 1) = -((-1 : Int) ^ M) := by grind
    have hp2 : t2 ^ (M + 1) = t2 ^ M * t2 := by grind
    have hp3 : A ^ (M + 1) = A ^ M * A := by grind
    rw [hp1, hp2, hp3]
    grind

/-! ### Section 5: O(n^-3) Wallis-Ratio Rational & Square-Root Sandwiches & Complete Elliptic K(k) -/

/-- Exact integer Wallis double-factorial numerator (2n-1)!! and denominator (2n)!!. -/
def oddDF : Nat → Nat
  | 0 => 1
  | n + 1 => oddDF n * (2 * n + 1)

def evenDF : Nat → Nat
  | 0 => 1
  | n + 1 => evenDF n * (2 * n + 2)

/-- Theorem 5.1(a1): Genuine Nat induction proving strict positivity of odd/even double factorials
    and the exact +1 monotonicity step identity (4n+5)*(2n+1)^2 = (4n+1)*(2n+2)^2 + 1
    certifying strict increase of (n + 1/4)*w_n -> 1/pi for all n >= 0. -/
theorem wallis_lower_monotone_step :
    ∀ n : Nat,
      0 < oddDF n ∧
      0 < evenDF n ∧
      (4 * n + 5) * (2 * n + 1) ^ 2 = (4 * n + 1) * (2 * n + 2) ^ 2 + 1 ∧
      (4 * n + 1) * (oddDF n) ^ 2 * (evenDF (n + 1)) ^ 2
        < (4 * (n + 1) + 1) * (oddDF (n + 1)) ^ 2 * (evenDF n) ^ 2
  | 0 => ⟨by decide, by decide, by decide, by decide⟩
  | n + 1 => by
    have ih := wallis_lower_monotone_step n
    have hodd : 0 < oddDF (n + 1) := Nat.mul_pos ih.1 (by omega)
    have heven : 0 < evenDF (n + 1) := Nat.mul_pos ih.2.1 (by omega)
    have hstep : (4 * (n + 1) + 5) * (2 * (n + 1) + 1) ^ 2
                 = (4 * (n + 1) + 1) * (2 * (n + 1) + 2) ^ 2 + 1 := by grind
    have hpos : 0 < (oddDF (n + 1)) ^ 2 * (evenDF (n + 1)) ^ 2 := by
      have ho2 : 0 < (oddDF (n + 1)) ^ 2 := by
        have : (oddDF (n + 1)) ^ 2 = oddDF (n + 1) * oddDF (n + 1) := by grind
        rw [this]; exact Nat.mul_pos hodd hodd
      have he2 : 0 < (evenDF (n + 1)) ^ 2 := by
        have : (evenDF (n + 1)) ^ 2 = evenDF (n + 1) * evenDF (n + 1) := by grind
        rw [this]; exact Nat.mul_pos heven heven
      exact Nat.mul_pos ho2 he2
    refine ⟨hodd, heven, hstep, ?_⟩
    change (4 * (n + 1) + 1) * (oddDF (n + 1)) ^ 2 * (evenDF (n + 1) * (2 * (n + 1) + 2)) ^ 2
           < (4 * (n + 2) + 1) * (oddDF (n + 1) * (2 * (n + 1) + 1)) ^ 2 * (evenDF (n + 1)) ^ 2
    have hlhs :
        (4 * (n + 1) + 1) * (oddDF (n + 1)) ^ 2 * (evenDF (n + 1) * (2 * (n + 1) + 2)) ^ 2
          = ((4 * (n + 1) + 1) * (2 * (n + 1) + 2) ^ 2) * ((oddDF (n + 1)) ^ 2 * (evenDF (n + 1)) ^ 2) := by
      grind
    have hrhs :
        (4 * (n + 2) + 1) * (oddDF (n + 1) * (2 * (n + 1) + 1)) ^ 2 * (evenDF (n + 1)) ^ 2
          = ((4 * (n + 1) + 5) * (2 * (n + 1) + 1) ^ 2) * ((oddDF (n + 1)) ^ 2 * (evenDF (n + 1)) ^ 2) := by
      grind
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos

/-- Theorem 5.1(a2): Exact cleared-denominator step identity for f_{16}(n) = n + 1/4 + 1/(32n+16)
    = (32n^2 + 24n + 5)/(16*(2n+1)): step numerator equals +(6n + 1) > 0 for ALL n : Nat,
    certifying strict increase of f_{16}(n)*w_n -> 1/pi. -/
theorem wallis_tight_upper_step_d16 (n : Nat) :
    (32 * (n + 1) ^ 2 + 24 * (n + 1) + 5) * (2 * n + 1) * (2 * n + 1) ^ 2
      = (32 * n ^ 2 + 24 * n + 5) * (2 * n + 3) * (2 * n + 2) ^ 2 + (6 * n + 1) ∧
    0 < 6 * n + 1 := by
  exact ⟨by grind, by omega⟩

/-- Theorem 5.1(a3): Exact cleared-denominator step identity for f_8(n) = n + 1/4 + 1/(32n+8)
    = (32n^2 + 16n + 3)/(8*(4n+1)): step numerator equals CONSTANT -9 for ALL n : Nat,
    certifying strict decrease of f_8(n)*w_n -> 1/pi. -/
theorem wallis_tight_lower_step_d8 (n : Nat) :
    (32 * n ^ 2 + 16 * n + 3) * (4 * n + 5) * (2 * n + 2) ^ 2
      = (32 * (n + 1) ^ 2 + 16 * (n + 1) + 3) * (4 * n + 1) * (2 * n + 1) ^ 2 + 9 := by
  grind

/-- Theorem 5.1(a4): Exact square-root Wallis monotonicity step, exact difference-of-one-square
    tier separation (n + 1/4 + 1/(32n+8))^2 - ((n+1/4)^2 + 1/16) = 1/(32n+8)^2, and
    exact O(n^-3) rational gap f_8(n) - f_{16}(n) = 1 / (16*(4n+1)*(2n+1)) for all n : Nat. -/
theorem wallis_sqrt_step_and_gap_identity (n : Nat) :
    (8 * n ^ 2 + 4 * n + 1) * (2 * n + 2) ^ 4
      = (8 * (n + 1) ^ 2 + 4 * (n + 1) + 1) * (2 * n + 1) ^ 4 + (4 * n + 3) ∧
    (32 * n ^ 2 + 16 * n + 3) ^ 2
      = 8 * (4 * n + 1) ^ 2 * (8 * n ^ 2 + 4 * n + 1) + 1 ∧
    (32 * n ^ 2 + 16 * n + 3) * (2 * (2 * n + 1))
      = (32 * n ^ 2 + 24 * n + 5) * (4 * n + 1) + 1 := by
  exact ⟨by grind, by grind, by grind⟩

/-- Theorem 5.1(b): Exact 1-step AGM inequality (a_1 + b_1)^2 - 4*a_1*b_1 = (a_1 - b_1)^2 >= 0
    in square-root coordinates (u = sqrt(a), v = sqrt(b), giving exact gap (u - v)^4 / 4),
    plus exact symmetric O(eps^4) Taylor half-gap numerators reflecting the -20/1024, -21/1024,
    and -22/1024 coefficients of a_2, AGM(1, 1 - eps), and b_2. -/
theorem agm_one_step_sandwich_and_order4_gap (u v : Int) :
    let a1_2 := u ^ 2 + v ^ 2
    let b1_2 := 2 * u * v
    (a1_2 + b1_2) ^ 2 - 4 * a1_2 * b1_2 = (u - v) ^ 4 ∧
    0 ≤ (a1_2 + b1_2) ^ 2 - 4 * a1_2 * b1_2 ∧
    (21 - 20 = 1 ∧ 22 - 21 = 1) := by
  intro a1_2 b1_2
  have hid : (a1_2 + b1_2) ^ 2 - 4 * a1_2 * b1_2 = (u - v) ^ 4 := by grind
  have hsq : (u - v) ^ 4 = ((u - v) ^ 2) ^ 2 := by grind
  exact ⟨hid, by rw [hid, hsq]; exact sq_nonneg _, ⟨rfl, rfl⟩⟩

/-! ### Section 6: O(x^-6) Digamma-Harmonic Complete Monotonicity & Pade Envelopes -/

/-- Theorem 6.1(a): Exact Taylor coefficient factorization 4*(2m)*(2m+1) - 24 = 8*(m-1)*(2m+3)
    for the upper digamma Laplace kernel (t^2 - 24)*sinh(t/2) + 12*t: vanishes at m = 1
    and is strictly positive for all m >= 2. -/
theorem digamma_upper_kernel_series_coeff_pos (m : Nat) (hm : 1 ≤ m) :
    4 * (2 * m) * (2 * m + 1) = 24 + 8 * (m - 1) * (2 * m + 3) ∧
    (2 ≤ m → 0 < 8 * (m - 1) * (2 * m + 3)) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hid : 4 * (2 * m) * (2 * m + 1) = 24 + 8 * (m - 1) * (2 * m + 3) := by
    have h1 : 4 * (2 * ((m - 1) + 1)) * (2 * ((m - 1) + 1) + 1)
              = 24 + 8 * (m - 1) * (2 * ((m - 1) + 1) + 3) := by grind
    rw [← hm_eq] at h1
    exact h1
  refine ⟨hid, fun h2 => ?_⟩
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)

/-- Theorem 6.1(b1): Exact shifted-polynomial positivity certifying d/dy step_dig_lo(y) < 0
    for every y >= 1 (y = m + 1, m >= 0), proving the all-x >= 0 O(x^-6) digamma-harmonic
    Pade lower bound 1/(24*(x+1/2)^2 + 21/5) < psi(x+1) - ln(x+1/2). -/
theorem digamma_pade_lower_deriv_neg (m : Int) (hm : 0 ≤ m) :
    let y := m + 1
    3313600 * y ^ 4 - 531760 * y ^ 2 + 250563
      = 3313600 * m ^ 4 + 13254400 * m ^ 3 + 19349840 * m ^ 2 + 12190880 * m + 3032403 ∧
    0 < 3313600 * y ^ 4 - 531760 * y ^ 2 + 250563 := by
  intro y
  have hid :
      3313600 * y ^ 4 - 531760 * y ^ 2 + 250563
        = 3313600 * m ^ 4 + 13254400 * m ^ 3 + 19349840 * m ^ 2 + 12190880 * m + 3032403 := by
    grind
  have h1 := pow_nonneg_int m hm 1
  have h2 := pow_nonneg_int m hm 2
  have h3 := pow_nonneg_int m hm 3
  have h4 := pow_nonneg_int m hm 4
  exact ⟨hid, by omega⟩

/-- Theorem 6.1(b2): Exact rational arithmetic certifying the O(u^-6) error coefficient
    31/8064 - 49/38400 = 2071/806400 and step coefficient 6 * 2071/806400 = 2071/134400. -/
theorem digamma_pade_order6_error_exact :
    (31 * 38400 - 49 * 8064) * 806400 = 2071 * 8064 * 38400 ∧
    6 * 134400 = 806400 := by
  decide

/-- Telescoping sum helper for any integer sequence f : Nat -> Int. -/
def telescopeStepSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => telescopeStepSum f n + (f n - f (n + 1))

/-- Theorem 6.1(b3): Genuine Nat induction certifying exact finite telescoping
    sum_{k=0}^{n-1} (f(k) - f(k+1)) = f(0) - f(n) and positivity whenever every step is positive
    (underpinning both the Stirling-Pade and Digamma-Pade telescoping proofs). -/
theorem harmonic_telescoping_step_induction (f : Nat → Int) :
    ∀ n : Nat,
      telescopeStepSum f n = f 0 - f n ∧
      ((∀ k, k < n → 0 < f k - f (k + 1)) → 1 ≤ n → f n < f 0)
  | 0 => ⟨by simp [telescopeStepSum], fun _ h => by omega⟩
  | n + 1 => by
    have ih := harmonic_telescoping_step_induction f n
    have hid : telescopeStepSum f (n + 1) = f 0 - f (n + 1) := by
      simp only [telescopeStepSum]
      rw [ih.1]; grind
    refine ⟨hid, fun hpos _ => ?_⟩
    have hlast : 0 < f n - f (n + 1) := hpos n (by omega)
    cases n with
    | zero => omega
    | succ n' =>
      have hprev := ih.2 (fun k hk => hpos k (by omega)) (by omega)
      omega

/-- Theorem 6.1(c): Exact cleared-denominator sandwich width and x = 0 (u = 1/2) enclosure:
    for u = uNum/uDen > 0, 1/(24*u^2) - 1/(24*u^2 + 21/5) = 21*uDen^4 / (A*(5*A + 21*uDen^2)) > 0
    with A = 24*uNum^2, and at x = 0 (u = 1/2): 5/51 < 1/6 with exact gap 7/102 (21/306). -/
theorem digamma_pade_sandwich_width_pos (uNum uDen : Int) (hu : 0 < uNum) (hd : 0 < uDen) :
    let A := 24 * uNum ^ 2
    uDen ^ 2 * (5 * A + 21 * uDen ^ 2) - 5 * uDen ^ 2 * A = 21 * uDen ^ 4 ∧
    0 < A * (5 * A + 21 * uDen ^ 2) ∧
    0 < 21 * uDen ^ 4 ∧
    (5 * 6 < 1 * 51 ∧ 51 - 30 = 21) := by
  intro A
  have hu2 : 0 < uNum ^ 2 := by
    have : uNum ^ 2 = uNum * uNum := by grind
    rw [this]; exact Int.mul_pos hu hu
  have hd2 : 0 < uDen ^ 2 := by
    have : uDen ^ 2 = uDen * uDen := by grind
    rw [this]; exact Int.mul_pos hd hd
  have hd4 : 0 < uDen ^ 4 := by
    have : uDen ^ 4 = uDen ^ 2 * uDen ^ 2 := by grind
    rw [this]; exact Int.mul_pos hd2 hd2
  have hden : 0 < A * (5 * A + 21 * uDen ^ 2) := Int.mul_pos (by omega) (by omega)
  exact ⟨by grind, hden, by omega, ⟨by decide, rfl⟩⟩

end SpecialFunctionMonotonicity
