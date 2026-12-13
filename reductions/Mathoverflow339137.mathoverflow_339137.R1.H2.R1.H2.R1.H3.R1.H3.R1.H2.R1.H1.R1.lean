import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1 of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Degree 10 with `P_1, P_9 ∈ {0, 1}`: split by the two end coefficients

The step asks: for normalized monic factors `P`, `Q` with `deg P = 10`, a `0, 1` product and
`P_1, P_9 ∈ {0, 1}`, `P` is a `0, 1` polynomial.

`main` splits on the values of `P_1` and `P_9`. The case `P_1 = 1, P_9 = 0` is turned into the
case `P_1 = 0, P_9 = 1` by reversing both factors. In the case `P_1 = P_9 = 0`, the trinomials
`1 + b x^k + x^10` with `k = 1, 2, 5, 8, 9` are excluded by the step itself, and the others
(`k = 3, 4, 6, 7`) are handed to `H1`.

What is left (the pieces need fewer hypotheses than the step, so they are stated without the
degree, gap and palindrome conditions):

* `H1`: no fractional trinomial `1 + b x^k + x^10` has a `0, 1` product with a monic
  nonnegative cofactor of constant term `1` (a case of the merged trinomial theorem);
* `H2`: `P_1 = P_9 = 0` and `P` not a fractional trinomial;
* `H3`: `P_1 = 0`, `P_9 = 1`;
* `H4`: `P_1 = P_9 = 1`.
-/

open Polynomial

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1

open Mathoverflow339137

/-- No fractional trinomial `1 + b x^k + x^10` has a `0, 1` product with a monic nonnegative
cofactor of constant term `1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 9 → ∀ b : ℝ, 0 < b → b < 1 → ∀ Q : ℝ[X], Q.Monic →
    (∀ n, 0 ≤ Q.coeff n) → Q.coeff 0 = 1 → IsZeroOne ((1 + C b * X ^ k + X ^ 10) * Q) → False

/-- Degree 10, `P_1 = P_9 = 0`, `P` not a fractional trinomial. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) →
    P.coeff 1 = 0 → P.coeff 9 = 0 →
    (∀ k, 1 ≤ k → k ≤ 9 → ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ k + X ^ 10) →
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1

/-- Degree 10, `P_1 = 0`, `P_9 = 1`. -/
def H3 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) →
    P.coeff 1 = 0 → P.coeff 9 = 1 →
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1

/-- Degree 10, `P_1 = P_9 = 1`. -/
def H4 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) →
    P.coeff 1 = 1 → P.coeff 9 = 1 →
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 P Q hP hQ hp hq hp0 hq0 hd _ hR _ _ _ htrinom hz1 hz9
  have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
  rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff]
  rcases hz1 with h1a | h1a <;> rcases hz9 with h9a | h9a
  · refine h2 P Q hP hQ hp hq hp0 hq0 hd hR' h1a h9a ?_
    intro k hk1 hk9 b hb hb1 heq
    by_cases hk : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7
    · apply h1 k hk1 hk9 b hb hb1 Q hQ hq hq0
      rw [← heq]
      exact hR
    · have hdiv : k ∣ P.natDegree ∨ P.natDegree - k ∣ P.natDegree := by
        rw [hd]
        interval_cases k <;> first | exact Or.inl (by decide) | exact Or.inr (by decide) | exact absurd (by decide) hk
      apply htrinom k hk1 (by omega) hdiv b hb hb1
      rw [hd]
      exact heq
  · exact h3 P Q hP hQ hp hq hp0 hq0 hd hR' h1a h9a
  · obtain ⟨hPr, hpr0, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
    obtain ⟨hQr, hqr0, -, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
    have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
    have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
    have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨
        (P.reverse * Q.reverse).coeff n = 1 := by
      intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hR' _
    have hdr10 : P.reverse.natDegree = 10 := by rw [hdr, hd]
    have rc : ∀ i, i ≤ 10 → P.reverse.coeff i = P.coeff (10 - i) := by
      intro i hi; rw [hcr i (by omega), hd]
    have key := h3 P.reverse Q.reverse hPr hQr hpr hqr hpr0 hqr0 hdr10 hRr
      (by rw [rc 1 (by norm_num)]; exact h9a) (by rw [rc 9 (by norm_num)]; exact h1a)
    intro n
    rcases Nat.lt_or_ge 10 n with hn | hn
    · left
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · have := key (10 - n)
      rwa [rc (10 - n) (by omega), show 10 - (10 - n) = n by omega] at this
  · exact h4 P Q hP hQ hp hq hp0 hq0 hd hR' h1a h9a

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
