import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 4 more primes, the first at least 31. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 15, 18 come from divisors of 46683) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). This link is one exponent case of its parent, fixed by an exponent split (s224). -/
namespace Erdos470S224S0

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 19) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 15, 18]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [13]
  | 14 => [1, 13]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 15 => 1
  | 18 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 46683 % x = 0 ∧ x < 46683 := by decide

private lemma shift_ok : ∀ b, b < 19 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 46683 ∣ B) (hB : 46683 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 19 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 19) q
  have hml := Nat.mod_lt (t - 19) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 19 ≤ a ∧ a ≤ 3 * q + 18 ∧
      (b < 19 → bad b = false) ∧ q * b + 19 ≤ t := by
    by_cases hbad : (t - 19) / q < 19 ∧ bad ((t - 19) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 19) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 19) / q) ≤ q * ((t - 19) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 19) / q - shf ((t - 19) / q)) =
          q * ((t - 19) / q) - q * shf ((t - 19) / q) := Nat.mul_sub _ _ _
      exact ⟨19 + (t - 19) % q + q * shf ((t - 19) / q), (t - 19) / q - shf ((t - 19) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨19 + (t - 19) % q, (t - 19) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 19) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 19 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 19 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1919/1000 -/

private lemma grow' {A q : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hP : PP A)
    (hr : 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1919 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1919 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 46683 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1919 * A) = 1919 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1919 * (A * q ^ e) = (1919 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hP : PP A)
    (hr : 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 4 * q + 41 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1919 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 41 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 41 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hP : PP A)
    (hr0 : 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 37 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 14 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := Nat.mul_pos hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact Nat.mul_pos hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.le_of_dvd (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    Nat.le_of_dvd (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k3 : r * 14 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 46683 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 46683 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def gapRun : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + 19 ≤ U + 1) && gapRun (U + x) V xs

private lemma validIvs_gapRun : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ), ValidIvs S0 [(19, U)] →
    l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun U V l = true → ValidIvs (S0 ∪ l.toFinset) [(19, V)]
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun, decide_eq_true_eq] at hg
    intro iv hiv t h1 h2
    rw [List.mem_singleton] at hiv
    subst hiv
    obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 (by simp only at h2 ⊢; omega)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hx0 : x ∉ S0 := hdis x List.mem_cons_self
    have hstep : ValidIvs (insert x S0) [(19, U + x)] := by
      intro iv hiv t h1 h2
      rw [List.mem_singleton] at hiv
      subst hiv
      simp only at h1 h2
      by_cases htU : t ≤ U
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 htU
        exact ⟨Q, hQ.trans (Finset.subset_insert _ _), hs⟩
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) (t - x) (by simp only; omega) (by simp only; omega)
        have hxQ : x ∉ Q := fun hm => hx0 (hQ hm)
        refine ⟨insert x Q, Finset.insert_subset_insert _ hQ, ?_⟩
        rw [Finset.sum_insert hxQ, hs]
        omega
    have hdis' : ∀ y ∈ xs, y ∉ insert x S0 := by
      intro y hy hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hx hy
      · exact hdis y (List.mem_cons_of_mem _ hy) hm
    refine validIvs_sub ?_ (validIvs_gapRun xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2)
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hy ⊢
    tauto

private def dsP (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (divsS fs).filter (fun d => decide (d < P))

private def dsLo (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => decide (d < 32))

private def dsHi (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => !decide (d < 32))

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  (dsP P fs).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 38) ||
    (containedB [(19, (dsLo P fs).sum - 19)] (subsetSumIvs (dsLo P fs)) &&
      gapRun ((dsLo P fs).sum - 19) (S - P - 19) (dsHi P fs).reverse)) &&
  decide (1919 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1919 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hndP : (dsP P fs).Nodup := (nodup_of_descB hnd).filter _
  have hsub : ∀ d ∈ dsP P fs, d ∈ P.properDivisors := by
    intro d hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | ⟨hc1, hc2⟩
  · have := of_decide_eq_true hc
    omega
  · have hndLo : (dsLo P fs).Nodup := hndP.filter _
    have hv0 : ValidIvs (dsLo P fs).toFinset [(19, (dsLo P fs).sum - 19)] :=
      validIvs_contained (validIvs_subsetSumIvs _ hndLo) hc1
    have hndHi : (dsHi P fs).reverse.Nodup := List.nodup_reverse.mpr (hndP.filter _)
    have hdis : ∀ x ∈ (dsHi P fs).reverse, x ∉ (dsLo P fs).toFinset := by
      intro x hx hx'
      have a1 := (List.mem_filter.mp (List.mem_reverse.mp hx)).2
      have a2 := (List.mem_filter.mp (List.mem_toFinset.mp hx')).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at a1 a2
      exact a1 a2
    have hv := validIvs_gapRun _ _ _ _ hv0 hndHi hdis hc2
    have hv' : ValidIvs P.properDivisors [(19, S - P - 19)] := by
      refine validIvs_sub ?_ hv
      intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact hsub d (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      · exact hsub d (List.mem_filter.mp (List.mem_reverse.mp (List.mem_toFinset.mp hd))).1
    exact hv' _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [List.any_eq_false]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (14 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 37 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) || decide (num * tN q j ≤ 2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 100000 lo cap num den

private def segQ (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q => (sv q || eloop rec j q cap num den 100 q (q + 1)) && segQ rec j cap num den n (q + 2)

private lemma qloop_seg (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) :
    ∀ n m q, segQ rec j cap num den n q = true →
      qloop rec j m (q + 2 * n) cap num den = true → qloop rec j (m + n) q cap num den = true
  | 0, m, q, _, h => by simpa using h
  | n + 1, m, q, hs, h => by
    simp only [segQ, Bool.and_eq_true] at hs
    have h' := qloop_seg rec j cap num den n m (q + 2) hs.2
      (by rwa [show q + 2 + 2 * n = q + 2 * (n + 1) by ring])
    rw [show m + (n + 1) = (m + n) + 1 by ring, qloop, h', hs.1]
    simp

private lemma qsg {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den : ℕ} (n m q : ℕ)
    (hs : segQ rec j cap num den n q = true) (h : qloop rec j m (q + 2 * n) cap num den = true) :
    qloop rec j (m + n) q cap num den = true :=
  qloop_seg rec j cap num den n m q hs h

private lemma seg_one1 {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den q : ℕ}
    (h : eloop rec j q cap num den 100 q (q + 1) = true) : segQ rec j cap num den 1 q = true := by
  simp [segQ, h]

private lemma eloop_cons {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j q cap num den n pw s : ℕ}
    (h1 : (gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) = true)
    (h2 : eloop rec j q cap num den n (pw * q) (1 + q * s) = true) :
    eloop rec j q cap num den (n + 1) pw s = true := by
  rw [eloop, h1, h2]
  simp

private lemma rec_ok {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 lo cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB]; exact h

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := Nat.le_self_pow hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (Nat.le_self_pow he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := Nat.mul_le_mul k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 46683 ≤ A → 46683 ∣ A → 37 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 14 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (Nat.le_mul_of_pos_right A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm hho hab hdef

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := Nat.mul_lt_mul_of_pos_left K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact Nat.mul_le_mul_left S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := Nat.pow_le_pow_right hr hfF
      omega
    · rcases Nat.eq_or_lt_of_le hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 37 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 3 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← Nat.mul_add, show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := Nat.mul_pos (by omega) hd0
  rcases Nat.lt_or_ge f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := List.contains_iff_mem.mp hb
      have h2 := List.all_eq_true.mp hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := Nat.mod_lt S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := Nat.mul_le_mul_right d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [Nat.mul_comm d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [Nat.mul_comm d r, Nat.mul_add, Nat.mul_one]; omega
      have := Nat.lt_of_mul_lt_mul_left c1
      have := Nat.lt_of_mul_lt_mul_left c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hP : PP A)
    (hr0 : 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 31 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hNpos : 0 < A * r ^ f := Nat.mul_pos hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := Nat.mul_le_mul_left A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold Nat.Deficient at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := Nat.mul_pos hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [Nat.mem_properDivisors]
      have k1 : r ^ 2 ≤ r ^ f := Nat.pow_le_pow_right (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left r hr2
      refine ⟨Nat.mul_dvd_mul_left A (dvd_pow_self r (by omega)), ?_⟩
      have := Nat.mul_le_mul_left A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold Nat.Deficient at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 46683 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 46683 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact Nat.mul_pos (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := Nat.mul_le_mul_left _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (Nat.lt_of_mul_lt_mul_right k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private def tailA : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailA k (q + 2) (A * q ^ e) N

private lemma tail_sigA : ∀ (k lo A N : ℕ), tailA k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sigA k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cutA {k lo A N : ℕ} (ht : tailA k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sigA k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 46683 ≤ A → 46683 ∣ A → 31 ≤ lo → 37 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, Nat.mul_div_cancel_left _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (Nat.le_self_pow (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := Nat.mul_le_mul_left (A * q ^ e) hM2
      have := Nat.mul_pos hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 46683 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, Nat.mul_div_cancel_left _ (Nat.mul_pos hApos hpos), Nat.le_div_iff_mul_le hpos,
          Nat.mul_comm]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := Nat.pow_le_pow_right hq.pos hee
          have c2 := Nat.mul_le_mul c1 hqk
          omega
        · rcases Nat.eq_or_lt_of_le hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → lo ≤ q' → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd le_rfl hqlo h

/- The link: n = 3^3 * 7^e * 13^e * 19^1 times 4 further primes, the first at least 31. -/

private def PF (b1 b2 : ℕ) : ℕ := 3 ^ 3 * 7 ^ b1 * 13 ^ b2 * 19 ^ 1

private def SF (b1 b2 : ℕ) : ℕ := sigmaPE 3 3 * sigmaPE 7 b1 * sigmaPE 13 b2 * sigmaPE 19 1

private lemma sigPF (b1 b2 : ℕ) : ∑ d ∈ (PF b1 b2).divisors, d = SF b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 3 * 7 ^ b1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) 1,
    sig_mul_pow (A := 3 ^ 3 * 7 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 3) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 46683 ≤ PF b1 b2 := by
  unfold PF
  calc (46683 : ℕ) = 3 ^ 3 * 7 ^ 1 * 13 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ 3 * 7 ^ b1 * 13 ^ b2 * 19 ^ 1 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 46683 ∣ PF b1 b2 := by
  unfold PF
  rw [show (46683 : ℕ) = 3 ^ 3 * 7 ^ 1 * 13 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 13 hb2)) (dvd_refl _))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 q : ℕ) : Bool :=
  (decide (33 ≤ q))

private def caseOK (b1 b2 q e : ℕ) : Bool :=
  !decide (PF b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 q ||
  decide (SF b1 b2 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b1 b2 * q ^ e) * tD (q + 2) 2) ||
  (decide (4 * q + 41 ≤ PF b1 b2) && (
  (decide (14 ≤ Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e)))) ||
  gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e)))

private def qsR (b1 b2 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 7).all (fun e => caseOK b1 b2 q e))

private def qsOK (b1 b2 : ℕ) : Bool := qsR b1 b2 31 6032

private def boxOK (b1 b2 : ℕ) : Bool :=
  !decide (PF b1 b2 * 1324785 < 10 ^ 21) || decide (2 * PF b1 b2 ≤ SF b1 b2) ||
    (baseOK (PF b1 b2) (SF b1 b2) [(3, 3), (7, b1), (13, b2), (19, 1)] && qsOK b1 b2)

private lemma qs_cut {b1 b2 : ℕ} (c : ℕ) (h1 : qsR b1 b2 31 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 * (31 + 2 * c) * RQ (31 + 2 * c)) : qsOK b1 b2 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 31 + 2 * c ≤ 31 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 31 + 2 * i ≤ (31 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b1 b2 * (31 + 2 * c) * RQ (31 + 2 * c) ≤ PF b1 b2 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b1 b2 : ℕ) : Bool := baseOK (PF b1 b2) (SF b1 b2) [(3, 3), (7, b1), (13, b2), (19, 1)]

private lemma box_of {b1 b2 : ℕ} (hb : baseB b1 b2 = true) (hq : qsOK b1 b2 = true) : boxOK b1 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 lo a = true) (h2 : qsR b1 b2 (lo + 2 * a) c = true) : qsR b1 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 q e : ℕ} (hk : 4 * q + 41 ≤ PF b1 b2) (h : gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e) = true) : caseOK b1 b2 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS4 : PLift (qsR 1 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 1 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS6 : PLift (qsR 1 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS7 : PLift (qsR 1 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS8 : PLift (qsR 1 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS9 : PLift (qsR 1 1 3531 250 = true) := ⟨by decide +kernel⟩
private def QS10 : PLift (qsR 1 1 4031 250 = true) := ⟨by decide +kernel⟩
private def QS11 : PLift (qsR 1 1 4531 250 = true) := ⟨by decide +kernel⟩
private def QS12 : PLift (qsR 1 1 5031 250 = true) := ⟨by decide +kernel⟩
private def QS13 : PLift (qsR 1 1 5531 250 = true) := ⟨by decide +kernel⟩
private def QS14 : PLift (qsR 1 1 6031 250 = true) := ⟨by decide +kernel⟩
private def QS15 : PLift (qsR 1 1 6531 250 = true) := ⟨by decide +kernel⟩
private def QS16 : PLift (qsR 1 1 7031 250 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 1 1 7531 250 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 1 1 8031 250 = true) := ⟨by decide +kernel⟩
private def QS19 : PLift (qsR 1 1 8531 250 = true) := ⟨by decide +kernel⟩
private def QS20 : PLift (qsR 1 1 9031 250 = true) := ⟨by decide +kernel⟩
private def QS21 : PLift (qsR 1 1 9531 250 = true) := ⟨by decide +kernel⟩
private def QS22 : PLift (qsR 1 1 10031 250 = true) := ⟨by decide +kernel⟩
private def QS23 : PLift (qsR 1 1 10531 250 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 1 1 11031 250 = true) := ⟨by decide +kernel⟩
private def QS25 : PLift (qsR 1 1 11531 250 = true) := ⟨by decide +kernel⟩
private def QS26 : PLift (qsR 1 1 12031 32 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 1 1 = true) := ⟨box_of XB1.down (qs_split 31 250 5782 QS2.down (qs_split 531 250 5532 QS3.down (qs_split 1031 250 5282 QS4.down (qs_split 1531 250 5032 QS5.down (qs_split 2031 250 4782 QS6.down (qs_split 2531 250 4532 QS7.down (qs_split 3031 250 4282 QS8.down (qs_split 3531 250 4032 QS9.down (qs_split 4031 250 3782 QS10.down (qs_split 4531 250 3532 QS11.down (qs_split 5031 250 3282 QS12.down (qs_split 5531 250 3032 QS13.down (qs_split 6031 250 2782 QS14.down (qs_split 6531 250 2532 QS15.down (qs_split 7031 250 2282 QS16.down (qs_split 7531 250 2032 QS17.down (qs_split 8031 250 1782 QS18.down (qs_split 8531 250 1532 QS19.down (qs_split 9031 250 1282 QS20.down (qs_split 9531 250 1032 QS21.down (qs_split 10031 250 782 QS22.down (qs_split 10531 250 532 QS23.down (qs_split 11031 250 282 QS24.down (qs_split 11531 250 32 QS25.down QS26.down))))))))))))))))))))))))⟩

private def XB27 : PLift (baseB 1 2 = true) := ⟨by decide +kernel⟩
private def T28 : PLift (qloop (gBB 0) 1 83537 33185 206825019094 9669427200 4835004993 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1424 30337 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1567 27203 = true) := ⟨by decide +kernel⟩
private def S31 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1565 24073 = true) := ⟨by decide +kernel⟩
private def S32 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1562 20949 = true) := ⟨by decide +kernel⟩
private def S33 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1567 17815 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1566 14683 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1568 11547 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1572 8403 = true) := ⟨by decide +kernel⟩
private def S37 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1511 5381 = true) := ⟨by decide +kernel⟩
private def S38 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1318 2745 = true) := ⟨by decide +kernel⟩
private def S39 : PLift (segQ (gBB 0) 1 206825019094 9669427200 4835004993 1243 259 = true) := ⟨by decide +kernel⟩
private lemma O40 : gBB 1 259 206825019094 9669427200 4835004993 = true :=
  gBB_succ (k := 0) (qsg 1243 98757 259 S39.down (qsg 1318 97439 2745 S38.down (qsg 1511 95928 5381 S37.down (qsg 1572 94356 8403 S36.down (qsg 1568 92788 11547 S35.down (qsg 1566 91222 14683 S34.down (qsg 1567 89655 17815 S33.down (qsg 1562 88093 20949 S32.down (qsg 1565 86528 24073 S31.down (qsg 1567 84961 27203 S30.down (qsg 1424 83537 30337 S29.down T28.down)))))))))))

private def T41 : PLift (qloop (gBB 0) 1 85945 28369 804766611 2485080268800 1242596283201 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 9 28351 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1566 25219 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1565 22089 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1564 18961 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1572 15817 = true) := ⟨by decide +kernel⟩
private def S47 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1565 12687 = true) := ⟨by decide +kernel⟩
private def S48 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1572 9543 = true) := ⟨by decide +kernel⟩
private def S49 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1575 6393 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1575 3243 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 0) 1 804766611 2485080268800 1242596283201 1492 259 = true) := ⟨by decide +kernel⟩
private lemma O52 : gBB 1 259 804766611 2485080268800 1242596283201 = true :=
  gBB_succ (k := 0) (qsg 1492 98508 259 S51.down (qsg 1575 96933 3243 S50.down (qsg 1575 95358 6393 S49.down (qsg 1572 93786 9543 S48.down (qsg 1565 92221 12687 S47.down (qsg 1572 90649 15817 S46.down (qsg 1564 89085 18961 S45.down (qsg 1565 87520 22089 S44.down (qsg 1566 85954 25219 S43.down (qsg 9 85945 28351 S42.down T41.down))))))))))

private def H53 : PLift ((gtest 638665666560000 319347244782657 || gBB 1 259 3131387 638665666560000 319347244782657) = true) := ⟨by decide +kernel⟩
private def E54 : PLift (eloop (gBB 1) 2 257 53154029907327 37478400 18813249 97 4362470401 4379511301 = true) := ⟨by decide +kernel⟩
private def T55 : PLift (qloop (gBB 0) 1 93407 13451 202106577594 9894297600 4947884487 = true) := ⟨by decide +kernel⟩
private def S56 : PLift (segQ (gBB 0) 1 202106577594 9894297600 4947884487 940 11571 = true) := ⟨by decide +kernel⟩
private def S57 : PLift (segQ (gBB 0) 1 202106577594 9894297600 4947884487 1572 8427 = true) := ⟨by decide +kernel⟩
private def S58 : PLift (segQ (gBB 0) 1 202106577594 9894297600 4947884487 1519 5389 = true) := ⟨by decide +kernel⟩
private def S59 : PLift (segQ (gBB 0) 1 202106577594 9894297600 4947884487 1318 2753 = true) := ⟨by decide +kernel⟩
private def S60 : PLift (segQ (gBB 0) 1 202106577594 9894297600 4947884487 1244 265 = true) := ⟨by decide +kernel⟩
private lemma O61 : gBB 1 265 202106577594 9894297600 4947884487 = true :=
  gBB_succ (k := 0) (qsg 1244 98756 265 S60.down (qsg 1318 97438 2753 S59.down (qsg 1519 95919 5389 S58.down (qsg 1572 94347 8427 S57.down (qsg 940 93407 11571 S56.down T55.down)))))

private def H62 : PLift ((gtest 2602237747200 1301293620081 || gBB 1 265 768466074 2602237747200 1301293620081) = true) := ⟨by decide +kernel⟩
private def H63 : PLift ((gtest 684388564992000 342240222081303 || gBB 1 265 2921924 684388564992000 342240222081303) = true) := ⟨by decide +kernel⟩
private def E64 : PLift (eloop (gBB 1) 2 263 53154029907327 37478400 18813249 97 4784350561 4802611441 = true) := ⟨by decide +kernel⟩
private def T65 : PLift (qloop (gBB 0) 1 96298 7677 196140331761 10194124800 5098390479 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segQ (gBB 0) 1 196140331761 10194124800 5098390479 1139 5399 = true) := ⟨by decide +kernel⟩
private def S67 : PLift (segQ (gBB 0) 1 196140331761 10194124800 5098390479 1316 2767 = true) := ⟨by decide +kernel⟩
private def S68 : PLift (segQ (gBB 0) 1 196140331761 10194124800 5098390479 1247 273 = true) := ⟨by decide +kernel⟩
private lemma O69 : gBB 1 273 196140331761 10194124800 5098390479 = true :=
  gBB_succ (k := 0) (qsg 1247 98753 273 S68.down (qsg 1316 97437 2767 S67.down (qsg 1139 96298 5399 S66.down T65.down)))

private def T70 : PLift (qloop (gBB 0) 1 96087 8099 723765061 2762645299200 1381663819809 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 0) 1 723765061 2762645299200 1381663819809 838 6423 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segQ (gBB 0) 1 723765061 2762645299200 1381663819809 1577 3269 = true) := ⟨by decide +kernel⟩
private def S73 : PLift (segQ (gBB 0) 1 723765061 2762645299200 1381663819809 1498 273 = true) := ⟨by decide +kernel⟩
private lemma O74 : gBB 1 273 723765061 2762645299200 1381663819809 = true :=
  gBB_succ (k := 0) (qsg 1498 98502 273 S73.down (qsg 1577 96925 3269 S72.down (qsg 838 96087 6423 S71.down T70.down)))

private def H75 : PLift ((gtest 748676913561600 374430895168239 || gBB 1 273 2670719 748676913561600 374430895168239) = true) := ⟨by decide +kernel⟩
private def E76 : PLift (eloop (gBB 1) 2 271 53154029907327 37478400 18813249 97 5393580481 5413556705 = true) := ⟨by decide +kernel⟩
private def T77 : PLift (qloop (gBB 0) 1 97199 5881 191891804719 10418995200 5211269973 = true) := ⟨by decide +kernel⟩
private def S78 : PLift (segQ (gBB 0) 1 191891804719 10418995200 5211269973 236 5409 = true) := ⟨by decide +kernel⟩
private def S79 : PLift (segQ (gBB 0) 1 191891804719 10418995200 5211269973 1316 2777 = true) := ⟨by decide +kernel⟩
private def S80 : PLift (segQ (gBB 0) 1 191891804719 10418995200 5211269973 1249 279 = true) := ⟨by decide +kernel⟩
private lemma O81 : gBB 1 279 191891804719 10418995200 5211269973 = true :=
  gBB_succ (k := 0) (qsg 1249 98751 279 S80.down (qsg 1316 97435 2777 S79.down (qsg 236 97199 5409 S78.down T77.down)))

private def H82 : PLift ((gtest 2886099148800 1443521782521 || gBB 1 279 692750197 2886099148800 1443521782521) = true) := ⟨by decide +kernel⟩
private def H83 : PLift ((gtest 799449501696000 399855533758317 || gBB 1 279 2500903 799449501696000 399855533758317) = true) := ⟨by decide +kernel⟩
private def E84 : PLift (eloop (gBB 1) 2 277 53154029907327 37478400 18813249 97 5887339441 5908670381 = true) := ⟨by decide +kernel⟩
private def T85 : PLift (qloop (gBB 0) 1 97586 5111 189160248780 10568908800 5286522969 = true) := ⟨by decide +kernel⟩
private def S86 : PLift (segQ (gBB 0) 1 189160248780 10568908800 5286522969 1162 2787 = true) := ⟨by decide +kernel⟩
private def S87 : PLift (segQ (gBB 0) 1 189160248780 10568908800 5286522969 1252 283 = true) := ⟨by decide +kernel⟩
private lemma O88 : gBB 1 283 189160248780 10568908800 5286522969 = true :=
  gBB_succ (k := 0) (qsg 1252 98748 283 S87.down (qsg 1162 97586 2787 S86.down T85.down))

private def T89 : PLift (qloop (gBB 0) 1 97501 5281 673168145 2969900851200 1485512954289 = true) := ⟨by decide +kernel⟩
private def S90 : PLift (segQ (gBB 0) 1 673168145 2969900851200 1485512954289 994 3293 = true) := ⟨by decide +kernel⟩
private def S91 : PLift (segQ (gBB 0) 1 673168145 2969900851200 1485512954289 1505 283 = true) := ⟨by decide +kernel⟩
private lemma O92 : gBB 1 283 673168145 2969900851200 1485512954289 = true :=
  gBB_succ (k := 0) (qsg 1505 98495 283 S91.down (qsg 994 97501 3293 S90.down T89.down))

private def H93 : PLift ((gtest 834542176665600 417429140155209 || gBB 1 283 2395616 834542176665600 417429140155209) = true) := ⟨by decide +kernel⟩
private def E94 : PLift (eloop (gBB 1) 2 281 53154029907327 37478400 18813249 97 6234839521 6257106805 = true) := ⟨by decide +kernel⟩
private def T95 : PLift (qloop (gBB 0) 1 97741 4803 187823427234 10643865600 5324149467 = true) := ⟨by decide +kernel⟩
private def S96 : PLift (segQ (gBB 0) 1 187823427234 10643865600 5324149467 1006 2791 = true) := ⟨by decide +kernel⟩
private def S97 : PLift (segQ (gBB 0) 1 187823427234 10643865600 5324149467 1253 285 = true) := ⟨by decide +kernel⟩
private lemma O98 : gBB 1 285 187823427234 10643865600 5324149467 = true :=
  gBB_succ (k := 0) (qsg 1253 98747 285 S97.down (qsg 1006 97741 2791 S96.down T95.down))

private def T99 : PLift (qloop (gBB 0) 1 97667 4951 663687022 3012251443200 1506734299161 = true) := ⟨by decide +kernel⟩
private def S100 : PLift (segQ (gBB 0) 1 663687022 3012251443200 1506734299161 826 3299 = true) := ⟨by decide +kernel⟩
private def S101 : PLift (segQ (gBB 0) 1 663687022 3012251443200 1506734299161 1507 285 = true) := ⟨by decide +kernel⟩
private lemma O102 : gBB 1 285 663687022 3012251443200 1506734299161 = true :=
  gBB_succ (k := 0) (qsg 1507 98493 285 S101.down (qsg 826 97667 3299 S100.down T99.down))

private def H103 : PLift ((gtest 852467195904000 426405806662563 || gBB 1 285 2345183 852467195904000 426405806662563) = true) := ⟨by decide +kernel⟩
private def E104 : PLift (eloop (gBB 1) 2 283 53154029907327 37478400 18813249 97 6414247921 6436993481 = true) := ⟨by decide +kernel⟩
private def H105 : PLift ((gtest 11018649600 5512281957 || gBB 1 295 181413071356 11018649600 5512281957) = true) := ⟨by decide +kernel⟩
private def T106 : PLift (qloop (gBB 0) 1 98242 3811 619157240 3228501811200 1615098613401 = true) := ⟨by decide +kernel⟩
private def S107 : PLift (segQ (gBB 0) 1 619157240 3228501811200 1615098613401 249 3313 = true) := ⟨by decide +kernel⟩
private def S108 : PLift (segQ (gBB 0) 1 619157240 3228501811200 1615098613401 1509 295 = true) := ⟨by decide +kernel⟩
private lemma O109 : gBB 1 295 619157240 3228501811200 1615098613401 = true :=
  gBB_succ (k := 0) (qsg 1509 98491 295 S108.down (qsg 249 98242 3313 S107.down T106.down))

private def H110 : PLift ((gtest 945951068160000 473223893726493 || gBB 1 295 2113164 945951068160000 473223893726493) = true) := ⟨by decide +kernel⟩
private def E111 : PLift (eloop (gBB 1) 2 293 53154029907327 37478400 18813249 97 7370050801 7395290701 = true) := ⟨by decide +kernel⟩
private def H112 : PLift ((gtest 11543347200 5775667443 || gBB 1 309 173140162564 11543347200 5775667443) = true) := ⟨by decide +kernel⟩
private def T113 : PLift (qloop (gBB 0) 1 98686 2937 563974470 3543845068800 1773129905001 = true) := ⟨by decide +kernel⟩
private def S114 : PLift (segQ (gBB 0) 1 563974470 3543845068800 1773129905001 1314 309 = true) := ⟨by decide +kernel⟩
private lemma O115 : gBB 1 309 563974470 3543845068800 1773129905001 = true :=
  gBB_succ (k := 0) (qsg 1314 98686 309 S114.down T113.down)

private def H116 : PLift ((gtest 1087960473600000 544350880835307 || gBB 1 309 1837050 1087960473600000 544350880835307) = true) := ⟨by decide +kernel⟩
private def E117 : PLift (eloop (gBB 1) 2 307 53154029907327 37478400 18813249 97 8882874001 8911903001 = true) := ⟨by decide +kernel⟩
private def T118 : PLift (qloop (gBB 0) 1 98831 2653 169821181812 11768217600 5888546937 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 0) 1 169821181812 11768217600 5888546937 1169 315 = true) := ⟨by decide +kernel⟩
private lemma O120 : gBB 1 315 169821181812 11768217600 5888546937 = true :=
  gBB_succ (k := 0) (qsg 1169 98831 315 S119.down T118.down)

private def H121 : PLift ((gtest 3683489587200 1843115191281 || gBB 1 315 542559686 3683489587200 1843115191281) = true) := ⟨by decide +kernel⟩
private def H122 : PLift ((gtest 1152932278272000 576895054870953 || gBB 1 315 1733417 1152932278272000 576895054870953) = true) := ⟨by decide +kernel⟩
private def E123 : PLift (eloop (gBB 1) 2 313 53154029907327 37478400 18813249 97 9597924961 9628687541 = true) := ⟨by decide +kernel⟩
private def T124 : PLift (qloop (gBB 0) 1 98900 2519 167678327783 11918131200 5963799933 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 0) 1 167678327783 11918131200 5963799933 1100 319 = true) := ⟨by decide +kernel⟩
private lemma O126 : gBB 1 319 167678327783 11918131200 5963799933 = true :=
  gBB_succ (k := 0) (qsg 1100 98900 319 S125.down T124.down)

private def H127 : PLift ((gtest 3778085068800 1890524578761 || gBB 1 319 528953715 3778085068800 1890524578761) = true) := ⟨by decide +kernel⟩
private def H128 : PLift ((gtest 1197653004288000 599296291467237 || gBB 1 319 1668623 1197653004288000 599296291467237) = true) := ⟨by decide +kernel⟩
private def E129 : PLift (eloop (gBB 1) 2 317 53154029907327 37478400 18813249 97 10098039121 10129994941 = true) := ⟨by decide +kernel⟩
private def H130 : PLift ((gtest 12442828800 6227185419 || gBB 1 333 160586193073 12442828800 6227185419) = true) := ⟨by decide +kernel⟩
private def H131 : PLift ((gtest 4118613811200 2061198373689 || gBB 1 333 485154661 4118613811200 2061198373689) = true) := ⟨by decide +kernel⟩
private def H132 : PLift ((gtest 1363261208985600 682256661691059 || gBB 1 333 1465724 1363261208985600 682256661691059) = true) := ⟨by decide +kernel⟩
private def E133 : PLift (eloop (gBB 1) 2 331 53154029907327 37478400 18813249 97 12003612721 12039987305 = true) := ⟨by decide +kernel⟩
private def H134 : PLift ((gtest 13042483200 6528197403 || gBB 1 349 153181642384 13042483200 6528197403) = true) := ⟨by decide +kernel⟩
private def H135 : PLift ((gtest 4525779148800 2265284498841 || gBB 1 349 441445655 4525779148800 2265284498841) = true) := ⟨by decide +kernel⟩
private def H136 : PLift ((gtest 1570445402112000 786053721097827 || gBB 1 349 1272177 1570445402112000 786053721097827) = true) := ⟨by decide +kernel⟩
private def E137 : PLift (eloop (gBB 1) 2 347 53154029907327 37478400 18813249 97 14498327281 14540229961 = true) := ⟨by decide +kernel⟩
private def H138 : PLift ((gtest 13267353600 6641076897 || gBB 1 355 150577988406 13267353600 6641076897) = true) := ⟨by decide +kernel⟩
private def H139 : PLift ((gtest 4683413299200 2344300144641 || gBB 1 355 426566539 4683413299200 2344300144641) = true) := ⟨by decide +kernel⟩
private def H140 : PLift ((gtest 1653244932096000 827537951058273 || gBB 1 355 1208403 1653244932096000 827537951058273) = true) := ⟨by decide +kernel⟩
private def E141 : PLift (eloop (gBB 1) 2 353 53154029907327 37478400 18813249 97 15527402881 15571514821 = true) := ⟨by decide +kernel⟩
private def H142 : PLift ((gtest 14391705600 7205474367 || gBB 1 385 138783367904 14391705600 7205474367) = true) := ⟨by decide +kernel⟩
private def H143 : PLift ((gtest 5512060723200 2759696682561 || gBB 1 385 362358662 5512060723200 2759696682561) = true) := ⟨by decide +kernel⟩
private def H144 : PLift ((gtest 2111119294464000 1056963829420863 || gBB 1 385 946106 2111119294464000 1056963829420863) = true) := ⟨by decide +kernel⟩
private def E145 : PLift (eloop (gBB 1) 2 383 53154029907327 37478400 18813249 97 21517662721 21573991681 = true) := ⟨by decide +kernel⟩
private def H146 : PLift ((gtest 15366144000 7694618841 || gBB 1 411 129960953318 15366144000 7694618841) = true) := ⟨by decide +kernel⟩
private def H147 : PLift ((gtest 6284790374400 3147099105969 || gBB 1 411 317752942 6284790374400 3147099105969) = true) := ⟨by decide +kernel⟩
private def H148 : PLift ((gtest 2570479300608000 1287163534341321 || gBB 1 411 776902 2570479300608000 1287163534341321) = true) := ⟨by decide +kernel⟩
private def E149 : PLift (eloop (gBB 1) 2 409 53154029907327 37478400 18813249 97 27982932961 28051518581 = true) := ⟨by decide +kernel⟩
private def T150 : PLift (qloop (gBB 1) 2 99636 761 53154029907327 37478400 18813249 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 42 677 = true) := ⟨by decide +kernel⟩
private def S152 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 23 631 = true) := ⟨by decide +kernel⟩
private def S153 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 27 577 = true) := ⟨by decide +kernel⟩
private def S154 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 18 541 = true) := ⟨by decide +kernel⟩
private def S155 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 16 509 = true) := ⟨by decide +kernel⟩
private def S156 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 9 491 = true) := ⟨by decide +kernel⟩
private def S157 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 2 487 = true) := ⟨by decide +kernel⟩
private def S158 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 4 479 = true) := ⟨by decide +kernel⟩
private def S159 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 8 463 = true) := ⟨by decide +kernel⟩
private def S160 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 3 457 = true) := ⟨by decide +kernel⟩
private def S161 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 7 443 = true) := ⟨by decide +kernel⟩
private def S162 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 5 433 = true) := ⟨by decide +kernel⟩
private def S163 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 11 411 = true) := ⟨by decide +kernel⟩
private def S164 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 4 401 = true) := ⟨by decide +kernel⟩
private def S165 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 8 385 = true) := ⟨by decide +kernel⟩
private def S166 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 2 379 = true) := ⟨by decide +kernel⟩
private def S167 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 3 373 = true) := ⟨by decide +kernel⟩
private def S168 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 9 355 = true) := ⟨by decide +kernel⟩
private def S169 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 2 349 = true) := ⟨by decide +kernel⟩
private def S170 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 7 333 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 6 319 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 1 315 = true) := ⟨by decide +kernel⟩
private def S173 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 2 309 = true) := ⟨by decide +kernel⟩
private def S174 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 6 295 = true) := ⟨by decide +kernel⟩
private def S175 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 4 285 = true) := ⟨by decide +kernel⟩
private def S176 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 1 279 = true) := ⟨by decide +kernel⟩
private def S177 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 2 273 = true) := ⟨by decide +kernel⟩
private def S178 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 3 265 = true) := ⟨by decide +kernel⟩
private def S179 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 2 259 = true) := ⟨by decide +kernel⟩
private def S180 : PLift (segQ (gBB 1) 2 53154029907327 37478400 18813249 112 33 = true) := ⟨by decide +kernel⟩
private lemma O181 : gBB 2 33 53154029907327 37478400 18813249 = true :=
  gBB_succ (k := 1) (qsg 112 99888 33 S180.down (qsg 1 99887 257 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 257) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 257) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 257) (s := 258) (rec_ok (a := gtest 9669427200 4835004993) O40) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 257) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 66049) (s := 66307) (rec_ok (a := gtest 2485080268800 1242596283201) O52) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 257) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 16974593) (s := 17040900) H53.down E54.down)))) (qsg 2 99885 259 S179.down (qsg 1 99884 263 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 263) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 263) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 263) (s := 264) (rec_ok (a := gtest 9894297600 4947884487) O61) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 263) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 69169) (s := 69433) H62.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 263) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 18191447) (s := 18260880) H63.down E64.down)))) (qsg 3 99881 265 S178.down (qsg 1 99880 271 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 271) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 271) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 271) (s := 272) (rec_ok (a := gtest 10194124800 5098390479) O69) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 271) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 73441) (s := 73713) (rec_ok (a := gtest 2762645299200 1381663819809) O74) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 271) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 19902511) (s := 19976224) H75.down E76.down)))) (qsg 2 99878 273 S177.down (qsg 1 99877 277 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 277) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 277) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 277) (s := 278) (rec_ok (a := gtest 10418995200 5211269973) O81) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 277) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 76729) (s := 77007) H82.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 277) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 21253933) (s := 21330940) H83.down E84.down)))) (qsg 1 99876 279 S176.down (qsg 1 99875 281 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 281) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 281) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 281) (s := 282) (rec_ok (a := gtest 10568908800 5286522969) O88) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 281) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 78961) (s := 79243) (rec_ok (a := gtest 2969900851200 1485512954289) O92) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 281) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 22188041) (s := 22267284) H93.down E94.down)))) (qsg 1 99874 283 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 283) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 283) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 283) (s := 284) (rec_ok (a := gtest 10643865600 5324149467) O98) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 283) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 80089) (s := 80373) (rec_ok (a := gtest 3012251443200 1506734299161) O102) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 283) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 22665187) (s := 22745560) H103.down E104.down)))) (qsg 4 99870 285 S175.down (qsg 1 99869 293 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 293) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 293) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 293) (s := 294) H105.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 293) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 85849) (s := 86143) (rec_ok (a := gtest 3228501811200 1615098613401) O109) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 293) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 25153757) (s := 25239900) H110.down E111.down)))) (qsg 6 99863 295 S174.down (qsg 1 99862 307 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 307) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 307) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 307) (s := 308) H112.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 307) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 94249) (s := 94557) (rec_ok (a := gtest 3543845068800 1773129905001) O115) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 307) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 28934443) (s := 29029000) H116.down E117.down)))) (qsg 2 99860 309 S173.down (qsg 1 99859 313 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 313) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 313) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 313) (s := 314) (rec_ok (a := gtest 11768217600 5888546937) O120) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 313) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 97969) (s := 98283) H121.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 313) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 30664297) (s := 30762580) H122.down E123.down)))) (qsg 1 99858 315 S172.down (qsg 1 99857 317 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 317) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 317) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 317) (s := 318) (rec_ok (a := gtest 11918131200 5963799933) O126) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 317) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 100489) (s := 100807) H127.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 317) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 31855013) (s := 31955820) H128.down E129.down)))) (qsg 6 99851 319 S171.down (qsg 1 99850 331 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 331) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 331) (s := 332) H130.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 109561) (s := 109893) H131.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 36264691) (s := 36374584) H132.down E133.down)))) (qsg 7 99843 333 S170.down (qsg 1 99842 347 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 347) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 347) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 347) (s := 348) H134.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 347) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 120409) (s := 120757) H135.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 347) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 41781923) (s := 41902680) H136.down E137.down)))) (qsg 2 99840 349 S169.down (qsg 1 99839 353 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 353) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 353) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 353) (s := 354) H138.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 353) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 124609) (s := 124963) H139.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 353) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 43986977) (s := 44111940) H140.down E141.down)))) (qsg 9 99830 355 S168.down (qsg 3 99827 373 S167.down (qsg 2 99825 379 S166.down (qsg 1 99824 383 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 383) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 383) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 383) (s := 384) H142.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 383) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 146689) (s := 147073) H143.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 383) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 56181887) (s := 56328960) H144.down E145.down)))) (qsg 8 99816 385 S165.down (qsg 4 99812 401 S164.down (qsg 1 99811 409 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53154029907327) (num := 37478400) (den := 18813249) (q := 409) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 409) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 99) (pw := 409) (s := 410) H146.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 409) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 98) (pw := 167281) (s := 167691) H147.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 409) (cap := 53154029907327) (num := 37478400) (den := 18813249) (n := 97) (pw := 68417929) (s := 68585620) H148.down E149.down)))) (qsg 11 99800 411 S163.down (qsg 5 99795 433 S162.down (qsg 7 99788 443 S161.down (qsg 3 99785 457 S160.down (qsg 8 99777 463 S159.down (qsg 4 99773 479 S158.down (qsg 2 99771 487 S157.down (qsg 9 99762 491 S156.down (qsg 16 99746 509 S155.down (qsg 18 99728 541 S154.down (qsg 27 99701 577 S153.down (qsg 23 99678 631 S152.down (qsg 42 99636 677 S151.down T150.down)))))))))))))))))))))))))))))))))))))))))))))

private def T182 : PLift (qloop (gBB 0) 1 95536 9297 4672060288 427984588800 214038333873 = true) := ⟨by decide +kernel⟩
private def S183 : PLift (segQ (gBB 0) 1 4672060288 427984588800 214038333873 1463 6371 = true) := ⟨by decide +kernel⟩
private def S184 : PLift (segQ (gBB 0) 1 4672060288 427984588800 214038333873 1575 3221 = true) := ⟨by decide +kernel⟩
private def S185 : PLift (segQ (gBB 0) 1 4672060288 427984588800 214038333873 1426 369 = true) := ⟨by decide +kernel⟩
private lemma O186 : gBB 1 369 4672060288 427984588800 214038333873 = true :=
  gBB_succ (k := 0) (qsg 1426 98574 369 S185.down (qsg 1575 96999 3221 S184.down (qsg 1463 95536 6371 S183.down T182.down)))

private def H187 : PLift ((gtest 157071507091200 78552068531391 || gBB 1 369 12730409 157071507091200 78552068531391) = true) := ⟨by decide +kernel⟩
private def E188 : PLift (eloop (gBB 1) 2 367 1714646126042 1163001600 583210719 98 49430863 49565920 = true) := ⟨by decide +kernel⟩
private def T189 : PLift (qloop (gBB 0) 1 96324 7727 4596906504 434962598400 217537598187 = true) := ⟨by decide +kernel⟩
private def S190 : PLift (segQ (gBB 0) 1 4596906504 434962598400 217537598187 672 6383 = true) := ⟨by decide +kernel⟩
private def S191 : PLift (segQ (gBB 0) 1 4596906504 434962598400 217537598187 1575 3233 = true) := ⟨by decide +kernel⟩
private def S192 : PLift (segQ (gBB 0) 1 4596906504 434962598400 217537598187 1429 375 = true) := ⟨by decide +kernel⟩
private lemma O193 : gBB 1 375 4596906504 434962598400 217537598187 = true :=
  gBB_succ (k := 0) (qsg 1429 98571 375 S192.down (qsg 1575 96996 3233 S191.down (qsg 672 96324 6383 S190.down T189.down)))

private def H194 : PLift ((gtest 162242212204800 81141524123751 || gBB 1 375 12324146 162242212204800 81141524123751) = true) := ⟨by decide +kernel⟩
private def E195 : PLift (eloop (gBB 1) 2 373 1714646126042 1163001600 583210719 98 51895117 52034620 = true) := ⟨by decide +kernel⟩
private def H196 : PLift ((gtest 446592614400 223369705377 || gBB 1 385 4476882835 446592614400 223369705377) = true) := ⟨by decide +kernel⟩
private def T197 : PLift (qloop (gBB 0) 1 98483 3419 11688989 171046134316800 85550597159391 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 0) 1 11688989 171046134316800 85550597159391 1517 385 = true) := ⟨by decide +kernel⟩
private lemma O199 : gBB 1 385 11688989 171046134316800 85550597159391 = true :=
  gBB_succ (k := 0) (qsg 1517 98483 385 S198.down T197.down)

private def E200 : PLift (eloop (gBB 1) 2 383 1714646126042 1163001600 583210719 98 56181887 56328960 = true) := ⟨by decide +kernel⟩
private def T201 : PLift (qloop (gBB 0) 1 97821 4757 4319007874 462874636800 231534655443 = true) := ⟨by decide +kernel⟩
private def S202 : PLift (segQ (gBB 0) 1 4319007874 462874636800 231534655443 745 3267 = true) := ⟨by decide +kernel⟩
private def S203 : PLift (segQ (gBB 0) 1 4319007874 462874636800 231534655443 1434 399 = true) := ⟨by decide +kernel⟩
private lemma O204 : gBB 1 399 4319007874 462874636800 231534655443 = true :=
  gBB_succ (k := 0) (qsg 1434 98566 399 S203.down (qsg 745 97821 3267 S202.down T201.down))

private def H205 : PLift ((gtest 183762393811200 91919258210871 || gBB 1 399 10879113 183762393811200 91919258210871) = true) := ⟨by decide +kernel⟩
private def E206 : PLift (eloop (gBB 1) 2 397 1714646126042 1163001600 583210719 98 62570773 62728780 = true) := ⟨by decide +kernel⟩
private def T207 : PLift (qloop (gBB 0) 1 98182 4047 4192288816 476830656000 238533184071 = true) := ⟨by decide +kernel⟩
private def S208 : PLift (segQ (gBB 0) 1 4192288816 476830656000 238533184071 377 3293 = true) := ⟨by decide +kernel⟩
private def S209 : PLift (segQ (gBB 0) 1 4192288816 476830656000 238533184071 1441 411 = true) := ⟨by decide +kernel⟩
private lemma O210 : gBB 1 411 4192288816 476830656000 238533184071 = true :=
  gBB_succ (k := 0) (qsg 1441 98559 411 S209.down (qsg 377 98182 3293 S208.down T207.down))

private def H211 : PLift ((gtest 195024901305600 97560072285039 || gBB 1 411 10250094 195024901305600 97560072285039) = true) := ⟨by decide +kernel⟩
private def E212 : PLift (eloop (gBB 1) 2 409 1714646126042 1163001600 583210719 98 68417929 68585620 = true) := ⟨by decide +kernel⟩
private def T213 : PLift (qloop (gBB 0) 1 98437 3549 4072793648 490786675200 245531712699 = true) := ⟨by decide +kernel⟩
private def S214 : PLift (segQ (gBB 0) 1 4072793648 490786675200 245531712699 118 3313 = true) := ⟨by decide +kernel⟩
private def S215 : PLift (segQ (gBB 0) 1 4072793648 490786675200 245531712699 1445 423 = true) := ⟨by decide +kernel⟩
private lemma O216 : gBB 1 423 4072793648 490786675200 245531712699 = true :=
  gBB_succ (k := 0) (qsg 1445 98555 423 S215.down (qsg 118 98437 3313 S214.down T213.down))

private def H217 : PLift ((gtest 206622353260800 103368851046279 || gBB 1 423 9674094 206622353260800 103368851046279) = true) := ⟨by decide +kernel⟩
private def E218 : PLift (eloop (gBB 1) 2 421 1714646126042 1163001600 583210719 98 74618461 74796124 = true) := ⟨by decide +kernel⟩
private def T219 : PLift (qloop (gBB 0) 1 98707 3027 3905799831 511720704000 256029505641 = true) := ⟨by decide +kernel⟩
private def S220 : PLift (segQ (gBB 0) 1 3905799831 511720704000 256029505641 1293 441 = true) := ⟨by decide +kernel⟩
private lemma O221 : gBB 1 441 3905799831 511720704000 256029505641 = true :=
  gBB_succ (k := 0) (qsg 1293 98707 441 S220.down T219.down)

private def H222 : PLift ((gtest 224646552057600 112396952976399 || gBB 1 441 8897038 224646552057600 112396952976399) = true) := ⟨by decide +kernel⟩
private def E223 : PLift (eloop (gBB 1) 2 439 1714646126042 1163001600 583210719 98 84604519 84797680 = true) := ⟨by decide +kernel⟩
private def T224 : PLift (qloop (gBB 1) 2 99506 1021 1714646126042 1163001600 583210719 = true) := ⟨by decide +kernel⟩
private def S225 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 82 857 = true) := ⟨by decide +kernel⟩
private def S226 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 35 787 = true) := ⟨by decide +kernel⟩
private def S227 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 18 751 = true) := ⟨by decide +kernel⟩
private def S228 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 9 733 = true) := ⟨by decide +kernel⟩
private def S229 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 16 701 = true) := ⟨by decide +kernel⟩
private def S230 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 14 673 = true) := ⟨by decide +kernel⟩
private def S231 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 13 647 = true) := ⟨by decide +kernel⟩
private def S232 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 15 617 = true) := ⟨by decide +kernel⟩
private def S233 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 12 593 = true) := ⟨by decide +kernel⟩
private def S234 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 8 577 = true) := ⟨by decide +kernel⟩
private def S235 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 15 547 = true) := ⟨by decide +kernel⟩
private def S236 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 3 541 = true) := ⟨by decide +kernel⟩
private def S237 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 9 523 = true) := ⟨by decide +kernel⟩
private def S238 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 7 509 = true) := ⟨by decide +kernel⟩
private def S239 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 5 499 = true) := ⟨by decide +kernel⟩
private def S240 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 4 491 = true) := ⟨by decide +kernel⟩
private def S241 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 2 487 = true) := ⟨by decide +kernel⟩
private def S242 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 4 479 = true) := ⟨by decide +kernel⟩
private def S243 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 8 463 = true) := ⟨by decide +kernel⟩
private def S244 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 1 461 = true) := ⟨by decide +kernel⟩
private def S245 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 2 457 = true) := ⟨by decide +kernel⟩
private def S246 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 8 441 = true) := ⟨by decide +kernel⟩
private def S247 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 8 423 = true) := ⟨by decide +kernel⟩
private def S248 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 5 411 = true) := ⟨by decide +kernel⟩
private def S249 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 5 399 = true) := ⟨by decide +kernel⟩
private def S250 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 6 385 = true) := ⟨by decide +kernel⟩
private def S251 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 4 375 = true) := ⟨by decide +kernel⟩
private def S252 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 2 369 = true) := ⟨by decide +kernel⟩
private def S253 : PLift (segQ (gBB 1) 2 1714646126042 1163001600 583210719 167 33 = true) := ⟨by decide +kernel⟩
private lemma O254 : gBB 2 33 1714646126042 1163001600 583210719 = true :=
  gBB_succ (k := 1) (qsg 167 99833 33 S253.down (qsg 1 99832 367 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (q := 367) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 367) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 99) (pw := 367) (s := 368) (rec_ok (a := gtest 427984588800 214038333873) O186) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 367) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 98) (pw := 134689) (s := 135057) H187.down E188.down))) (qsg 2 99830 369 S252.down (qsg 1 99829 373 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (q := 373) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 373) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 99) (pw := 373) (s := 374) (rec_ok (a := gtest 434962598400 217537598187) O193) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 373) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 98) (pw := 139129) (s := 139503) H194.down E195.down))) (qsg 4 99825 375 S251.down (qsg 1 99824 383 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (q := 383) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 383) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 99) (pw := 383) (s := 384) H196.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 383) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 98) (pw := 146689) (s := 147073) (rec_ok (a := gtest 171046134316800 85550597159391) O199) E200.down))) (qsg 6 99818 385 S250.down (qsg 1 99817 397 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (q := 397) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 397) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 99) (pw := 397) (s := 398) (rec_ok (a := gtest 462874636800 231534655443) O204) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 397) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 98) (pw := 157609) (s := 158007) H205.down E206.down))) (qsg 5 99812 399 S249.down (qsg 1 99811 409 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (q := 409) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 409) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 99) (pw := 409) (s := 410) (rec_ok (a := gtest 476830656000 238533184071) O210) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 409) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 98) (pw := 167281) (s := 167691) H211.down E212.down))) (qsg 5 99806 411 S248.down (qsg 1 99805 421 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (q := 421) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 421) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 99) (pw := 421) (s := 422) (rec_ok (a := gtest 490786675200 245531712699) O216) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 421) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 98) (pw := 177241) (s := 177663) H217.down E218.down))) (qsg 8 99797 423 S247.down (qsg 1 99796 439 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (q := 439) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 439) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 99) (pw := 439) (s := 440) (rec_ok (a := gtest 511720704000 256029505641) O221) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 439) (cap := 1714646126042) (num := 1163001600) (den := 583210719) (n := 98) (pw := 192721) (s := 193161) H222.down E223.down))) (qsg 8 99788 441 S246.down (qsg 2 99786 457 S245.down (qsg 1 99785 461 S244.down (qsg 8 99777 463 S243.down (qsg 4 99773 479 S242.down (qsg 2 99771 487 S241.down (qsg 4 99767 491 S240.down (qsg 5 99762 499 S239.down (qsg 7 99755 509 S238.down (qsg 9 99746 523 S237.down (qsg 3 99743 541 S236.down (qsg 15 99728 547 S235.down (qsg 8 99720 577 S234.down (qsg 12 99708 593 S233.down (qsg 15 99693 617 S232.down (qsg 13 99680 647 S231.down (qsg 14 99666 673 S230.down (qsg 16 99650 701 S229.down (qsg 9 99641 733 S228.down (qsg 18 99623 751 S227.down (qsg 35 99588 787 S226.down (qsg 82 99506 857 S225.down T224.down))))))))))))))))))))))))))))))))))))

private def C255 : PLift (caseOK 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def T256 : PLift (qloop (gBB 1) 2 99500 1033 1784231140 1117682016000 560465500959 = true) := ⟨by decide +kernel⟩
private def S257 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 87 859 = true) := ⟨by decide +kernel⟩
private def S258 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 49 761 = true) := ⟨by decide +kernel⟩
private def S259 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 14 733 = true) := ⟨by decide +kernel⟩
private def S260 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 28 677 = true) := ⟨by decide +kernel⟩
private def S261 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 9 659 = true) := ⟨by decide +kernel⟩
private def S262 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 9 641 = true) := ⟨by decide +kernel⟩
private def S263 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 12 617 = true) := ⟨by decide +kernel⟩
private def S264 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 9 599 = true) := ⟨by decide +kernel⟩
private def S265 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 18 563 = true) := ⟨by decide +kernel⟩
private def S266 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 8 547 = true) := ⟨by decide +kernel⟩
private def S267 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 3 541 = true) := ⟨by decide +kernel⟩
private def S268 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 9 523 = true) := ⟨by decide +kernel⟩
private def S269 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 7 509 = true) := ⟨by decide +kernel⟩
private def S270 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 5 499 = true) := ⟨by decide +kernel⟩
private def S271 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 4 491 = true) := ⟨by decide +kernel⟩
private def S272 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 2 487 = true) := ⟨by decide +kernel⟩
private def S273 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 4 479 = true) := ⟨by decide +kernel⟩
private def S274 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 8 463 = true) := ⟨by decide +kernel⟩
private def S275 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 3 457 = true) := ⟨by decide +kernel⟩
private def S276 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 7 443 = true) := ⟨by decide +kernel⟩
private def S277 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 2 439 = true) := ⟨by decide +kernel⟩
private def S278 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 9 421 = true) := ⟨by decide +kernel⟩
private def S279 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 6 409 = true) := ⟨by decide +kernel⟩
private def S280 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 4 401 = true) := ⟨by decide +kernel⟩
private def S281 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 2 397 = true) := ⟨by decide +kernel⟩
private def S282 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 7 383 = true) := ⟨by decide +kernel⟩
private def S283 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 5 373 = true) := ⟨by decide +kernel⟩
private def S284 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 3 367 = true) := ⟨by decide +kernel⟩
private def S285 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 7 353 = true) := ⟨by decide +kernel⟩
private def S286 : PLift (segQ (gBB 1) 2 1784231140 1117682016000 560465500959 160 33 = true) := ⟨by decide +kernel⟩
private lemma O287 : gBB 2 33 1784231140 1117682016000 560465500959 = true :=
  gBB_succ (k := 1) (qsg 160 99840 33 S286.down (qsg 7 99833 353 S285.down (qsg 3 99830 367 S284.down (qsg 5 99825 373 S283.down (qsg 7 99818 383 S282.down (qsg 2 99816 397 S281.down (qsg 4 99812 401 S280.down (qsg 6 99806 409 S279.down (qsg 9 99797 421 S278.down (qsg 2 99795 439 S277.down (qsg 7 99788 443 S276.down (qsg 3 99785 457 S275.down (qsg 8 99777 463 S274.down (qsg 4 99773 479 S273.down (qsg 2 99771 487 S272.down (qsg 4 99767 491 S271.down (qsg 5 99762 499 S270.down (qsg 7 99755 509 S269.down (qsg 9 99746 523 S268.down (qsg 3 99743 541 S267.down (qsg 8 99735 547 S266.down (qsg 18 99717 563 S265.down (qsg 9 99708 599 S264.down (qsg 12 99696 617 S263.down (qsg 9 99687 641 S262.down (qsg 9 99678 659 S261.down (qsg 28 99650 677 S260.down (qsg 14 99636 733 S259.down (qsg 49 99587 761 S258.down (qsg 87 99500 859 S257.down T256.down))))))))))))))))))))))))))))))

private def C288 : PLift (caseOK 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C289 : PLift (caseOK 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C290 : PLift (caseOK 1 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH291 : qsR 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O181)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O254)
    · exact C255.down
    · exact (caseOK_of (q := 31) (e := 4) (by norm_num [PF]) O287)
    · exact C288.down
    · exact C289.down
    · exact C290.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS292 : PLift (qsR 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS293 : PLift (qsR 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS294 : PLift (qsR 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS295 : PLift (qsR 1 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS296 : PLift (qsR 1 2 2033 250 = true) := ⟨by decide +kernel⟩
private def QS297 : PLift (qsR 1 2 2533 250 = true) := ⟨by decide +kernel⟩
private def QS298 : PLift (qsR 1 2 3033 250 = true) := ⟨by decide +kernel⟩
private def QS299 : PLift (qsR 1 2 3533 250 = true) := ⟨by decide +kernel⟩
private def QS300 : PLift (qsR 1 2 4033 250 = true) := ⟨by decide +kernel⟩
private def QS301 : PLift (qsR 1 2 4533 250 = true) := ⟨by decide +kernel⟩
private def QS302 : PLift (qsR 1 2 5033 250 = true) := ⟨by decide +kernel⟩
private def QS303 : PLift (qsR 1 2 5533 250 = true) := ⟨by decide +kernel⟩
private def QS304 : PLift (qsR 1 2 6033 168 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 2 = true) := ⟨box_of XB27.down (qs_cut 3169 (qs_split 31 1 3168 QH291 (qs_split 33 250 2918 QS292.down (qs_split 533 250 2668 QS293.down (qs_split 1033 250 2418 QS294.down (qs_split 1533 250 2168 QS295.down (qs_split 2033 250 1918 QS296.down (qs_split 2533 250 1668 QS297.down (qs_split 3033 250 1418 QS298.down (qs_split 3533 250 1168 QS299.down (qs_split 4033 250 918 QS300.down (qs_split 4533 250 668 QS301.down (qs_split 5033 250 418 QS302.down (qs_split 5533 250 168 QS303.down QS304.down))))))))))))) (by decide +kernel))⟩

private def XB305 : PLift (baseB 1 3 = true) := ⟨by decide +kernel⟩
private def QS306 : PLift (qsR 1 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS307 : PLift (qsR 1 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS308 : PLift (qsR 1 3 1031 250 = true) := ⟨by decide +kernel⟩
private def QS309 : PLift (qsR 1 3 1531 250 = true) := ⟨by decide +kernel⟩
private def QS310 : PLift (qsR 1 3 2031 250 = true) := ⟨by decide +kernel⟩
private def QS311 : PLift (qsR 1 3 2531 250 = true) := ⟨by decide +kernel⟩
private def QS312 : PLift (qsR 1 3 3031 161 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 3 = true) := ⟨box_of XB305.down (qs_cut 1661 (qs_split 31 250 1411 QS306.down (qs_split 531 250 1161 QS307.down (qs_split 1031 250 911 QS308.down (qs_split 1531 250 661 QS309.down (qs_split 2031 250 411 QS310.down (qs_split 2531 250 161 QS311.down QS312.down)))))) (by decide +kernel))⟩

private def XB313 : PLift (baseB 1 4 = true) := ⟨by decide +kernel⟩
private def T314 : PLift (qloop (gBB 0) 1 96839 6637 1004859063 1989729075200 995164432353 = true) := ⟨by decide +kernel⟩
private def S315 : PLift (segQ (gBB 0) 1 1004859063 1989729075200 995164432353 90 6457 = true) := ⟨by decide +kernel⟩
private def S316 : PLift (segQ (gBB 0) 1 1004859063 1989729075200 995164432353 1576 3305 = true) := ⟨by decide +kernel⟩
private def S317 : PLift (segQ (gBB 0) 1 1004859063 1989729075200 995164432353 1495 315 = true) := ⟨by decide +kernel⟩
private lemma O318 : gBB 1 315 1004859063 1989729075200 995164432353 = true :=
  gBB_succ (k := 0) (qsg 1495 98505 315 S317.down (qsg 1576 96929 3305 S316.down (qsg 90 96839 6457 S315.down T314.down)))

private def H319 : PLift ((gtest 622791537254400 311486467326489 || gBB 1 315 3210412 622791537254400 311486467326489) = true) := ⟨by decide +kernel⟩
private def E320 : PLift (eloop (gBB 1) 2 313 314520887025 6336716800 3179439081 98 30664297 30762580 = true) := ⟨by decide +kernel⟩
private def T321 : PLift (qloop (gBB 0) 1 97232 5855 992179454 2015075942400 1007882188677 = true) := ⟨by decide +kernel⟩
private def S322 : PLift (segQ (gBB 0) 1 992179454 2015075942400 1007882188677 1272 3311 = true) := ⟨by decide +kernel⟩
private def S323 : PLift (segQ (gBB 0) 1 992179454 2015075942400 1007882188677 1496 319 = true) := ⟨by decide +kernel⟩
private lemma O324 : gBB 1 319 992179454 2015075942400 1007882188677 = true :=
  gBB_succ (k := 0) (qsg 1496 98504 319 S323.down (qsg 1272 97232 3311 S322.down T321.down))

private def H325 : PLift ((gtest 638785410457600 319498653810609 || gBB 1 319 3129903 638785410457600 319498653810609) = true) := ⟨by decide +kernel⟩
private def E326 : PLift (eloop (gBB 1) 2 317 314520887025 6336716800 3179439081 98 31855013 31955820 = true) := ⟨by decide +kernel⟩
private def T327 : PLift (qloop (gBB 0) 1 98059 4215 950214160 2103789977600 1052394335811 = true) := ⟨by decide +kernel⟩
private def S328 : PLift (segQ (gBB 0) 1 950214160 2103789977600 1052394335811 444 3327 = true) := ⟨by decide +kernel⟩
private def S329 : PLift (segQ (gBB 0) 1 950214160 2103789977600 1052394335811 1497 333 = true) := ⟨by decide +kernel⟩
private lemma O330 : gBB 1 333 950214160 2103789977600 1052394335811 = true :=
  gBB_succ (k := 0) (qsg 1497 98503 333 S329.down (qsg 444 98059 3327 S328.down T327.down))

private def H331 : PLift ((gtest 696360819302400 348342525153441 || gBB 1 333 2870737 696360819302400 348342525153441) = true) := ⟨by decide +kernel⟩
private def E332 : PLift (eloop (gBB 1) 2 331 314520887025 6336716800 3179439081 98 36264691 36374584 = true) := ⟨by decide +kernel⟩
private def T333 : PLift (qloop (gBB 0) 1 98544 3261 906400250 2205177446400 1103265361107 = true) := ⟨by decide +kernel⟩
private def S334 : PLift (segQ (gBB 0) 1 906400250 2205177446400 1103265361107 1456 349 = true) := ⟨by decide +kernel⟩
private lemma O335 : gBB 1 349 906400250 2205177446400 1103265361107 = true :=
  gBB_succ (k := 0) (qsg 1456 98544 349 S334.down T333.down)

private def H336 : PLift ((gtest 765202910617600 382833080304129 || gBB 1 349 2612104 765202910617600 382833080304129) = true) := ⟨by decide +kernel⟩
private def E337 : PLift (eloop (gBB 1) 2 347 314520887025 6336716800 3179439081 98 41781923 41902680 = true) := ⟨by decide +kernel⟩
private def T338 : PLift (qloop (gBB 0) 1 98667 3021 890994014 2243197747200 1122341995593 = true) := ⟨by decide +kernel⟩
private def S339 : PLift (segQ (gBB 0) 1 890994014 2243197747200 1122341995593 1333 355 = true) := ⟨by decide +kernel⟩
private lemma O340 : gBB 1 355 890994014 2243197747200 1122341995593 = true :=
  gBB_succ (k := 0) (qsg 1333 98667 355 S339.down T338.down)

private def H341 : PLift ((gtest 791855141478400 396186724444329 || gBB 1 355 2524062 791855141478400 396186724444329) = true) := ⟨by decide +kernel⟩
private def E342 : PLift (eloop (gBB 1) 2 353 314520887025 6336716800 3179439081 98 43986977 44111940 = true) := ⟨by decide +kernel⟩
private def T343 : PLift (qloop (gBB 0) 1 98771 2819 876102749 2281218048000 1141418630079 = true) := ⟨by decide +kernel⟩
private def S344 : PLift (segQ (gBB 0) 1 876102749 2281218048000 1141418630079 1229 361 = true) := ⟨by decide +kernel⟩
private lemma O345 : gBB 1 361 876102749 2281218048000 1141418630079 = true :=
  gBB_succ (k := 0) (qsg 1229 98771 361 S344.down T343.down)

private def H346 : PLift ((gtest 818963615948800 409769288198361 || gBB 1 361 2440397 818963615948800 409769288198361) = true) := ⟨by decide +kernel⟩
private def E347 : PLift (eloop (gBB 1) 2 359 314520887025 6336716800 3179439081 98 46268279 46397520 = true) := ⟨by decide +kernel⟩
private def H348 : PLift ((gtest 2433299251200 1217725168023 || gBB 1 385 821203360 2433299251200 1217725168023) = true) := ⟨by decide +kernel⟩
private def H349 : PLift ((gtest 931959949926400 466388739352809 || gBB 1 385 2144134 931959949926400 466388739352809) = true) := ⟨by decide +kernel⟩
private def E350 : PLift (eloop (gBB 1) 2 383 314520887025 6336716800 3179439081 98 56181887 56328960 = true) := ⟨by decide +kernel⟩
private def H351 : PLift ((gtest 2598053888000 1300390584129 || gBB 1 411 768999723 2598053888000 1300390584129) = true) := ⟨by decide +kernel⟩
private def H352 : PLift ((gtest 1062610376908800 531859748908761 || gBB 1 411 1880194 1062610376908800 531859748908761) = true) := ⟨by decide +kernel⟩
private def E353 : PLift (eloop (gBB 1) 2 409 314520887025 6336716800 3179439081 98 68417929 68585620 = true) := ⟨by decide +kernel⟩
private def T354 : PLift (qloop (gBB 1) 2 99587 859 314520887025 6336716800 3179439081 = true) := ⟨by decide +kernel⟩
private def S355 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 60 739 = true) := ⟨by decide +kernel⟩
private def S356 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 33 673 = true) := ⟨by decide +kernel⟩
private def S357 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 16 641 = true) := ⟨by decide +kernel⟩
private def S358 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 14 613 = true) := ⟨by decide +kernel⟩
private def S359 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 18 577 = true) := ⟨by decide +kernel⟩
private def S360 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 15 547 = true) := ⟨by decide +kernel⟩
private def S361 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 12 523 = true) := ⟨by decide +kernel⟩
private def S362 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 7 509 = true) := ⟨by decide +kernel⟩
private def S363 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 5 499 = true) := ⟨by decide +kernel⟩
private def S364 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 4 491 = true) := ⟨by decide +kernel⟩
private def S365 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 2 487 = true) := ⟨by decide +kernel⟩
private def S366 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 4 479 = true) := ⟨by decide +kernel⟩
private def S367 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 8 463 = true) := ⟨by decide +kernel⟩
private def S368 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 3 457 = true) := ⟨by decide +kernel⟩
private def S369 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 4 449 = true) := ⟨by decide +kernel⟩
private def S370 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 3 443 = true) := ⟨by decide +kernel⟩
private def S371 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 6 431 = true) := ⟨by decide +kernel⟩
private def S372 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 5 421 = true) := ⟨by decide +kernel⟩
private def S373 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 5 411 = true) := ⟨by decide +kernel⟩
private def S374 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 4 401 = true) := ⟨by decide +kernel⟩
private def S375 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 8 385 = true) := ⟨by decide +kernel⟩
private def S376 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 2 379 = true) := ⟨by decide +kernel⟩
private def S377 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 3 373 = true) := ⟨by decide +kernel⟩
private def S378 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 6 361 = true) := ⟨by decide +kernel⟩
private def S379 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 2 355 = true) := ⟨by decide +kernel⟩
private def S380 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 2 349 = true) := ⟨by decide +kernel⟩
private def S381 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 7 333 = true) := ⟨by decide +kernel⟩
private def S382 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 6 319 = true) := ⟨by decide +kernel⟩
private def S383 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 1 315 = true) := ⟨by decide +kernel⟩
private def S384 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 3 307 = true) := ⟨by decide +kernel⟩
private def S385 : PLift (segQ (gBB 1) 2 314520887025 6336716800 3179439081 137 33 = true) := ⟨by decide +kernel⟩
private lemma O386 : gBB 2 33 314520887025 6336716800 3179439081 = true :=
  gBB_succ (k := 1) (qsg 137 99863 33 S385.down (qsg 3 99860 307 S384.down (qsg 1 99859 313 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (q := 313) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 313) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 99) (pw := 313) (s := 314) (rec_ok (a := gtest 1989729075200 995164432353) O318) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 313) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 98) (pw := 97969) (s := 98283) H319.down E320.down))) (qsg 1 99858 315 S383.down (qsg 1 99857 317 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (q := 317) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 317) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 99) (pw := 317) (s := 318) (rec_ok (a := gtest 2015075942400 1007882188677) O324) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 317) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 98) (pw := 100489) (s := 100807) H325.down E326.down))) (qsg 6 99851 319 S382.down (qsg 1 99850 331 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (q := 331) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 2103789977600 1052394335811) O330) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 98) (pw := 109561) (s := 109893) H331.down E332.down))) (qsg 7 99843 333 S381.down (qsg 1 99842 347 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (q := 347) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 347) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 99) (pw := 347) (s := 348) (rec_ok (a := gtest 2205177446400 1103265361107) O335) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 347) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 98) (pw := 120409) (s := 120757) H336.down E337.down))) (qsg 2 99840 349 S380.down (qsg 1 99839 353 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (q := 353) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 353) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 99) (pw := 353) (s := 354) (rec_ok (a := gtest 2243197747200 1122341995593) O340) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 353) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 98) (pw := 124609) (s := 124963) H341.down E342.down))) (qsg 2 99837 355 S379.down (qsg 1 99836 359 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (q := 359) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 359) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 99) (pw := 359) (s := 360) (rec_ok (a := gtest 2281218048000 1141418630079) O345) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 359) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 98) (pw := 128881) (s := 129241) H346.down E347.down))) (qsg 6 99830 361 S378.down (qsg 3 99827 373 S377.down (qsg 2 99825 379 S376.down (qsg 1 99824 383 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (q := 383) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 383) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 99) (pw := 383) (s := 384) H348.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 383) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 98) (pw := 146689) (s := 147073) H349.down E350.down))) (qsg 8 99816 385 S375.down (qsg 4 99812 401 S374.down (qsg 1 99811 409 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (q := 409) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 409) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 99) (pw := 409) (s := 410) H351.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 409) (cap := 314520887025) (num := 6336716800) (den := 3179439081) (n := 98) (pw := 167281) (s := 167691) H352.down E353.down))) (qsg 5 99806 411 S373.down (qsg 5 99801 421 S372.down (qsg 6 99795 431 S371.down (qsg 3 99792 443 S370.down (qsg 4 99788 449 S369.down (qsg 3 99785 457 S368.down (qsg 8 99777 463 S367.down (qsg 4 99773 479 S366.down (qsg 2 99771 487 S365.down (qsg 4 99767 491 S364.down (qsg 5 99762 499 S363.down (qsg 7 99755 509 S362.down (qsg 12 99743 523 S361.down (qsg 15 99728 547 S360.down (qsg 18 99710 577 S359.down (qsg 14 99696 613 S358.down (qsg 16 99680 641 S357.down (qsg 33 99647 673 S356.down (qsg 60 99587 739 S355.down T354.down)))))))))))))))))))))))))))))))))))))))

private def T387 : PLift (qloop (gBB 0) 1 97715 4981 24806442 80620859712000 40312108107999 = true) := ⟨by decide +kernel⟩
private def S388 : PLift (segQ (gBB 0) 1 24806442 80620859712000 40312108107999 709 3563 = true) := ⟨by decide +kernel⟩
private def S389 : PLift (segQ (gBB 0) 1 24806442 80620859712000 40312108107999 1576 411 = true) := ⟨by decide +kernel⟩
private lemma O390 : gBB 1 411 24806442 80620859712000 40312108107999 = true :=
  gBB_succ (k := 0) (qsg 1576 98424 411 S389.down (qsg 709 97715 3563 S388.down T387.down))

private def E391 : PLift (eloop (gBB 1) 2 409 10145835065 196636243200 98562611511 99 167281 167691 = true) := ⟨by decide +kernel⟩
private def T392 : PLift (qloop (gBB 0) 1 97756 4911 24099370 82980494630400 41494859446131 = true) := ⟨by decide +kernel⟩
private def S393 : PLift (segQ (gBB 0) 1 24099370 82980494630400 41494859446131 667 3577 = true) := ⟨by decide +kernel⟩
private def S394 : PLift (segQ (gBB 0) 1 24099370 82980494630400 41494859446131 1577 423 = true) := ⟨by decide +kernel⟩
private lemma O395 : gBB 1 423 24099370 82980494630400 41494859446131 = true :=
  gBB_succ (k := 0) (qsg 1577 98423 423 S394.down (qsg 667 97756 3577 S393.down T392.down))

private def E396 : PLift (eloop (gBB 1) 2 421 10145835065 196636243200 98562611511 99 177241 177663 = true) := ⟨by decide +kernel⟩
private def T397 : PLift (qloop (gBB 0) 1 97816 4809 23111241 86519947008000 43268986453329 = true) := ⟨by decide +kernel⟩
private def S398 : PLift (segQ (gBB 0) 1 23111241 86519947008000 43268986453329 607 3595 = true) := ⟨by decide +kernel⟩
private def S399 : PLift (segQ (gBB 0) 1 23111241 86519947008000 43268986453329 1577 441 = true) := ⟨by decide +kernel⟩
private lemma O400 : gBB 1 441 23111241 86519947008000 43268986453329 = true :=
  gBB_succ (k := 0) (qsg 1577 98423 441 S399.down (qsg 607 97816 3595 S398.down T397.down))

private def E401 : PLift (eloop (gBB 1) 2 439 10145835065 196636243200 98562611511 99 192721 193161 = true) := ⟨by decide +kernel⟩
private def T402 : PLift (qloop (gBB 0) 1 97829 4787 22902562 87306491980800 43663236899373 = true) := ⟨by decide +kernel⟩
private def S403 : PLift (segQ (gBB 0) 1 22902562 87306491980800 43663236899373 594 3599 = true) := ⟨by decide +kernel⟩
private def S404 : PLift (segQ (gBB 0) 1 22902562 87306491980800 43663236899373 1577 445 = true) := ⟨by decide +kernel⟩
private lemma O405 : gBB 1 445 22902562 87306491980800 43663236899373 = true :=
  gBB_succ (k := 0) (qsg 1577 98423 445 S404.down (qsg 594 97829 3599 S403.down T402.down))

private def E406 : PLift (eloop (gBB 1) 2 443 10145835065 196636243200 98562611511 99 196249 196693 = true) := ⟨by decide +kernel⟩
private def T407 : PLift (qloop (gBB 0) 1 97873 4713 22200952 90059399385600 45043113460527 = true) := ⟨by decide +kernel⟩
private def S408 : PLift (segQ (gBB 0) 1 22200952 90059399385600 45043113460527 550 3613 = true) := ⟨by decide +kernel⟩
private def S409 : PLift (segQ (gBB 0) 1 22200952 90059399385600 45043113460527 1577 459 = true) := ⟨by decide +kernel⟩
private lemma O410 : gBB 1 459 22200952 90059399385600 45043113460527 = true :=
  gBB_succ (k := 0) (qsg 1577 98423 459 S409.down (qsg 550 97873 3613 S408.down T407.down))

private def E411 : PLift (eloop (gBB 1) 2 457 10145835065 196636243200 98562611511 99 208849 209307 = true) := ⟨by decide +kernel⟩
private def T412 : PLift (qloop (gBB 0) 1 97891 4683 21913250 91239216844800 45634489129593 = true) := ⟨by decide +kernel⟩
private def S413 : PLift (segQ (gBB 0) 1 21913250 91239216844800 45634489129593 531 3621 = true) := ⟨by decide +kernel⟩
private def S414 : PLift (segQ (gBB 0) 1 21913250 91239216844800 45634489129593 1578 465 = true) := ⟨by decide +kernel⟩
private lemma O415 : gBB 1 465 21913250 91239216844800 45634489129593 = true :=
  gBB_succ (k := 0) (qsg 1578 98422 465 S414.down (qsg 531 97891 3621 S413.down T412.down))

private def E416 : PLift (eloop (gBB 1) 2 463 10145835065 196636243200 98562611511 99 214369 214833 = true) := ⟨by decide +kernel⟩
private def T417 : PLift (qloop (gBB 0) 1 97939 4603 21181284 94385396736000 47211490913769 = true) := ⟨by decide +kernel⟩
private def S418 : PLift (segQ (gBB 0) 1 21181284 94385396736000 47211490913769 483 3637 = true) := ⟨by decide +kernel⟩
private def S419 : PLift (segQ (gBB 0) 1 21181284 94385396736000 47211490913769 1578 481 = true) := ⟨by decide +kernel⟩
private lemma O420 : gBB 1 481 21181284 94385396736000 47211490913769 = true :=
  gBB_succ (k := 0) (qsg 1578 98422 481 S419.down (qsg 483 97939 3637 S418.down T417.down))

private def E421 : PLift (eloop (gBB 1) 2 479 10145835065 196636243200 98562611511 99 229441 229921 = true) := ⟨by decide +kernel⟩
private def T422 : PLift (qloop (gBB 0) 1 97962 4565 20833336 95958486681600 47999991805857 = true) := ⟨by decide +kernel⟩
private def S423 : PLift (segQ (gBB 0) 1 20833336 95958486681600 47999991805857 461 3643 = true) := ⟨by decide +kernel⟩
private def S424 : PLift (segQ (gBB 0) 1 20833336 95958486681600 47999991805857 1577 489 = true) := ⟨by decide +kernel⟩
private lemma O425 : gBB 1 489 20833336 95958486681600 47999991805857 = true :=
  gBB_succ (k := 0) (qsg 1577 98423 489 S424.down (qsg 461 97962 3643 S423.down T422.down))

private def E426 : PLift (eloop (gBB 1) 2 487 10145835065 196636243200 98562611511 99 237169 237657 = true) := ⟨by decide +kernel⟩
private def T427 : PLift (qloop (gBB 0) 1 98019 4455 20663615 96745031654400 48394242251901 = true) := ⟨by decide +kernel⟩
private def S428 : PLift (segQ (gBB 0) 1 20663615 96745031654400 48394242251901 403 3649 = true) := ⟨by decide +kernel⟩
private def S429 : PLift (segQ (gBB 0) 1 20663615 96745031654400 48394242251901 1578 493 = true) := ⟨by decide +kernel⟩
private lemma O430 : gBB 1 493 20663615 96745031654400 48394242251901 = true :=
  gBB_succ (k := 0) (qsg 1578 98422 493 S429.down (qsg 403 98019 3649 S428.down T427.down))

private def E431 : PLift (eloop (gBB 1) 2 491 10145835065 196636243200 98562611511 99 241081 241573 = true) := ⟨by decide +kernel⟩
private def T432 : PLift (qloop (gBB 0) 1 98174 4153 20332334 98318121600000 49182743143989 = true) := ⟨by decide +kernel⟩
private def S433 : PLift (segQ (gBB 0) 1 20332334 98318121600000 49182743143989 247 3659 = true) := ⟨by decide +kernel⟩
private def S434 : PLift (segQ (gBB 0) 1 20332334 98318121600000 49182743143989 1579 501 = true) := ⟨by decide +kernel⟩
private lemma O435 : gBB 1 501 20332334 98318121600000 49182743143989 = true :=
  gBB_succ (k := 0) (qsg 1579 98421 501 S434.down (qsg 247 98174 3659 S433.down T432.down))

private def E436 : PLift (eloop (gBB 1) 2 499 10145835065 196636243200 98562611511 99 249001 249501 = true) := ⟨by decide +kernel⟩
private def T437 : PLift (qloop (gBB 0) 1 98336 3839 19932878 100284484032000 50168369259099 = true) := ⟨by decide +kernel⟩
private def S438 : PLift (segQ (gBB 0) 1 19932878 100284484032000 50168369259099 84 3671 = true) := ⟨by decide +kernel⟩
private def S439 : PLift (segQ (gBB 0) 1 19932878 100284484032000 50168369259099 1580 511 = true) := ⟨by decide +kernel⟩
private lemma O440 : gBB 1 511 19932878 100284484032000 50168369259099 = true :=
  gBB_succ (k := 0) (qsg 1580 98420 511 S439.down (qsg 84 98336 3671 S438.down T437.down))

private def E441 : PLift (eloop (gBB 1) 2 509 10145835065 196636243200 98562611511 99 259081 259591 = true) := ⟨by decide +kernel⟩
private def T442 : PLift (qloop (gBB 0) 1 98518 3489 19399302 103037391436800 51548245820253 = true) := ⟨by decide +kernel⟩
private def S443 : PLift (segQ (gBB 0) 1 19399302 103037391436800 51548245820253 1482 525 = true) := ⟨by decide +kernel⟩
private lemma O444 : gBB 1 525 19399302 103037391436800 51548245820253 = true :=
  gBB_succ (k := 0) (qsg 1482 98518 525 S443.down T442.down)

private def E445 : PLift (eloop (gBB 1) 2 523 10145835065 196636243200 98562611511 99 273529 274053 = true) := ⟨by decide +kernel⟩
private def T446 : PLift (qloop (gBB 0) 1 98701 3141 18753854 106576843814400 53322372827451 = true) := ⟨by decide +kernel⟩
private def S447 : PLift (segQ (gBB 0) 1 18753854 106576843814400 53322372827451 1299 543 = true) := ⟨by decide +kernel⟩
private lemma O448 : gBB 1 543 18753854 106576843814400 53322372827451 = true :=
  gBB_succ (k := 0) (qsg 1299 98701 543 S447.down T446.down)

private def E449 : PLift (eloop (gBB 1) 2 541 10145835065 196636243200 98562611511 99 292681 293223 = true) := ⟨by decide +kernel⟩
private def T450 : PLift (qloop (gBB 0) 1 98753 3043 18548144 107756661273600 53913748496517 = true) := ⟨by decide +kernel⟩
private def S451 : PLift (segQ (gBB 0) 1 18548144 107756661273600 53913748496517 1247 549 = true) := ⟨by decide +kernel⟩
private lemma O452 : gBB 1 549 18548144 107756661273600 53913748496517 = true :=
  gBB_succ (k := 0) (qsg 1247 98753 549 S451.down T450.down)

private def E453 : PLift (eloop (gBB 1) 2 547 10145835065 196636243200 98562611511 99 299209 299757 = true) := ⟨by decide +kernel⟩
private def T454 : PLift (qloop (gBB 1) 2 99413 1207 10145835065 196636243200 98562611511 = true) := ⟨by decide +kernel⟩
private def S455 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 57 1093 = true) := ⟨by decide +kernel⟩
private def S456 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 48 997 = true) := ⟨by decide +kernel⟩
private def S457 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 28 941 = true) := ⟨by decide +kernel⟩
private def S458 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 32 877 = true) := ⟨by decide +kernel⟩
private def S459 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 27 823 = true) := ⟨by decide +kernel⟩
private def S460 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 18 787 = true) := ⟨by decide +kernel⟩
private def S461 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 15 757 = true) := ⟨by decide +kernel⟩
private def S462 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 9 739 = true) := ⟨by decide +kernel⟩
private def S463 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 15 709 = true) := ⟨by decide +kernel⟩
private def S464 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 9 691 = true) := ⟨by decide +kernel⟩
private def S465 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 7 677 = true) := ⟨by decide +kernel⟩
private def S466 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 2 673 = true) := ⟨by decide +kernel⟩
private def S467 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 6 661 = true) := ⟨by decide +kernel⟩
private def S468 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 1 659 = true) := ⟨by decide +kernel⟩
private def S469 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 3 653 = true) := ⟨by decide +kernel⟩
private def S470 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 6 641 = true) := ⟨by decide +kernel⟩
private def S471 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 5 631 = true) := ⟨by decide +kernel⟩
private def S472 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 7 617 = true) := ⟨by decide +kernel⟩
private def S473 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 2 613 = true) := ⟨by decide +kernel⟩
private def S474 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 7 599 = true) := ⟨by decide +kernel⟩
private def S475 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 11 577 = true) := ⟨by decide +kernel⟩
private def S476 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 14 549 = true) := ⟨by decide +kernel⟩
private def S477 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 2 543 = true) := ⟨by decide +kernel⟩
private def S478 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 8 525 = true) := ⟨by decide +kernel⟩
private def S479 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 6 511 = true) := ⟨by decide +kernel⟩
private def S480 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 4 501 = true) := ⟨by decide +kernel⟩
private def S481 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 3 493 = true) := ⟨by decide +kernel⟩
private def S482 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 1 489 = true) := ⟨by decide +kernel⟩
private def S483 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 3 481 = true) := ⟨by decide +kernel⟩
private def S484 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 7 465 = true) := ⟨by decide +kernel⟩
private def S485 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 2 459 = true) := ⟨by decide +kernel⟩
private def S486 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 6 445 = true) := ⟨by decide +kernel⟩
private def S487 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 1 441 = true) := ⟨by decide +kernel⟩
private def S488 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 8 423 = true) := ⟨by decide +kernel⟩
private def S489 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 5 411 = true) := ⟨by decide +kernel⟩
private def S490 : PLift (segQ (gBB 1) 2 10145835065 196636243200 98562611511 188 33 = true) := ⟨by decide +kernel⟩
private lemma O491 : gBB 2 33 10145835065 196636243200 98562611511 = true :=
  gBB_succ (k := 1) (qsg 188 99812 33 S490.down (qsg 1 99811 409 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 409) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 409) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 409) (s := 410) (rec_ok (a := gtest 80620859712000 40312108107999) O390) E391.down)) (qsg 5 99806 411 S489.down (qsg 1 99805 421 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 421) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 421) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 421) (s := 422) (rec_ok (a := gtest 82980494630400 41494859446131) O395) E396.down)) (qsg 8 99797 423 S488.down (qsg 1 99796 439 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 439) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 439) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 439) (s := 440) (rec_ok (a := gtest 86519947008000 43268986453329) O400) E401.down)) (qsg 1 99795 441 S487.down (qsg 1 99794 443 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 443) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 443) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 443) (s := 444) (rec_ok (a := gtest 87306491980800 43663236899373) O405) E406.down)) (qsg 6 99788 445 S486.down (qsg 1 99787 457 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 457) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 457) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 457) (s := 458) (rec_ok (a := gtest 90059399385600 45043113460527) O410) E411.down)) (qsg 2 99785 459 S485.down (qsg 1 99784 463 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 463) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 463) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 463) (s := 464) (rec_ok (a := gtest 91239216844800 45634489129593) O415) E416.down)) (qsg 7 99777 465 S484.down (qsg 1 99776 479 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 479) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 479) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 479) (s := 480) (rec_ok (a := gtest 94385396736000 47211490913769) O420) E421.down)) (qsg 3 99773 481 S483.down (qsg 1 99772 487 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 487) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 487) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 487) (s := 488) (rec_ok (a := gtest 95958486681600 47999991805857) O425) E426.down)) (qsg 1 99771 489 S482.down (qsg 1 99770 491 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 491) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 491) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 491) (s := 492) (rec_ok (a := gtest 96745031654400 48394242251901) O430) E431.down)) (qsg 3 99767 493 S481.down (qsg 1 99766 499 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 499) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 499) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 499) (s := 500) (rec_ok (a := gtest 98318121600000 49182743143989) O435) E436.down)) (qsg 4 99762 501 S480.down (qsg 1 99761 509 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 509) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 509) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 509) (s := 510) (rec_ok (a := gtest 100284484032000 50168369259099) O440) E441.down)) (qsg 6 99755 511 S479.down (qsg 1 99754 523 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 523) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 523) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 523) (s := 524) (rec_ok (a := gtest 103037391436800 51548245820253) O444) E445.down)) (qsg 8 99746 525 S478.down (qsg 1 99745 541 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 541) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 541) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 541) (s := 542) (rec_ok (a := gtest 106576843814400 53322372827451) O448) E449.down)) (qsg 2 99743 543 S477.down (qsg 1 99742 547 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (q := 547) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 547) (cap := 10145835065) (num := 196636243200) (den := 98562611511) (n := 99) (pw := 547) (s := 548) (rec_ok (a := gtest 107756661273600 53913748496517) O452) E453.down)) (qsg 14 99728 549 S476.down (qsg 11 99717 577 S475.down (qsg 7 99710 599 S474.down (qsg 2 99708 613 S473.down (qsg 7 99701 617 S472.down (qsg 5 99696 631 S471.down (qsg 6 99690 641 S470.down (qsg 3 99687 653 S469.down (qsg 1 99686 659 S468.down (qsg 6 99680 661 S467.down (qsg 2 99678 673 S466.down (qsg 7 99671 677 S465.down (qsg 9 99662 691 S464.down (qsg 15 99647 709 S463.down (qsg 9 99638 739 S462.down (qsg 15 99623 757 S461.down (qsg 18 99605 787 S460.down (qsg 27 99578 823 S459.down (qsg 32 99546 877 S458.down (qsg 28 99518 941 S457.down (qsg 48 99470 997 S456.down (qsg 57 99413 1093 S455.down T454.down))))))))))))))))))))))))))))))))))))))))))))))))))

private def C492 : PLift (caseOK 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C493 : PLift (caseOK 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C494 : PLift (caseOK 1 4 31 5 = true) := ⟨by decide +kernel⟩
private def C495 : PLift (caseOK 1 4 31 6 = true) := ⟨by decide +kernel⟩
private def C496 : PLift (caseOK 1 4 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH497 : qsR 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O386)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O491)
    · exact C492.down
    · exact C493.down
    · exact C494.down
    · exact C495.down
    · exact C496.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS498 : PLift (qsR 1 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS499 : PLift (qsR 1 4 533 250 = true) := ⟨by decide +kernel⟩
private def QS500 : PLift (qsR 1 4 1033 250 = true) := ⟨by decide +kernel⟩
private def QS501 : PLift (qsR 1 4 1533 116 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 4 = true) := ⟨box_of XB313.down (qs_cut 867 (qs_split 31 1 866 QH497 (qs_split 33 250 616 QS498.down (qs_split 533 250 366 QS499.down (qs_split 1033 250 116 QS500.down QS501.down)))) (by decide +kernel))⟩

private def XB502 : PLift (baseB 1 5 = true) := ⟨by decide +kernel⟩
private def QS503 : PLift (qsR 1 5 31 250 = true) := ⟨by decide +kernel⟩
private def QS504 : PLift (qsR 1 5 531 199 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 1 5 = true) := ⟨box_of XB502.down (qs_cut 449 (qs_split 31 250 199 QS503.down QS504.down) (by decide +kernel))⟩

private def XB505 : PLift (baseB 1 6 = true) := ⟨by decide +kernel⟩
private def T506 : PLift (qloop (gBB 1) 2 99587 859 1861070337 1070908006400 537325204689 = true) := ⟨by decide +kernel⟩
private def S507 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 19 821 = true) := ⟨by decide +kernel⟩
private def S508 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 72 677 = true) := ⟨by decide +kernel⟩
private def S509 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 23 631 = true) := ⟨by decide +kernel⟩
private def S510 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 27 577 = true) := ⟨by decide +kernel⟩
private def S511 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 18 541 = true) := ⟨by decide +kernel⟩
private def S512 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 16 509 = true) := ⟨by decide +kernel⟩
private def S513 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 9 491 = true) := ⟨by decide +kernel⟩
private def S514 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 6 479 = true) := ⟨by decide +kernel⟩
private def S515 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 11 457 = true) := ⟨by decide +kernel⟩
private def S516 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 7 443 = true) := ⟨by decide +kernel⟩
private def S517 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 2 439 = true) := ⟨by decide +kernel⟩
private def S518 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 9 421 = true) := ⟨by decide +kernel⟩
private def S519 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 6 409 = true) := ⟨by decide +kernel⟩
private def S520 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 4 401 = true) := ⟨by decide +kernel⟩
private def S521 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 2 397 = true) := ⟨by decide +kernel⟩
private def S522 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 7 383 = true) := ⟨by decide +kernel⟩
private def S523 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 5 373 = true) := ⟨by decide +kernel⟩
private def S524 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 3 367 = true) := ⟨by decide +kernel⟩
private def S525 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 4 359 = true) := ⟨by decide +kernel⟩
private def S526 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 3 353 = true) := ⟨by decide +kernel⟩
private def S527 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 3 347 = true) := ⟨by decide +kernel⟩
private def S528 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 8 331 = true) := ⟨by decide +kernel⟩
private def S529 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 7 317 = true) := ⟨by decide +kernel⟩
private def S530 : PLift (segQ (gBB 1) 2 1861070337 1070908006400 537325204689 142 33 = true) := ⟨by decide +kernel⟩
private lemma O531 : gBB 2 33 1861070337 1070908006400 537325204689 = true :=
  gBB_succ (k := 1) (qsg 142 99858 33 S530.down (qsg 7 99851 317 S529.down (qsg 8 99843 331 S528.down (qsg 3 99840 347 S527.down (qsg 3 99837 353 S526.down (qsg 4 99833 359 S525.down (qsg 3 99830 367 S524.down (qsg 5 99825 373 S523.down (qsg 7 99818 383 S522.down (qsg 2 99816 397 S521.down (qsg 4 99812 401 S520.down (qsg 6 99806 409 S519.down (qsg 9 99797 421 S518.down (qsg 2 99795 439 S517.down (qsg 7 99788 443 S516.down (qsg 11 99777 457 S515.down (qsg 6 99771 479 S514.down (qsg 9 99762 491 S513.down (qsg 16 99746 509 S512.down (qsg 18 99728 541 S511.down (qsg 27 99701 577 S510.down (qsg 23 99678 631 S509.down (qsg 72 99606 677 S508.down (qsg 19 99587 821 S507.down T506.down))))))))))))))))))))))))

private def C532 : PLift (caseOK 1 6 31 2 = true) := ⟨by decide +kernel⟩
private def C533 : PLift (caseOK 1 6 31 3 = true) := ⟨by decide +kernel⟩
private def C534 : PLift (caseOK 1 6 31 4 = true) := ⟨by decide +kernel⟩
private def C535 : PLift (caseOK 1 6 31 5 = true) := ⟨by decide +kernel⟩
private def C536 : PLift (caseOK 1 6 31 6 = true) := ⟨by decide +kernel⟩
private def C537 : PLift (caseOK 1 6 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH538 : qsR 1 6 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 6 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O531)
    · exact C532.down
    · exact C533.down
    · exact C534.down
    · exact C535.down
    · exact C536.down
    · exact C537.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 1 6 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS539 : PLift (qsR 1 6 33 228 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 1 6 = true) := ⟨box_of XB505.down (qs_cut 229 (qs_split 31 1 228 QH538 QS539.down) (by decide +kernel))⟩

private def X6 : PLift (boxOK 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 113 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 1 10 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB540 : PLift (baseB 2 1 = true) := ⟨by decide +kernel⟩
private def QS541 : PLift (qsR 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS542 : PLift (qsR 2 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS543 : PLift (qsR 2 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS544 : PLift (qsR 2 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS545 : PLift (qsR 2 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS546 : PLift (qsR 2 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS547 : PLift (qsR 2 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS548 : PLift (qsR 2 1 3531 250 = true) := ⟨by decide +kernel⟩
private def QS549 : PLift (qsR 2 1 4031 250 = true) := ⟨by decide +kernel⟩
private def QS550 : PLift (qsR 2 1 4531 250 = true) := ⟨by decide +kernel⟩
private def QS551 : PLift (qsR 2 1 5031 250 = true) := ⟨by decide +kernel⟩
private def QS552 : PLift (qsR 2 1 5531 250 = true) := ⟨by decide +kernel⟩
private def QS553 : PLift (qsR 2 1 6031 250 = true) := ⟨by decide +kernel⟩
private def QS554 : PLift (qsR 2 1 6531 250 = true) := ⟨by decide +kernel⟩
private def QS555 : PLift (qsR 2 1 7031 202 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 2 1 = true) := ⟨box_of XB540.down (qs_cut 3702 (qs_split 31 250 3452 QS541.down (qs_split 531 250 3202 QS542.down (qs_split 1031 250 2952 QS543.down (qs_split 1531 250 2702 QS544.down (qs_split 2031 250 2452 QS545.down (qs_split 2531 250 2202 QS546.down (qs_split 3031 250 1952 QS547.down (qs_split 3531 250 1702 QS548.down (qs_split 4031 250 1452 QS549.down (qs_split 4531 250 1202 QS550.down (qs_split 5031 250 952 QS551.down (qs_split 5531 250 702 QS552.down (qs_split 6031 250 452 QS553.down (qs_split 6531 250 202 QS554.down QS555.down)))))))))))))) (by decide +kernel))⟩

private def XB556 : PLift (baseB 2 2 = true) := ⟨by decide +kernel⟩
private def QS557 : PLift (qsR 2 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS558 : PLift (qsR 2 2 531 250 = true) := ⟨by decide +kernel⟩
private def QS559 : PLift (qsR 2 2 1031 250 = true) := ⟨by decide +kernel⟩
private def QS560 : PLift (qsR 2 2 1531 250 = true) := ⟨by decide +kernel⟩
private def QS561 : PLift (qsR 2 2 2031 250 = true) := ⟨by decide +kernel⟩
private def QS562 : PLift (qsR 2 2 2531 250 = true) := ⟨by decide +kernel⟩
private def QS563 : PLift (qsR 2 2 3031 250 = true) := ⟨by decide +kernel⟩
private def QS564 : PLift (qsR 2 2 3531 192 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 2 2 = true) := ⟨box_of XB556.down (qs_cut 1942 (qs_split 31 250 1692 QS557.down (qs_split 531 250 1442 QS558.down (qs_split 1031 250 1192 QS559.down (qs_split 1531 250 942 QS560.down (qs_split 2031 250 692 QS561.down (qs_split 2531 250 442 QS562.down (qs_split 3031 250 192 QS563.down QS564.down))))))) (by decide +kernel))⟩

private def XB565 : PLift (baseB 2 3 = true) := ⟨by decide +kernel⟩
private def QS566 : PLift (qsR 2 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS567 : PLift (qsR 2 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS568 : PLift (qsR 2 3 1031 250 = true) := ⟨by decide +kernel⟩
private def QS569 : PLift (qsR 2 3 1531 250 = true) := ⟨by decide +kernel⟩
private def QS570 : PLift (qsR 2 3 2031 15 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 2 3 = true) := ⟨box_of XB565.down (qs_cut 1015 (qs_split 31 250 765 QS566.down (qs_split 531 250 515 QS567.down (qs_split 1031 250 265 QS568.down (qs_split 1531 250 15 QS569.down QS570.down)))) (by decide +kernel))⟩

private def XB571 : PLift (baseB 2 4 = true) := ⟨by decide +kernel⟩
private def QS572 : PLift (qsR 2 4 31 250 = true) := ⟨by decide +kernel⟩
private def QS573 : PLift (qsR 2 4 531 250 = true) := ⟨by decide +kernel⟩
private def QS574 : PLift (qsR 2 4 1031 27 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 2 4 = true) := ⟨box_of XB571.down (qs_cut 527 (qs_split 31 250 277 QS572.down (qs_split 531 250 27 QS573.down QS574.down)) (by decide +kernel))⟩

private def XB575 : PLift (baseB 2 5 = true) := ⟨by decide +kernel⟩
private def QS576 : PLift (qsR 2 5 31 250 = true) := ⟨by decide +kernel⟩
private def QS577 : PLift (qsR 2 5 531 20 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 2 5 = true) := ⟨box_of XB575.down (qs_cut 270 (qs_split 31 250 20 QS576.down QS577.down) (by decide +kernel))⟩

private def X15 : PLift (boxOK 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 134 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 2 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB578 : PLift (baseB 3 1 = true) := ⟨by decide +kernel⟩
private def QS579 : PLift (qsR 3 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS580 : PLift (qsR 3 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS581 : PLift (qsR 3 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS582 : PLift (qsR 3 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS583 : PLift (qsR 3 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS584 : PLift (qsR 3 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS585 : PLift (qsR 3 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS586 : PLift (qsR 3 1 3531 250 = true) := ⟨by decide +kernel⟩
private def QS587 : PLift (qsR 3 1 4031 250 = true) := ⟨by decide +kernel⟩
private def QS588 : PLift (qsR 3 1 4531 20 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 3 1 = true) := ⟨box_of XB578.down (qs_cut 2270 (qs_split 31 250 2020 QS579.down (qs_split 531 250 1770 QS580.down (qs_split 1031 250 1520 QS581.down (qs_split 1531 250 1270 QS582.down (qs_split 2031 250 1020 QS583.down (qs_split 2531 250 770 QS584.down (qs_split 3031 250 520 QS585.down (qs_split 3531 250 270 QS586.down (qs_split 4031 250 20 QS587.down QS588.down))))))))) (by decide +kernel))⟩

private def XB589 : PLift (baseB 3 2 = true) := ⟨by decide +kernel⟩
private def T590 : PLift (qloop (gBB 1) 2 94879 10275 1084776120557 1873920000 921849201 = true) := ⟨by decide +kernel⟩
private def S591 : PLift (segQ (gBB 1) 2 1084776120557 1873920000 921849201 580 9115 = true) := ⟨by decide +kernel⟩
private def S592 : PLift (segQ (gBB 1) 2 1084776120557 1873920000 921849201 1577 5961 = true) := ⟨by decide +kernel⟩
private def S593 : PLift (segQ (gBB 1) 2 1084776120557 1873920000 921849201 1582 2797 = true) := ⟨by decide +kernel⟩
private def S594 : PLift (segQ (gBB 1) 2 1084776120557 1873920000 921849201 1382 33 = true) := ⟨by decide +kernel⟩
private lemma O595 : gBB 2 33 1084776120557 1873920000 921849201 = true :=
  gBB_succ (k := 1) (qsg 1382 98618 33 S594.down (qsg 1582 97036 2797 S593.down (qsg 1577 95459 5961 S592.down (qsg 580 94879 9115 S591.down T590.down))))

private def T596 : PLift (qloop (gBB 1) 2 98381 3271 34992778082 58150080000 28577325231 = true) := ⟨by decide +kernel⟩
private def S597 : PLift (segQ (gBB 1) 2 34992778082 58150080000 28577325231 136 2999 = true) := ⟨by decide +kernel⟩
private def S598 : PLift (segQ (gBB 1) 2 34992778082 58150080000 28577325231 1483 33 = true) := ⟨by decide +kernel⟩
private lemma O599 : gBB 2 33 34992778082 58150080000 28577325231 = true :=
  gBB_succ (k := 1) (qsg 1483 98517 33 S598.down (qsg 136 98381 2999 S597.down T596.down))

private def C600 : PLift (caseOK 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C601 : PLift (caseOK 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C602 : PLift (caseOK 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C603 : PLift (caseOK 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C604 : PLift (caseOK 3 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH605 : qsR 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O595)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O599)
    · exact C600.down
    · exact C601.down
    · exact C602.down
    · exact C603.down
    · exact C604.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS606 : PLift (qsR 3 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS607 : PLift (qsR 3 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS608 : PLift (qsR 3 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS609 : PLift (qsR 3 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS610 : PLift (qsR 3 2 2033 187 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 3 2 = true) := ⟨box_of XB589.down (qs_cut 1188 (qs_split 31 1 1187 QH605 (qs_split 33 250 937 QS606.down (qs_split 533 250 687 QS607.down (qs_split 1033 250 437 QS608.down (qs_split 1533 250 187 QS609.down QS610.down))))) (by decide +kernel))⟩

private def XB611 : PLift (baseB 3 3 = true) := ⟨by decide +kernel⟩
private def QS612 : PLift (qsR 3 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS613 : PLift (qsR 3 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS614 : PLift (qsR 3 3 1031 118 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 3 3 = true) := ⟨box_of XB611.down (qs_cut 618 (qs_split 31 250 368 QS612.down (qs_split 531 250 118 QS613.down QS614.down)) (by decide +kernel))⟩

private def XB615 : PLift (baseB 3 4 = true) := ⟨by decide +kernel⟩
private def C616 : PLift (caseOK 3 4 31 1 = true) := ⟨by decide +kernel⟩
private def C617 : PLift (caseOK 3 4 31 2 = true) := ⟨by decide +kernel⟩
private def C618 : PLift (caseOK 3 4 31 3 = true) := ⟨by decide +kernel⟩
private def C619 : PLift (caseOK 3 4 31 4 = true) := ⟨by decide +kernel⟩
private def C620 : PLift (caseOK 3 4 31 5 = true) := ⟨by decide +kernel⟩
private def C621 : PLift (caseOK 3 4 31 6 = true) := ⟨by decide +kernel⟩
private def C622 : PLift (caseOK 3 4 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH623 : qsR 3 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C616.down
    · exact C617.down
    · exact C618.down
    · exact C619.down
    · exact C620.down
    · exact C621.down
    · exact C622.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 3 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS624 : PLift (qsR 3 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS625 : PLift (qsR 3 4 533 66 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 3 4 = true) := ⟨box_of XB615.down (qs_cut 317 (qs_split 31 1 316 QH623 (qs_split 33 250 66 QS624.down QS625.down)) (by decide +kernel))⟩

private def X23 : PLift (boxOK 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 159 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 3 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB626 : PLift (baseB 4 1 = true) := ⟨by decide +kernel⟩
private def QS627 : PLift (qsR 4 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS628 : PLift (qsR 4 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS629 : PLift (qsR 4 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS630 : PLift (qsR 4 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS631 : PLift (qsR 4 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS632 : PLift (qsR 4 1 2531 139 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 4 1 = true) := ⟨box_of XB626.down (qs_cut 1389 (qs_split 31 250 1139 QS627.down (qs_split 531 250 889 QS628.down (qs_split 1031 250 639 QS629.down (qs_split 1531 250 389 QS630.down (qs_split 2031 250 139 QS631.down QS632.down))))) (by decide +kernel))⟩

private def XB633 : PLift (baseB 4 2 = true) := ⟨by decide +kernel⟩
private def T634 : PLift (qloop (gBB 1) 2 97330 5373 154968017222 13122124800 6452944407 = true) := ⟨by decide +kernel⟩
private def S635 : PLift (segQ (gBB 1) 2 154968017222 13122124800 6452944407 1225 2923 = true) := ⟨by decide +kernel⟩
private def S636 : PLift (segQ (gBB 1) 2 154968017222 13122124800 6452944407 1445 33 = true) := ⟨by decide +kernel⟩
private lemma O637 : gBB 2 33 154968017222 13122124800 6452944407 = true :=
  gBB_succ (k := 1) (qsg 1445 98555 33 S636.down (qsg 1225 97330 2923 S635.down T634.down))

private def C638 : PLift (caseOK 4 2 31 2 = true) := ⟨by decide +kernel⟩
private def C639 : PLift (caseOK 4 2 31 3 = true) := ⟨by decide +kernel⟩
private def C640 : PLift (caseOK 4 2 31 4 = true) := ⟨by decide +kernel⟩
private def C641 : PLift (caseOK 4 2 31 5 = true) := ⟨by decide +kernel⟩
private def C642 : PLift (caseOK 4 2 31 6 = true) := ⟨by decide +kernel⟩
private def C643 : PLift (caseOK 4 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH644 : qsR 4 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O637)
    · exact C638.down
    · exact C639.down
    · exact C640.down
    · exact C641.down
    · exact C642.down
    · exact C643.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 4 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS645 : PLift (qsR 4 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS646 : PLift (qsR 4 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS647 : PLift (qsR 4 2 1033 223 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 4 2 = true) := ⟨box_of XB633.down (qs_cut 724 (qs_split 31 1 723 QH644 (qs_split 33 250 473 QS645.down (qs_split 533 250 223 QS646.down QS647.down))) (by decide +kernel))⟩

private def XB648 : PLift (baseB 4 3 = true) := ⟨by decide +kernel⟩
private def QS649 : PLift (qsR 4 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS650 : PLift (qsR 4 3 531 123 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 4 3 = true) := ⟨box_of XB648.down (qs_cut 373 (qs_split 31 250 123 QS649.down QS650.down) (by decide +kernel))⟩

private def XB651 : PLift (baseB 4 4 = true) := ⟨by decide +kernel⟩
private def QS652 : PLift (qsR 4 4 31 116 = true) := ⟨by decide +kernel⟩
private def QS653 : PLift (qsR 4 4 263 73 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 4 4 = true) := ⟨box_of XB651.down (qs_cut 189 (qs_split 31 116 73 QS652.down QS653.down) (by decide +kernel))⟩

private def X31 : PLift (boxOK 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def XB654 : PLift (baseB 5 1 = true) := ⟨by decide +kernel⟩
private def QS655 : PLift (qsR 5 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS656 : PLift (qsR 5 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS657 : PLift (qsR 5 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS658 : PLift (qsR 5 1 1531 98 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 5 1 = true) := ⟨box_of XB654.down (qs_cut 848 (qs_split 31 250 598 QS655.down (qs_split 531 250 348 QS656.down (qs_split 1031 250 98 QS657.down QS658.down))) (by decide +kernel))⟩

private def XB659 : PLift (baseB 5 2 = true) := ⟨by decide +kernel⟩
private def QS660 : PLift (qsR 5 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS661 : PLift (qsR 5 2 531 189 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 5 2 = true) := ⟨box_of XB659.down (qs_cut 439 (qs_split 31 250 189 QS660.down QS661.down) (by decide +kernel))⟩

private def X36 : PLift (boxOK 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 223 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 110 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 5 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB662 : PLift (baseB 6 1 = true) := ⟨by decide +kernel⟩
private def QS663 : PLift (qsR 6 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS664 : PLift (qsR 6 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS665 : PLift (qsR 6 1 1031 15 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 6 1 = true) := ⟨box_of XB662.down (qs_cut 515 (qs_split 31 250 265 QS663.down (qs_split 531 250 15 QS664.down QS665.down)) (by decide +kernel))⟩

private def XB666 : PLift (baseB 6 2 = true) := ⟨by decide +kernel⟩
private def QS667 : PLift (qsR 6 2 31 47 = true) := ⟨by decide +kernel⟩
private def QS668 : PLift (qsR 6 2 125 216 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 6 2 = true) := ⟨box_of XB666.down (qs_cut 263 (qs_split 31 47 216 QS667.down QS668.down) (by decide +kernel))⟩

private def X43 : PLift (boxOK 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 131 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 6 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB669 : PLift (baseB 7 1 = true) := ⟨by decide +kernel⟩
private def QS670 : PLift (qsR 7 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS671 : PLift (qsR 7 1 531 60 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 7 1 = true) := ⟨box_of XB669.down (qs_cut 310 (qs_split 31 250 60 QS670.down QS671.down) (by decide +kernel))⟩

private def XB672 : PLift (baseB 7 2 = true) := ⟨by decide +kernel⟩
private def QS673 : PLift (qsR 7 2 31 144 = true) := ⟨by decide +kernel⟩
private def QS674 : PLift (qsR 7 2 319 12 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 7 2 = true) := ⟨box_of XB672.down (qs_cut 156 (qs_split 31 144 12 QS673.down QS674.down) (by decide +kernel))⟩

private def X49 : PLift (boxOK 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 7 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 184 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 8 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 107 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 9 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 9 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 10 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 11 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 12 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 13 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2] => boxOK b1 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2] => decide (PF b1 b2 * 1324785 < 10 ^ 21) && !decide (2 * PF b1 b2 ≤ SF b1 b2)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 10]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 10).map (fun b2 => [1, b2])

private def cover1 : PLift ((allB1).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 1 b2 < 2 * PF 1 b2) (hs : PF 1 b2 * 1324785 < 10 ^ 21) : boxOK 1 b2 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 1 11 ≤ PF 1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 11 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [1, b2] ∈ allB1 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [1, b2] ∈ liveL0 := by
    rw [← cover1.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 [1, b2] hlv

private def liveL1 : List (List ℕ) :=
  [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [2, 9]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 9).map (fun b2 => [2, b2])

private def cover2 : PLift ((allB2).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 2 b2 < 2 * PF 2 b2) (hs : PF 2 b2 * 1324785 < 10 ^ 21) : boxOK 2 b2 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 10 ≤ PF 2 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 10 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [2, b2] ∈ allB2 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [2, b2] ∈ liveL1 := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 [2, b2] hlv

private def liveL2 : List (List ℕ) :=
  [[3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 8).map (fun b2 => [3, b2])

private def cover3 : PLift ((allB3).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 3 b2 < 2 * PF 3 b2) (hs : PF 3 b2 * 1324785 < 10 ^ 21) : boxOK 3 b2 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 9 ≤ PF 3 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 9 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [3, b2] ∈ allB3 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [3, b2] ∈ liveL2 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [3, b2] hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6], [4, 7]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 7).map (fun b2 => [4, b2])

private def cover4 : PLift ((allB4).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 4 b2 < 2 * PF 4 b2) (hs : PF 4 b2 * 1324785 < 10 ^ 21) : boxOK 4 b2 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 8 ≤ PF 4 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 8 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [4, b2] ∈ allB4 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [4, b2] ∈ liveL3 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [4, b2] hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 7]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 7).map (fun b2 => [5, b2])

private def cover5 : PLift ((allB5).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 5 b2 < 2 * PF 5 b2) (hs : PF 5 b2 * 1324785 < 10 ^ 21) : boxOK 5 b2 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 ≤ PF 5 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 8 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [5, b2] ∈ allB5 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [5, b2] ∈ liveL4 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [5, b2] hlv

private def liveL5 : List (List ℕ) :=
  [[6, 1], [6, 2], [6, 3], [6, 4], [6, 5], [6, 6]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 6).map (fun b2 => [6, b2])

private def cover6 : PLift ((allB6).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 6 b2 < 2 * PF 6 b2) (hs : PF 6 b2 * 1324785 < 10 ^ 21) : boxOK 6 b2 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 7 ≤ PF 6 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 7 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [6, b2] ∈ allB6 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [6, b2] ∈ liveL5 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [6, b2] hlv

private def liveL6 : List (List ℕ) :=
  [[7, 1], [7, 2], [7, 3], [7, 4], [7, 5]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 5).map (fun b2 => [7, b2])

private def cover7 : PLift ((allB7).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 7 b2 < 2 * PF 7 b2) (hs : PF 7 b2 * 1324785 < 10 ^ 21) : boxOK 7 b2 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 6 ≤ PF 7 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 6 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [7, b2] ∈ allB7 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [7, b2] ∈ liveL6 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [7, b2] hlv

private def liveL7 : List (List ℕ) :=
  [[8, 1], [8, 2], [8, 3], [8, 4]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 4).map (fun b2 => [8, b2])

private def cover8 : PLift ((allB8).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 8 b2 < 2 * PF 8 b2) (hs : PF 8 b2 * 1324785 < 10 ^ 21) : boxOK 8 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 ≤ PF 8 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 5 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [8, b2] ∈ allB8 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [8, b2] ∈ liveL7 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [8, b2] hlv

private def liveL8 : List (List ℕ) :=
  [[9, 1], [9, 2], [9, 3], [9, 4]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 4).map (fun b2 => [9, b2])

private def cover9 : PLift ((allB9).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 9 b2 < 2 * PF 9 b2) (hs : PF 9 b2 * 1324785 < 10 ^ 21) : boxOK 9 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 ≤ PF 9 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 5 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [9, b2] ∈ allB9 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [9, b2] ∈ liveL8 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [9, b2] hlv

private def liveL9 : List (List ℕ) :=
  [[10, 1], [10, 2], [10, 3]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, fun _ h => nomatch h⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 3).map (fun b2 => [10, b2])

private def cover10 : PLift ((allB10).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 10 b2 < 2 * PF 10 b2) (hs : PF 10 b2 * 1324785 < 10 ^ 21) : boxOK 10 b2 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 ≤ PF 10 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [10, b2] ∈ allB10 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [10, b2] ∈ liveL9 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [10, b2] hlv

private def liveL10 : List (List ℕ) :=
  [[11, 1], [11, 2]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, fun _ h => nomatch h⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 2).map (fun b2 => [11, b2])

private def cover11 : PLift ((allB11).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 11 b2 < 2 * PF 11 b2) (hs : PF 11 b2 * 1324785 < 10 ^ 21) : boxOK 11 b2 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 3 ≤ PF 11 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 3 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [11, b2] ∈ allB11 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [11, b2] ∈ liveL10 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [11, b2] hlv

private def liveL11 : List (List ℕ) :=
  [[12, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X65.down, fun _ h => nomatch h⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 1).map (fun b2 => [12, b2])

private def cover12 : PLift ((allB12).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 12 b2 < 2 * PF 12 b2) (hs : PF 12 b2 * 1324785 < 10 ^ 21) : boxOK 12 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 2 ≤ PF 12 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [12, b2] ∈ allB12 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [12, b2] ∈ liveL11 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [12, b2] hlv

private def liveL12 : List (List ℕ) :=
  [[13, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X66.down, fun _ h => nomatch h⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 1).map (fun b2 => [13, b2])

private def cover13 : PLift ((allB13).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 13 b2 < 2 * PF 13 b2) (hs : PF 13 b2 * 1324785 < 10 ^ 21) : boxOK 13 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 ≤ PF 13 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [13, b2] ∈ allB13 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [13, b2] ∈ liveL12 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [13, b2] hlv

private lemma box_all {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hs : PF b1 b2 * 1324785 < 10 ^ 21) : boxOK b1 b2 = true := by
  have u1 : b1 ≤ 13 := by
    by_contra hc
    have k1 : PF 14 1 ≤ PF b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2) (2 * PF b1 b2) with hna | hab
  · interval_cases b1
    · exact boxv1 hb2 hna hs
    · exact boxv2 hb2 hna hs
    · exact boxv3 hb2 hna hs
    · exact boxv4 hb2 hna hs
    · exact boxv5 hb2 hna hs
    · exact boxv6 hb2 hna hs
    · exact boxv7 hb2 hna hs
    · exact boxv8 hb2 hna hs
    · exact boxv9 hb2 hna hs
    · exact boxv10 hb2 hna hs
    · exact boxv11 hb2 hna hs
    · exact boxv12 hb2 hna hs
    · exact boxv13 hb2 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 q e : ℕ} (h : qsOK b1 b2 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 46683 ≤ PF b1 b2) : caseOK b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 12094 := by
    by_contra hc
    have k1 : 12095 * RQ 12095 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 46683 * (q * RQ q) ≤ PF b1 b2 * q ^ e * RQ q := by
      calc 46683 * (q * RQ q) = 46683 * q * RQ q := by ring
        _ ≤ PF b1 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 46683 * (12095 * RQ 12095) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 46683 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 31 ^ 8 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 46683 * 31 ^ 8 * RQ 31 ≤ PF b1 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 46683 * 31 ^ 8 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 31 6032 2 := List.mem_range'.mpr ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 q e : ℕ} (h : caseOK b1 b2 q e = true) (hs : PF b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 q = false) :
    SF b1 b2 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b1 b2 * q ^ e) * tD (q + 2) 2 ∨ (4 * q + 41 ≤ PF b1 b2 ∧ (
    (14 ≤ Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e))) = true) ∨
    gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 : ℕ} (h : boxOK b1 b2 = true) (hs : PF b1 b2 * 1324785 < 10 ^ 21) :
    2 * PF b1 b2 ≤ SF b1 b2 ∨ (baseOK (PF b1 b2) (SF b1 b2) [(3, 3), (7, b1), (13, b2), (19, 1)] = true ∧ qsOK b1 b2 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 q1 = false)
    (hlt : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21) (hw : (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 33 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 35 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 37 ≤ q4 := by omega
  have hP := P0_le hb1 hb2
  have hPd := P0_dvd hb1 hb2
  have hPpos : 0 < PF b1 b2 := by omega
  have s0 : PF b1 b2 * 1324785 < 10 ^ 21 := by
    calc PF b1 b2 * 1324785 = PF b1 b2 * (31 * 33 * 35 * 37) := by norm_num
      _ ≤ PF b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * RQ q1 = PF b1 b2 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) := by rfl
      _ ≤ PF b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 * q1 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ 4 = PF b1 b2 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ 3 = PF b1 b2 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 46683 * 31 ≤ PF b1 b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 46683 * 31 * 33 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 46683 * 31 * 33 * 35 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 35 ≤ q3 ^ f3 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have hApos : 0 < PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)
  have hlt2 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  rcases box_dec (box_all hb1 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 * q1 ^ f1).divisors, d = SF b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 2 (q1 + 2) (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 * sigmaPE q1 f1) (2 * (PF b1 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 * sigmaPE q1 f1) (2 * (PF b1 b2 * q1 ^ f1)) ∣ 2 * (PF b1 b2 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 88409) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 4575967) sz2 M2 (by norm_num) (by norm_num)) f3
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega) hf4 c2.1 c2.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 88409) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 4575967) sz2 M2 (by norm_num) (by norm_num)) f3
    rw [← hσ1] at hbb
    have ht : tailC 2 (q1 + 2) (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    have hNle : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 2 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S224S0

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨-, rfl, -, hb3⟩⟩ := hs
  subst hb0 hb3
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S224S0.covB b1 b2 q1 = true
  · simp only [Erdos470S224S0.covB, decide_eq_true_eq] at hcv
    have hx0 := hcv
    exact prem0 [(3, 3), (7, b1), (13, b2), (19, 1)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S224S0.covB b1 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S224S0.PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S224S0.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S224S0.mainC hb1 hb2 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
