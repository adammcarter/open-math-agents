import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 4 more primes, the first at least 31. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 15, 18 come from divisors of 140049) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). This link is one exponent case of its parent, fixed by an exponent split (s224). -/
namespace Erdos470S224S2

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
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 140049 % x = 0 ∧ x < 140049 := by decide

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

private lemma small_rep {B b : ℕ} (hP0 : 140049 ∣ B) (hB : 140049 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 140049 ≤ A) (hP0 : 140049 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 140049 ≤ A) (hP0 : 140049 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1935/1000 -/

private lemma grow' {A q : ℕ} (hA : 140049 ≤ A) (hP0 : 140049 ∣ A) (hP : PP A)
    (hr : 1935 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1935 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1935 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 140049 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1935 * A) = 1935 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1935 * (A * q ^ e) = (1935 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 140049 ≤ A) (hP0 : 140049 ∣ A) (hP : PP A)
    (hr : 1935 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 4 * q + 40 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1935 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 40 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 40 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 140049 ≤ A) (hP0 : 140049 ∣ A) (hP : PP A)
    (hr0 : 1935 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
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
  have hP0N : 140049 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 140049 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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
  decide (1935 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1935 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
      PP A ∧ 1935 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 140049 ≤ A → 140049 ∣ A → 37 ≤ lo + 2 * k →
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 140049 ≤ A) (hP0 : 140049 ∣ A) (hP : PP A)
    (hr0 : 1935 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 140049 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 140049 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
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
    tailC k lo A N → N / A ≤ cap → 140049 ≤ A → 140049 ∣ A → 31 ≤ lo → 37 ≤ lo + 2 * k →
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
    have hAq : 140049 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 7^e * 13^e * 19^1 times 4 further primes, the first at least 31. -/

private def PF (b0 b1 b2 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 13 ^ b2 * 19 ^ 1

private def SF (b0 b1 b2 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 13 b2 * sigmaPE 19 1

private lemma sigPF (b0 b1 b2 : ℕ) : ∑ d ∈ (PF b0 b1 b2).divisors, d = SF b0 b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) 1,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b0 b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 : ℕ} (hb0 : 4 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 140049 ≤ PF b0 b1 b2 := by
  unfold PF
  calc (140049 : ℕ) = 3 ^ 4 * 7 ^ 1 * 13 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 13 ^ b2 * 19 ^ 1 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 : ℕ} (hb0 : 4 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 140049 ∣ PF b0 b1 b2 := by
  unfold PF
  rw [show (140049 : ℕ) = 3 ^ 4 * 7 ^ 1 * 13 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 13 hb2)) (dvd_refl _))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 _b1 _b2 q : ℕ) : Bool :=
  (decide (33 ≤ q))

private def caseOK (b0 b1 b2 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 q ||
  decide (SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 2) ||
  (decide (4 * q + 40 ≤ PF b0 b1 b2) && (
  (decide (14 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)))) ||
  gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e)))

private def qsR (b0 b1 b2 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 7).all (fun e => caseOK b0 b1 b2 q e))

private def qsOK (b0 b1 b2 : ℕ) : Bool := qsR b0 b1 b2 31 4580

private def boxOK (b0 b1 b2 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * 1324785 < 10 ^ 21) || decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2) ||
    (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (13, b2), (19, 1)] && qsOK b0 b1 b2)

private lemma qs_cut {b0 b1 b2 : ℕ} (c : ℕ) (h1 : qsR b0 b1 b2 31 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b1 b2 * (31 + 2 * c) * RQ (31 + 2 * c)) : qsOK b0 b1 b2 = true := by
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
    have k1 : PF b0 b1 b2 * (31 + 2 * c) * RQ (31 + 2 * c) ≤ PF b0 b1 b2 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b1 b2 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b0 b1 b2 : ℕ) : Bool := baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (13, b2), (19, 1)]

private lemma box_of {b0 b1 b2 : ℕ} (hb : baseB b0 b1 b2 = true) (hq : qsOK b0 b1 b2 = true) : boxOK b0 b1 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b0 b1 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 lo a = true) (h2 : qsR b0 b1 b2 (lo + 2 * a) c = true) : qsR b0 b1 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 q e : ℕ} (hk : 4 * q + 40 ≤ PF b0 b1 b2) (h : gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true) : caseOK b0 b1 b2 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 4 1 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 4 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 4 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS4 : PLift (qsR 4 1 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 4 1 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS6 : PLift (qsR 4 1 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS7 : PLift (qsR 4 1 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS8 : PLift (qsR 4 1 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS9 : PLift (qsR 4 1 1 3531 250 = true) := ⟨by decide +kernel⟩
private def QS10 : PLift (qsR 4 1 1 4031 250 = true) := ⟨by decide +kernel⟩
private def QS11 : PLift (qsR 4 1 1 4531 250 = true) := ⟨by decide +kernel⟩
private def QS12 : PLift (qsR 4 1 1 5031 250 = true) := ⟨by decide +kernel⟩
private def QS13 : PLift (qsR 4 1 1 5531 250 = true) := ⟨by decide +kernel⟩
private def QS14 : PLift (qsR 4 1 1 6031 250 = true) := ⟨by decide +kernel⟩
private def QS15 : PLift (qsR 4 1 1 6531 250 = true) := ⟨by decide +kernel⟩
private def QS16 : PLift (qsR 4 1 1 7031 250 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 4 1 1 7531 250 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 4 1 1 8031 250 = true) := ⟨by decide +kernel⟩
private def QS19 : PLift (qsR 4 1 1 8531 250 = true) := ⟨by decide +kernel⟩
private def QS20 : PLift (qsR 4 1 1 9031 80 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 4 1 1 = true) := ⟨box_of XB1.down (qs_split 31 250 4330 QS2.down (qs_split 531 250 4080 QS3.down (qs_split 1031 250 3830 QS4.down (qs_split 1531 250 3580 QS5.down (qs_split 2031 250 3330 QS6.down (qs_split 2531 250 3080 QS7.down (qs_split 3031 250 2830 QS8.down (qs_split 3531 250 2580 QS9.down (qs_split 4031 250 2330 QS10.down (qs_split 4531 250 2080 QS11.down (qs_split 5031 250 1830 QS12.down (qs_split 5531 250 1580 QS13.down (qs_split 6031 250 1330 QS14.down (qs_split 6531 250 1080 QS15.down (qs_split 7031 250 830 QS16.down (qs_split 7531 250 580 QS17.down (qs_split 8031 250 330 QS18.down (qs_split 8531 250 80 QS19.down QS20.down))))))))))))))))))⟩

private def XB21 : PLift (baseB 4 1 2 = true) := ⟨by decide +kernel⟩
private def T22 : PLift (qloop (gBB 1) 2 86981 26071 17718009969109 113372160 56439747 = true) := ⟨by decide +kernel⟩
private def S23 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 793 24485 = true) := ⟨by decide +kernel⟩
private def S24 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 1564 21357 = true) := ⟨by decide +kernel⟩
private def S25 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 1567 18223 = true) := ⟨by decide +kernel⟩
private def S26 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 1566 15091 = true) := ⟨by decide +kernel⟩
private def S27 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 1567 11957 = true) := ⟨by decide +kernel⟩
private def S28 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 1569 8819 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 1576 5667 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 1585 2497 = true) := ⟨by decide +kernel⟩
private def S31 : PLift (segQ (gBB 1) 2 17718009969109 113372160 56439747 1232 33 = true) := ⟨by decide +kernel⟩
private lemma O32 : gBB 2 33 17718009969109 113372160 56439747 = true :=
  gBB_succ (k := 1) (qsg 1232 98768 33 S31.down (qsg 1585 97183 2497 S30.down (qsg 1576 95607 5667 S29.down (qsg 1569 94038 8819 S28.down (qsg 1567 92471 11957 S27.down (qsg 1566 90905 15091 S26.down (qsg 1567 89338 18223 S25.down (qsg 1564 87774 21357 S24.down (qsg 793 86981 24485 S23.down T22.down)))))))))

private def T33 : PLift (qloop (gBB 1) 2 95867 8299 571548708680 3518079840 1749632157 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 1) 2 571548708680 3518079840 1749632157 1144 6011 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 1) 2 571548708680 3518079840 1749632157 1584 2843 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 1) 2 571548708680 3518079840 1749632157 1405 33 = true) := ⟨by decide +kernel⟩
private lemma O37 : gBB 2 33 571548708680 3518079840 1749632157 = true :=
  gBB_succ (k := 1) (qsg 1405 98595 33 S36.down (qsg 1584 97011 2843 S35.down (qsg 1144 95867 6011 S34.down T33.down)))

private def C38 : PLift (caseOK 4 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C39 : PLift (caseOK 4 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C40 : PLift (caseOK 4 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C41 : PLift (caseOK 4 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C42 : PLift (caseOK 4 1 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH43 : qsR 4 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O32)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O37)
    · exact C38.down
    · exact C39.down
    · exact C40.down
    · exact C41.down
    · exact C42.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 4 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS44 : PLift (qsR 4 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS45 : PLift (qsR 4 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS46 : PLift (qsR 4 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS47 : PLift (qsR 4 1 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS48 : PLift (qsR 4 1 2 2033 250 = true) := ⟨by decide +kernel⟩
private def QS49 : PLift (qsR 4 1 2 2533 250 = true) := ⟨by decide +kernel⟩
private def QS50 : PLift (qsR 4 1 2 3033 250 = true) := ⟨by decide +kernel⟩
private def QS51 : PLift (qsR 4 1 2 3533 250 = true) := ⟨by decide +kernel⟩
private def QS52 : PLift (qsR 4 1 2 4033 250 = true) := ⟨by decide +kernel⟩
private def QS53 : PLift (qsR 4 1 2 4533 153 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB21.down (qs_cut 2404 (qs_split 31 1 2403 QH43 (qs_split 33 250 2153 QS44.down (qs_split 533 250 1903 QS45.down (qs_split 1033 250 1653 QS46.down (qs_split 1533 250 1403 QS47.down (qs_split 2033 250 1153 QS48.down (qs_split 2533 250 903 QS49.down (qs_split 3033 250 653 QS50.down (qs_split 3533 250 403 QS51.down (qs_split 4033 250 153 QS52.down QS53.down)))))))))) (by decide +kernel))⟩

private def XB54 : PLift (baseB 4 1 3 = true) := ⟨by decide +kernel⟩
private def QS55 : PLift (qsR 4 1 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS56 : PLift (qsR 4 1 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS57 : PLift (qsR 4 1 3 1031 250 = true) := ⟨by decide +kernel⟩
private def QS58 : PLift (qsR 4 1 3 1531 250 = true) := ⟨by decide +kernel⟩
private def QS59 : PLift (qsR 4 1 3 2031 250 = true) := ⟨by decide +kernel⟩
private def QS60 : PLift (qsR 4 1 3 2531 8 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 4 1 3 = true) := ⟨box_of XB54.down (qs_cut 1258 (qs_split 31 250 1008 QS55.down (qs_split 531 250 758 QS56.down (qs_split 1031 250 508 QS57.down (qs_split 1531 250 258 QS58.down (qs_split 2031 250 8 QS59.down QS60.down))))) (by decide +kernel))⟩

private def XB61 : PLift (baseB 4 1 4 = true) := ⟨by decide +kernel⟩
private def T62 : PLift (qloop (gBB 1) 2 97658 4717 104840295675 19168568320 9538317243 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segQ (gBB 1) 2 104840295675 19168568320 9538317243 884 2949 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 1) 2 104840295675 19168568320 9538317243 1458 33 = true) := ⟨by decide +kernel⟩
private lemma O65 : gBB 2 33 104840295675 19168568320 9538317243 = true :=
  gBB_succ (k := 1) (qsg 1458 98542 33 S64.down (qsg 884 97658 2949 S63.down T62.down))

private def C66 : PLift (caseOK 4 1 4 31 2 = true) := ⟨by decide +kernel⟩
private def C67 : PLift (caseOK 4 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C68 : PLift (caseOK 4 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C69 : PLift (caseOK 4 1 4 31 5 = true) := ⟨by decide +kernel⟩
private def C70 : PLift (caseOK 4 1 4 31 6 = true) := ⟨by decide +kernel⟩
private def C71 : PLift (caseOK 4 1 4 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH72 : qsR 4 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O65)
    · exact C66.down
    · exact C67.down
    · exact C68.down
    · exact C69.down
    · exact C70.down
    · exact C71.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 4 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS73 : PLift (qsR 4 1 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS74 : PLift (qsR 4 1 4 533 250 = true) := ⟨by decide +kernel⟩
private def QS75 : PLift (qsR 4 1 4 1033 154 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 4 1 4 = true) := ⟨box_of XB61.down (qs_cut 655 (qs_split 31 1 654 QH72 (qs_split 33 250 404 QS73.down (qs_split 533 250 154 QS74.down QS75.down))) (by decide +kernel))⟩

private def XB76 : PLift (baseB 4 1 5 = true) := ⟨by decide +kernel⟩
private def QS77 : PLift (qsR 4 1 5 31 250 = true) := ⟨by decide +kernel⟩
private def QS78 : PLift (qsR 4 1 5 531 87 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 4 1 5 = true) := ⟨box_of XB76.down (qs_cut 337 (qs_split 31 250 87 QS77.down QS78.down) (by decide +kernel))⟩

private def XB79 : PLift (baseB 4 1 6 = true) := ⟨by decide +kernel⟩
private def QS80 : PLift (qsR 4 1 6 31 133 = true) := ⟨by decide +kernel⟩
private def QS81 : PLift (qsR 4 1 6 297 37 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 4 1 6 = true) := ⟨box_of XB79.down (qs_cut 170 (qs_split 31 133 37 QS80.down QS81.down) (by decide +kernel))⟩

private def X6 : PLift (boxOK 4 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 4 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 4 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def XB82 : PLift (baseB 4 2 1 = true) := ⟨by decide +kernel⟩
private def QS83 : PLift (qsR 4 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS84 : PLift (qsR 4 2 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS85 : PLift (qsR 4 2 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS86 : PLift (qsR 4 2 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS87 : PLift (qsR 4 2 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS88 : PLift (qsR 4 2 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS89 : PLift (qsR 4 2 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS90 : PLift (qsR 4 2 1 3531 250 = true) := ⟨by decide +kernel⟩
private def QS91 : PLift (qsR 4 2 1 4031 250 = true) := ⟨by decide +kernel⟩
private def QS92 : PLift (qsR 4 2 1 4531 250 = true) := ⟨by decide +kernel⟩
private def QS93 : PLift (qsR 4 2 1 5031 250 = true) := ⟨by decide +kernel⟩
private def QS94 : PLift (qsR 4 2 1 5531 59 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 4 2 1 = true) := ⟨box_of XB82.down (qs_cut 2809 (qs_split 31 250 2559 QS83.down (qs_split 531 250 2309 QS84.down (qs_split 1031 250 2059 QS85.down (qs_split 1531 250 1809 QS86.down (qs_split 2031 250 1559 QS87.down (qs_split 2531 250 1309 QS88.down (qs_split 3031 250 1059 QS89.down (qs_split 3531 250 809 QS90.down (qs_split 4031 250 559 QS91.down (qs_split 4531 250 309 QS92.down (qs_split 5031 250 59 QS93.down QS94.down))))))))))) (by decide +kernel))⟩

private def XB95 : PLift (baseB 4 2 2 = true) := ⟨by decide +kernel⟩
private def QS96 : PLift (qsR 4 2 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS97 : PLift (qsR 4 2 2 531 250 = true) := ⟨by decide +kernel⟩
private def QS98 : PLift (qsR 4 2 2 1031 250 = true) := ⟨by decide +kernel⟩
private def QS99 : PLift (qsR 4 2 2 1531 250 = true) := ⟨by decide +kernel⟩
private def QS100 : PLift (qsR 4 2 2 2031 250 = true) := ⟨by decide +kernel⟩
private def QS101 : PLift (qsR 4 2 2 2531 222 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 4 2 2 = true) := ⟨box_of XB95.down (qs_cut 1472 (qs_split 31 250 1222 QS96.down (qs_split 531 250 972 QS97.down (qs_split 1031 250 722 QS98.down (qs_split 1531 250 472 QS99.down (qs_split 2031 250 222 QS100.down QS101.down))))) (by decide +kernel))⟩

private def XB102 : PLift (baseB 4 2 3 = true) := ⟨by decide +kernel⟩
private def QS103 : PLift (qsR 4 2 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS104 : PLift (qsR 4 2 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS105 : PLift (qsR 4 2 3 1031 250 = true) := ⟨by decide +kernel⟩
private def QS106 : PLift (qsR 4 2 3 1531 17 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 4 2 3 = true) := ⟨box_of XB102.down (qs_cut 767 (qs_split 31 250 517 QS103.down (qs_split 531 250 267 QS104.down (qs_split 1031 250 17 QS105.down QS106.down))) (by decide +kernel))⟩

private def XB107 : PLift (baseB 4 2 4 = true) := ⟨by decide +kernel⟩
private def QS108 : PLift (qsR 4 2 4 31 250 = true) := ⟨by decide +kernel⟩
private def QS109 : PLift (qsR 4 2 4 531 146 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 4 2 4 = true) := ⟨box_of XB107.down (qs_cut 396 (qs_split 31 250 146 QS108.down QS109.down) (by decide +kernel))⟩

private def X13 : PLift (boxOK 4 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 201 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 4 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 4 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 4 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def XB110 : PLift (baseB 4 3 1 = true) := ⟨by decide +kernel⟩
private def QS111 : PLift (qsR 4 3 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS112 : PLift (qsR 4 3 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS113 : PLift (qsR 4 3 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS114 : PLift (qsR 4 3 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS115 : PLift (qsR 4 3 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS116 : PLift (qsR 4 3 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS117 : PLift (qsR 4 3 1 3031 221 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 4 3 1 = true) := ⟨box_of XB110.down (qs_cut 1721 (qs_split 31 250 1471 QS111.down (qs_split 531 250 1221 QS112.down (qs_split 1031 250 971 QS113.down (qs_split 1531 250 721 QS114.down (qs_split 2031 250 471 QS115.down (qs_split 2531 250 221 QS116.down QS117.down)))))) (by decide +kernel))⟩

private def XB118 : PLift (baseB 4 3 2 = true) := ⟨by decide +kernel⟩
private def T119 : PLift (qloop (gBB 1) 2 96454 7125 361592040185 5668608000 2765547603 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 1) 2 361592040185 5668608000 2765547603 543 6039 = true) := ⟨by decide +kernel⟩
private def S121 : PLift (segQ (gBB 1) 2 361592040185 5668608000 2765547603 1585 2869 = true) := ⟨by decide +kernel⟩
private def S122 : PLift (segQ (gBB 1) 2 361592040185 5668608000 2765547603 1418 33 = true) := ⟨by decide +kernel⟩
private lemma O123 : gBB 2 33 361592040185 5668608000 2765547603 = true :=
  gBB_succ (k := 1) (qsg 1418 98582 33 S122.down (qsg 1585 96997 2869 S121.down (qsg 543 96454 6039 S120.down T119.down)))

private def C124 : PLift (caseOK 4 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C125 : PLift (caseOK 4 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C126 : PLift (caseOK 4 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C127 : PLift (caseOK 4 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C128 : PLift (caseOK 4 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C129 : PLift (caseOK 4 3 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH130 : qsR 4 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O123)
    · exact C124.down
    · exact C125.down
    · exact C126.down
    · exact C127.down
    · exact C128.down
    · exact C129.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 4 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS131 : PLift (qsR 4 3 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS132 : PLift (qsR 4 3 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS133 : PLift (qsR 4 3 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS134 : PLift (qsR 4 3 2 1533 147 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 4 3 2 = true) := ⟨box_of XB118.down (qs_cut 898 (qs_split 31 1 897 QH130 (qs_split 33 250 647 QS131.down (qs_split 533 250 397 QS132.down (qs_split 1033 250 147 QS133.down QS134.down)))) (by decide +kernel))⟩

private def XB135 : PLift (baseB 4 3 3 = true) := ⟨by decide +kernel⟩
private def QS136 : PLift (qsR 4 3 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS137 : PLift (qsR 4 3 3 531 215 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 4 3 3 = true) := ⟨box_of XB135.down (qs_cut 465 (qs_split 31 250 215 QS136.down QS137.down) (by decide +kernel))⟩

private def XB138 : PLift (baseB 4 3 4 = true) := ⟨by decide +kernel⟩
private def QS139 : PLift (qsR 4 3 4 31 72 = true) := ⟨by decide +kernel⟩
private def QS140 : PLift (qsR 4 3 4 175 165 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 4 3 4 = true) := ⟨box_of XB138.down (qs_cut 237 (qs_split 31 72 165 QS139.down QS140.down) (by decide +kernel))⟩

private def X21 : PLift (boxOK 4 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 117 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 4 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 4 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 4 3 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB141 : PLift (baseB 4 4 1 = true) := ⟨by decide +kernel⟩
private def QS142 : PLift (qsR 4 4 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS143 : PLift (qsR 4 4 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS144 : PLift (qsR 4 4 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS145 : PLift (qsR 4 4 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS146 : PLift (qsR 4 4 1 2031 52 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 4 4 1 = true) := ⟨box_of XB141.down (qs_cut 1052 (qs_split 31 250 802 QS142.down (qs_split 531 250 552 QS143.down (qs_split 1031 250 302 QS144.down (qs_split 1531 250 52 QS145.down QS146.down)))) (by decide +kernel))⟩

private def XB147 : PLift (baseB 4 4 2 = true) := ⟨by decide +kernel⟩
private def T148 : PLift (qloop (gBB 1) 2 98154 3725 51656005740 39694427520 19358833221 = true) := ⟨by decide +kernel⟩
private def S149 : PLift (segQ (gBB 1) 2 51656005740 39694427520 19358833221 374 2977 = true) := ⟨by decide +kernel⟩
private def S150 : PLift (segQ (gBB 1) 2 51656005740 39694427520 19358833221 1472 33 = true) := ⟨by decide +kernel⟩
private lemma O151 : gBB 2 33 51656005740 39694427520 19358833221 = true :=
  gBB_succ (k := 1) (qsg 1472 98528 33 S150.down (qsg 374 98154 2977 S149.down T148.down))

private def C152 : PLift (caseOK 4 4 2 31 2 = true) := ⟨by decide +kernel⟩
private def C153 : PLift (caseOK 4 4 2 31 3 = true) := ⟨by decide +kernel⟩
private def C154 : PLift (caseOK 4 4 2 31 4 = true) := ⟨by decide +kernel⟩
private def C155 : PLift (caseOK 4 4 2 31 5 = true) := ⟨by decide +kernel⟩
private def C156 : PLift (caseOK 4 4 2 31 6 = true) := ⟨by decide +kernel⟩
private def C157 : PLift (caseOK 4 4 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH158 : qsR 4 4 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 4 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O151)
    · exact C152.down
    · exact C153.down
    · exact C154.down
    · exact C155.down
    · exact C156.down
    · exact C157.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 4 4 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS159 : PLift (qsR 4 4 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS160 : PLift (qsR 4 4 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS161 : PLift (qsR 4 4 2 1033 45 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 4 4 2 = true) := ⟨box_of XB147.down (qs_cut 546 (qs_split 31 1 545 QH158 (qs_split 33 250 295 QS159.down (qs_split 533 250 45 QS160.down QS161.down))) (by decide +kernel))⟩

private def XB162 : PLift (baseB 4 4 3 = true) := ⟨by decide +kernel⟩
private def QS163 : PLift (qsR 4 4 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS164 : PLift (qsR 4 4 3 531 30 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 4 4 3 = true) := ⟨box_of XB162.down (qs_cut 280 (qs_split 31 250 30 QS163.down QS164.down) (by decide +kernel))⟩

private def X28 : PLift (boxOK 4 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 140 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 4 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 4 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 4 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB165 : PLift (baseB 4 5 1 = true) := ⟨by decide +kernel⟩
private def QS166 : PLift (qsR 4 5 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS167 : PLift (qsR 4 5 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS168 : PLift (qsR 4 5 1 1031 140 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 4 5 1 = true) := ⟨box_of XB165.down (qs_cut 640 (qs_split 31 250 390 QS166.down (qs_split 531 250 140 QS167.down QS168.down)) (by decide +kernel))⟩

private def XB169 : PLift (baseB 4 5 2 = true) := ⟨by decide +kernel⟩
private def QS170 : PLift (qsR 4 5 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS171 : PLift (qsR 4 5 2 531 79 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 4 5 2 = true) := ⟨box_of XB169.down (qs_cut 329 (qs_split 31 250 79 QS170.down QS171.down) (by decide +kernel))⟩

private def X34 : PLift (boxOK 4 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 166 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 4 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 79 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 4 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 4 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def XB172 : PLift (baseB 4 6 1 = true) := ⟨by decide +kernel⟩
private def QS173 : PLift (qsR 4 6 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS174 : PLift (qsR 4 6 1 531 137 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 4 6 1 = true) := ⟨box_of XB172.down (qs_cut 387 (qs_split 31 250 137 QS173.down QS174.down) (by decide +kernel))⟩

private def XB175 : PLift (baseB 4 6 2 = true) := ⟨by decide +kernel⟩
private def QS176 : PLift (qsR 4 6 2 31 110 = true) := ⟨by decide +kernel⟩
private def QS177 : PLift (qsR 4 6 2 251 86 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 4 6 2 = true) := ⟨box_of XB175.down (qs_cut 196 (qs_split 31 110 86 QS176.down QS177.down) (by decide +kernel))⟩

private def X40 : PLift (boxOK 4 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 95 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 4 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 4 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 4 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 232 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 4 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 114 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 4 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 4 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 4 7 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 4 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 136 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 4 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 4 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 4 8 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 4 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 77 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 4 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 4 9 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 4 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 4 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 4 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 4 11 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 4 12 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB178 : PLift (baseB 5 1 1 = true) := ⟨by decide +kernel⟩
private def QS179 : PLift (qsR 5 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS180 : PLift (qsR 5 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS181 : PLift (qsR 5 1 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS182 : PLift (qsR 5 1 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS183 : PLift (qsR 5 1 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS184 : PLift (qsR 5 1 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS185 : PLift (qsR 5 1 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS186 : PLift (qsR 5 1 1 3531 250 = true) := ⟨by decide +kernel⟩
private def QS187 : PLift (qsR 5 1 1 4031 250 = true) := ⟨by decide +kernel⟩
private def QS188 : PLift (qsR 5 1 1 4531 250 = true) := ⟨by decide +kernel⟩
private def QS189 : PLift (qsR 5 1 1 5031 250 = true) := ⟨by decide +kernel⟩
private def QS190 : PLift (qsR 5 1 1 5531 250 = true) := ⟨by decide +kernel⟩
private def QS191 : PLift (qsR 5 1 1 6031 250 = true) := ⟨by decide +kernel⟩
private def QS192 : PLift (qsR 5 1 1 6531 226 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 5 1 1 = true) := ⟨box_of XB178.down (qs_cut 3476 (qs_split 31 250 3226 QS179.down (qs_split 531 250 2976 QS180.down (qs_split 1031 250 2726 QS181.down (qs_split 1531 250 2476 QS182.down (qs_split 2031 250 2226 QS183.down (qs_split 2531 250 1976 QS184.down (qs_split 3031 250 1726 QS185.down (qs_split 3531 250 1476 QS186.down (qs_split 4031 250 1226 QS187.down (qs_split 4531 250 976 QS188.down (qs_split 5031 250 726 QS189.down (qs_split 5531 250 476 QS190.down (qs_split 6031 250 226 QS191.down QS192.down))))))))))))) (by decide +kernel))⟩

private def XB193 : PLift (baseB 5 1 2 = true) := ⟨by decide +kernel⟩
private def QS194 : PLift (qsR 5 1 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS195 : PLift (qsR 5 1 2 531 250 = true) := ⟨by decide +kernel⟩
private def QS196 : PLift (qsR 5 1 2 1031 250 = true) := ⟨by decide +kernel⟩
private def QS197 : PLift (qsR 5 1 2 1531 250 = true) := ⟨by decide +kernel⟩
private def QS198 : PLift (qsR 5 1 2 2031 250 = true) := ⟨by decide +kernel⟩
private def QS199 : PLift (qsR 5 1 2 2531 250 = true) := ⟨by decide +kernel⟩
private def QS200 : PLift (qsR 5 1 2 3031 250 = true) := ⟨by decide +kernel⟩
private def QS201 : PLift (qsR 5 1 2 3531 73 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB193.down (qs_cut 1823 (qs_split 31 250 1573 QS194.down (qs_split 531 250 1323 QS195.down (qs_split 1031 250 1073 QS196.down (qs_split 1531 250 823 QS197.down (qs_split 2031 250 573 QS198.down (qs_split 2531 250 323 QS199.down (qs_split 3031 250 73 QS200.down QS201.down))))))) (by decide +kernel))⟩

private def XB202 : PLift (baseB 5 1 3 = true) := ⟨by decide +kernel⟩
private def QS203 : PLift (qsR 5 1 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS204 : PLift (qsR 5 1 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS205 : PLift (qsR 5 1 3 1031 250 = true) := ⟨by decide +kernel⟩
private def QS206 : PLift (qsR 5 1 3 1531 202 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 5 1 3 = true) := ⟨box_of XB202.down (qs_cut 952 (qs_split 31 250 702 QS203.down (qs_split 531 250 452 QS204.down (qs_split 1031 250 202 QS205.down QS206.down))) (by decide +kernel))⟩

private def XB207 : PLift (baseB 5 1 4 = true) := ⟨by decide +kernel⟩
private def QS208 : PLift (qsR 5 1 4 31 250 = true) := ⟨by decide +kernel⟩
private def QS209 : PLift (qsR 5 1 4 531 244 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 5 1 4 = true) := ⟨box_of XB207.down (qs_cut 494 (qs_split 31 250 244 QS208.down QS209.down) (by decide +kernel))⟩

private def XB210 : PLift (baseB 5 1 5 = true) := ⟨by decide +kernel⟩
private def QS211 : PLift (qsR 5 1 5 31 250 = true) := ⟨by decide +kernel⟩
private def QS212 : PLift (qsR 5 1 5 531 2 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 5 1 5 = true) := ⟨box_of XB210.down (qs_cut 252 (qs_split 31 250 2 QS211.down QS212.down) (by decide +kernel))⟩

private def X65 : PLift (boxOK 5 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 125 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 5 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 5 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 5 1 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB213 : PLift (baseB 5 2 1 = true) := ⟨by decide +kernel⟩
private def QS214 : PLift (qsR 5 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS215 : PLift (qsR 5 2 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS216 : PLift (qsR 5 2 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS217 : PLift (qsR 5 2 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS218 : PLift (qsR 5 2 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS219 : PLift (qsR 5 2 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS220 : PLift (qsR 5 2 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS221 : PLift (qsR 5 2 1 3531 250 = true) := ⟨by decide +kernel⟩
private def QS222 : PLift (qsR 5 2 1 4031 131 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 5 2 1 = true) := ⟨box_of XB213.down (qs_cut 2131 (qs_split 31 250 1881 QS214.down (qs_split 531 250 1631 QS215.down (qs_split 1031 250 1381 QS216.down (qs_split 1531 250 1131 QS217.down (qs_split 2031 250 881 QS218.down (qs_split 2531 250 631 QS219.down (qs_split 3031 250 381 QS220.down (qs_split 3531 250 131 QS221.down QS222.down)))))))) (by decide +kernel))⟩

private def XB223 : PLift (baseB 5 2 2 = true) := ⟨by decide +kernel⟩
private def QS224 : PLift (qsR 5 2 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS225 : PLift (qsR 5 2 2 531 250 = true) := ⟨by decide +kernel⟩
private def QS226 : PLift (qsR 5 2 2 1031 250 = true) := ⟨by decide +kernel⟩
private def QS227 : PLift (qsR 5 2 2 1531 250 = true) := ⟨by decide +kernel⟩
private def QS228 : PLift (qsR 5 2 2 2031 114 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 5 2 2 = true) := ⟨box_of XB223.down (qs_cut 1114 (qs_split 31 250 864 QS224.down (qs_split 531 250 614 QS225.down (qs_split 1031 250 364 QS226.down (qs_split 1531 250 114 QS227.down QS228.down)))) (by decide +kernel))⟩

private def XB229 : PLift (baseB 5 2 3 = true) := ⟨by decide +kernel⟩
private def QS230 : PLift (qsR 5 2 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS231 : PLift (qsR 5 2 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS232 : PLift (qsR 5 2 3 1031 79 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 5 2 3 = true) := ⟨box_of XB229.down (qs_cut 579 (qs_split 31 250 329 QS230.down (qs_split 531 250 79 QS231.down QS232.down)) (by decide +kernel))⟩

private def XB233 : PLift (baseB 5 2 4 = true) := ⟨by decide +kernel⟩
private def QS234 : PLift (qsR 5 2 4 31 250 = true) := ⟨by decide +kernel⟩
private def QS235 : PLift (qsR 5 2 4 531 47 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 5 2 4 = true) := ⟨box_of XB233.down (qs_cut 297 (qs_split 31 250 47 QS234.down QS235.down) (by decide +kernel))⟩

private def X73 : PLift (boxOK 5 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 149 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 5 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 70 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 5 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 5 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def XB236 : PLift (baseB 5 3 1 = true) := ⟨by decide +kernel⟩
private def QS237 : PLift (qsR 5 3 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS238 : PLift (qsR 5 3 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS239 : PLift (qsR 5 3 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS240 : PLift (qsR 5 3 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS241 : PLift (qsR 5 3 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS242 : PLift (qsR 5 3 1 2531 53 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 5 3 1 = true) := ⟨box_of XB236.down (qs_cut 1303 (qs_split 31 250 1053 QS237.down (qs_split 531 250 803 QS238.down (qs_split 1031 250 553 QS239.down (qs_split 1531 250 303 QS240.down (qs_split 2031 250 53 QS241.down QS242.down))))) (by decide +kernel))⟩

private def XB243 : PLift (baseB 5 3 2 = true) := ⟨by decide +kernel⟩
private def QS244 : PLift (qsR 5 3 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS245 : PLift (qsR 5 3 2 531 250 = true) := ⟨by decide +kernel⟩
private def QS246 : PLift (qsR 5 3 2 1031 179 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 5 3 2 = true) := ⟨box_of XB243.down (qs_cut 679 (qs_split 31 250 429 QS244.down (qs_split 531 250 179 QS245.down QS246.down)) (by decide +kernel))⟩

private def XB247 : PLift (baseB 5 3 3 = true) := ⟨by decide +kernel⟩
private def QS248 : PLift (qsR 5 3 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS249 : PLift (qsR 5 3 3 531 100 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 5 3 3 = true) := ⟨box_of XB247.down (qs_cut 350 (qs_split 31 250 100 QS248.down QS249.down) (by decide +kernel))⟩

private def X80 : PLift (boxOK 5 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 176 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 5 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 85 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 5 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 5 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def XB250 : PLift (baseB 5 4 1 = true) := ⟨by decide +kernel⟩
private def QS251 : PLift (qsR 5 4 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS252 : PLift (qsR 5 4 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS253 : PLift (qsR 5 4 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS254 : PLift (qsR 5 4 1 1531 45 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 5 4 1 = true) := ⟨box_of XB250.down (qs_cut 795 (qs_split 31 250 545 QS251.down (qs_split 531 250 295 QS252.down (qs_split 1031 250 45 QS253.down QS254.down))) (by decide +kernel))⟩

private def XB255 : PLift (baseB 5 4 2 = true) := ⟨by decide +kernel⟩
private def QS256 : PLift (qsR 5 4 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS257 : PLift (qsR 5 4 2 531 161 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 5 4 2 = true) := ⟨box_of XB255.down (qs_cut 411 (qs_split 31 250 161 QS256.down QS257.down) (by decide +kernel))⟩

private def X86 : PLift (boxOK 5 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 209 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 5 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 102 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 5 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 5 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 5 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB258 : PLift (baseB 5 5 1 = true) := ⟨by decide +kernel⟩
private def QS259 : PLift (qsR 5 5 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS260 : PLift (qsR 5 5 1 531 232 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 5 5 1 = true) := ⟨box_of XB258.down (qs_cut 482 (qs_split 31 250 232 QS259.down QS260.down) (by decide +kernel))⟩

private def X92 : PLift (boxOK 5 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 246 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 5 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 122 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 5 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 5 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 5 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB261 : PLift (baseB 5 6 1 = true) := ⟨by decide +kernel⟩
private def QS262 : PLift (qsR 5 6 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS263 : PLift (qsR 5 6 1 531 40 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 5 6 1 = true) := ⟨box_of XB261.down (qs_cut 290 (qs_split 31 250 40 QS262.down QS263.down) (by decide +kernel))⟩

private def X98 : PLift (boxOK 5 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 145 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 5 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 69 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 5 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 5 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 5 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 172 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 5 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 5 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 5 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 5 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 99 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 5 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 5 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 5 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 5 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 5 9 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 5 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 5 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 5 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def XB264 : PLift (baseB 6 1 1 = true) := ⟨by decide +kernel⟩
private def QS265 : PLift (qsR 6 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS266 : PLift (qsR 6 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS267 : PLift (qsR 6 1 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS268 : PLift (qsR 6 1 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS269 : PLift (qsR 6 1 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS270 : PLift (qsR 6 1 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS271 : PLift (qsR 6 1 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS272 : PLift (qsR 6 1 1 3531 250 = true) := ⟨by decide +kernel⟩
private def QS273 : PLift (qsR 6 1 1 4031 250 = true) := ⟨by decide +kernel⟩
private def QS274 : PLift (qsR 6 1 1 4531 250 = true) := ⟨by decide +kernel⟩
private def QS275 : PLift (qsR 6 1 1 5031 137 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 6 1 1 = true) := ⟨box_of XB264.down (qs_cut 2637 (qs_split 31 250 2387 QS265.down (qs_split 531 250 2137 QS266.down (qs_split 1031 250 1887 QS267.down (qs_split 1531 250 1637 QS268.down (qs_split 2031 250 1387 QS269.down (qs_split 2531 250 1137 QS270.down (qs_split 3031 250 887 QS271.down (qs_split 3531 250 637 QS272.down (qs_split 4031 250 387 QS273.down (qs_split 4531 250 137 QS274.down QS275.down)))))))))) (by decide +kernel))⟩

private def XB276 : PLift (baseB 6 1 2 = true) := ⟨by decide +kernel⟩
private def T277 : PLift (qloop (gBB 1) 2 93749 12535 1968667774345 1024097280 507957723 = true) := ⟨by decide +kernel⟩
private def S278 : PLift (segQ (gBB 1) 2 1968667774345 1024097280 507957723 168 12199 = true) := ⟨by decide +kernel⟩
private def S279 : PLift (segQ (gBB 1) 2 1968667774345 1024097280 507957723 1570 9059 = true) := ⟨by decide +kernel⟩
private def S280 : PLift (segQ (gBB 1) 2 1968667774345 1024097280 507957723 1576 5907 = true) := ⟨by decide +kernel⟩
private def S281 : PLift (segQ (gBB 1) 2 1968667774345 1024097280 507957723 1582 2743 = true) := ⟨by decide +kernel⟩
private def S282 : PLift (segQ (gBB 1) 2 1968667774345 1024097280 507957723 1355 33 = true) := ⟨by decide +kernel⟩
private lemma O283 : gBB 2 33 1968667774345 1024097280 507957723 = true :=
  gBB_succ (k := 1) (qsg 1355 98645 33 S282.down (qsg 1582 97063 2743 S281.down (qsg 1576 95487 5907 S280.down (qsg 1570 93917 9059 S279.down (qsg 168 93749 12199 S278.down T277.down)))))

private def T284 : PLift (qloop (gBB 1) 2 98021 3991 63505412075 31779018720 15746689413 = true) := ⟨by decide +kernel⟩
private def S285 : PLift (segQ (gBB 1) 2 63505412075 31779018720 15746689413 511 2969 = true) := ⟨by decide +kernel⟩
private def S286 : PLift (segQ (gBB 1) 2 63505412075 31779018720 15746689413 1468 33 = true) := ⟨by decide +kernel⟩
private lemma O287 : gBB 2 33 63505412075 31779018720 15746689413 = true :=
  gBB_succ (k := 1) (qsg 1468 98532 33 S286.down (qsg 511 98021 2969 S285.down T284.down))

private def C288 : PLift (caseOK 6 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C289 : PLift (caseOK 6 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C290 : PLift (caseOK 6 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C291 : PLift (caseOK 6 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C292 : PLift (caseOK 6 1 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH293 : qsR 6 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O283)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O287)
    · exact C288.down
    · exact C289.down
    · exact C290.down
    · exact C291.down
    · exact C292.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 6 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS294 : PLift (qsR 6 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS295 : PLift (qsR 6 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS296 : PLift (qsR 6 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS297 : PLift (qsR 6 1 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS298 : PLift (qsR 6 1 2 2033 250 = true) := ⟨by decide +kernel⟩
private def QS299 : PLift (qsR 6 1 2 2533 130 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 6 1 2 = true) := ⟨box_of XB276.down (qs_cut 1381 (qs_split 31 1 1380 QH293 (qs_split 33 250 1130 QS294.down (qs_split 533 250 880 QS295.down (qs_split 1033 250 630 QS296.down (qs_split 1533 250 380 QS297.down (qs_split 2033 250 130 QS298.down QS299.down)))))) (by decide +kernel))⟩

private def XB300 : PLift (baseB 6 1 3 = true) := ⟨by decide +kernel⟩
private def QS301 : PLift (qsR 6 1 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS302 : PLift (qsR 6 1 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS303 : PLift (qsR 6 1 3 1031 219 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 6 1 3 = true) := ⟨box_of XB300.down (qs_cut 719 (qs_split 31 250 469 QS301.down (qs_split 531 250 219 QS302.down QS303.down)) (by decide +kernel))⟩

private def XB304 : PLift (baseB 6 1 4 = true) := ⟨by decide +kernel⟩
private def C305 : PLift (caseOK 6 1 4 31 1 = true) := ⟨by decide +kernel⟩
private def C306 : PLift (caseOK 6 1 4 31 2 = true) := ⟨by decide +kernel⟩
private def C307 : PLift (caseOK 6 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C308 : PLift (caseOK 6 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C309 : PLift (caseOK 6 1 4 31 5 = true) := ⟨by decide +kernel⟩
private def C310 : PLift (caseOK 6 1 4 31 6 = true) := ⟨by decide +kernel⟩
private def C311 : PLift (caseOK 6 1 4 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH312 : qsR 6 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C305.down
    · exact C306.down
    · exact C307.down
    · exact C308.down
    · exact C309.down
    · exact C310.down
    · exact C311.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 6 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS313 : PLift (qsR 6 1 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS314 : PLift (qsR 6 1 4 533 120 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 6 1 4 = true) := ⟨box_of XB304.down (qs_cut 371 (qs_split 31 1 370 QH312 (qs_split 33 250 120 QS313.down QS314.down)) (by decide +kernel))⟩

private def X119 : PLift (boxOK 6 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 188 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 6 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 91 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 6 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 6 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def XB315 : PLift (baseB 6 2 1 = true) := ⟨by decide +kernel⟩
private def QS316 : PLift (qsR 6 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS317 : PLift (qsR 6 2 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS318 : PLift (qsR 6 2 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS319 : PLift (qsR 6 2 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS320 : PLift (qsR 6 2 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS321 : PLift (qsR 6 2 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS322 : PLift (qsR 6 2 1 3031 115 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 6 2 1 = true) := ⟨box_of XB315.down (qs_cut 1615 (qs_split 31 250 1365 QS316.down (qs_split 531 250 1115 QS317.down (qs_split 1031 250 865 QS318.down (qs_split 1531 250 615 QS319.down (qs_split 2031 250 365 QS320.down (qs_split 2531 250 115 QS321.down QS322.down)))))) (by decide +kernel))⟩

private def XB323 : PLift (baseB 6 2 2 = true) := ⟨by decide +kernel⟩
private def QS324 : PLift (qsR 6 2 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS325 : PLift (qsR 6 2 2 531 250 = true) := ⟨by decide +kernel⟩
private def QS326 : PLift (qsR 6 2 2 1031 250 = true) := ⟨by decide +kernel⟩
private def QS327 : PLift (qsR 6 2 2 1531 93 = true) := ⟨by decide +kernel⟩
private def X124 : PLift (boxOK 6 2 2 = true) := ⟨box_of XB323.down (qs_cut 843 (qs_split 31 250 593 QS324.down (qs_split 531 250 343 QS325.down (qs_split 1031 250 93 QS326.down QS327.down))) (by decide +kernel))⟩

private def XB328 : PLift (baseB 6 2 3 = true) := ⟨by decide +kernel⟩
private def QS329 : PLift (qsR 6 2 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS330 : PLift (qsR 6 2 3 531 186 = true) := ⟨by decide +kernel⟩
private def X125 : PLift (boxOK 6 2 3 = true) := ⟨box_of XB328.down (qs_cut 436 (qs_split 31 250 186 QS329.down QS330.down) (by decide +kernel))⟩

private def X126 : PLift (boxOK 6 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 222 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 6 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 109 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 6 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 6 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 6 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB331 : PLift (baseB 6 3 1 = true) := ⟨by decide +kernel⟩
private def QS332 : PLift (qsR 6 3 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS333 : PLift (qsR 6 3 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS334 : PLift (qsR 6 3 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS335 : PLift (qsR 6 3 1 1531 236 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 6 3 1 = true) := ⟨box_of XB331.down (qs_cut 986 (qs_split 31 250 736 QS332.down (qs_split 531 250 486 QS333.down (qs_split 1031 250 236 QS334.down QS335.down))) (by decide +kernel))⟩

private def XB336 : PLift (baseB 6 3 2 = true) := ⟨by decide +kernel⟩
private def T337 : PLift (qloop (gBB 1) 2 98304 3425 40176893353 51204864000 24889928427 = true) := ⟨by decide +kernel⟩
private def S338 : PLift (segQ (gBB 1) 2 40176893353 51204864000 24889928427 216 2993 = true) := ⟨by decide +kernel⟩
private def S339 : PLift (segQ (gBB 1) 2 40176893353 51204864000 24889928427 1480 33 = true) := ⟨by decide +kernel⟩
private lemma O340 : gBB 2 33 40176893353 51204864000 24889928427 = true :=
  gBB_succ (k := 1) (qsg 1480 98520 33 S339.down (qsg 216 98304 2993 S338.down T337.down))

private def C341 : PLift (caseOK 6 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C342 : PLift (caseOK 6 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C343 : PLift (caseOK 6 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C344 : PLift (caseOK 6 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C345 : PLift (caseOK 6 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C346 : PLift (caseOK 6 3 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH347 : qsR 6 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O340)
    · exact C341.down
    · exact C342.down
    · exact C343.down
    · exact C344.down
    · exact C345.down
    · exact C346.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 6 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS348 : PLift (qsR 6 3 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS349 : PLift (qsR 6 3 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS350 : PLift (qsR 6 3 2 1033 11 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 6 3 2 = true) := ⟨box_of XB336.down (qs_cut 512 (qs_split 31 1 511 QH347 (qs_split 33 250 261 QS348.down (qs_split 533 250 11 QS349.down QS350.down))) (by decide +kernel))⟩

private def XB351 : PLift (baseB 6 3 3 = true) := ⟨by decide +kernel⟩
private def QS352 : PLift (qsR 6 3 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS353 : PLift (qsR 6 3 3 531 12 = true) := ⟨by decide +kernel⟩
private def X133 : PLift (boxOK 6 3 3 = true) := ⟨box_of XB351.down (qs_cut 262 (qs_split 31 250 12 QS352.down QS353.down) (by decide +kernel))⟩

private def X134 : PLift (boxOK 6 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 130 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 6 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 6 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 6 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB354 : PLift (baseB 6 4 1 = true) := ⟨by decide +kernel⟩
private def QS355 : PLift (qsR 6 4 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS356 : PLift (qsR 6 4 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS357 : PLift (qsR 6 4 1 1031 100 = true) := ⟨by decide +kernel⟩
private def X138 : PLift (boxOK 6 4 1 = true) := ⟨box_of XB354.down (qs_cut 600 (qs_split 31 250 350 QS355.down (qs_split 531 250 100 QS356.down QS357.down)) (by decide +kernel))⟩

private def XB358 : PLift (baseB 6 4 2 = true) := ⟨by decide +kernel⟩
private def QS359 : PLift (qsR 6 4 2 31 2 = true) := ⟨by decide +kernel⟩
private def QS360 : PLift (qsR 6 4 2 35 250 = true) := ⟨by decide +kernel⟩
private def QS361 : PLift (qsR 6 4 2 535 56 = true) := ⟨by decide +kernel⟩
private def X139 : PLift (boxOK 6 4 2 = true) := ⟨box_of XB358.down (qs_cut 308 (qs_split 31 2 306 QS359.down (qs_split 35 250 56 QS360.down QS361.down)) (by decide +kernel))⟩

private def X140 : PLift (boxOK 6 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 155 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 6 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 6 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 6 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB362 : PLift (baseB 6 5 1 = true) := ⟨by decide +kernel⟩
private def QS363 : PLift (qsR 6 5 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS364 : PLift (qsR 6 5 1 531 113 = true) := ⟨by decide +kernel⟩
private def X144 : PLift (boxOK 6 5 1 = true) := ⟨box_of XB362.down (qs_cut 363 (qs_split 31 250 113 QS363.down QS364.down) (by decide +kernel))⟩

private def X145 : PLift (boxOK 6 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 183 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 6 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 6 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 6 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 6 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 217 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 6 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 106 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 6 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 6 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 6 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 6 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 127 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 6 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 6 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 6 7 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 6 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 6 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 6 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 6 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 6 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 6 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 6 10 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 6 11 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB365 : PLift (baseB 7 1 1 = true) := ⟨by decide +kernel⟩
private def QS366 : PLift (qsR 7 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS367 : PLift (qsR 7 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS368 : PLift (qsR 7 1 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS369 : PLift (qsR 7 1 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS370 : PLift (qsR 7 1 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS371 : PLift (qsR 7 1 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS372 : PLift (qsR 7 1 1 3031 250 = true) := ⟨by decide +kernel⟩
private def QS373 : PLift (qsR 7 1 1 3531 250 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 7 1 1 = true) := ⟨box_of XB365.down (qs_cut 2000 (qs_split 31 250 1750 QS366.down (qs_split 531 250 1500 QS367.down (qs_split 1031 250 1250 QS368.down (qs_split 1531 250 1000 QS369.down (qs_split 2031 250 750 QS370.down (qs_split 2531 250 500 QS371.down (qs_split 3031 250 250 QS372.down QS373.down))))))) (by decide +kernel))⟩

private def XB374 : PLift (baseB 7 1 2 = true) := ⟨by decide +kernel⟩
private def T375 : PLift (qloop (gBB 1) 2 95671 8691 656222591448 3073228800 1523873169 = true) := ⟨by decide +kernel⟩
private def S376 : PLift (segQ (gBB 1) 2 656222591448 3073228800 1523873169 1346 5999 = true) := ⟨by decide +kernel⟩
private def S377 : PLift (segQ (gBB 1) 2 656222591448 3073228800 1523873169 1583 2833 = true) := ⟨by decide +kernel⟩
private def S378 : PLift (segQ (gBB 1) 2 656222591448 3073228800 1523873169 1400 33 = true) := ⟨by decide +kernel⟩
private lemma O379 : gBB 2 33 656222591448 3073228800 1523873169 = true :=
  gBB_succ (k := 1) (qsg 1400 98600 33 S378.down (qsg 1583 97017 2833 S377.down (qsg 1346 95671 5999 S376.down T375.down)))

private def T380 : PLift (qloop (gBB 1) 2 98633 2767 21168470691 95366131200 47240068239 = true) := ⟨by decide +kernel⟩
private def S381 : PLift (segQ (gBB 1) 2 21168470691 95366131200 47240068239 1367 33 = true) := ⟨by decide +kernel⟩
private lemma O382 : gBB 2 33 21168470691 95366131200 47240068239 = true :=
  gBB_succ (k := 1) (qsg 1367 98633 33 S381.down T380.down)

private def C383 : PLift (caseOK 7 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C384 : PLift (caseOK 7 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C385 : PLift (caseOK 7 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C386 : PLift (caseOK 7 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C387 : PLift (caseOK 7 1 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH388 : qsR 7 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O379)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O382)
    · exact C383.down
    · exact C384.down
    · exact C385.down
    · exact C386.down
    · exact C387.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 7 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS389 : PLift (qsR 7 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS390 : PLift (qsR 7 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS391 : PLift (qsR 7 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS392 : PLift (qsR 7 1 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS393 : PLift (qsR 7 1 2 2033 44 = true) := ⟨by decide +kernel⟩
private def X167 : PLift (boxOK 7 1 2 = true) := ⟨box_of XB374.down (qs_cut 1045 (qs_split 31 1 1044 QH388 (qs_split 33 250 794 QS389.down (qs_split 533 250 544 QS390.down (qs_split 1033 250 294 QS391.down (qs_split 1533 250 44 QS392.down QS393.down))))) (by decide +kernel))⟩

private def XB394 : PLift (baseB 7 1 3 = true) := ⟨by decide +kernel⟩
private def QS395 : PLift (qsR 7 1 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS396 : PLift (qsR 7 1 3 531 250 = true) := ⟨by decide +kernel⟩
private def QS397 : PLift (qsR 7 1 3 1031 43 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 7 1 3 = true) := ⟨box_of XB394.down (qs_cut 543 (qs_split 31 250 293 QS395.down (qs_split 531 250 43 QS396.down QS397.down)) (by decide +kernel))⟩

private def XB398 : PLift (baseB 7 1 4 = true) := ⟨by decide +kernel⟩
private def QS399 : PLift (qsR 7 1 4 31 32 = true) := ⟨by decide +kernel⟩
private def QS400 : PLift (qsR 7 1 4 95 246 = true) := ⟨by decide +kernel⟩
private def X169 : PLift (boxOK 7 1 4 = true) := ⟨box_of XB398.down (qs_cut 278 (qs_split 31 32 246 QS399.down QS400.down) (by decide +kernel))⟩

private def X170 : PLift (boxOK 7 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 139 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 7 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 7 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 7 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB401 : PLift (baseB 7 2 1 = true) := ⟨by decide +kernel⟩
private def QS402 : PLift (qsR 7 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS403 : PLift (qsR 7 2 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS404 : PLift (qsR 7 2 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS405 : PLift (qsR 7 2 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS406 : PLift (qsR 7 2 1 2031 223 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 7 2 1 = true) := ⟨box_of XB401.down (qs_cut 1223 (qs_split 31 250 973 QS402.down (qs_split 531 250 723 QS403.down (qs_split 1031 250 473 QS404.down (qs_split 1531 250 223 QS405.down QS406.down)))) (by decide +kernel))⟩

private def XB407 : PLift (baseB 7 2 2 = true) := ⟨by decide +kernel⟩
private def QS408 : PLift (qsR 7 2 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS409 : PLift (qsR 7 2 2 531 250 = true) := ⟨by decide +kernel⟩
private def QS410 : PLift (qsR 7 2 2 1031 136 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 7 2 2 = true) := ⟨box_of XB407.down (qs_cut 636 (qs_split 31 250 386 QS408.down (qs_split 531 250 136 QS409.down QS410.down)) (by decide +kernel))⟩

private def XB411 : PLift (baseB 7 2 3 = true) := ⟨by decide +kernel⟩
private def QS412 : PLift (qsR 7 2 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS413 : PLift (qsR 7 2 3 531 77 = true) := ⟨by decide +kernel⟩
private def X176 : PLift (boxOK 7 2 3 = true) := ⟨box_of XB411.down (qs_cut 327 (qs_split 31 250 77 QS412.down QS413.down) (by decide +kernel))⟩

private def X177 : PLift (boxOK 7 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 165 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 7 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 79 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 7 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 7 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def XB414 : PLift (baseB 7 3 1 = true) := ⟨by decide +kernel⟩
private def QS415 : PLift (qsR 7 3 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS416 : PLift (qsR 7 3 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS417 : PLift (qsR 7 3 1 1031 246 = true) := ⟨by decide +kernel⟩
private def X181 : PLift (boxOK 7 3 1 = true) := ⟨box_of XB414.down (qs_cut 746 (qs_split 31 250 496 QS415.down (qs_split 531 250 246 QS416.down QS417.down)) (by decide +kernel))⟩

private def XB418 : PLift (baseB 7 3 2 = true) := ⟨by decide +kernel⟩
private def C419 : PLift (caseOK 7 3 2 31 1 = true) := ⟨by decide +kernel⟩
private def C420 : PLift (caseOK 7 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C421 : PLift (caseOK 7 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C422 : PLift (caseOK 7 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C423 : PLift (caseOK 7 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C424 : PLift (caseOK 7 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C425 : PLift (caseOK 7 3 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH426 : qsR 7 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C419.down
    · exact C420.down
    · exact C421.down
    · exact C422.down
    · exact C423.down
    · exact C424.down
    · exact C425.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 7 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS427 : PLift (qsR 7 3 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS428 : PLift (qsR 7 3 2 533 134 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 7 3 2 = true) := ⟨box_of XB418.down (qs_cut 385 (qs_split 31 1 384 QH426 (qs_split 33 250 134 QS427.down QS428.down)) (by decide +kernel))⟩

private def X183 : PLift (boxOK 7 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 195 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 7 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 95 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 7 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 7 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def XB429 : PLift (baseB 7 4 1 = true) := ⟨by decide +kernel⟩
private def QS430 : PLift (qsR 7 4 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS431 : PLift (qsR 7 4 1 531 202 = true) := ⟨by decide +kernel⟩
private def X187 : PLift (boxOK 7 4 1 = true) := ⟨box_of XB429.down (qs_cut 452 (qs_split 31 250 202 QS430.down QS431.down) (by decide +kernel))⟩

private def XB432 : PLift (baseB 7 4 2 = true) := ⟨by decide +kernel⟩
private def QS433 : PLift (qsR 7 4 2 31 79 = true) := ⟨by decide +kernel⟩
private def QS434 : PLift (qsR 7 4 2 189 151 = true) := ⟨by decide +kernel⟩
private def X188 : PLift (boxOK 7 4 2 = true) := ⟨box_of XB432.down (qs_cut 230 (qs_split 31 79 151 QS433.down QS434.down) (by decide +kernel))⟩

private def X189 : PLift (boxOK 7 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 113 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 7 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 7 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 7 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB435 : PLift (baseB 7 5 1 = true) := ⟨by decide +kernel⟩
private def QS436 : PLift (qsR 7 5 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS437 : PLift (qsR 7 5 1 531 22 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 7 5 1 = true) := ⟨box_of XB435.down (qs_cut 272 (qs_split 31 250 22 QS436.down QS437.down) (by decide +kernel))⟩

private def X194 : PLift (boxOK 7 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 135 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 7 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 7 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 7 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 7 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 161 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 7 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 77 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 7 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 7 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 7 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 7 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 7 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 7 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 7 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 7 8 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 7 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 7 9 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 7 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB438 : PLift (baseB 8 1 1 = true) := ⟨by decide +kernel⟩
private def QS439 : PLift (qsR 8 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS440 : PLift (qsR 8 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS441 : PLift (qsR 8 1 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS442 : PLift (qsR 8 1 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS443 : PLift (qsR 8 1 1 2031 250 = true) := ⟨by decide +kernel⟩
private def QS444 : PLift (qsR 8 1 1 2531 250 = true) := ⟨by decide +kernel⟩
private def QS445 : PLift (qsR 8 1 1 3031 16 = true) := ⟨by decide +kernel⟩
private def X211 : PLift (boxOK 8 1 1 = true) := ⟨box_of XB438.down (qs_cut 1516 (qs_split 31 250 1266 QS439.down (qs_split 531 250 1016 QS440.down (qs_split 1031 250 766 QS441.down (qs_split 1531 250 516 QS442.down (qs_split 2031 250 266 QS443.down (qs_split 2531 250 16 QS444.down QS445.down)))))) (by decide +kernel))⟩

private def XB446 : PLift (baseB 8 1 2 = true) := ⟨by decide +kernel⟩
private def QS447 : PLift (qsR 8 1 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS448 : PLift (qsR 8 1 2 531 250 = true) := ⟨by decide +kernel⟩
private def QS449 : PLift (qsR 8 1 2 1031 250 = true) := ⟨by decide +kernel⟩
private def QS450 : PLift (qsR 8 1 2 1531 40 = true) := ⟨by decide +kernel⟩
private def X212 : PLift (boxOK 8 1 2 = true) := ⟨box_of XB446.down (qs_cut 790 (qs_split 31 250 540 QS447.down (qs_split 531 250 290 QS448.down (qs_split 1031 250 40 QS449.down QS450.down))) (by decide +kernel))⟩

private def XB451 : PLift (baseB 8 1 3 = true) := ⟨by decide +kernel⟩
private def QS452 : PLift (qsR 8 1 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS453 : PLift (qsR 8 1 3 531 158 = true) := ⟨by decide +kernel⟩
private def X213 : PLift (boxOK 8 1 3 = true) := ⟨box_of XB451.down (qs_cut 408 (qs_split 31 250 158 QS452.down QS453.down) (by decide +kernel))⟩

private def X214 : PLift (boxOK 8 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 207 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 8 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 8 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 8 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 8 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB454 : PLift (baseB 8 2 1 = true) := ⟨by decide +kernel⟩
private def QS455 : PLift (qsR 8 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS456 : PLift (qsR 8 2 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS457 : PLift (qsR 8 2 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS458 : PLift (qsR 8 2 1 1531 175 = true) := ⟨by decide +kernel⟩
private def X219 : PLift (boxOK 8 2 1 = true) := ⟨box_of XB454.down (qs_cut 925 (qs_split 31 250 675 QS455.down (qs_split 531 250 425 QS456.down (qs_split 1031 250 175 QS457.down QS458.down))) (by decide +kernel))⟩

private def XB459 : PLift (baseB 8 2 2 = true) := ⟨by decide +kernel⟩
private def QS460 : PLift (qsR 8 2 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS461 : PLift (qsR 8 2 2 531 230 = true) := ⟨by decide +kernel⟩
private def X220 : PLift (boxOK 8 2 2 = true) := ⟨box_of XB459.down (qs_cut 480 (qs_split 31 250 230 QS460.down QS461.down) (by decide +kernel))⟩

private def X221 : PLift (boxOK 8 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 245 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 8 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 121 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 8 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 8 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 8 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB462 : PLift (baseB 8 3 1 = true) := ⟨by decide +kernel⟩
private def QS463 : PLift (qsR 8 3 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS464 : PLift (qsR 8 3 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS465 : PLift (qsR 8 3 1 1031 63 = true) := ⟨by decide +kernel⟩
private def X226 : PLift (boxOK 8 3 1 = true) := ⟨box_of XB462.down (qs_cut 563 (qs_split 31 250 313 QS463.down (qs_split 531 250 63 QS464.down QS465.down)) (by decide +kernel))⟩

private def XB466 : PLift (baseB 8 3 2 = true) := ⟨by decide +kernel⟩
private def QS467 : PLift (qsR 8 3 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS468 : PLift (qsR 8 3 2 531 38 = true) := ⟨by decide +kernel⟩
private def X227 : PLift (boxOK 8 3 2 = true) := ⟨box_of XB466.down (qs_cut 288 (qs_split 31 250 38 QS467.down QS468.down) (by decide +kernel))⟩

private def X228 : PLift (boxOK 8 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 144 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 8 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 8 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 8 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB469 : PLift (baseB 8 4 1 = true) := ⟨by decide +kernel⟩
private def QS470 : PLift (qsR 8 4 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS471 : PLift (qsR 8 4 1 531 90 = true) := ⟨by decide +kernel⟩
private def X232 : PLift (boxOK 8 4 1 = true) := ⟨box_of XB469.down (qs_cut 340 (qs_split 31 250 90 QS470.down QS471.down) (by decide +kernel))⟩

private def X233 : PLift (boxOK 8 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 171 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 8 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 8 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 8 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 8 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 202 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 8 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 99 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 8 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 8 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 8 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 118 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 8 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 8 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 8 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 8 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 8 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 8 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 8 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 8 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 8 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 8 10 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB472 : PLift (baseB 9 1 1 = true) := ⟨by decide +kernel⟩
private def QS473 : PLift (qsR 9 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS474 : PLift (qsR 9 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS475 : PLift (qsR 9 1 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS476 : PLift (qsR 9 1 1 1531 250 = true) := ⟨by decide +kernel⟩
private def QS477 : PLift (qsR 9 1 1 2031 148 = true) := ⟨by decide +kernel⟩
private def X252 : PLift (boxOK 9 1 1 = true) := ⟨box_of XB472.down (qs_cut 1148 (qs_split 31 250 898 QS473.down (qs_split 531 250 648 QS474.down (qs_split 1031 250 398 QS475.down (qs_split 1531 250 148 QS476.down QS477.down)))) (by decide +kernel))⟩

private def XB478 : PLift (baseB 9 1 2 = true) := ⟨by decide +kernel⟩
private def T479 : PLift (qloop (gBB 1) 2 97927 4179 72913621272 27662807040 13714858521 = true) := ⟨by decide +kernel⟩
private def S480 : PLift (segQ (gBB 1) 2 72913621272 27662807040 13714858521 606 2967 = true) := ⟨by decide +kernel⟩
private def S481 : PLift (segQ (gBB 1) 2 72913621272 27662807040 13714858521 1467 33 = true) := ⟨by decide +kernel⟩
private lemma O482 : gBB 2 33 72913621272 27662807040 13714858521 = true :=
  gBB_succ (k := 1) (qsg 1467 98533 33 S481.down (qsg 606 97927 2967 S480.down T479.down))

private def C483 : PLift (caseOK 9 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C484 : PLift (caseOK 9 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C485 : PLift (caseOK 9 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C486 : PLift (caseOK 9 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C487 : PLift (caseOK 9 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C488 : PLift (caseOK 9 1 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH489 : qsR 9 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 9 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O482)
    · exact C483.down
    · exact C484.down
    · exact C485.down
    · exact C486.down
    · exact C487.down
    · exact C488.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 9 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS490 : PLift (qsR 9 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS491 : PLift (qsR 9 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS492 : PLift (qsR 9 1 2 1033 96 = true) := ⟨by decide +kernel⟩
private def X253 : PLift (boxOK 9 1 2 = true) := ⟨box_of XB478.down (qs_cut 597 (qs_split 31 1 596 QH489 (qs_split 33 250 346 QS490.down (qs_split 533 250 96 QS491.down QS492.down))) (by decide +kernel))⟩

private def XB493 : PLift (baseB 9 1 3 = true) := ⟨by decide +kernel⟩
private def QS494 : PLift (qsR 9 1 3 31 250 = true) := ⟨by decide +kernel⟩
private def QS495 : PLift (qsR 9 1 3 531 56 = true) := ⟨by decide +kernel⟩
private def X254 : PLift (boxOK 9 1 3 = true) := ⟨box_of XB493.down (qs_cut 306 (qs_split 31 250 56 QS494.down QS495.down) (by decide +kernel))⟩

private def XB496 : PLift (baseB 9 1 4 = true) := ⟨by decide +kernel⟩
private def QS497 : PLift (qsR 9 1 4 31 146 = true) := ⟨by decide +kernel⟩
private def QS498 : PLift (qsR 9 1 4 323 8 = true) := ⟨by decide +kernel⟩
private def X255 : PLift (boxOK 9 1 4 = true) := ⟨box_of XB496.down (qs_cut 154 (qs_split 31 146 8 QS497.down QS498.down) (by decide +kernel))⟩

private def X256 : PLift (boxOK 9 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 73 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 9 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 9 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def XB499 : PLift (baseB 9 2 1 = true) := ⟨by decide +kernel⟩
private def QS500 : PLift (qsR 9 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS501 : PLift (qsR 9 2 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS502 : PLift (qsR 9 2 1 1031 199 = true) := ⟨by decide +kernel⟩
private def X259 : PLift (boxOK 9 2 1 = true) := ⟨box_of XB499.down (qs_cut 699 (qs_split 31 250 449 QS500.down (qs_split 531 250 199 QS501.down QS502.down)) (by decide +kernel))⟩

private def XB503 : PLift (baseB 9 2 2 = true) := ⟨by decide +kernel⟩
private def QS504 : PLift (qsR 9 2 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS505 : PLift (qsR 9 2 2 531 110 = true) := ⟨by decide +kernel⟩
private def X260 : PLift (boxOK 9 2 2 = true) := ⟨box_of XB503.down (qs_cut 360 (qs_split 31 250 110 QS504.down QS505.down) (by decide +kernel))⟩

private def X261 : PLift (boxOK 9 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 182 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 9 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 9 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 9 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def XB506 : PLift (baseB 9 3 1 = true) := ⟨by decide +kernel⟩
private def QS507 : PLift (qsR 9 3 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS508 : PLift (qsR 9 3 1 531 173 = true) := ⟨by decide +kernel⟩
private def X265 : PLift (boxOK 9 3 1 = true) := ⟨box_of XB506.down (qs_cut 423 (qs_split 31 250 173 QS507.down QS508.down) (by decide +kernel))⟩

private def XB509 : PLift (baseB 9 3 2 = true) := ⟨by decide +kernel⟩
private def QS510 : PLift (qsR 9 3 2 31 92 = true) := ⟨by decide +kernel⟩
private def QS511 : PLift (qsR 9 3 2 215 123 = true) := ⟨by decide +kernel⟩
private def X266 : PLift (boxOK 9 3 2 = true) := ⟨box_of XB509.down (qs_cut 215 (qs_split 31 92 123 QS510.down QS511.down) (by decide +kernel))⟩

private def X267 : PLift (boxOK 9 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 106 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 9 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 9 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 9 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB512 : PLift (baseB 9 4 1 = true) := ⟨by decide +kernel⟩
private def QS513 : PLift (qsR 9 4 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS514 : PLift (qsR 9 4 1 531 4 = true) := ⟨by decide +kernel⟩
private def X271 : PLift (boxOK 9 4 1 = true) := ⟨box_of XB512.down (qs_cut 254 (qs_split 31 250 4 QS513.down QS514.down) (by decide +kernel))⟩

private def X272 : PLift (boxOK 9 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 126 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 9 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 9 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 9 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 9 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 150 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 9 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 9 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 9 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 9 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 86 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 9 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 9 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 9 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 9 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 9 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 9 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 9 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 9 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB515 : PLift (baseB 10 1 1 = true) := ⟨by decide +kernel⟩
private def QS516 : PLift (qsR 10 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS517 : PLift (qsR 10 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS518 : PLift (qsR 10 1 1 1031 250 = true) := ⟨by decide +kernel⟩
private def QS519 : PLift (qsR 10 1 1 1531 118 = true) := ⟨by decide +kernel⟩
private def X289 : PLift (boxOK 10 1 1 = true) := ⟨box_of XB515.down (qs_cut 868 (qs_split 31 250 618 QS516.down (qs_split 531 250 368 QS517.down (qs_split 1031 250 118 QS518.down QS519.down))) (by decide +kernel))⟩

private def XB520 : PLift (baseB 10 1 2 = true) := ⟨by decide +kernel⟩
private def T521 : PLift (qloop (gBB 1) 2 98568 2897 24304540424 82989358080 41144575563 = true) := ⟨by decide +kernel⟩
private def S522 : PLift (segQ (gBB 1) 2 24304540424 82989358080 41144575563 1432 33 = true) := ⟨by decide +kernel⟩
private lemma O523 : gBB 2 33 24304540424 82989358080 41144575563 = true :=
  gBB_succ (k := 1) (qsg 1432 98568 33 S522.down T521.down)

private def C524 : PLift (caseOK 10 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C525 : PLift (caseOK 10 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C526 : PLift (caseOK 10 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C527 : PLift (caseOK 10 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C528 : PLift (caseOK 10 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C529 : PLift (caseOK 10 1 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH530 : qsR 10 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 10 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O523)
    · exact C524.down
    · exact C525.down
    · exact C526.down
    · exact C527.down
    · exact C528.down
    · exact C529.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 10 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS531 : PLift (qsR 10 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS532 : PLift (qsR 10 1 2 533 198 = true) := ⟨by decide +kernel⟩
private def X290 : PLift (boxOK 10 1 2 = true) := ⟨box_of XB520.down (qs_cut 449 (qs_split 31 1 448 QH530 (qs_split 33 250 198 QS531.down QS532.down)) (by decide +kernel))⟩

private def X291 : PLift (boxOK 10 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 229 (by decide +kernel) (by decide +kernel))⟩
private def X292 : PLift (boxOK 10 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 113 (by decide +kernel) (by decide +kernel))⟩
private def X293 : PLift (boxOK 10 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X294 : PLift (boxOK 10 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 10 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB533 : PLift (baseB 10 2 1 = true) := ⟨by decide +kernel⟩
private def QS534 : PLift (qsR 10 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS535 : PLift (qsR 10 2 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS536 : PLift (qsR 10 2 1 1031 27 = true) := ⟨by decide +kernel⟩
private def X296 : PLift (boxOK 10 2 1 = true) := ⟨box_of XB533.down (qs_cut 527 (qs_split 31 250 277 QS534.down (qs_split 531 250 27 QS535.down QS536.down)) (by decide +kernel))⟩

private def XB537 : PLift (baseB 10 2 2 = true) := ⟨by decide +kernel⟩
private def QS538 : PLift (qsR 10 2 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS539 : PLift (qsR 10 2 2 531 20 = true) := ⟨by decide +kernel⟩
private def X297 : PLift (boxOK 10 2 2 = true) := ⟨box_of XB537.down (qs_cut 270 (qs_split 31 250 20 QS538.down QS539.down) (by decide +kernel))⟩

private def X298 : PLift (boxOK 10 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 134 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 10 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 10 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 10 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB540 : PLift (baseB 10 3 1 = true) := ⟨by decide +kernel⟩
private def QS541 : PLift (qsR 10 3 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS542 : PLift (qsR 10 3 1 531 68 = true) := ⟨by decide +kernel⟩
private def X302 : PLift (boxOK 10 3 1 = true) := ⟨box_of XB540.down (qs_cut 318 (qs_split 31 250 68 QS541.down QS542.down) (by decide +kernel))⟩

private def XB543 : PLift (baseB 10 3 2 = true) := ⟨by decide +kernel⟩
private def QS544 : PLift (qsR 10 3 2 31 141 = true) := ⟨by decide +kernel⟩
private def QS545 : PLift (qsR 10 3 2 313 19 = true) := ⟨by decide +kernel⟩
private def X303 : PLift (boxOK 10 3 2 = true) := ⟨box_of XB543.down (qs_cut 160 (qs_split 31 141 19 QS544.down QS545.down) (by decide +kernel))⟩

private def X304 : PLift (boxOK 10 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 76 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 10 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 10 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 10 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 189 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 10 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 10 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 10 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 10 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 110 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 10 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 10 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 10 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 10 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 10 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 10 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 10 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 10 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 10 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 10 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def XB546 : PLift (baseB 11 1 1 = true) := ⟨by decide +kernel⟩
private def QS547 : PLift (qsR 11 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS548 : PLift (qsR 11 1 1 531 250 = true) := ⟨by decide +kernel⟩
private def QS549 : PLift (qsR 11 1 1 1031 156 = true) := ⟨by decide +kernel⟩
private def X322 : PLift (boxOK 11 1 1 = true) := ⟨box_of XB546.down (qs_cut 656 (qs_split 31 250 406 QS547.down (qs_split 531 250 156 QS548.down QS549.down)) (by decide +kernel))⟩

private def XB550 : PLift (baseB 11 1 2 = true) := ⟨by decide +kernel⟩
private def QS551 : PLift (qsR 11 1 2 31 250 = true) := ⟨by decide +kernel⟩
private def QS552 : PLift (qsR 11 1 2 531 87 = true) := ⟨by decide +kernel⟩
private def X323 : PLift (boxOK 11 1 2 = true) := ⟨box_of XB550.down (qs_cut 337 (qs_split 31 250 87 QS551.down QS552.down) (by decide +kernel))⟩

private def X324 : PLift (boxOK 11 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 170 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 11 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 11 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 11 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def XB553 : PLift (baseB 11 2 1 = true) := ⟨by decide +kernel⟩
private def QS554 : PLift (qsR 11 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS555 : PLift (qsR 11 2 1 531 147 = true) := ⟨by decide +kernel⟩
private def X328 : PLift (boxOK 11 2 1 = true) := ⟨box_of XB553.down (qs_cut 397 (qs_split 31 250 147 QS554.down QS555.down) (by decide +kernel))⟩

private def X329 : PLift (boxOK 11 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 201 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 11 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 11 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 11 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 11 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 238 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 11 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 117 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 11 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 11 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 11 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 11 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 140 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 11 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 11 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 11 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 11 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 11 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 11 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 11 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 11 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 11 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 11 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 11 8 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB556 : PLift (baseB 12 1 1 = true) := ⟨by decide +kernel⟩
private def QS557 : PLift (qsR 12 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS558 : PLift (qsR 12 1 1 531 244 = true) := ⟨by decide +kernel⟩
private def X350 : PLift (boxOK 12 1 1 = true) := ⟨box_of XB556.down (qs_cut 494 (qs_split 31 250 244 QS557.down QS558.down) (by decide +kernel))⟩

private def XB559 : PLift (baseB 12 1 2 = true) := ⟨by decide +kernel⟩
private def QS560 : PLift (qsR 12 1 2 31 58 = true) := ⟨by decide +kernel⟩
private def QS561 : PLift (qsR 12 1 2 147 194 = true) := ⟨by decide +kernel⟩
private def X351 : PLift (boxOK 12 1 2 = true) := ⟨box_of XB559.down (qs_cut 252 (qs_split 31 58 194 QS560.down QS561.down) (by decide +kernel))⟩

private def X352 : PLift (boxOK 12 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 125 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 12 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 12 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 12 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB562 : PLift (baseB 12 2 1 = true) := ⟨by decide +kernel⟩
private def QS563 : PLift (qsR 12 2 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS564 : PLift (qsR 12 2 1 531 47 = true) := ⟨by decide +kernel⟩
private def X356 : PLift (boxOK 12 2 1 = true) := ⟨box_of XB562.down (qs_cut 297 (qs_split 31 250 47 QS563.down QS564.down) (by decide +kernel))⟩

private def X357 : PLift (boxOK 12 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 149 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 12 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 12 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 12 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 12 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 177 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 12 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 85 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 12 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 12 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X365 : PLift (boxOK 12 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 102 (by decide +kernel) (by decide +kernel))⟩
private def X366 : PLift (boxOK 12 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 12 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 12 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 12 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 12 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 12 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 12 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 12 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 12 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def XB565 : PLift (baseB 13 1 1 = true) := ⟨by decide +kernel⟩
private def QS566 : PLift (qsR 13 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS567 : PLift (qsR 13 1 1 531 122 = true) := ⟨by decide +kernel⟩
private def X375 : PLift (boxOK 13 1 1 = true) := ⟨box_of XB565.down (qs_cut 372 (qs_split 31 250 122 QS566.down QS567.down) (by decide +kernel))⟩

private def XB568 : PLift (baseB 13 1 2 = true) := ⟨by decide +kernel⟩
private def QS569 : PLift (qsR 13 1 2 31 117 = true) := ⟨by decide +kernel⟩
private def QS570 : PLift (qsR 13 1 2 265 71 = true) := ⟨by decide +kernel⟩
private def X376 : PLift (boxOK 13 1 2 = true) := ⟨box_of XB568.down (qs_cut 188 (qs_split 31 117 71 QS569.down QS570.down) (by decide +kernel))⟩

private def X377 : PLift (boxOK 13 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 91 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 13 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 13 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 13 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 222 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 13 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 109 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 13 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 13 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 13 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 13 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 130 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 13 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 13 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 13 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 13 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 13 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 13 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X392 : PLift (boxOK 13 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X393 : PLift (boxOK 13 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X394 : PLift (boxOK 13 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X395 : PLift (boxOK 13 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X396 : PLift (boxOK 13 7 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB571 : PLift (baseB 14 1 1 = true) := ⟨by decide +kernel⟩
private def QS572 : PLift (qsR 14 1 1 31 250 = true) := ⟨by decide +kernel⟩
private def QS573 : PLift (qsR 14 1 1 531 28 = true) := ⟨by decide +kernel⟩
private def X397 : PLift (boxOK 14 1 1 = true) := ⟨box_of XB571.down (qs_cut 278 (qs_split 31 250 28 QS572.down QS573.down) (by decide +kernel))⟩

private def X398 : PLift (boxOK 14 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 139 (by decide +kernel) (by decide +kernel))⟩
private def X399 : PLift (boxOK 14 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X400 : PLift (boxOK 14 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X401 : PLift (boxOK 14 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X402 : PLift (boxOK 14 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 165 (by decide +kernel) (by decide +kernel))⟩
private def X403 : PLift (boxOK 14 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 79 (by decide +kernel) (by decide +kernel))⟩
private def X404 : PLift (boxOK 14 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X405 : PLift (boxOK 14 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X406 : PLift (boxOK 14 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 95 (by decide +kernel) (by decide +kernel))⟩
private def X407 : PLift (boxOK 14 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X408 : PLift (boxOK 14 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X409 : PLift (boxOK 14 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X410 : PLift (boxOK 14 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X411 : PLift (boxOK 14 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X412 : PLift (boxOK 14 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X413 : PLift (boxOK 14 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X414 : PLift (boxOK 14 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X415 : PLift (boxOK 15 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 208 (by decide +kernel) (by decide +kernel))⟩
private def X416 : PLift (boxOK 15 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X417 : PLift (boxOK 15 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X418 : PLift (boxOK 15 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X419 : PLift (boxOK 15 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X420 : PLift (boxOK 15 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 121 (by decide +kernel) (by decide +kernel))⟩
private def X421 : PLift (boxOK 15 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X422 : PLift (boxOK 15 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X423 : PLift (boxOK 15 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X424 : PLift (boxOK 15 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X425 : PLift (boxOK 15 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X426 : PLift (boxOK 15 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X427 : PLift (boxOK 15 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X428 : PLift (boxOK 15 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X429 : PLift (boxOK 15 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X430 : PLift (boxOK 15 6 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X431 : PLift (boxOK 16 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 154 (by decide +kernel) (by decide +kernel))⟩
private def X432 : PLift (boxOK 16 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 73 (by decide +kernel) (by decide +kernel))⟩
private def X433 : PLift (boxOK 16 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X434 : PLift (boxOK 16 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X435 : PLift (boxOK 16 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X436 : PLift (boxOK 16 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X437 : PLift (boxOK 16 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X438 : PLift (boxOK 16 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X439 : PLift (boxOK 16 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X440 : PLift (boxOK 16 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X441 : PLift (boxOK 16 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X442 : PLift (boxOK 16 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X443 : PLift (boxOK 16 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X444 : PLift (boxOK 17 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 113 (by decide +kernel) (by decide +kernel))⟩
private def X445 : PLift (boxOK 17 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X446 : PLift (boxOK 17 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X447 : PLift (boxOK 17 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X448 : PLift (boxOK 17 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X449 : PLift (boxOK 17 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X450 : PLift (boxOK 17 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X451 : PLift (boxOK 17 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X452 : PLift (boxOK 17 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X453 : PLift (boxOK 17 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X454 : PLift (boxOK 17 5 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X455 : PLift (boxOK 18 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X456 : PLift (boxOK 18 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X457 : PLift (boxOK 18 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X458 : PLift (boxOK 18 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X459 : PLift (boxOK 18 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X460 : PLift (boxOK 18 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X461 : PLift (boxOK 18 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X462 : PLift (boxOK 18 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X463 : PLift (boxOK 19 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X464 : PLift (boxOK 19 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X465 : PLift (boxOK 19 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X466 : PLift (boxOK 19 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X467 : PLift (boxOK 19 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X468 : PLift (boxOK 19 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X469 : PLift (boxOK 19 4 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X470 : PLift (boxOK 20 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X471 : PLift (boxOK 20 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X472 : PLift (boxOK 20 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X473 : PLift (boxOK 20 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X474 : PLift (boxOK 20 3 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X475 : PLift (boxOK 21 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X476 : PLift (boxOK 21 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X477 : PLift (boxOK 21 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X478 : PLift (boxOK 22 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X479 : PLift (boxOK 22 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X480 : PLift (boxOK 22 2 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X481 : PLift (boxOK 23 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X482 : PLift (boxOK 24 1 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2] => boxOK b0 b1 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2] => decide (PF b0 b1 b2 * 1324785 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 1, 8], [4, 1, 9], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 2, 7], [4, 2, 8], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 3, 6], [4, 3, 7], [4, 3, 8], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 4, 6], [4, 4, 7], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 5, 4], [4, 5, 5], [4, 5, 6], [4, 6, 1], [4, 6, 2]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[4, 6, 3], [4, 6, 4], [4, 6, 5], [4, 7, 1], [4, 7, 2], [4, 7, 3], [4, 7, 4], [4, 7, 5], [4, 8, 1], [4, 8, 2], [4, 8, 3], [4, 8, 4], [4, 9, 1], [4, 9, 2], [4, 9, 3], [4, 10, 1], [4, 10, 2], [4, 11, 1], [4, 11, 2], [4, 12, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 12).flatMap (fun b1 => (List.range' 1 9).map (fun b2 => [4, b1, b2]))

private def cover4 : PLift ((allB4).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 4 b1 b2 < 2 * PF 4 b1 b2) (hs : PF 4 b1 b2 * 1324785 < 10 ^ 21) : boxOK 4 b1 b2 = true := by
  have u1 : b1 ≤ 12 := by
    by_contra hc
    have k1 : PF 4 13 1 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 13 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 4 1 10 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 10 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [4, b1, b2] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [4, b1, b2] ∈ liveL0 ++ (liveL1) := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [4, b1, b2] h
  exact LC1 [4, b1, b2] hlv

private def liveL2 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 1, 7], [5, 1, 8], [5, 1, 9], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 2, 6], [5, 2, 7], [5, 2, 8], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 3, 5], [5, 3, 6], [5, 3, 7], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 4, 5], [5, 4, 6], [5, 4, 7], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 5, 4], [5, 5, 5], [5, 5, 6], [5, 6, 1], [5, 6, 2], [5, 6, 3]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[5, 6, 4], [5, 6, 5], [5, 7, 1], [5, 7, 2], [5, 7, 3], [5, 7, 4], [5, 8, 1], [5, 8, 2], [5, 8, 3], [5, 9, 1], [5, 9, 2], [5, 9, 3], [5, 10, 1], [5, 10, 2], [5, 11, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 11).flatMap (fun b1 => (List.range' 1 9).map (fun b2 => [5, b1, b2]))

private def cover5 : PLift ((allB5).filter liveP = liveL2 ++ (liveL3)) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 5 b1 b2 < 2 * PF 5 b1 b2) (hs : PF 5 b1 b2 * 1324785 < 10 ^ 21) : boxOK 5 b1 b2 = true := by
  have u1 : b1 ≤ 11 := by
    by_contra hc
    have k1 : PF 5 12 1 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 12 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 5 1 10 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 10 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [5, b1, b2] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [5, b1, b2] ∈ liveL2 ++ (liveL3) := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC2 [5, b1, b2] h
  exact LC3 [5, b1, b2] hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 1, 6], [6, 1, 7], [6, 1, 8], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 2, 6], [6, 2, 7], [6, 2, 8], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 3, 5], [6, 3, 6], [6, 3, 7], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 4, 4], [6, 4, 5], [6, 4, 6], [6, 5, 1], [6, 5, 2], [6, 5, 3], [6, 5, 4], [6, 5, 5], [6, 6, 1], [6, 6, 2], [6, 6, 3], [6, 6, 4], [6, 6, 5], [6, 7, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL5 : List (List ℕ) :=
  [[6, 7, 2], [6, 7, 3], [6, 7, 4], [6, 8, 1], [6, 8, 2], [6, 8, 3], [6, 9, 1], [6, 9, 2], [6, 10, 1], [6, 10, 2], [6, 11, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 11).flatMap (fun b1 => (List.range' 1 8).map (fun b2 => [6, b1, b2]))

private def cover6 : PLift ((allB6).filter liveP = liveL4 ++ (liveL5)) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 6 b1 b2 < 2 * PF 6 b1 b2) (hs : PF 6 b1 b2 * 1324785 < 10 ^ 21) : boxOK 6 b1 b2 = true := by
  have u1 : b1 ≤ 11 := by
    by_contra hc
    have k1 : PF 6 12 1 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 12 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 6 1 9 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 9 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [6, b1, b2] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [6, b1, b2] ∈ liveL4 ++ (liveL5) := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC4 [6, b1, b2] h
  exact LC5 [6, b1, b2] hlv

private def liveL6 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 1, 6], [7, 1, 7], [7, 1, 8], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 2, 5], [7, 2, 6], [7, 2, 7], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 3, 4], [7, 3, 5], [7, 3, 6], [7, 4, 1], [7, 4, 2], [7, 4, 3], [7, 4, 4], [7, 4, 5], [7, 4, 6], [7, 5, 1], [7, 5, 2], [7, 5, 3], [7, 5, 4], [7, 5, 5], [7, 6, 1], [7, 6, 2], [7, 6, 3], [7, 6, 4], [7, 7, 1], [7, 7, 2], [7, 7, 3], [7, 8, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL7 : List (List ℕ) :=
  [[7, 8, 2], [7, 8, 3], [7, 9, 1], [7, 9, 2], [7, 10, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 8).map (fun b2 => [7, b1, b2]))

private def cover7 : PLift ((allB7).filter liveP = liveL6 ++ (liveL7)) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 7 b1 b2 < 2 * PF 7 b1 b2) (hs : PF 7 b1 b2 * 1324785 < 10 ^ 21) : boxOK 7 b1 b2 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 7 11 1 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 11 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 7 1 9 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 9 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [7, b1, b2] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [7, b1, b2] ∈ liveL6 ++ (liveL7) := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC6 [7, b1, b2] h
  exact LC7 [7, b1, b2] hlv

private def liveL8 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 1, 5], [8, 1, 6], [8, 1, 7], [8, 1, 8], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 2, 4], [8, 2, 5], [8, 2, 6], [8, 2, 7], [8, 3, 1], [8, 3, 2], [8, 3, 3], [8, 3, 4], [8, 3, 5], [8, 3, 6], [8, 4, 1], [8, 4, 2], [8, 4, 3], [8, 4, 4], [8, 4, 5], [8, 5, 1], [8, 5, 2], [8, 5, 3], [8, 5, 4], [8, 6, 1], [8, 6, 2], [8, 6, 3], [8, 6, 4], [8, 7, 1], [8, 7, 2], [8, 7, 3], [8, 8, 1], [8, 8, 2], [8, 9, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL9 : List (List ℕ) :=
  [[8, 10, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X251.down, fun _ h => nomatch h⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b1 => (List.range' 1 8).map (fun b2 => [8, b1, b2]))

private def cover8 : PLift ((allB8).filter liveP = liveL8 ++ (liveL9)) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 8 b1 b2 < 2 * PF 8 b1 b2) (hs : PF 8 b1 b2 * 1324785 < 10 ^ 21) : boxOK 8 b1 b2 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 8 11 1 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 11 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 8 1 9 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 9 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [8, b1, b2] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [8, b1, b2] ∈ liveL8 ++ (liveL9) := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC8 [8, b1, b2] h
  exact LC9 [8, b1, b2] hlv

private def liveL10 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 1, 5], [9, 1, 6], [9, 1, 7], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 2, 4], [9, 2, 5], [9, 2, 6], [9, 3, 1], [9, 3, 2], [9, 3, 3], [9, 3, 4], [9, 3, 5], [9, 3, 6], [9, 4, 1], [9, 4, 2], [9, 4, 3], [9, 4, 4], [9, 4, 5], [9, 5, 1], [9, 5, 2], [9, 5, 3], [9, 5, 4], [9, 6, 1], [9, 6, 2], [9, 6, 3], [9, 7, 1], [9, 7, 2], [9, 7, 3], [9, 8, 1], [9, 8, 2], [9, 9, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 7).map (fun b2 => [9, b1, b2]))

private def cover9 : PLift ((allB9).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 9 b1 b2 < 2 * PF 9 b1 b2) (hs : PF 9 b1 b2 * 1324785 < 10 ^ 21) : boxOK 9 b1 b2 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 9 10 1 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 10 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 9 1 8 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 8 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [9, b1, b2] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [9, b1, b2] ∈ liveL10 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [9, b1, b2] hlv

private def liveL11 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 1, 4], [10, 1, 5], [10, 1, 6], [10, 1, 7], [10, 2, 1], [10, 2, 2], [10, 2, 3], [10, 2, 4], [10, 2, 5], [10, 2, 6], [10, 3, 1], [10, 3, 2], [10, 3, 3], [10, 3, 4], [10, 3, 5], [10, 4, 1], [10, 4, 2], [10, 4, 3], [10, 4, 4], [10, 5, 1], [10, 5, 2], [10, 5, 3], [10, 5, 4], [10, 6, 1], [10, 6, 2], [10, 6, 3], [10, 7, 1], [10, 7, 2], [10, 8, 1], [10, 9, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 7).map (fun b2 => [10, b1, b2]))

private def cover10 : PLift ((allB10).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 10 b1 b2 < 2 * PF 10 b1 b2) (hs : PF 10 b1 b2 * 1324785 < 10 ^ 21) : boxOK 10 b1 b2 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 10 10 1 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 10 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 10 1 8 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 8 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [10, b1, b2] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [10, b1, b2] ∈ liveL11 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [10, b1, b2] hlv

private def liveL12 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 1, 3], [11, 1, 4], [11, 1, 5], [11, 1, 6], [11, 2, 1], [11, 2, 2], [11, 2, 3], [11, 2, 4], [11, 2, 5], [11, 3, 1], [11, 3, 2], [11, 3, 3], [11, 3, 4], [11, 3, 5], [11, 4, 1], [11, 4, 2], [11, 4, 3], [11, 4, 4], [11, 5, 1], [11, 5, 2], [11, 5, 3], [11, 6, 1], [11, 6, 2], [11, 7, 1], [11, 7, 2], [11, 8, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 6).map (fun b2 => [11, b1, b2]))

private def cover11 : PLift ((allB11).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 11 b1 b2 < 2 * PF 11 b1 b2) (hs : PF 11 b1 b2 * 1324785 < 10 ^ 21) : boxOK 11 b1 b2 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 11 9 1 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 9 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 11 1 7 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 7 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [11, b1, b2] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [11, b1, b2] ∈ liveL12 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [11, b1, b2] hlv

private def liveL13 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 1, 3], [12, 1, 4], [12, 1, 5], [12, 1, 6], [12, 2, 1], [12, 2, 2], [12, 2, 3], [12, 2, 4], [12, 2, 5], [12, 3, 1], [12, 3, 2], [12, 3, 3], [12, 3, 4], [12, 4, 1], [12, 4, 2], [12, 4, 3], [12, 4, 4], [12, 5, 1], [12, 5, 2], [12, 5, 3], [12, 6, 1], [12, 6, 2], [12, 7, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X350.down, List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, List.forall_mem_cons.mpr ⟨X353.down, List.forall_mem_cons.mpr ⟨X354.down, List.forall_mem_cons.mpr ⟨X355.down, List.forall_mem_cons.mpr ⟨X356.down, List.forall_mem_cons.mpr ⟨X357.down, List.forall_mem_cons.mpr ⟨X358.down, List.forall_mem_cons.mpr ⟨X359.down, List.forall_mem_cons.mpr ⟨X360.down, List.forall_mem_cons.mpr ⟨X361.down, List.forall_mem_cons.mpr ⟨X362.down, List.forall_mem_cons.mpr ⟨X363.down, List.forall_mem_cons.mpr ⟨X364.down, List.forall_mem_cons.mpr ⟨X365.down, List.forall_mem_cons.mpr ⟨X366.down, List.forall_mem_cons.mpr ⟨X367.down, List.forall_mem_cons.mpr ⟨X368.down, List.forall_mem_cons.mpr ⟨X369.down, List.forall_mem_cons.mpr ⟨X370.down, List.forall_mem_cons.mpr ⟨X371.down, List.forall_mem_cons.mpr ⟨X372.down, List.forall_mem_cons.mpr ⟨X373.down, List.forall_mem_cons.mpr ⟨X374.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).map (fun b2 => [12, b1, b2]))

private def cover12 : PLift ((allB12).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 12 b1 b2 < 2 * PF 12 b1 b2) (hs : PF 12 b1 b2 * 1324785 < 10 ^ 21) : boxOK 12 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 12 8 1 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 8 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 12 1 7 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 7 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [12, b1, b2] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [12, b1, b2] ∈ liveL13 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [12, b1, b2] hlv

private def liveL14 : List (List ℕ) :=
  [[13, 1, 1], [13, 1, 2], [13, 1, 3], [13, 1, 4], [13, 1, 5], [13, 2, 1], [13, 2, 2], [13, 2, 3], [13, 2, 4], [13, 2, 5], [13, 3, 1], [13, 3, 2], [13, 3, 3], [13, 3, 4], [13, 4, 1], [13, 4, 2], [13, 4, 3], [13, 5, 1], [13, 5, 2], [13, 6, 1], [13, 6, 2], [13, 7, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X375.down, List.forall_mem_cons.mpr ⟨X376.down, List.forall_mem_cons.mpr ⟨X377.down, List.forall_mem_cons.mpr ⟨X378.down, List.forall_mem_cons.mpr ⟨X379.down, List.forall_mem_cons.mpr ⟨X380.down, List.forall_mem_cons.mpr ⟨X381.down, List.forall_mem_cons.mpr ⟨X382.down, List.forall_mem_cons.mpr ⟨X383.down, List.forall_mem_cons.mpr ⟨X384.down, List.forall_mem_cons.mpr ⟨X385.down, List.forall_mem_cons.mpr ⟨X386.down, List.forall_mem_cons.mpr ⟨X387.down, List.forall_mem_cons.mpr ⟨X388.down, List.forall_mem_cons.mpr ⟨X389.down, List.forall_mem_cons.mpr ⟨X390.down, List.forall_mem_cons.mpr ⟨X391.down, List.forall_mem_cons.mpr ⟨X392.down, List.forall_mem_cons.mpr ⟨X393.down, List.forall_mem_cons.mpr ⟨X394.down, List.forall_mem_cons.mpr ⟨X395.down, List.forall_mem_cons.mpr ⟨X396.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [13, b1, b2]))

private def cover13 : PLift ((allB13).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 13 b1 b2 < 2 * PF 13 b1 b2) (hs : PF 13 b1 b2 * 1324785 < 10 ^ 21) : boxOK 13 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 13 8 1 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 8 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 13 1 6 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 6 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [13, b1, b2] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [13, b1, b2] ∈ liveL14 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [13, b1, b2] hlv

private def liveL15 : List (List ℕ) :=
  [[14, 1, 1], [14, 1, 2], [14, 1, 3], [14, 1, 4], [14, 1, 5], [14, 2, 1], [14, 2, 2], [14, 2, 3], [14, 2, 4], [14, 3, 1], [14, 3, 2], [14, 3, 3], [14, 4, 1], [14, 4, 2], [14, 4, 3], [14, 5, 1], [14, 5, 2], [14, 6, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X397.down, List.forall_mem_cons.mpr ⟨X398.down, List.forall_mem_cons.mpr ⟨X399.down, List.forall_mem_cons.mpr ⟨X400.down, List.forall_mem_cons.mpr ⟨X401.down, List.forall_mem_cons.mpr ⟨X402.down, List.forall_mem_cons.mpr ⟨X403.down, List.forall_mem_cons.mpr ⟨X404.down, List.forall_mem_cons.mpr ⟨X405.down, List.forall_mem_cons.mpr ⟨X406.down, List.forall_mem_cons.mpr ⟨X407.down, List.forall_mem_cons.mpr ⟨X408.down, List.forall_mem_cons.mpr ⟨X409.down, List.forall_mem_cons.mpr ⟨X410.down, List.forall_mem_cons.mpr ⟨X411.down, List.forall_mem_cons.mpr ⟨X412.down, List.forall_mem_cons.mpr ⟨X413.down, List.forall_mem_cons.mpr ⟨X414.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [14, b1, b2]))

private def cover14 : PLift ((allB14).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 14 b1 b2 < 2 * PF 14 b1 b2) (hs : PF 14 b1 b2 * 1324785 < 10 ^ 21) : boxOK 14 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 14 7 1 ≤ PF 14 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 7 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 14 1 6 ≤ PF 14 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 6 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [14, b1, b2] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [14, b1, b2] ∈ liveL15 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [14, b1, b2] hlv

private def liveL16 : List (List ℕ) :=
  [[15, 1, 1], [15, 1, 2], [15, 1, 3], [15, 1, 4], [15, 1, 5], [15, 2, 1], [15, 2, 2], [15, 2, 3], [15, 2, 4], [15, 3, 1], [15, 3, 2], [15, 3, 3], [15, 4, 1], [15, 4, 2], [15, 5, 1], [15, 6, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X415.down, List.forall_mem_cons.mpr ⟨X416.down, List.forall_mem_cons.mpr ⟨X417.down, List.forall_mem_cons.mpr ⟨X418.down, List.forall_mem_cons.mpr ⟨X419.down, List.forall_mem_cons.mpr ⟨X420.down, List.forall_mem_cons.mpr ⟨X421.down, List.forall_mem_cons.mpr ⟨X422.down, List.forall_mem_cons.mpr ⟨X423.down, List.forall_mem_cons.mpr ⟨X424.down, List.forall_mem_cons.mpr ⟨X425.down, List.forall_mem_cons.mpr ⟨X426.down, List.forall_mem_cons.mpr ⟨X427.down, List.forall_mem_cons.mpr ⟨X428.down, List.forall_mem_cons.mpr ⟨X429.down, List.forall_mem_cons.mpr ⟨X430.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).map (fun b2 => [15, b1, b2]))

private def cover15 : PLift ((allB15).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 15 b1 b2 < 2 * PF 15 b1 b2) (hs : PF 15 b1 b2 * 1324785 < 10 ^ 21) : boxOK 15 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 15 7 1 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 7 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 15 1 6 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 6 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [15, b1, b2] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [15, b1, b2] ∈ liveL16 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [15, b1, b2] hlv

private def liveL17 : List (List ℕ) :=
  [[16, 1, 1], [16, 1, 2], [16, 1, 3], [16, 1, 4], [16, 2, 1], [16, 2, 2], [16, 2, 3], [16, 3, 1], [16, 3, 2], [16, 3, 3], [16, 4, 1], [16, 4, 2], [16, 5, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X431.down, List.forall_mem_cons.mpr ⟨X432.down, List.forall_mem_cons.mpr ⟨X433.down, List.forall_mem_cons.mpr ⟨X434.down, List.forall_mem_cons.mpr ⟨X435.down, List.forall_mem_cons.mpr ⟨X436.down, List.forall_mem_cons.mpr ⟨X437.down, List.forall_mem_cons.mpr ⟨X438.down, List.forall_mem_cons.mpr ⟨X439.down, List.forall_mem_cons.mpr ⟨X440.down, List.forall_mem_cons.mpr ⟨X441.down, List.forall_mem_cons.mpr ⟨X442.down, List.forall_mem_cons.mpr ⟨X443.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [16, b1, b2]))

private def cover16 : PLift ((allB16).filter liveP = liveL17) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 16 b1 b2 < 2 * PF 16 b1 b2) (hs : PF 16 b1 b2 * 1324785 < 10 ^ 21) : boxOK 16 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 16 6 1 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 6 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 16 1 5 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 5 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [16, b1, b2] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [16, b1, b2] ∈ liveL17 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 [16, b1, b2] hlv

private def liveL18 : List (List ℕ) :=
  [[17, 1, 1], [17, 1, 2], [17, 1, 3], [17, 1, 4], [17, 2, 1], [17, 2, 2], [17, 2, 3], [17, 3, 1], [17, 3, 2], [17, 4, 1], [17, 5, 1]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X444.down, List.forall_mem_cons.mpr ⟨X445.down, List.forall_mem_cons.mpr ⟨X446.down, List.forall_mem_cons.mpr ⟨X447.down, List.forall_mem_cons.mpr ⟨X448.down, List.forall_mem_cons.mpr ⟨X449.down, List.forall_mem_cons.mpr ⟨X450.down, List.forall_mem_cons.mpr ⟨X451.down, List.forall_mem_cons.mpr ⟨X452.down, List.forall_mem_cons.mpr ⟨X453.down, List.forall_mem_cons.mpr ⟨X454.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).map (fun b2 => [17, b1, b2]))

private def cover17 : PLift ((allB17).filter liveP = liveL18) := ⟨by decide +kernel⟩

private lemma boxv17 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 17 b1 b2 < 2 * PF 17 b1 b2) (hs : PF 17 b1 b2 * 1324785 < 10 ^ 21) : boxOK 17 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 17 6 1 ≤ PF 17 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 6 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 17 1 5 ≤ PF 17 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 5 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [17, b1, b2] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [17, b1, b2] ∈ liveL18 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC18 [17, b1, b2] hlv

private def liveL19 : List (List ℕ) :=
  [[18, 1, 1], [18, 1, 2], [18, 1, 3], [18, 2, 1], [18, 2, 2], [18, 3, 1], [18, 3, 2], [18, 4, 1]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X455.down, List.forall_mem_cons.mpr ⟨X456.down, List.forall_mem_cons.mpr ⟨X457.down, List.forall_mem_cons.mpr ⟨X458.down, List.forall_mem_cons.mpr ⟨X459.down, List.forall_mem_cons.mpr ⟨X460.down, List.forall_mem_cons.mpr ⟨X461.down, List.forall_mem_cons.mpr ⟨X462.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB18 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).map (fun b2 => [18, b1, b2]))

private def cover18 : PLift ((allB18).filter liveP = liveL19) := ⟨by decide +kernel⟩

private lemma boxv18 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 18 b1 b2 < 2 * PF 18 b1 b2) (hs : PF 18 b1 b2 * 1324785 < 10 ^ 21) : boxOK 18 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 18 5 1 ≤ PF 18 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 5 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 18 1 4 ≤ PF 18 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 4 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [18, b1, b2] ∈ allB18 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [18, b1, b2] ∈ liveL19 := by
    rw [← cover18.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC19 [18, b1, b2] hlv

private def liveL20 : List (List ℕ) :=
  [[19, 1, 1], [19, 1, 2], [19, 1, 3], [19, 2, 1], [19, 2, 2], [19, 3, 1], [19, 4, 1]]

private lemma LC20 : ∀ l ∈ liveL20, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X463.down, List.forall_mem_cons.mpr ⟨X464.down, List.forall_mem_cons.mpr ⟨X465.down, List.forall_mem_cons.mpr ⟨X466.down, List.forall_mem_cons.mpr ⟨X467.down, List.forall_mem_cons.mpr ⟨X468.down, List.forall_mem_cons.mpr ⟨X469.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB19 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).map (fun b2 => [19, b1, b2]))

private def cover19 : PLift ((allB19).filter liveP = liveL20) := ⟨by decide +kernel⟩

private lemma boxv19 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 19 b1 b2 < 2 * PF 19 b1 b2) (hs : PF 19 b1 b2 * 1324785 < 10 ^ 21) : boxOK 19 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 19 5 1 ≤ PF 19 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 5 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 19 1 4 ≤ PF 19 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 4 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [19, b1, b2] ∈ allB19 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [19, b1, b2] ∈ liveL20 := by
    rw [← cover19.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC20 [19, b1, b2] hlv

private def liveL21 : List (List ℕ) :=
  [[20, 1, 1], [20, 1, 2], [20, 2, 1], [20, 2, 2], [20, 3, 1]]

private lemma LC21 : ∀ l ∈ liveL21, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X470.down, List.forall_mem_cons.mpr ⟨X471.down, List.forall_mem_cons.mpr ⟨X472.down, List.forall_mem_cons.mpr ⟨X473.down, List.forall_mem_cons.mpr ⟨X474.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB20 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [20, b1, b2]))

private def cover20 : PLift ((allB20).filter liveP = liveL21) := ⟨by decide +kernel⟩

private lemma boxv20 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 20 b1 b2 < 2 * PF 20 b1 b2) (hs : PF 20 b1 b2 * 1324785 < 10 ^ 21) : boxOK 20 b1 b2 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 20 4 1 ≤ PF 20 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 4 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 20 1 3 ≤ PF 20 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 3 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [20, b1, b2] ∈ allB20 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [20, b1, b2] ∈ liveL21 := by
    rw [← cover20.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC21 [20, b1, b2] hlv

private def liveL22 : List (List ℕ) :=
  [[21, 1, 1], [21, 1, 2], [21, 2, 1]]

private lemma LC22 : ∀ l ∈ liveL22, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X475.down, List.forall_mem_cons.mpr ⟨X476.down, List.forall_mem_cons.mpr ⟨X477.down, fun _ h => nomatch h⟩⟩⟩

private def allB21 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [21, b1, b2]))

private def cover21 : PLift ((allB21).filter liveP = liveL22) := ⟨by decide +kernel⟩

private lemma boxv21 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 21 b1 b2 < 2 * PF 21 b1 b2) (hs : PF 21 b1 b2 * 1324785 < 10 ^ 21) : boxOK 21 b1 b2 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 21 3 1 ≤ PF 21 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 3 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 21 1 3 ≤ PF 21 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 1 3 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [21, b1, b2] ∈ allB21 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [21, b1, b2] ∈ liveL22 := by
    rw [← cover21.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC22 [21, b1, b2] hlv

private def liveL23 : List (List ℕ) :=
  [[22, 1, 1], [22, 1, 2], [22, 2, 1]]

private lemma LC23 : ∀ l ∈ liveL23, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X478.down, List.forall_mem_cons.mpr ⟨X479.down, List.forall_mem_cons.mpr ⟨X480.down, fun _ h => nomatch h⟩⟩⟩

private def allB22 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).map (fun b2 => [22, b1, b2]))

private def cover22 : PLift ((allB22).filter liveP = liveL23) := ⟨by decide +kernel⟩

private lemma boxv22 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 22 b1 b2 < 2 * PF 22 b1 b2) (hs : PF 22 b1 b2 * 1324785 < 10 ^ 21) : boxOK 22 b1 b2 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 22 3 1 ≤ PF 22 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 3 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 22 1 3 ≤ PF 22 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 1 3 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [22, b1, b2] ∈ allB22 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [22, b1, b2] ∈ liveL23 := by
    rw [← cover22.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC23 [22, b1, b2] hlv

private def liveL24 : List (List ℕ) :=
  [[23, 1, 1]]

private lemma LC24 : ∀ l ∈ liveL24, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X481.down, fun _ h => nomatch h⟩

private def allB23 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [23, b1, b2]))

private def cover23 : PLift ((allB23).filter liveP = liveL24) := ⟨by decide +kernel⟩

private lemma boxv23 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 23 b1 b2 < 2 * PF 23 b1 b2) (hs : PF 23 b1 b2 * 1324785 < 10 ^ 21) : boxOK 23 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 23 2 1 ≤ PF 23 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 23 2 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 23 1 2 ≤ PF 23 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 23 1 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [23, b1, b2] ∈ allB23 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [23, b1, b2] ∈ liveL24 := by
    rw [← cover23.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC24 [23, b1, b2] hlv

private def liveL25 : List (List ℕ) :=
  [[24, 1, 1]]

private lemma LC25 : ∀ l ∈ liveL25, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X482.down, fun _ h => nomatch h⟩

private def allB24 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).map (fun b2 => [24, b1, b2]))

private def cover24 : PLift ((allB24).filter liveP = liveL25) := ⟨by decide +kernel⟩

private lemma boxv24 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 24 b1 b2 < 2 * PF 24 b1 b2) (hs : PF 24 b1 b2 * 1324785 < 10 ^ 21) : boxOK 24 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 24 2 1 ≤ PF 24 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 24 2 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 24 1 2 ≤ PF 24 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 24 1 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [24, b1, b2] ∈ allB24 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [24, b1, b2] ∈ liveL25 := by
    rw [← cover24.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC25 [24, b1, b2] hlv

private lemma box_all {b0 b1 b2 : ℕ} (hb0 : 4 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hs : PF b0 b1 b2 * 1324785 < 10 ^ 21) : boxOK b0 b1 b2 = true := by
  have u0 : b0 ≤ 24 := by
    by_contra hc
    have k1 : PF 25 1 1 ≤ PF b0 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 25 1 1 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b1 b2) (2 * PF b0 b1 b2) with hna | hab
  · interval_cases b0
    · exact boxv4 hb1 hb2 hna hs
    · exact boxv5 hb1 hb2 hna hs
    · exact boxv6 hb1 hb2 hna hs
    · exact boxv7 hb1 hb2 hna hs
    · exact boxv8 hb1 hb2 hna hs
    · exact boxv9 hb1 hb2 hna hs
    · exact boxv10 hb1 hb2 hna hs
    · exact boxv11 hb1 hb2 hna hs
    · exact boxv12 hb1 hb2 hna hs
    · exact boxv13 hb1 hb2 hna hs
    · exact boxv14 hb1 hb2 hna hs
    · exact boxv15 hb1 hb2 hna hs
    · exact boxv16 hb1 hb2 hna hs
    · exact boxv17 hb1 hb2 hna hs
    · exact boxv18 hb1 hb2 hna hs
    · exact boxv19 hb1 hb2 hna hs
    · exact boxv20 hb1 hb2 hna hs
    · exact boxv21 hb1 hb2 hna hs
    · exact boxv22 hb1 hb2 hna hs
    · exact boxv23 hb1 hb2 hna hs
    · exact boxv24 hb1 hb2 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 q e : ℕ} (h : qsOK b0 b1 b2 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 140049 ≤ PF b0 b1 b2) : caseOK b0 b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 9189 := by
    by_contra hc
    have k1 : 9190 * RQ 9190 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 140049 * (q * RQ q) ≤ PF b0 b1 b2 * q ^ e * RQ q := by
      calc 140049 * (q * RQ q) = 140049 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 140049 * (9190 * RQ 9190) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 140049 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 31 ^ 8 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 140049 * 31 ^ 8 * RQ 31 ≤ PF b0 b1 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 140049 * 31 ^ 8 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 31 4580 2 := List.mem_range'.mpr ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 q e : ℕ} (h : caseOK b0 b1 b2 q e = true) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 q = false) :
    SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 2 ∨ (4 * q + 40 ≤ PF b0 b1 b2 ∧ (
    (14 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) = true) ∨
    gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 : ℕ} (h : boxOK b0 b1 b2 = true) (hs : PF b0 b1 b2 * 1324785 < 10 ^ 21) :
    2 * PF b0 b1 b2 ≤ SF b0 b1 b2 ∨ (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (7, b1), (13, b2), (19, 1)] = true ∧ qsOK b0 b1 b2 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ} (hb0 : 4 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 q1 = false)
    (hlt : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21) (hw : (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) : False := by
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
  have hP := P0_le hb0 hb1 hb2
  have hPd := P0_dvd hb0 hb1 hb2
  have hPpos : 0 < PF b0 b1 b2 := by omega
  have s0 : PF b0 b1 b2 * 1324785 < 10 ^ 21 := by
    calc PF b0 b1 b2 * 1324785 = PF b0 b1 b2 * (31 * 33 * 35 * 37) := by norm_num
      _ ≤ PF b0 b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) := by rfl
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b1 b2 * q1 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ 4 = PF b0 b1 b2 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ 3 = PF b0 b1 b2 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 140049 * 31 ≤ PF b0 b1 b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 140049 * 31 * 33 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 140049 * 31 * 33 * 35 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 35 ≤ q3 ^ f3 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have hApos : 0 < PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)
  have hlt2 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b1 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d = SF b0 b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 2 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 61299) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2641936) sz2 M2 (by norm_num) (by norm_num)) f3
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega) hf4 c2.1 c2.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 61299) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2641936) sz2 M2 (by norm_num) (by norm_num)) f3
    rw [← hσ1] at hbb
    have ht : tailC 2 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    have hNle : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 2 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S224S2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨-, rfl, -, hb3⟩⟩ := hs
  subst hb3
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S224S2.covB b0 b1 b2 q1 = true
  · simp only [Erdos470S224S2.covB, decide_eq_true_eq] at hcv
    have hx0 := hcv
    exact prem0 [(3, b0), (7, b1), (13, b2), (19, 1)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S224S2.covB b0 b1 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S224S2.PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S224S2.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S224S2.mainC hb0 hb1 hb2 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
