import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln06


/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]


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




/- ### Part 2a: verified subset-sum interval lists (from the s156 box files of `bdolan02`) -/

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

private def covd (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs S ivs)
    (h : covd ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private lemma validIvs_mul {N : ℕ} {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) {m : ℕ}
    (hm : m ≠ 0) : ValidIvs (N * m).divisors ivs := by
  by_cases hN0 : N = 0
  · rw [hN0, zero_mul]; rw [hN0] at hv; exact hv
  · exact validIvs_sub (Nat.divisors_subset_of_dvd (mul_ne_zero hN0 hm) (dvd_mul_right N m)) hv

/- ### Part 2: products over factor lists, the search and its soundness (s165) -/

private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod

private lemma pp_nil : pp [] = 1 := rfl
private lemma ps_nil : ps [] = 1 := rfl
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]

private lemma pp_pos : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, 0 < x.1) → 0 < pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons]
    have hp : 0 < p := h (p, e) (by simp)
    exact Nat.mul_pos (pow_pos hp e) (pp_pos t (fun x hx => h x (by simp [hx])))

private lemma sigma_pp (l : List (ℕ × ℕ)) (h1 : ∀ x ∈ l, x.1.Prime)
    (h2 : l.Pairwise (fun x y => x.1 < y.1)) : ∑ d ∈ (pp l).divisors, d = ps l :=
  sum_divisors_eq_prod_sigmaPE l h1 h2

private lemma two_lt_sigma {n : ℕ} (hn : 0 < n) (hW : n.Weird) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h1 : n < ∑ i ∈ n.properDivisors, i := hW.1
  omega

private lemma tail_ratio {p : ℕ} (hp : 2 ≤ p) : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1) →
    ps ys * (p - 1) ^ ys.length ≤ pp ys * p ^ ys.length
  | [], _ => by simp [pp, ps]
  | (q, a) :: t, h => by
    have hq : p ≤ q := h (q, a) (by simp)
    have ih := tail_ratio hp t (fun y hy => h y (by simp [hy]))
    have h1 := sigmaPE_mul_sub_lt_of_le hp hq a
    rw [ps_cons, pp_cons, List.length_cons, pow_succ, pow_succ]
    calc sigmaPE q a * ps t * ((p - 1) ^ t.length * (p - 1))
        = (sigmaPE q a * (p - 1)) * (ps t * (p - 1) ^ t.length) := by ring
      _ ≤ (q ^ a * p) * (pp t * p ^ t.length) := Nat.mul_le_mul h1.le ih
      _ = q ^ a * pp t * (p ^ t.length * p) := by ring

private lemma tail_size {p : ℕ} : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1 ∧ 0 < y.2) →
    p ^ ys.length ≤ pp ys
  | [], _ => by simp [pp]
  | (q, a) :: t, h => by
    have hq := h (q, a) (by simp)
    have ha : 0 < a := hq.2
    have hq1 : p ≤ q := hq.1
    have ih := tail_size t (fun y hy => h y (by simp [hy]))
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 : p ≤ q ^ a := le_trans hq1 (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul h1 ih

private def F : ℕ × ℕ → (ℕ → Prop) → ℕ → Prop := fun x rest cutoff =>
  cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)

private lemma foldr_all : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), ys.foldr F (fun _ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons, F] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_all t (q + 2) hr y hy
      have h3 := h2.1
      exact ⟨by omega, h2.2⟩

private def drops : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (p, e) :: t => ((p, e - 1) :: t) :: (drops t).map (fun g => (p, e) :: g)

private lemma drops_spec : ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, 0 < x.2) → ∀ g ∈ drops fs,
    g.map Prod.fst = fs.map Prod.fst ∧ ∃ x ∈ fs, pp g * x.1 = pp fs
  | [], _, g, hg => by simp [drops] at hg
  | (p, e) :: t, hpos, g, hg => by
    simp only [drops, List.mem_cons, List.mem_map] at hg
    have he : 0 < e := hpos (p, e) (by simp)
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · refine ⟨by simp, (p, e), by simp, ?_⟩
      rw [pp_cons, pp_cons]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    · obtain ⟨hmap, x, hx, hxe⟩ := drops_spec t (fun y hy => hpos y (by simp [hy])) g' hg'
      refine ⟨by simp [hmap], x, by simp [hx], ?_⟩
      rw [pp_cons, pp_cons, ← hxe]; ring

private def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else hasDiv p f (d + 2)

private lemma hasDiv_spec {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → hasDiv p f d = true → False
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2] at h
        exact hasDiv_spec hp f (d + 2) (by omega) h

private def gcdL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def gcdM : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

private lemma gcdL_prod : gcdL.prod = gcdM := by decide +kernel

private lemma gcdL_le : ∀ l ∈ gcdL, 0 < l ∧ l ≤ 1000 := by decide +kernel

/-- composite test: trial division up to 1000, a gcd with the product of the odd primes below 1000 above -/
private def isComp (p : ℕ) : Bool := if 1000 < p then decide (1 < Nat.gcd gcdM p) else hasDiv p p 3

private lemma isComp_spec {p : ℕ} (hp : p.Prime) (h : isComp p = true) : False := by
  unfold isComp at h
  split_ifs at h with h1
  · have h2 : 1 < Nat.gcd gcdM p := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right gcdM p) with h4 | h4
    · omega
    · have h5 : p ∣ gcdM := by
        have h6 := Nat.gcd_dvd_left gcdM p
        rwa [h4] at h6
      rw [← gcdL_prod] at h5
      obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp h5
      have h6 := gcdL_le z hz
      have h7 := Nat.le_of_dvd h6.1 hdz
      omega
  · exact hasDiv_spec hp _ _ (by norm_num) h

private def nextOdd (m : ℕ) : ℕ := 2 * ((m + 1) / 2) + 1

private lemma ndvd_pp {fs : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime) (hfpr : ∀ x ∈ fs, x.1.Prime)
    (hlt : ∀ x ∈ fs, x.1 < q) : ¬ q ∣ pp fs := by
  intro hd
  unfold pp at hd
  obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hd
  obtain ⟨⟨r, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
  have h1 := (Nat.prime_dvd_prime_iff_eq hq (hfpr (r, e2) hx)).mp (hq.dvd_of_dvd_pow hdz)
  have h2 := hlt (r, e2) hx
  simp only at h1 h2
  omega

private def decode : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p, e) :: t, c => p ^ (c % (e + 1)) * decode t (c / (e + 1))

private def descB : List ℕ → Bool
  | a :: b :: t => decide (b < a) && descB (b :: t)
  | _ => true

private lemma descB_pw : ∀ l : List ℕ, descB l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := descB_pw (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans (List.rel_of_pairwise_cons ih hx) h.1

private def witOK (N S : ℕ) (ds : List ℕ) : Bool :=
  descB ds && ds.all (fun d => decide (N % d = 0) && decide (d < N)) && decide (ds.sum + 2 * N = S)

private def leafF (fs : List (ℕ × ℕ)) (N S : ℕ) (ws : List (List ℕ)) : Option (List (List ℕ)) :=
  if S ≤ 2 * N then some ws
  else if (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) then some ws
  else match ws with
    | [] => none
    | w :: ws' => if witOK N S (w.map (decode fs)) then some ws' else none

private abbrev Fn := List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))

private def Ext (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) → False

private def Sound (g : Fn) (k : ℕ) : Prop :=
  ∀ fs N S start U ivs ws ws', g fs N S start U ivs ws = some ws' → N = pp fs → S = ps fs →
    (∀ x ∈ fs, 0 < x.2) → start % 2 = 1 → 3 ≤ start → ValidIvs N.divisors ivs → Ext fs start U k

private def leafG : Fn := fun fs N S _ _ _ ws => leafF fs N S ws

private lemma leaf_sound : Sound leafG 0 := by
  intro fs N S start U ivs ws ws' h hN hS hpos _ _ _ ys _ _ hlen hpr hpw hlt hW hD
  simp only [leafG] at h
  rcases ys with _ | ⟨y, ys⟩
  swap
  · simp at hlen
  simp only [List.append_nil] at hpr hpw hlt hW hD
  rw [← hN] at hW hD
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hpr x hx).pos)
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hpr hpw
  have hab := two_lt_sigma hNpos hW
  simp only [leafF] at h
  by_cases h1 : S ≤ 2 * N
  · omega
  rw [if_neg h1] at h
  by_cases h2 : (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) = true
  · obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp h2
    have hgc' : 2 * pp g ≤ ps g := of_decide_eq_true hgc
    obtain ⟨hmap, x, hx, hxe⟩ := drops_spec fs hpos g hg
    have hxp : x.1.Prime := hpr x hx
    have hgpr : ∀ y ∈ g, y.1.Prime := by
      intro y hy
      have h3 : y.1 ∈ g.map Prod.fst := List.mem_map_of_mem hy
      rw [hmap] at h3
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h3
      rw [← hzy]; exact hpr z hz
    have hgpw : g.Pairwise (fun x y => x.1 < y.1) := by
      have h3 : (fs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
      rw [← hmap] at h3
      exact List.pairwise_map.mp h3
    have hgσ := sigma_pp g hgpr hgpw
    have hgpos : 0 < pp g := pp_pos g (fun y hy => (hgpr y hy).pos)
    have hmem : pp g ∈ N.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨x.1, by rw [hN, ← hxe]⟩, ?_⟩
      rw [hN, ← hxe]
      have h4 := hxp.two_le
      have h5 : pp g * 2 ≤ pp g * x.1 := Nat.mul_le_mul_left _ h4
      omega
    have hdef : ∑ d ∈ (pp g).properDivisors, d < pp g := hD _ hmem
    have hsplit : ∑ d ∈ (pp g).divisors, d = (∑ d ∈ (pp g).properDivisors, d) + pp g := by
      rw [← Nat.insert_self_properDivisors hgpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  rw [if_neg h2] at h
  rcases ws with _ | ⟨w, ws''⟩
  · simp at h
  simp only at h
  by_cases h3 : witOK N S (w.map (decode fs)) = true
  · simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    obtain ⟨⟨hdesc, hall⟩, hsum⟩ := h3
    have hnd : (w.map (decode fs)).Nodup :=
      (descB_pw _ hdesc).imp (fun h => (Nat.ne_of_lt h).symm)
    have hT : (w.map (decode fs)).toFinset ⊆ N.properDivisors := by
      intro d hd
      rw [List.mem_toFinset] at hd
      have h4 := hall d hd
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4.1, h4.2⟩
    have hTs : ∑ d ∈ (w.map (decode fs)).toFinset, d = (∑ d ∈ N.divisors, d) - 2 * N := by
      rw [List.sum_toFinset _ hnd, hsig, List.map_id']
      omega
    exact hW.2 (pseudoperfect_of_complement hNpos (by omega) hT hTs)
  · rw [if_neg h3] at h; simp at h

private def shiftIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (iv2 : ℕ × ℕ) : List (ℕ × ℕ) :=
  (ivs0.filter (fun iv => decide (iv.1 + p ≤ iv.2 + 1))).map (fun iv => (iv.1 + p * iv2.1, iv.2 + p * iv2.2))

private def minkIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (ivs2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ivs2.filter (fun iv2 => decide (iv2.1 ≤ iv2.2))).foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) ivs0

private lemma validIvs_mink_one {A B C : Finset ℕ} {p a1 b1 a2 b2 : ℕ} (hp : 0 < p) (hw : a1 + p ≤ b1 + 1)
    (hA : ∀ t, a1 ≤ t → t ≤ b1 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hB : ∀ t, a2 ≤ t → t ≤ b2 → ∃ T ⊆ B, ∑ d ∈ T, d = t) (hle : a2 ≤ b2)
    (hAC : A ⊆ C) (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) :
    ∀ t, a1 + p * a2 ≤ t → t ≤ b1 + p * b2 → ∃ T ⊆ C, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨x, y, hxy, hx1, hx2, hy1, hy2⟩ : ∃ x y, t = x + p * y ∧ a1 ≤ x ∧ x ≤ b1 ∧ a2 ≤ y ∧ y ≤ b2 := by
    have hdm := Nat.div_add_mod (t - a1) p
    have hmod := Nat.mod_lt (t - a1) hp
    have hc2 : p * a2 = a2 * p := Nat.mul_comm _ _
    by_cases hc : (t - a1) / p ≤ b2
    · refine ⟨a1 + (t - a1) % p, (t - a1) / p, by omega, by omega, by omega, ?_, hc⟩
      rw [Nat.le_div_iff_mul_le hp]
      omega
    · have hc' : (b2 + 1) * p ≤ t - a1 := (Nat.le_div_iff_mul_le hp).mp (by omega)
      have hc3 : (b2 + 1) * p = p * b2 + p := by ring
      exact ⟨t - p * b2, b2, by omega, by omega, by omega, hle, le_rfl⟩
  obtain ⟨T1, hT1, hs1⟩ := hA x hx1 hx2
  obtain ⟨T2, hT2, hs2⟩ := hB y hy1 hy2
  refine ⟨T1 ∪ T2.image (fun d => p * d), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hAC (hT1 hz)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      exact hBC b (hT2 hb)
  · rw [Finset.sum_union, Finset.sum_image, ← Finset.mul_sum, hs1, hs2]
    · exact hxy.symm
    · intro u _ v _ huv
      exact Nat.eq_of_mul_eq_mul_left hp huv
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hz2
      exact hdisj z (hT1 hz1) b (hT2 hb) hbz.symm

private lemma validIvs_mink {A B C : Finset ℕ} {p : ℕ} (hp : 0 < p) (hAC : A ⊆ C)
    (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) {ivs0 ivs2 : List (ℕ × ℕ)}
    (hA : ValidIvs A ivs0) (hB : ValidIvs B ivs2) : ValidIvs C (minkIvs ivs0 p ivs2) := by
  unfold minkIvs
  have key : ∀ (l acc : List (ℕ × ℕ)), (∀ iv2 ∈ l, iv2.1 ≤ iv2.2 ∧ iv2 ∈ ivs2) → ValidIvs C acc →
      ValidIvs C (l.foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) acc) := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons iv2 l ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      apply validIvs_mergeIvs hacc
      obtain ⟨hle, hmem⟩ := hl iv2 (by simp)
      intro j hj t ht1 ht2
      simp only [shiftIvs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
      obtain ⟨iv, ⟨hiv, hw⟩, rfl⟩ := hj
      exact validIvs_mink_one hp hw (hA iv hiv) (hB iv2 hmem) hle hAC hBC hdisj t ht1 ht2
  exact key _ ivs0 (fun x hx => by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2, hx.1⟩) (validIvs_sub hAC hA)

private lemma validIvs_step {N p e : ℕ} {ivs cur : List (ℕ × ℕ)} (hpP : p.Prime) (hndvd : ¬ p ∣ N)
    (hN0 : N ≠ 0) (hv : ValidIvs N.divisors ivs) (hc : ValidIvs (N * p ^ e).divisors cur) :
    ValidIvs (N * p ^ (e + 1)).divisors (minkIvs ivs p cur) := by
  have hne : N * p ^ (e + 1) ≠ 0 := mul_ne_zero hN0 (pow_ne_zero _ hpP.ne_zero)
  apply validIvs_mink hpP.pos _ _ _ hv hc
  · exact Nat.divisors_subset_of_dvd hne (dvd_mul_right N _)
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    have h1 : N * p ^ (e + 1) = p * (N * p ^ e) := by ring
    rw [h1]
    exact Nat.mul_dvd_mul_left p hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private def loopE (g : Fn) (fs : List (ℕ × ℕ)) (N S k p : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _, _ => none
  | f + 1, e, cur, ws =>
    if 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k then some ws
    else match g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => none
      | some ws' => loopE g fs N S k p ivs f (e + 1) (minkIvs ivs p cur) ws'

private lemma loopE_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S p : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hp : p % 2 = 1) (hp3 : 3 ≤ p)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f e cur ws ws', 1 ≤ e → (p.Prime → ¬ p ∣ N → ValidIvs (N * p ^ (e - 1)).divisors cur) →
    loopE g fs N S k p ivs f e cur ws = some ws' →
    ∀ a ys, e ≤ a → ys.foldr F (fun _ => True) (p + 2) → ys.length = k →
    (∀ x ∈ fs ++ (p, a) :: ys, x.1.Prime) → (fs ++ (p, a) :: ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ (p, a) :: ys) < 10 ^ 21 → (pp (fs ++ (p, a) :: ys)).Weird →
    (∀ d ∈ (pp (fs ++ (p, a) :: ys)).properDivisors, d.Deficient) → False := by
  intro f
  induction f with
  | zero => intro e cur ws ws' _ _ h; simp [loopE] at h
  | succ f ih =>
    intro e cur ws ws' he hcur h a ys hea hF hlen hpr hpw hlt hW hD
    simp only [loopE] at h
    by_cases hbig : 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k
    · have h1 : (p + 2) ^ k ≤ pp ys := by
        have h0 := tail_size ys (fun y hy => foldr_all ys (p + 2) hF y hy)
        rwa [hlen] at h0
      have h2 : p ^ e ≤ p ^ a := Nat.pow_le_pow_right (by omega) hea
      have h3 : pp (fs ++ (p, a) :: ys) = N * (p ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
      have h4 : N * p ^ e * (p + 2) ^ k ≤ N * (p ^ a * pp ys) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      omega
    · rw [if_neg hbig] at h
      have hpP : p.Prime := hpr (p, a) (by simp)
      obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
      have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
      have hN0 : N ≠ 0 := (hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)).ne'
      have hndvd : ¬ p ∣ N := by
        intro hd
        rw [hN] at hd
        unfold pp at hd
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpP)).mp hd
        obtain ⟨⟨q, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
        have hxp := hfpr (q, e2) hx
        have h1 := (Nat.prime_dvd_prime_iff_eq hpP hxp).mp (hpP.dvd_of_dvd_pow hdz)
        have h2 := hcross (q, e2) hx (p, a) (by simp)
        simp only at h2 h1
        omega
      have hcur' : ValidIvs (N * p ^ e).divisors (minkIvs ivs p cur) := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        exact validIvs_step hpP hndvd hN0 hv (by simpa using hcur hpP hndvd)
      cases hres : g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => rw [hres] at h; simp at h
      | some ws'' =>
        rw [hres] at h
        simp only at h
        rcases Nat.eq_or_lt_of_le hea with rfl | hlt'
        · have hext := hg _ _ _ _ _ _ _ _ hres
            (by rw [pp_append, pp_cons, pp_nil, hN]; ring)
            (by rw [ps_append, ps_cons, ps_nil, hS]; ring)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpos x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                show 0 < e
                omega)
            (by omega) (by omega) hcur'
          have heq : fs ++ [(p, e)] ++ ys = fs ++ (p, e) :: ys := by simp
          have h5 := hext ys (Or.inl rfl) hF hlen
          rw [heq] at h5
          exact h5 hpr hpw hlt hW hD
        · exact ih (e + 1) (minkIvs ivs p cur) ws'' ws' (by omega) (fun _ _ => by simpa using hcur') h a ys hlt' hF hlen hpr hpw hlt hW hD

private lemma cut_core {fs ys : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (ha : 0 < a) (hys : 2 ≤ pp ys)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hD : ∀ d ∈ (pp (fs ++ (q, a) :: ys)).properDivisors, d.Deficient)
    (hNS : S < 2 * N) (hqD : q * (2 * N - S) ≤ S) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hqa : q ≤ q ^ a := Nat.le_self_pow ha.ne' q
  have hmem : N * q ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨Nat.mul_dvd_mul_left N (Dvd.dvd.mul_right (dvd_pow_self q ha.ne') _), ?_⟩
    apply Nat.mul_lt_mul_of_pos_left _ hNpos
    have h3 : q ^ a * 2 ≤ q ^ a * pp ys := Nat.mul_le_mul_left _ hys
    omega
  have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
    rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  rw [hsig, hs1] at hsplit
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  omega

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S then
      loopP g fs N S k U ivs f (nextOdd (S / (2 * N - S))) ws
    else if isComp p then loopP g fs N S k U ivs f (p + 2) ws
    else match loopE g fs N S k p ivs 64 1 ivs ws with
      | none => none
      | some ws' => loopP g fs N S k U ivs f (p + 2) ws'

private lemma loopP_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S U : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → loopP g fs N S k U ivs f p ws = some ws' → Ext fs p U (k + 1) := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [loopP] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    simp only [loopP] at h
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
        10 ^ 21 ≤ N * p ^ (k + 1)
    · rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
      · rcases hU with h0 | hU
        · exact hU0 h0
        · have h4 := hU (q, a) (by simp)
          simp only at h4 hpq
          omega
      · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
        have hab := two_lt_sigma hnpos hW
        rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
        have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
        rw [List.length_cons, hlen'] at hr
        have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
        have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
            2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
          calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
              = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
            _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
            _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
            _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
            _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
        have h5 := Nat.le_of_mul_le_mul_right h4 hpow
        omega
      · have h1 := tail_size ((q, a) :: ys) hall
        rw [List.length_cons, hlen'] at h1
        have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
        omega
    · rw [if_neg hstop] at h
      try simp only at hpq h2q hqp hqodd ha
      have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
      have hF2 : p + 2 ≤ q → ((q, a) :: ys).foldr F (fun _ => True) (p + 2) := by
        intro h2
        simp only [List.foldr_cons, F]
        exact ⟨h2, h2q, hqp, hqodd, ha, hF'⟩
      by_cases hcut : 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S
      · rw [if_pos hcut] at h
        obtain ⟨hk, hNS, hpD⟩ := hcut
        have hD0 : 0 < 2 * N - S := by omega
        have hmp : p ≤ S / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr hpD
        by_cases hqm : q ≤ S / (2 * N - S)
        · have hqD : q * (2 * N - S) ≤ S :=
            le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
          have hys : 2 ≤ pp ys := by
            have h1 := tail_size ys (fun y hy => foldr_all ys (q + 2) hF' y hy)
            rw [hlen'] at h1
            have h2 : q + 2 ≤ (q + 2) ^ k := Nat.le_self_pow hk.ne' _
            omega
          exact cut_core hN hS ha hys hpr hpw hD hNS hqD
        · have hle : nextOdd (S / (2 * N - S)) ≤ q := by
            unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega
          exact ih _ ws ws' (by unfold nextOdd; omega) (by unfold nextOdd; omega) h ((q, a) :: ys) hU
            (by simp only [List.foldr_cons, F]; exact ⟨hle, h2q, hqp, hqodd, ha, hF'⟩) hlen hpr hpw hlt hW hD
      rw [if_neg hcut] at h
      by_cases hd : isComp p = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact isComp_spec hqp hd
        · exact ih (p + 2) ws ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr hpw
            hlt hW hD
      · rw [if_neg hd] at h
        cases hres : loopE g fs N S k p ivs 64 1 ivs ws with
        | none => rw [hres] at h; simp at h
        | some ws'' =>
          rw [hres] at h
          simp only at h
          rcases hcase with rfl | h2
          · exact loopE_sound hg hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a ys ha hF' hlen' hpr
              hpw hlt hW hD
          · exact ih (p + 2) ws'' ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr
              hpw hlt hW hD

/- ### Part 2c: the last prime in closed form (s169): prune, interval jumps and the exponent walk -/

private lemma stop_false {fs : List (ℕ × ℕ)} {N S U k p q a : ℕ} {ys : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hp3 : 3 ≤ p)
    (hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2) (hlen' : ys.length = k)
    (hU : U = 0 ∨ ∀ x ∈ ((q, a) :: ys).head?, x.1 < U)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ (q, a) :: ys) < 10 ^ 21) (hW : (pp (fs ++ (q, a) :: ys)).Weird)
    (hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
      10 ^ 21 ≤ N * p ^ (k + 1)) : False := by
  have hpq : p ≤ q := (hall (q, a) (by simp)).1
  have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
  rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
  · rcases hU with h0 | hU
    · exact hU0 h0
    · have h4 := hU (q, a) (by simp)
      simp only at h4
      omega
  · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
    have hab := two_lt_sigma hnpos hW
    rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
    have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
    rw [List.length_cons, hlen'] at hr
    have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
    have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
        2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
      calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
          = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
        _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
        _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
        _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
        _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
    have h5 := Nat.le_of_mul_le_mul_right h4 hpow
    omega
  · have h1 := tail_size ((q, a) :: ys) hall
    rw [List.length_cons, hlen'] at h1
    have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
    omega

private lemma prune_ext {fs : List (ℕ × ℕ)} {N S start U k : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (hNS : 2 * N ≤ S) : Ext fs start U (k + 1) := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨_, h2q, _, _, ha, _⟩ := hF0
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  have hfpw : fs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hyspos : 0 < pp ys := pp_pos ys (fun x hx => (hpr x (by simp [hx])).pos)
  have hqa : q ≤ q ^ a := Nat.le_self_pow (by omega) q
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hm : 2 ≤ q ^ a * pp ys := by
    have : q ^ a ≤ q ^ a * pp ys := Nat.le_mul_of_pos_right _ hyspos
    omega
  have hmem : N ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨dvd_mul_right N _, ?_⟩
    have : N * 2 ≤ N * (q ^ a * pp ys) := Nat.mul_le_mul_left _ hm
    omega
  have hdef : ∑ d ∈ N.properDivisors, d < N := hD N hmem
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hfpr hfpw
  have hsplit : ∑ d ∈ N.divisors, d = (∑ d ∈ N.properDivisors, d) + N := by
    rw [← Nat.insert_self_properDivisors hNpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private def findLo : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | iv :: rest, x => if iv.1 ≤ x ∧ x ≤ iv.2 then some iv.1 else findLo rest x

private lemma findLo_spec : ∀ {ivs : List (ℕ × ℕ)} {x a : ℕ}, findLo ivs x = some a →
    ∃ b, (a, b) ∈ ivs ∧ a ≤ x ∧ x ≤ b
  | [], _, _, h => by simp [findLo] at h
  | iv :: rest, x, a, h => by
    simp only [findLo] at h
    split_ifs at h with h1
    · obtain rfl := Option.some_inj.mp h
      exact ⟨iv.2, by simp, h1.1, h1.2⟩
    · obtain ⟨b, hb, h2⟩ := findLo_spec h
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩

private def walk (q S : ℕ) (ivs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, P, δ =>
    if 10 ^ 21 ≤ P * q then true
    else if q * δ ≤ S then covd ivs (S - q * δ)
    else walk q S ivs f (P * q) (q * δ - S)

private lemma lp_core {fs : List (ℕ × ℕ)} {N S q a : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hv : ValidIvs N.divisors ivs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ [(q, a)]) < 10 ^ 21) (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) :
    ∀ f P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P →
      walk q S ivs f P δ = true → False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hq2 := hqp.two_le
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∀ c, ∑ d ∈ (N * q ^ c).divisors, d = S * sigmaPE q c := by
    intro c
    have h1 := sigma_pp (fs ++ [(q, c)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one] at h1
    exact h1
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  rw [hn] at hlt hW hD
  have hnpos : 0 < N * q ^ a := Nat.mul_pos hNpos (pow_pos (by omega) a)
  have hab0 := two_lt_sigma hnpos hW
  have hab : 2 * (N * q ^ a) < S * sigmaPE q a := by rw [← hsig a]; exact hab0
  have hdef : ∀ c, c < a → S * sigmaPE q c < 2 * (N * q ^ c) := by
    intro c hc
    have hmem : N * q ^ c ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow q hc.le), ?_⟩
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq2 hc) hNpos
    have h1 : ∑ d ∈ (N * q ^ c).properDivisors, d < N * q ^ c := hD _ hmem
    have hcpos : 0 < N * q ^ c := Nat.mul_pos hNpos (pow_pos (by omega) c)
    have hsplit : ∑ d ∈ (N * q ^ c).divisors, d = (∑ d ∈ (N * q ^ c).properDivisors, d) + N * q ^ c := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig c] at hsplit
    omega
  have hcovF : ∀ x, (∃ T ⊆ N.divisors, ∑ d ∈ T, d = x) →
      S * sigmaPE q a = 2 * (N * q ^ a) + x → False := by
    intro x ⟨T, hT, hTs⟩ heq
    apply hW.2
    refine pseudoperfect_of_complement hnpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := Nat.mem_divisors.mp (hT hd)
      rw [Nat.mem_properDivisors]
      refine ⟨Dvd.dvd.mul_right hdN.1 _, ?_⟩
      have hle := Nat.le_of_dvd hNpos hdN.1
      have : N < N * q ^ a := lt_mul_of_one_lt_right hNpos (Nat.one_lt_pow ha.ne' (by omega))
      omega
    · rw [hsig a, hTs]; omega
  have hstep : ∀ P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P → q * δ ≤ S →
      (∃ T ⊆ N.divisors, ∑ d ∈ T, d = S - q * δ) → False := by
    intro P δ b hb hP hδ hle hc
    have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
    have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
    have hEq : S * sigmaPE q (b + 1) = 2 * (P * q) + (S - q * δ) := by rw [hs1]; omega
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    rw [hPq] at hEq
    rcases Nat.lt_or_ge (b + 1) a with hlt' | hge
    · have := hdef (b + 1) hlt'
      omega
    · have hb1 : b + 1 = a := by omega
      subst hb1
      exact hcovF _ hc hEq
  intro f
  induction f with
  | zero => intro P δ b _ _ _ h; simp [walk] at h
  | succ f ih =>
    intro P δ b hb hP hδ h
    simp only [walk] at h
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    split_ifs at h with h1 h2
    · have : N * q ^ (b + 1) ≤ N * q ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
      omega
    · exact hstep P δ b hb hP hδ h2 (covd_spec hv h)
    · have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
      have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
      have hb1 : b + 1 < a := by
        by_contra hc
        have hba : b + 1 = a := by omega
        subst hba
        rw [hs1] at hab
        rw [hPq] at hm
        omega
      refine ih (P * q) (q * δ - S) (b + 1) hb1 hPq ?_ h
      rw [hs1]; omega

/-- the r-range closed by a pair of intervals: N r is pseudoperfect when S - r (2N - S) = t1 + r t2 -/
private def pairHi (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  if iv2.1 ≤ iv2.2 ∧ iv1.1 + p ≤ iv1.2 + 1 ∧ p * (2 * N - S + iv2.1) + iv1.1 ≤ S ∧
      S ≤ iv1.2 + p * (2 * N - S + iv2.2) then
    min ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1)
  else 0

private def pairHiB (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  bif Nat.ble (iv1.1 + p) (iv1.2 + 1) && Nat.ble iv2.1 iv2.2 && Nat.ble (p * (2 * N - S + iv2.1) + iv1.1) S &&
      Nat.ble S (iv1.2 + p * (2 * N - S + iv2.2)) then
    (bif Nat.ble ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1) then (S - iv1.1) / (2 * N - S + iv2.1) else iv1.2 + 1 - iv1.1)
  else 0

private lemma pairHiB_eq (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : pairHiB N S p iv1 iv2 = pairHi N S p iv1 iv2 := by
  unfold pairHiB pairHi
  by_cases h1 : iv1.1 + p ≤ iv1.2 + 1 <;> by_cases h2 : iv2.1 ≤ iv2.2 <;>
    by_cases h3 : p * (2 * N - S + iv2.1) + iv1.1 ≤ S <;> by_cases h4 : S ≤ iv1.2 + p * (2 * N - S + iv2.2) <;>
    simp [h1, h2, h3, h4, Nat.ble_eq, Nat.min_def, Bool.cond_eq_ite]

private def maxOver (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => maxOver f xs (bif Nat.ble acc (f x) then f x else acc)

private lemma maxOver_spec (f : ℕ × ℕ → ℕ) :
    ∀ l acc, maxOver f l acc = acc ∨ ∃ x ∈ l, maxOver f l acc = f x
  | [], acc => Or.inl rfl
  | x :: xs, acc => by
    rcases maxOver_spec f xs (bif Nat.ble acc (f x) then f x else acc) with h | ⟨y, hy, h⟩
    · simp only [maxOver]
      rw [h]
      cases Nat.ble acc (f x)
      · left; rfl
      · right; exact ⟨x, by simp, rfl⟩
    · right
      exact ⟨y, List.mem_cons_of_mem _ hy, by simp only [maxOver]; exact h⟩

private def bestHi (N S p : ℕ) (ivs : List (ℕ × ℕ)) : ℕ :=
  maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0

private lemma bestHi_spec {N S p : ℕ} {ivs : List (ℕ × ℕ)} (h : 0 < bestHi N S p ivs) :
    ∃ iv1 ∈ ivs, ∃ iv2 ∈ ivs, pairHi N S p iv1 iv2 = bestHi N S p ivs := by
  unfold bestHi at h ⊢
  rcases maxOver_spec (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 with h1 | ⟨iv1, h1m', h1⟩
  · rw [h1] at h; omega
  have h1m : iv1 ∈ ivs := (List.mem_filter.mp h1m').1
  have h1' : maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 =
      maxOver (pairHiB N S p iv1) ivs 0 := h1
  rw [h1'] at h ⊢
  rcases maxOver_spec (pairHiB N S p iv1) ivs 0 with h2 | ⟨iv2, h2m, h2⟩
  · rw [h2] at h; omega
  exact ⟨iv1, h1m, iv2, h2m, by rw [h2, pairHiB_eq]⟩

private lemma pair_T {N q x : ℕ} {ivs : List (ℕ × ℕ)} {iv1 iv2 : ℕ × ℕ} (hv : ValidIvs N.divisors ivs)
    (h1 : iv1 ∈ ivs) (h2 : iv2 ∈ ivs) (hqP : q.Prime) (hndvd : ¬ q ∣ N) (hN0 : N ≠ 0)
    (hw : iv1.1 + q ≤ iv1.2 + 1) (hle : iv2.1 ≤ iv2.2) (hx1 : iv1.1 + q * iv2.1 ≤ x)
    (hx2 : x ≤ iv1.2 + q * iv2.2) : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = x := by
  have hne : N * q ≠ 0 := mul_ne_zero hN0 hqP.ne_zero
  refine validIvs_mink_one hqP.pos hw (hv iv1 h1) (hv iv2 h2) hle
    (Nat.divisors_subset_of_dvd hne (dvd_mul_right N q)) ?_ ?_ x hx1 hx2
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    rw [mul_comm N q]
    exact Nat.mul_dvd_mul_left q hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private lemma pair_close {fs : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) (hNS : S < 2 * N)
    (hqD : q * (2 * N - S) ≤ S)
    (hT : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = S - q * (2 * N - S)) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  have e3 : N * 2 ≤ N * q := Nat.mul_le_mul_left N hq2
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  rw [hn] at hW hD
  rcases Nat.lt_or_ge 1 a with ha2 | ha1
  · have hmem : N * q ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (dvd_pow_self q ha.ne'), ?_⟩
      apply Nat.mul_lt_mul_of_pos_left _ hNpos
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ a := Nat.pow_lt_pow_right hq2 ha2
    have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
    have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig, hs1] at hsplit
    omega
  · obtain rfl : a = 1 := by omega
    rw [pow_one] at hW hD
    obtain ⟨T, hT, hTs⟩ := hT
    have hab0 := two_lt_sigma hcpos hW
    apply hW.2
    refine pseudoperfect_of_complement hcpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := hT hd
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.dvd_of_mem_divisors hdN, ?_⟩
      have hle := Nat.le_of_dvd hcpos (Nat.dvd_of_mem_divisors hdN)
      rcases Nat.lt_or_ge d (N * q) with h5 | h5
      · exact h5
      · have h6 : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
        omega
    · rw [hsig, hs1, hTs]; omega

private def lpLoop (fs : List (ℕ × ℕ)) (N S U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨ 10 ^ 21 ≤ N * p ^ (0 + 1) then
      some ws
    else if p ≤ bestHi N S p ivs then lpLoop fs N S U ivs f (nextOdd (bestHi N S p ivs)) ws
    else match (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
      | some a => lpLoop fs N S U ivs f (nextOdd ((S - a) / (2 * N - S))) ws
      | none =>
        if walk p S ivs 64 N (2 * N - S) then lpLoop fs N S U ivs f (p + 2) ws
        else if isComp p then lpLoop fs N S U ivs f (p + 2) ws
        else match loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => none
          | some ws' => lpLoop fs N S U ivs f (p + 2) ws'

private lemma lpLoop_sound {fs : List (ℕ × ℕ)} {N S U : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hNS : S < 2 * N)
    (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → lpLoop fs N S U ivs f p ws = some ws' → Ext fs p U 1 := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [lpLoop] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = 0 := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    simp only [lpLoop] at h
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨
        10 ^ 21 ≤ N * p ^ (0 + 1)
    · exact stop_false hN hS hp3 hall hlen' hU hpr hpw hlt hW hstop
    rw [if_neg hstop] at h
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hlen'
    try simp only at hpq h2q hqp hqodd ha
    have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    have hcore := lp_core hN hS hv ha hpr hpw hlt hW hD
    have hrec : ∀ p', p' % 2 = 1 → 3 ≤ p' → p' ≤ q → ∀ ws1 ws1',
        lpLoop fs N S U ivs f p' ws1 = some ws1' → False := by
      intro p' hp' hp3' hle ws1 ws1' h1
      exact ih p' ws1 ws1' hp' hp3' h1 [(q, a)] hU
        (by simp only [List.foldr_cons, List.foldr_nil, F]; exact ⟨hle, h2q, hqp, hqodd, ha, trivial⟩)
        hlen hpr hpw hlt hW hD
    have hD0 : 0 < 2 * N - S := by omega
    have hw0 : ∀ f', walk q S ivs f' N (2 * N - S) = true → False := fun f' hw =>
      hcore f' N (2 * N - S) 0 ha (by simp) (by simp only [sigmaPE]; omega) hw
    by_cases hbh : p ≤ bestHi N S p ivs
    · rw [if_pos hbh] at h
      obtain ⟨iv1, h1m, iv2, h2m, heq⟩ := bestHi_spec (N := N) (S := S) (p := p) (ivs := ivs) (by omega)
      by_cases hqh : q ≤ bestHi N S p ivs
      · rw [← heq] at hqh hbh
        unfold pairHi at hqh hbh
        split_ifs at hqh hbh with hc
        · obtain ⟨hle2, _, _, hhi⟩ := hc
          have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
          have hqP : q.Prime := hpr (q, a) (by simp)
          have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
          have hndvd : ¬ q ∣ N := by
            rw [hN]
            apply ndvd_pp hqP hfpr
            intro x hx
            exact (List.pairwise_append.mp hpw).2.2 x hx (q, a) (by simp)
          have hm1 : q ≤ (S - iv1.1) / (2 * N - S + iv2.1) := le_trans hqh (min_le_left _ _)
          have hm2 : q ≤ iv1.2 + 1 - iv1.1 := le_trans hqh (min_le_right _ _)
          have hA : q * (2 * N - S + iv2.1) ≤ S - iv1.1 := (Nat.le_div_iff_mul_le (by omega)).mp hm1
          have hB : p * (2 * N - S + iv2.2) ≤ q * (2 * N - S + iv2.2) := Nat.mul_le_mul_right _ hpq
          have hexp1 : q * (2 * N - S + iv2.1) = q * (2 * N - S) + q * iv2.1 := by ring
          have hexp2 : q * (2 * N - S + iv2.2) = q * (2 * N - S) + q * iv2.2 := by ring
          have hqD : q * (2 * N - S) ≤ S := by omega
          have hTx := pair_T (x := S - q * (2 * N - S)) hv h1m h2m hqP hndvd hNpos.ne' (by omega) hle2
            (by omega) (by omega)
          exact pair_close hN hS ha hpr hpw hW hD hNS hqD hTx
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    rw [if_neg hbh] at h
    cases hfl : (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
    | some a0 =>
      rw [hfl] at h
      simp only at h
      by_cases hpD : p * (2 * N - S) ≤ S
      swap
      · rw [if_neg hpD] at hfl; simp at hfl
      rw [if_pos hpD] at hfl
      obtain ⟨b0, hmem, h1, h2⟩ := findLo_spec hfl
      have hmp : p ≤ (S - a0) / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr (by omega)
      by_cases hqm : q ≤ (S - a0) / (2 * N - S)
      · have hqD : q * (2 * N - S) ≤ S - a0 :=
          le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
        have hpq' : p * (2 * N - S) ≤ q * (2 * N - S) := Nat.mul_le_mul_right _ hpq
        have hcv : covd ivs (S - q * (2 * N - S)) = true := List.any_eq_true.mpr
          ⟨(a0, b0), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        apply hw0 1
        simp only [walk]
        split_ifs with h3 h4
        · rfl
        · exact hcv
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    | none =>
      rw [hfl] at h
      simp only at h
      by_cases hw : walk p S ivs 64 N (2 * N - S) = true
      · rw [if_pos hw] at h
        rcases hcase with rfl | h2
        · exact hw0 64 hw
        · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
      · rw [if_neg hw] at h
        by_cases hd : isComp p = true
        · rw [if_pos hd] at h
          rcases hcase with rfl | h2
          · exact isComp_spec hqp hd
          · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
        · rw [if_neg hd] at h
          cases hres : loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => rw [hres] at h; simp at h
          | some ws'' =>
            rw [hres] at h
            simp only at h
            rcases hcase with rfl | h2
            · exact loopE_sound leaf_sound hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a [] ha trivial
                rfl hpr hpw hlt hW hD
            · exact hrec (p + 2) (by omega) (by omega) h2 ws'' ws' h

private def go : ℕ → Fn
  | 0 => leafG
  | 1 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws
  | k + 2 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (go (k + 1)) fs N S (k + 1) U ivs 100000 start ws

private lemma go_sound : ∀ k, Sound (go k) k
  | 0 => leaf_sound
  | 1 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h
  | k + 2 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (go_sound (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h

private lemma run_sound {k : ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (go k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact go_sound k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

theorem ext_split {fs : List (ℕ × ℕ)} {s m U k : ℕ} (h1 : Ext fs s m k) (h2 : Ext fs m U k) :
    Ext fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y :: ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y :: ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons, F] at hF ⊢
      exact ⟨by omega, hF.2⟩

theorem ext_peel {fs : List (ℕ × ℕ)} {s U k p E : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) (p + 2) 0 k)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * (p + 2) ^ k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    by_cases haE : a ≤ E
    · have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
      rw [e1] at hpr hpw hlt hW hD
      exact h3 a ha haE ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
    · have hall := foldr_all ys _ hF'
      have h5 := tail_size ys hall
      rw [hlen'] at h5
      have h6 : p ^ (E + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
      have h7 : pp fs * p ^ (E + 1) * (p + 2) ^ k ≤ pp fs * p ^ a * pp ys :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
      rw [pp_append, pp_cons] at hlt
      have h8 : pp fs * (p ^ a * pp ys) = pp fs * p ^ a * pp ys := by ring
      exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩

theorem ext_all_e {fs : List (ℕ × ℕ)} {p s U k E : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, 0 < e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

theorem ext_peel' {fs : List (ℕ × ℕ)} {s U k p : ℕ} (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → Ext (fs ++ [(p, e)]) (p + 2) 0 k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
    rw [e1] at hpr hpw hlt hW hD
    exact h3 a ha ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩


theorem ext_empty {fs : List (ℕ × ℕ)} {p k : ℕ} (hp : 0 < p) : Ext fs p p (k + 1) := by
  intro ys hU hF hlen _ _ _ _ _
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  simp only [List.foldr_cons, F] at hF
  obtain ⟨hpq, _⟩ := hF
  rcases hU with h | h
  · omega
  · have h2 := h (q, a) (by simp)
    simp only at h2
    omega

theorem ext_from {fs : List (ℕ × ℕ)} {p s U k E a : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, a ≤ e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, a ≤ e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

private def ClosesW (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private lemma linkI {p a s u : ℕ} {ex : Bool}
    (h : ∀ e, a ≤ e → (ex = true → a = e) → Ext ([(3, 2), (5, 1), (7, 1)] ++ [(p, e)]) s u 3) :
    ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] s u 3 (10 ^ 21) := by
  intro xs ys hU ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 2 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, ha3, hex3⟩
  exact h e3 ha3 hex3 ys hU hys hlen hpr hpw hlt hW hD

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def RootOK (fs : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)) : Bool :=
  decide (subsetSumIvs (divsD fs) = ivs) && nodupBool (divsD fs) &&
    (divsD fs).all (fun d => decide (pp fs % d = 0)) && fs.all (fun x => decide (0 < x.2)) && decide (0 < pp fs)

private lemma runD {k : ℕ} {fs : List (ℕ × ℕ)} {ivs : List (ℕ × ℕ)} {s u : ℕ} {ws : List (List ℕ)}
    (hR : RootOK fs ivs = true) (h : (go k fs (pp fs) (ps fs) s u ivs ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s u k := by
  simp only [RootOK, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨hI, hdl⟩, hdv⟩, hpos⟩, hN0⟩ := hR
  exact run_sound h hI hdl hdv rfl rfl (fun x hx => by simpa using List.all_eq_true.mp hpos x hx) hodd h3 hN0

private def F_n06r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1)]
private def I_n06r0 : List (ℕ × ℕ) := [(0, 1), (3, 55932), (55934, 55935), (56385, 56386), (56388, 112317), (112319, 112320)]
private def V_n06r0 : PLift (RootOK F_n06r0 I_n06r0 = true) := ⟨by decide +kernel⟩
private def c_n06w0 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 181 251 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (251, 1)]
private def I_n06r1 : List (ℕ × ℕ) := [(0, 1), (3, 14152002), (14152004, 14152005), (14152635, 14152636), (14152638, 28304637), (28304639, 28304640)]
private def V_n06r1 : PLift (RootOK F_n06r1 I_n06r1 = true) := ⟨by decide +kernel⟩
private def c_n06w1 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 253 46803 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w2 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 46803 48715 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w3 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 48715 50671 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w4 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 50671 52639 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w5 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 52639 54605 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w6 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 54605 56611 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w7 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 56611 58573 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w8 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 58573 60591 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w9 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 60591 62603 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w10 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 62603 64603 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w11 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 64603 66609 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w12 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 66609 68621 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w13 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 68621 70657 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w14 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 70657 72653 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w15 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 72653 74665 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w16 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 74665 76713 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w17 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 76713 78745 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w18 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 78745 80775 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w19 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 80775 82781 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w20 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 82781 84837 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w21 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 84837 86857 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w22 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 86857 88885 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w23 : PLift ((go 2 F_n06r1 (pp F_n06r1) (ps F_n06r1) 88885 0 I_n06r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n0 : Ext F_n06r1 253 0 2 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_n06r1.down c_n06w1.down (by decide) (by decide)) (runD V_n06r1.down c_n06w2.down (by decide) (by decide))) (ext_split (runD V_n06r1.down c_n06w3.down (by decide) (by decide)) (ext_split (runD V_n06r1.down c_n06w4.down (by decide) (by decide)) (runD V_n06r1.down c_n06w5.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n06r1.down c_n06w6.down (by decide) (by decide)) (ext_split (runD V_n06r1.down c_n06w7.down (by decide) (by decide)) (runD V_n06r1.down c_n06w8.down (by decide) (by decide)))) (ext_split (runD V_n06r1.down c_n06w9.down (by decide) (by decide)) (ext_split (runD V_n06r1.down c_n06w10.down (by decide) (by decide)) (runD V_n06r1.down c_n06w11.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n06r1.down c_n06w12.down (by decide) (by decide)) (ext_split (runD V_n06r1.down c_n06w13.down (by decide) (by decide)) (runD V_n06r1.down c_n06w14.down (by decide) (by decide)))) (ext_split (runD V_n06r1.down c_n06w15.down (by decide) (by decide)) (ext_split (runD V_n06r1.down c_n06w16.down (by decide) (by decide)) (runD V_n06r1.down c_n06w17.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n06r1.down c_n06w18.down (by decide) (by decide)) (ext_split (runD V_n06r1.down c_n06w19.down (by decide) (by decide)) (runD V_n06r1.down c_n06w20.down (by decide) (by decide)))) (ext_split (runD V_n06r1.down c_n06w21.down (by decide) (by decide)) (ext_split (runD V_n06r1.down c_n06w22.down (by decide) (by decide)) (runD V_n06r1.down c_n06w23.down (by decide) (by decide)))))))

private def F_n06r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (251, 2)]
private def I_n06r2 : List (ℕ × ℕ) := [(0, 1), (3, 3552265572), (3552265574, 3552265575), (3552311385, 3552311386), (3552311388, 7104576957), (7104576959, 7104576960)]
private def V_n06r2 : PLift (RootOK F_n06r2 I_n06r2 = true) := ⟨by decide +kernel⟩
private def c_n06w24 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 253 157331 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w25 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 157331 159617 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w26 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 159617 161857 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w27 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 161857 164113 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w28 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 164113 166397 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w29 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 166397 168665 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w30 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 168665 170897 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w31 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 170897 172981 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w32 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 172981 175059 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w33 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 175059 177101 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w34 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 177101 179167 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w35 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 179167 181223 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w36 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 181223 183297 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w37 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 183297 185359 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w38 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 185359 187385 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w39 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 187385 189453 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w40 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 189453 191533 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w41 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 191533 193593 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w42 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 193593 195729 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w43 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 195729 197775 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w44 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 197775 199839 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w45 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 199839 201907 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w46 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 201907 203989 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w47 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 203989 206037 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w48 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 206037 208057 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w49 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 208057 210085 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w50 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 210085 212103 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w51 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 212103 214201 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w52 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 214201 216317 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w53 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 216317 218405 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w54 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 218405 220423 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w55 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 220423 222497 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w56 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 222497 224581 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w57 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 224581 226657 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w58 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 226657 228725 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w59 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 228725 230743 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w60 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 230743 232851 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w61 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 232851 234929 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w62 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 234929 237051 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w63 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 237051 239109 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w64 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 239109 241211 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w65 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 241211 243271 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w66 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 243271 245337 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w67 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 245337 247427 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w68 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 247427 249475 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w69 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 249475 251567 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w70 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 251567 253693 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w71 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 253693 255767 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w72 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 255767 257867 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w73 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 257867 259947 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w74 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 259947 262063 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w75 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 262063 264119 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w76 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 264119 266165 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w77 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 266165 268193 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w78 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 268193 270277 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w79 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 270277 272343 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w80 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 272343 274453 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w81 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 274453 276497 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w82 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 276497 278617 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w83 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 278617 280705 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w84 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 280705 282773 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w85 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 282773 284837 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w86 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 284837 286971 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w87 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 286971 289099 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w88 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 289099 291129 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w89 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 291129 293221 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w90 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 293221 295347 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w91 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 295347 297463 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w92 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 297463 299573 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w93 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 299573 301651 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w94 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 301651 303715 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w95 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 303715 305771 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w96 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 305771 307871 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w97 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 307871 309971 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w98 : PLift ((go 2 F_n06r2 (pp F_n06r2) (ps F_n06r2) 309971 0 I_n06r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n1 : Ext F_n06r2 253 0 2 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n06r2.down c_n06w24.down (by decide) (by decide)) (runD V_n06r2.down c_n06w25.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w26.down (by decide) (by decide)) (runD V_n06r2.down c_n06w27.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n06r2.down c_n06w28.down (by decide) (by decide)) (runD V_n06r2.down c_n06w29.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w30.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w31.down (by decide) (by decide)) (runD V_n06r2.down c_n06w32.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n06r2.down c_n06w33.down (by decide) (by decide)) (runD V_n06r2.down c_n06w34.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w35.down (by decide) (by decide)) (runD V_n06r2.down c_n06w36.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n06r2.down c_n06w37.down (by decide) (by decide)) (runD V_n06r2.down c_n06w38.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w39.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w40.down (by decide) (by decide)) (runD V_n06r2.down c_n06w41.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n06r2.down c_n06w42.down (by decide) (by decide)) (runD V_n06r2.down c_n06w43.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w44.down (by decide) (by decide)) (runD V_n06r2.down c_n06w45.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n06r2.down c_n06w46.down (by decide) (by decide)) (runD V_n06r2.down c_n06w47.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w48.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w49.down (by decide) (by decide)) (runD V_n06r2.down c_n06w50.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n06r2.down c_n06w51.down (by decide) (by decide)) (runD V_n06r2.down c_n06w52.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w53.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w54.down (by decide) (by decide)) (runD V_n06r2.down c_n06w55.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n06r2.down c_n06w56.down (by decide) (by decide)) (runD V_n06r2.down c_n06w57.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w58.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w59.down (by decide) (by decide)) (runD V_n06r2.down c_n06w60.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n06r2.down c_n06w61.down (by decide) (by decide)) (runD V_n06r2.down c_n06w62.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w63.down (by decide) (by decide)) (runD V_n06r2.down c_n06w64.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n06r2.down c_n06w65.down (by decide) (by decide)) (runD V_n06r2.down c_n06w66.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w67.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w68.down (by decide) (by decide)) (runD V_n06r2.down c_n06w69.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n06r2.down c_n06w70.down (by decide) (by decide)) (runD V_n06r2.down c_n06w71.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w72.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w73.down (by decide) (by decide)) (runD V_n06r2.down c_n06w74.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n06r2.down c_n06w75.down (by decide) (by decide)) (runD V_n06r2.down c_n06w76.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w77.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w78.down (by decide) (by decide)) (runD V_n06r2.down c_n06w79.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n06r2.down c_n06w80.down (by decide) (by decide)) (runD V_n06r2.down c_n06w81.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w82.down (by decide) (by decide)) (runD V_n06r2.down c_n06w83.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n06r2.down c_n06w84.down (by decide) (by decide)) (runD V_n06r2.down c_n06w85.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w86.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w87.down (by decide) (by decide)) (runD V_n06r2.down c_n06w88.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n06r2.down c_n06w89.down (by decide) (by decide)) (runD V_n06r2.down c_n06w90.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w91.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w92.down (by decide) (by decide)) (runD V_n06r2.down c_n06w93.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n06r2.down c_n06w94.down (by decide) (by decide)) (runD V_n06r2.down c_n06w95.down (by decide) (by decide))) (ext_split (runD V_n06r2.down c_n06w96.down (by decide) (by decide)) (ext_split (runD V_n06r2.down c_n06w97.down (by decide) (by decide)) (runD V_n06r2.down c_n06w98.down (by decide) (by decide)))))))))

private def F_n06r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (251, 3)]
private def I_n06r3 : List (ℕ × ℕ) := [(0, 1), (3, 891618771642), (891618771644, 891618771645), (891630157635, 891630157636), (891630157638, 1783248929277), (1783248929279, 1783248929280)]
private def V_n06r3 : PLift (RootOK F_n06r3 I_n06r3 = true) := ⟨by decide +kernel⟩
private def c_n06w99 : PLift ((go 2 F_n06r3 (pp F_n06r3) (ps F_n06r3) 253 0 I_n06r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n2 : Ext F_n06r3 253 0 2 :=
  (runD V_n06r3.down c_n06w99.down (by decide) (by decide))

private def F_n06r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (251, 4)]
private def I_n06r4 : List (ℕ × ℕ) := [(0, 1), (3, 223796311795212), (223796311795214, 223796311795215), (223799169566385, 223799169566386), (223799169566388, 447595481361597), (447595481361599, 447595481361600)]
private def V_n06r4 : PLift (RootOK F_n06r4 I_n06r4 = true) := ⟨by decide +kernel⟩
private def c_n06w100 : PLift ((go 2 F_n06r4 (pp F_n06r4) (ps F_n06r4) 253 0 I_n06r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n3 : Ext F_n06r4 253 0 2 :=
  (runD V_n06r4.down c_n06w100.down (by decide) (by decide))

private def c_n06w101 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 253 257 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (257, 1)]
private def I_n06r5 : List (ℕ × ℕ) := [(0, 1), (3, 14487612), (14487614, 14487615), (14490945, 14490946), (14490948, 28978557), (28978559, 28978560)]
private def V_n06r5 : PLift (RootOK F_n06r5 I_n06r5 = true) := ⟨by decide +kernel⟩
private def c_n06w102 : PLift ((go 2 F_n06r5 (pp F_n06r5) (ps F_n06r5) 259 10099 I_n06r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w103 : PLift ((go 2 F_n06r5 (pp F_n06r5) (ps F_n06r5) 10099 11567 I_n06r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w104 : PLift ((go 2 F_n06r5 (pp F_n06r5) (ps F_n06r5) 11567 13003 I_n06r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w105 : PLift ((go 2 F_n06r5 (pp F_n06r5) (ps F_n06r5) 13003 14479 I_n06r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w106 : PLift ((go 2 F_n06r5 (pp F_n06r5) (ps F_n06r5) 14479 15905 I_n06r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w107 : PLift ((go 2 F_n06r5 (pp F_n06r5) (ps F_n06r5) 15905 17401 I_n06r5 [[169, 151, 124, 72, 100, 22, 21, 13, 10, 1]]).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w108 : PLift ((go 2 F_n06r5 (pp F_n06r5) (ps F_n06r5) 17401 0 I_n06r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n4 : Ext F_n06r5 259 0 2 :=
  (ext_split (ext_split (runD V_n06r5.down c_n06w102.down (by decide) (by decide)) (ext_split (runD V_n06r5.down c_n06w103.down (by decide) (by decide)) (runD V_n06r5.down c_n06w104.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n06r5.down c_n06w105.down (by decide) (by decide)) (runD V_n06r5.down c_n06w106.down (by decide) (by decide))) (ext_split (runD V_n06r5.down c_n06w107.down (by decide) (by decide)) (runD V_n06r5.down c_n06w108.down (by decide) (by decide)))))

private def F_n06r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (257, 2)]
private def I_n06r6 : List (ℕ × ℕ) := [(0, 1), (3, 3723429372), (3723429374, 3723429375), (3724172865, 3724172866), (3724172868, 7447602237), (7447602239, 7447602240)]
private def V_n06r6 : PLift (RootOK F_n06r6 I_n06r6 = true) := ⟨by decide +kernel⟩
private def c_n06w109 : PLift ((go 2 F_n06r6 (pp F_n06r6) (ps F_n06r6) 259 11951 I_n06r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w110 : PLift ((go 2 F_n06r6 (pp F_n06r6) (ps F_n06r6) 11951 13833 I_n06r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w111 : PLift ((go 2 F_n06r6 (pp F_n06r6) (ps F_n06r6) 13833 15741 I_n06r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w112 : PLift ((go 2 F_n06r6 (pp F_n06r6) (ps F_n06r6) 15741 17683 I_n06r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w113 : PLift ((go 2 F_n06r6 (pp F_n06r6) (ps F_n06r6) 17683 19627 I_n06r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w114 : PLift ((go 2 F_n06r6 (pp F_n06r6) (ps F_n06r6) 19627 0 I_n06r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n5 : Ext F_n06r6 259 0 2 :=
  (ext_split (ext_split (runD V_n06r6.down c_n06w109.down (by decide) (by decide)) (ext_split (runD V_n06r6.down c_n06w110.down (by decide) (by decide)) (runD V_n06r6.down c_n06w111.down (by decide) (by decide)))) (ext_split (runD V_n06r6.down c_n06w112.down (by decide) (by decide)) (ext_split (runD V_n06r6.down c_n06w113.down (by decide) (by decide)) (runD V_n06r6.down c_n06w114.down (by decide) (by decide)))))

private def F_n06r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (257, 3)]
private def I_n06r7 : List (ℕ × ℕ) := [(0, 1), (3, 956921461692), (956921461694, 956921461695), (957112426305, 957112426306), (957112426308, 1914033887997), (1914033887999, 1914033888000)]
private def V_n06r7 : PLift (RootOK F_n06r7 I_n06r7 = true) := ⟨by decide +kernel⟩
private def c_n06w115 : PLift ((go 2 F_n06r7 (pp F_n06r7) (ps F_n06r7) 259 12071 I_n06r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w116 : PLift ((go 2 F_n06r7 (pp F_n06r7) (ps F_n06r7) 12071 13921 I_n06r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w117 : PLift ((go 2 F_n06r7 (pp F_n06r7) (ps F_n06r7) 13921 15817 I_n06r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w118 : PLift ((go 2 F_n06r7 (pp F_n06r7) (ps F_n06r7) 15817 17749 I_n06r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w119 : PLift ((go 2 F_n06r7 (pp F_n06r7) (ps F_n06r7) 17749 19683 I_n06r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w120 : PLift ((go 2 F_n06r7 (pp F_n06r7) (ps F_n06r7) 19683 0 I_n06r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n6 : Ext F_n06r7 259 0 2 :=
  (ext_split (ext_split (runD V_n06r7.down c_n06w115.down (by decide) (by decide)) (ext_split (runD V_n06r7.down c_n06w116.down (by decide) (by decide)) (runD V_n06r7.down c_n06w117.down (by decide) (by decide)))) (ext_split (runD V_n06r7.down c_n06w118.down (by decide) (by decide)) (ext_split (runD V_n06r7.down c_n06w119.down (by decide) (by decide)) (runD V_n06r7.down c_n06w120.down (by decide) (by decide)))))

private def F_n06r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (257, 4)]
private def I_n06r8 : List (ℕ × ℕ) := [(0, 1), (3, 245928815767932), (245928815767934, 245928815767935), (245977893560385, 245977893560386), (245977893560388, 491906709328317), (491906709328319, 491906709328320)]
private def V_n06r8 : PLift (RootOK F_n06r8 I_n06r8 = true) := ⟨by decide +kernel⟩
private def c_n06w121 : PLift ((go 2 F_n06r8 (pp F_n06r8) (ps F_n06r8) 259 0 I_n06r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n7 : Ext F_n06r8 259 0 2 :=
  (runD V_n06r8.down c_n06w121.down (by decide) (by decide))

private def c_n06w122 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 259 263 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (263, 1)]
private def I_n06r9 : List (ℕ × ℕ) := [(0, 1), (3, 14823222), (14823224, 14823225), (14829255, 14829256), (14829258, 29652477), (29652479, 29652480)]
private def V_n06r9 : PLift (RootOK F_n06r9 I_n06r9 = true) := ⟨by decide +kernel⟩
private def c_n06w123 : PLift ((go 2 F_n06r9 (pp F_n06r9) (ps F_n06r9) 265 6299 I_n06r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w124 : PLift ((go 2 F_n06r9 (pp F_n06r9) (ps F_n06r9) 6299 7699 I_n06r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w125 : PLift ((go 2 F_n06r9 (pp F_n06r9) (ps F_n06r9) 7699 9151 I_n06r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w126 : PLift ((go 2 F_n06r9 (pp F_n06r9) (ps F_n06r9) 9151 0 I_n06r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n8 : Ext F_n06r9 265 0 2 :=
  (ext_split (ext_split (runD V_n06r9.down c_n06w123.down (by decide) (by decide)) (runD V_n06r9.down c_n06w124.down (by decide) (by decide))) (ext_split (runD V_n06r9.down c_n06w125.down (by decide) (by decide)) (runD V_n06r9.down c_n06w126.down (by decide) (by decide))))

private def F_n06r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (263, 2)]
private def I_n06r10 : List (ℕ × ℕ) := [(0, 1), (3, 3898620492), (3898620494, 3898620495), (3900094065, 3900094066), (3900094068, 7798714557), (7798714559, 7798714560)]
private def V_n06r10 : PLift (RootOK F_n06r10 I_n06r10 = true) := ⟨by decide +kernel⟩
private def c_n06w127 : PLift ((go 2 F_n06r10 (pp F_n06r10) (ps F_n06r10) 265 6901 I_n06r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w128 : PLift ((go 2 F_n06r10 (pp F_n06r10) (ps F_n06r10) 6901 8777 I_n06r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w129 : PLift ((go 2 F_n06r10 (pp F_n06r10) (ps F_n06r10) 8777 0 I_n06r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n9 : Ext F_n06r10 265 0 2 :=
  (ext_split (runD V_n06r10.down c_n06w127.down (by decide) (by decide)) (ext_split (runD V_n06r10.down c_n06w128.down (by decide) (by decide)) (runD V_n06r10.down c_n06w129.down (by decide) (by decide))))

private def F_n06r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (263, 3)]
private def I_n06r11 : List (ℕ × ℕ) := [(0, 1), (3, 1025337302502), (1025337302504, 1025337302505), (1025724739095, 1025724739096), (1025724739098, 2051062041597), (2051062041599, 2051062041600)]
private def V_n06r11 : PLift (RootOK F_n06r11 I_n06r11 = true) := ⟨by decide +kernel⟩
private def c_n06w130 : PLift ((go 2 F_n06r11 (pp F_n06r11) (ps F_n06r11) 265 7159 I_n06r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w131 : PLift ((go 2 F_n06r11 (pp F_n06r11) (ps F_n06r11) 7159 9037 I_n06r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w132 : PLift ((go 2 F_n06r11 (pp F_n06r11) (ps F_n06r11) 9037 0 I_n06r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n10 : Ext F_n06r11 265 0 2 :=
  (ext_split (runD V_n06r11.down c_n06w130.down (by decide) (by decide)) (ext_split (runD V_n06r11.down c_n06w131.down (by decide) (by decide)) (runD V_n06r11.down c_n06w132.down (by decide) (by decide))))

private def F_n06r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (263, 4)]
private def I_n06r12 : List (ℕ × ℕ) := [(0, 1), (3, 269663710671132), (269663710671134, 269663710671135), (269765606381985, 269765606381986), (269765606381988, 539429317053117), (539429317053119, 539429317053120)]
private def V_n06r12 : PLift (RootOK F_n06r12 I_n06r12 = true) := ⟨by decide +kernel⟩
private def c_n06w133 : PLift ((go 2 F_n06r12 (pp F_n06r12) (ps F_n06r12) 265 0 I_n06r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n11 : Ext F_n06r12 265 0 2 :=
  (runD V_n06r12.down c_n06w133.down (by decide) (by decide))

private def c_n06w134 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 265 269 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (269, 1)]
private def I_n06r13 : List (ℕ × ℕ) := [(0, 1), (3, 15158832), (15158834, 15158835), (15167565, 15167566), (15167568, 30326397), (30326399, 30326400)]
private def V_n06r13 : PLift (RootOK F_n06r13 I_n06r13 = true) := ⟨by decide +kernel⟩
private def c_n06w135 : PLift ((go 2 F_n06r13 (pp F_n06r13) (ps F_n06r13) 271 4831 I_n06r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w136 : PLift ((go 2 F_n06r13 (pp F_n06r13) (ps F_n06r13) 4831 6221 I_n06r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w137 : PLift ((go 2 F_n06r13 (pp F_n06r13) (ps F_n06r13) 6221 0 I_n06r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n12 : Ext F_n06r13 271 0 2 :=
  (ext_split (runD V_n06r13.down c_n06w135.down (by decide) (by decide)) (ext_split (runD V_n06r13.down c_n06w136.down (by decide) (by decide)) (runD V_n06r13.down c_n06w137.down (by decide) (by decide))))

private def F_n06r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (269, 2)]
private def I_n06r14 : List (ℕ × ℕ) := [(0, 1), (3, 4077838932), (4077838934, 4077838935), (4080074985, 4080074986), (4080074988, 8157913917), (8157913919, 8157913920)]
private def V_n06r14 : PLift (RootOK F_n06r14 I_n06r14 = true) := ⟨by decide +kernel⟩
private def c_n06w138 : PLift ((go 2 F_n06r14 (pp F_n06r14) (ps F_n06r14) 271 5119 I_n06r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w139 : PLift ((go 2 F_n06r14 (pp F_n06r14) (ps F_n06r14) 5119 6719 I_n06r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w140 : PLift ((go 2 F_n06r14 (pp F_n06r14) (ps F_n06r14) 6719 0 I_n06r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n13 : Ext F_n06r14 271 0 2 :=
  (ext_split (runD V_n06r14.down c_n06w138.down (by decide) (by decide)) (ext_split (runD V_n06r14.down c_n06w139.down (by decide) (by decide)) (runD V_n06r14.down c_n06w140.down (by decide) (by decide))))

private def F_n06r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (269, 3)]
private def I_n06r15 : List (ℕ × ℕ) := [(0, 1), (3, 1096938785832), (1096938785834, 1096938785835), (1097540170965, 1097540170966), (1097540170968, 2194478956797), (2194478956799, 2194478956800)]
private def V_n06r15 : PLift (RootOK F_n06r15 I_n06r15 = true) := ⟨by decide +kernel⟩
private def c_n06w141 : PLift ((go 2 F_n06r15 (pp F_n06r15) (ps F_n06r15) 271 5471 I_n06r15 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w142 : PLift ((go 2 F_n06r15 (pp F_n06r15) (ps F_n06r15) 5471 0 I_n06r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n14 : Ext F_n06r15 271 0 2 :=
  (ext_split (runD V_n06r15.down c_n06w141.down (by decide) (by decide)) (runD V_n06r15.down c_n06w142.down (by decide) (by decide)))

private def F_n06r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (269, 4)]
private def I_n06r16 : List (ℕ × ℕ) := [(0, 1), (3, 295076533501932), (295076533501934, 295076533501935), (295238305989585, 295238305989586), (295238305989588, 590314839491517), (590314839491519, 590314839491520)]
private def V_n06r16 : PLift (RootOK F_n06r16 I_n06r16 = true) := ⟨by decide +kernel⟩
private def c_n06w143 : PLift ((go 2 F_n06r16 (pp F_n06r16) (ps F_n06r16) 271 0 I_n06r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n15 : Ext F_n06r16 271 0 2 :=
  (runD V_n06r16.down c_n06w143.down (by decide) (by decide))

private def F_n06r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (271, 1)]
private def I_n06r17 : List (ℕ × ℕ) := [(0, 1), (3, 15270702), (15270704, 15270705), (15280335, 15280336), (15280338, 30551037), (30551039, 30551040)]
private def V_n06r17 : PLift (RootOK F_n06r17 I_n06r17 = true) := ⟨by decide +kernel⟩
private def c_n06w144 : PLift ((go 2 F_n06r17 (pp F_n06r17) (ps F_n06r17) 273 4519 I_n06r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w145 : PLift ((go 2 F_n06r17 (pp F_n06r17) (ps F_n06r17) 4519 5867 I_n06r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w146 : PLift ((go 2 F_n06r17 (pp F_n06r17) (ps F_n06r17) 5867 0 I_n06r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n16 : Ext F_n06r17 273 0 2 :=
  (ext_split (runD V_n06r17.down c_n06w144.down (by decide) (by decide)) (ext_split (runD V_n06r17.down c_n06w145.down (by decide) (by decide)) (runD V_n06r17.down c_n06w146.down (by decide) (by decide))))

private def F_n06r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (271, 2)]
private def I_n06r18 : List (ℕ × ℕ) := [(0, 1), (3, 4138473372), (4138473374, 4138473375), (4140970785, 4140970786), (4140970788, 8279444157), (8279444159, 8279444160)]
private def V_n06r18 : PLift (RootOK F_n06r18 I_n06r18 = true) := ⟨by decide +kernel⟩
private def c_n06w147 : PLift ((go 2 F_n06r18 (pp F_n06r18) (ps F_n06r18) 273 4799 I_n06r18 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w148 : PLift ((go 2 F_n06r18 (pp F_n06r18) (ps F_n06r18) 4799 6329 I_n06r18 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w149 : PLift ((go 2 F_n06r18 (pp F_n06r18) (ps F_n06r18) 6329 0 I_n06r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n17 : Ext F_n06r18 273 0 2 :=
  (ext_split (runD V_n06r18.down c_n06w147.down (by decide) (by decide)) (ext_split (runD V_n06r18.down c_n06w148.down (by decide) (by decide)) (runD V_n06r18.down c_n06w149.down (by decide) (by decide))))

private def F_n06r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (271, 3)]
private def I_n06r19 : List (ℕ × ℕ) := [(0, 1), (3, 1121526396942), (1121526396944, 1121526396945), (1122203082735, 1122203082736), (1122203082738, 2243729479677), (2243729479679, 2243729479680)]
private def V_n06r19 : PLift (RootOK F_n06r19 I_n06r19 = true) := ⟨by decide +kernel⟩
private def c_n06w150 : PLift ((go 2 F_n06r19 (pp F_n06r19) (ps F_n06r19) 273 5127 I_n06r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w151 : PLift ((go 2 F_n06r19 (pp F_n06r19) (ps F_n06r19) 5127 0 I_n06r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n18 : Ext F_n06r19 273 0 2 :=
  (ext_split (runD V_n06r19.down c_n06w150.down (by decide) (by decide)) (runD V_n06r19.down c_n06w151.down (by decide) (by decide)))

private def F_n06r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (271, 4)]
private def I_n06r20 : List (ℕ × ℕ) := [(0, 1), (3, 303933653684412), (303933653684414, 303933653684415), (304117035421185, 304117035421186), (304117035421188, 608050689105597), (608050689105599, 608050689105600)]
private def V_n06r20 : PLift (RootOK F_n06r20 I_n06r20 = true) := ⟨by decide +kernel⟩
private def c_n06w152 : PLift ((go 2 F_n06r20 (pp F_n06r20) (ps F_n06r20) 273 0 I_n06r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n19 : Ext F_n06r20 273 0 2 :=
  (runD V_n06r20.down c_n06w152.down (by decide) (by decide))

private def c_n06w153 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 273 277 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (277, 1)]
private def I_n06r21 : List (ℕ × ℕ) := [(0, 1), (3, 15606312), (15606314, 15606315), (15618645, 15618646), (15618648, 31224957), (31224959, 31224960)]
private def V_n06r21 : PLift (RootOK F_n06r21 I_n06r21 = true) := ⟨by decide +kernel⟩
private def c_n06w154 : PLift ((go 2 F_n06r21 (pp F_n06r21) (ps F_n06r21) 279 3817 I_n06r21 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w155 : PLift ((go 2 F_n06r21 (pp F_n06r21) (ps F_n06r21) 3817 0 I_n06r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n20 : Ext F_n06r21 279 0 2 :=
  (ext_split (runD V_n06r21.down c_n06w154.down (by decide) (by decide)) (runD V_n06r21.down c_n06w155.down (by decide) (by decide)))

private def F_n06r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (277, 2)]
private def I_n06r22 : List (ℕ × ℕ) := [(0, 1), (3, 4323061572), (4323061574, 4323061575), (4326364665, 4326364666), (4326364668, 8649426237), (8649426239, 8649426240)]
private def V_n06r22 : PLift (RootOK F_n06r22 I_n06r22 = true) := ⟨by decide +kernel⟩
private def c_n06w156 : PLift ((go 2 F_n06r22 (pp F_n06r22) (ps F_n06r22) 279 3989 I_n06r22 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w157 : PLift ((go 2 F_n06r22 (pp F_n06r22) (ps F_n06r22) 3989 0 I_n06r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n21 : Ext F_n06r22 279 0 2 :=
  (ext_split (runD V_n06r22.down c_n06w156.down (by decide) (by decide)) (runD V_n06r22.down c_n06w157.down (by decide) (by decide)))

private def F_n06r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (277, 3)]
private def I_n06r23 : List (ℕ × ℕ) := [(0, 1), (3, 1197488168592), (1197488168594, 1197488168595), (1198403012205, 1198403012206), (1198403012208, 2395891180797), (2395891180799, 2395891180800)]
private def V_n06r23 : PLift (RootOK F_n06r23 I_n06r23 = true) := ⟨by decide +kernel⟩
private def c_n06w158 : PLift ((go 2 F_n06r23 (pp F_n06r23) (ps F_n06r23) 279 4397 I_n06r23 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w159 : PLift ((go 2 F_n06r23 (pp F_n06r23) (ps F_n06r23) 4397 0 I_n06r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n22 : Ext F_n06r23 279 0 2 :=
  (ext_split (runD V_n06r23.down c_n06w158.down (by decide) (by decide)) (runD V_n06r23.down c_n06w159.down (by decide) (by decide)))

private def F_n06r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (277, 4)]
private def I_n06r24 : List (ℕ × ℕ) := [(0, 1), (3, 331704222813132), (331704222813134, 331704222813135), (331957634380785, 331957634380786), (331957634380788, 663661857193917), (663661857193919, 663661857193920)]
private def V_n06r24 : PLift (RootOK F_n06r24 I_n06r24 = true) := ⟨by decide +kernel⟩
private def c_n06w160 : PLift ((go 2 F_n06r24 (pp F_n06r24) (ps F_n06r24) 279 0 I_n06r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n23 : Ext F_n06r24 279 0 2 :=
  (runD V_n06r24.down c_n06w160.down (by decide) (by decide))

private def c_n06w161 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 279 281 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (281, 1)]
private def I_n06r25 : List (ℕ × ℕ) := [(0, 1), (3, 15830052), (15830054, 15830055), (15844185, 15844186), (15844188, 31674237), (31674239, 31674240)]
private def V_n06r25 : PLift (RootOK F_n06r25 I_n06r25 = true) := ⟨by decide +kernel⟩
private def c_n06w162 : PLift ((go 2 F_n06r25 (pp F_n06r25) (ps F_n06r25) 283 3459 I_n06r25 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w163 : PLift ((go 2 F_n06r25 (pp F_n06r25) (ps F_n06r25) 3459 0 I_n06r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n24 : Ext F_n06r25 283 0 2 :=
  (ext_split (runD V_n06r25.down c_n06w162.down (by decide) (by decide)) (runD V_n06r25.down c_n06w163.down (by decide) (by decide)))

private def F_n06r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (281, 2)]
private def I_n06r26 : List (ℕ × ℕ) := [(0, 1), (3, 4448357772), (4448357774, 4448357775), (4452215985, 4452215986), (4452215988, 8900573757), (8900573759, 8900573760)]
private def V_n06r26 : PLift (RootOK F_n06r26 I_n06r26 = true) := ⟨by decide +kernel⟩
private def c_n06w164 : PLift ((go 2 F_n06r26 (pp F_n06r26) (ps F_n06r26) 283 3643 I_n06r26 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w165 : PLift ((go 2 F_n06r26 (pp F_n06r26) (ps F_n06r26) 3643 0 I_n06r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n25 : Ext F_n06r26 283 0 2 :=
  (ext_split (runD V_n06r26.down c_n06w164.down (by decide) (by decide)) (runD V_n06r26.down c_n06w165.down (by decide) (by decide)))

private def F_n06r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (281, 3)]
private def I_n06r27 : List (ℕ × ℕ) := [(0, 1), (3, 1249988647092), (1249988647094, 1249988647095), (1251072691785, 1251072691786), (1251072691788, 2501061338877), (2501061338879, 2501061338880)]
private def V_n06r27 : PLift (RootOK F_n06r27 I_n06r27 = true) := ⟨by decide +kernel⟩
private def c_n06w166 : PLift ((go 2 F_n06r27 (pp F_n06r27) (ps F_n06r27) 283 4101 I_n06r27 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w167 : PLift ((go 2 F_n06r27 (pp F_n06r27) (ps F_n06r27) 4101 0 I_n06r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n26 : Ext F_n06r27 283 0 2 :=
  (ext_split (runD V_n06r27.down c_n06w166.down (by decide) (by decide)) (runD V_n06r27.down c_n06w167.down (by decide) (by decide)))

private def F_n06r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (281, 4)]
private def I_n06r28 : List (ℕ × ℕ) := [(0, 1), (3, 351246809946012), (351246809946014, 351246809946015), (351551426391585, 351551426391586), (351551426391588, 702798236337597), (702798236337599, 702798236337600)]
private def V_n06r28 : PLift (RootOK F_n06r28 I_n06r28 = true) := ⟨by decide +kernel⟩
private def c_n06w168 : PLift ((go 2 F_n06r28 (pp F_n06r28) (ps F_n06r28) 283 0 I_n06r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n27 : Ext F_n06r28 283 0 2 :=
  (runD V_n06r28.down c_n06w168.down (by decide) (by decide))

private def F_n06r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (283, 1)]
private def I_n06r29 : List (ℕ × ℕ) := [(0, 1), (3, 15941922), (15941924, 15941925), (15956955, 15956956), (15956958, 31898877), (31898879, 31898880)]
private def V_n06r29 : PLift (RootOK F_n06r29 I_n06r29 = true) := ⟨by decide +kernel⟩
private def c_n06w169 : PLift ((go 2 F_n06r29 (pp F_n06r29) (ps F_n06r29) 285 3349 I_n06r29 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w170 : PLift ((go 2 F_n06r29 (pp F_n06r29) (ps F_n06r29) 3349 0 I_n06r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n28 : Ext F_n06r29 285 0 2 :=
  (ext_split (runD V_n06r29.down c_n06w169.down (by decide) (by decide)) (runD V_n06r29.down c_n06w170.down (by decide) (by decide)))

private def F_n06r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (283, 2)]
private def I_n06r30 : List (ℕ × ℕ) := [(0, 1), (3, 4511677092), (4511677094, 4511677095), (4515818265, 4515818266), (4515818268, 9027495357), (9027495359, 9027495360)]
private def V_n06r30 : PLift (RootOK F_n06r30 I_n06r30 = true) := ⟨by decide +kernel⟩
private def c_n06w171 : PLift ((go 2 F_n06r30 (pp F_n06r30) (ps F_n06r30) 285 3533 I_n06r30 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w172 : PLift ((go 2 F_n06r30 (pp F_n06r30) (ps F_n06r30) 3533 0 I_n06r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n29 : Ext F_n06r30 285 0 2 :=
  (ext_split (runD V_n06r30.down c_n06w171.down (by decide) (by decide)) (runD V_n06r30.down c_n06w172.down (by decide) (by decide)))

private def F_n06r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (283, 3)]
private def I_n06r31 : List (ℕ × ℕ) := [(0, 1), (3, 1276804730202), (1276804730204, 1276804730205), (1277976568995, 1277976568996), (1277976568998, 2554781299197), (2554781299199, 2554781299200)]
private def V_n06r31 : PLift (RootOK F_n06r31 I_n06r31 = true) := ⟨by decide +kernel⟩
private def c_n06w173 : PLift ((go 2 F_n06r31 (pp F_n06r31) (ps F_n06r31) 285 3937 I_n06r31 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w174 : PLift ((go 2 F_n06r31 (pp F_n06r31) (ps F_n06r31) 3937 0 I_n06r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n30 : Ext F_n06r31 285 0 2 :=
  (ext_split (runD V_n06r31.down c_n06w173.down (by decide) (by decide)) (runD V_n06r31.down c_n06w174.down (by decide) (by decide)))

private def F_n06r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (283, 4)]
private def I_n06r32 : List (ℕ × ℕ) := [(0, 1), (3, 361335738760332), (361335738760334, 361335738760335), (361667369025585, 361667369025586), (361667369025588, 723003107785917), (723003107785919, 723003107785920)]
private def V_n06r32 : PLift (RootOK F_n06r32 I_n06r32 = true) := ⟨by decide +kernel⟩
private def c_n06w175 : PLift ((go 2 F_n06r32 (pp F_n06r32) (ps F_n06r32) 285 0 I_n06r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n31 : Ext F_n06r32 285 0 2 :=
  (runD V_n06r32.down c_n06w175.down (by decide) (by decide))

private def c_n06w176 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 285 293 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (293, 1)]
private def I_n06r33 : List (ℕ × ℕ) := [(0, 1), (3, 16501272), (16501274, 16501275), (16520805, 16520806), (16520808, 33022077), (33022079, 33022080)]
private def V_n06r33 : PLift (RootOK F_n06r33 I_n06r33 = true) := ⟨by decide +kernel⟩
private def c_n06w177 : PLift ((go 2 F_n06r33 (pp F_n06r33) (ps F_n06r33) 295 2819 I_n06r33 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w178 : PLift ((go 2 F_n06r33 (pp F_n06r33) (ps F_n06r33) 2819 0 I_n06r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n32 : Ext F_n06r33 295 0 2 :=
  (ext_split (runD V_n06r33.down c_n06w177.down (by decide) (by decide)) (runD V_n06r33.down c_n06w178.down (by decide) (by decide)))

private def F_n06r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (293, 2)]
private def I_n06r34 : List (ℕ × ℕ) := [(0, 1), (3, 4834985892), (4834985894, 4834985895), (4840595865, 4840595866), (4840595868, 9675581757), (9675581759, 9675581760)]
private def V_n06r34 : PLift (RootOK F_n06r34 I_n06r34 = true) := ⟨by decide +kernel⟩
private def c_n06w179 : PLift ((go 2 F_n06r34 (pp F_n06r34) (ps F_n06r34) 295 3037 I_n06r34 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w180 : PLift ((go 2 F_n06r34 (pp F_n06r34) (ps F_n06r34) 3037 0 I_n06r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n33 : Ext F_n06r34 295 0 2 :=
  (ext_split (runD V_n06r34.down c_n06w179.down (by decide) (by decide)) (runD V_n06r34.down c_n06w180.down (by decide) (by decide)))

private def F_n06r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (293, 3)]
private def I_n06r35 : List (ℕ × ℕ) := [(0, 1), (3, 1416650979552), (1416650979554, 1416650979555), (1418294588445, 1418294588446), (1418294588448, 2834945567997), (2834945567999, 2834945568000)]
private def V_n06r35 : PLift (RootOK F_n06r35 I_n06r35 = true) := ⟨by decide +kernel⟩
private def c_n06w181 : PLift ((go 2 F_n06r35 (pp F_n06r35) (ps F_n06r35) 295 0 I_n06r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n34 : Ext F_n06r35 295 0 2 :=
  (runD V_n06r35.down c_n06w181.down (by decide) (by decide))

private def F_n06r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (293, 4)]
private def I_n06r36 : List (ℕ × ℕ) := [(0, 1), (3, 415078737121932), (415078737121934, 415078737121935), (415560314414385, 415560314414386), (415560314414388, 830639051536317), (830639051536319, 830639051536320)]
private def V_n06r36 : PLift (RootOK F_n06r36 I_n06r36 = true) := ⟨by decide +kernel⟩
private def c_n06w182 : PLift ((go 2 F_n06r36 (pp F_n06r36) (ps F_n06r36) 295 0 I_n06r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n35 : Ext F_n06r36 295 0 2 :=
  (runD V_n06r36.down c_n06w182.down (by decide) (by decide))

private def c_n06w183 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 295 307 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (307, 1)]
private def I_n06r37 : List (ℕ × ℕ) := [(0, 1), (3, 17284362), (17284364, 17284365), (17310195, 17310196), (17310198, 34594557), (34594559, 34594560)]
private def V_n06r37 : PLift (RootOK F_n06r37 I_n06r37 = true) := ⟨by decide +kernel⟩
private def c_n06w184 : PLift ((go 2 F_n06r37 (pp F_n06r37) (ps F_n06r37) 309 2377 I_n06r37 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w185 : PLift ((go 2 F_n06r37 (pp F_n06r37) (ps F_n06r37) 2377 0 I_n06r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n36 : Ext F_n06r37 309 0 2 :=
  (ext_split (runD V_n06r37.down c_n06w184.down (by decide) (by decide)) (runD V_n06r37.down c_n06w185.down (by decide) (by decide)))

private def F_n06r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (307, 2)]
private def I_n06r38 : List (ℕ × ℕ) := [(0, 1), (3, 5306412372), (5306412374, 5306412375), (5314229865, 5314229866), (5314229868, 10620642237), (10620642239, 10620642240)]
private def V_n06r38 : PLift (RootOK F_n06r38 I_n06r38 = true) := ⟨by decide +kernel⟩
private def c_n06w186 : PLift ((go 2 F_n06r38 (pp F_n06r38) (ps F_n06r38) 309 2659 I_n06r38 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w187 : PLift ((go 2 F_n06r38 (pp F_n06r38) (ps F_n06r38) 2659 0 I_n06r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n37 : Ext F_n06r38 309 0 2 :=
  (ext_split (runD V_n06r38.down c_n06w186.down (by decide) (by decide)) (runD V_n06r38.down c_n06w187.down (by decide) (by decide)))

private def F_n06r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (307, 3)]
private def I_n06r39 : List (ℕ × ℕ) := [(0, 1), (3, 1629068711442), (1629068711444, 1629068711445), (1631468568555, 1631468568556), (1631468568558, 3260537279997), (3260537279999, 3260537280000)]
private def V_n06r39 : PLift (RootOK F_n06r39 I_n06r39 = true) := ⟨by decide +kernel⟩
private def c_n06w188 : PLift ((go 2 F_n06r39 (pp F_n06r39) (ps F_n06r39) 309 0 I_n06r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n38 : Ext F_n06r39 309 0 2 :=
  (runD V_n06r39.down c_n06w188.down (by decide) (by decide))

private def F_n06r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (307, 4)]
private def I_n06r40 : List (ℕ × ℕ) := [(0, 1), (3, 500124094525932), (500124094525934, 500124094525935), (500860850546385, 500860850546386), (500860850546388, 1000984945072317), (1000984945072319, 1000984945072320)]
private def V_n06r40 : PLift (RootOK F_n06r40 I_n06r40 = true) := ⟨by decide +kernel⟩
private def c_n06w189 : PLift ((go 2 F_n06r40 (pp F_n06r40) (ps F_n06r40) 309 0 I_n06r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n39 : Ext F_n06r40 309 0 2 :=
  (runD V_n06r40.down c_n06w189.down (by decide) (by decide))

private def c_n06w190 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 309 311 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (311, 1)]
private def I_n06r41 : List (ℕ × ℕ) := [(0, 1), (3, 17508102), (17508104, 17508105), (17535735, 17535736), (17535738, 35043837), (35043839, 35043840)]
private def V_n06r41 : PLift (RootOK F_n06r41 I_n06r41 = true) := ⟨by decide +kernel⟩
private def c_n06w191 : PLift ((go 2 F_n06r41 (pp F_n06r41) (ps F_n06r41) 313 2269 I_n06r41 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w192 : PLift ((go 2 F_n06r41 (pp F_n06r41) (ps F_n06r41) 2269 0 I_n06r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n40 : Ext F_n06r41 313 0 2 :=
  (ext_split (runD V_n06r41.down c_n06w191.down (by decide) (by decide)) (runD V_n06r41.down c_n06w192.down (by decide) (by decide)))

private def F_n06r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (311, 2)]
private def I_n06r42 : List (ℕ × ℕ) := [(0, 1), (3, 5445132972), (5445132974, 5445132975), (5453613585, 5453613586), (5453613588, 10898746557), (10898746559, 10898746560)]
private def V_n06r42 : PLift (RootOK F_n06r42 I_n06r42 = true) := ⟨by decide +kernel⟩
private def c_n06w193 : PLift ((go 2 F_n06r42 (pp F_n06r42) (ps F_n06r42) 313 0 I_n06r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n41 : Ext F_n06r42 313 0 2 :=
  (runD V_n06r42.down c_n06w193.down (by decide) (by decide))

private def F_n06r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (311, 3)]
private def I_n06r43 : List (ℕ × ℕ) := [(0, 1), (3, 1693436467542), (1693436467544, 1693436467545), (1696073824935, 1696073824936), (1696073824938, 3389510292477), (3389510292479, 3389510292480)]
private def V_n06r43 : PLift (RootOK F_n06r43 I_n06r43 = true) := ⟨by decide +kernel⟩
private def c_n06w194 : PLift ((go 2 F_n06r43 (pp F_n06r43) (ps F_n06r43) 313 0 I_n06r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n42 : Ext F_n06r43 313 0 2 :=
  (runD V_n06r43.down c_n06w194.down (by decide) (by decide))

private def F_n06r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (311, 4)]
private def I_n06r44 : List (ℕ × ℕ) := [(0, 1), (3, 526658741518812), (526658741518814, 526658741518815), (527478959554785, 527478959554786), (527478959554788, 1054137701073597), (1054137701073599, 1054137701073600)]
private def V_n06r44 : PLift (RootOK F_n06r44 I_n06r44 = true) := ⟨by decide +kernel⟩
private def c_n06w195 : PLift ((go 2 F_n06r44 (pp F_n06r44) (ps F_n06r44) 313 0 I_n06r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n43 : Ext F_n06r44 313 0 2 :=
  (runD V_n06r44.down c_n06w195.down (by decide) (by decide))

private def F_n06r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (313, 1)]
private def I_n06r45 : List (ℕ × ℕ) := [(0, 1), (3, 17619972), (17619974, 17619975), (17648505, 17648506), (17648508, 35268477), (35268479, 35268480)]
private def V_n06r45 : PLift (RootOK F_n06r45 I_n06r45 = true) := ⟨by decide +kernel⟩
private def c_n06w196 : PLift ((go 2 F_n06r45 (pp F_n06r45) (ps F_n06r45) 315 2301 I_n06r45 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w197 : PLift ((go 2 F_n06r45 (pp F_n06r45) (ps F_n06r45) 2301 0 I_n06r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n44 : Ext F_n06r45 315 0 2 :=
  (ext_split (runD V_n06r45.down c_n06w196.down (by decide) (by decide)) (runD V_n06r45.down c_n06w197.down (by decide) (by decide)))

private def F_n06r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (313, 2)]
private def I_n06r46 : List (ℕ × ℕ) := [(0, 1), (3, 5515164492), (5515164494, 5515164495), (5523982065, 5523982066), (5523982068, 11039146557), (11039146559, 11039146560)]
private def V_n06r46 : PLift (RootOK F_n06r46 I_n06r46 = true) := ⟨by decide +kernel⟩
private def c_n06w198 : PLift ((go 2 F_n06r46 (pp F_n06r46) (ps F_n06r46) 315 0 I_n06r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n45 : Ext F_n06r46 315 0 2 :=
  (runD V_n06r46.down c_n06w198.down (by decide) (by decide))

private def F_n06r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (313, 3)]
private def I_n06r47 : List (ℕ × ℕ) := [(0, 1), (3, 1726246599252), (1726246599254, 1726246599255), (1729006386345, 1729006386346), (1729006386348, 3455252985597), (3455252985599, 3455252985600)]
private def V_n06r47 : PLift (RootOK F_n06r47 I_n06r47 = true) := ⟨by decide +kernel⟩
private def c_n06w199 : PLift ((go 2 F_n06r47 (pp F_n06r47) (ps F_n06r47) 315 0 I_n06r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n46 : Ext F_n06r47 315 0 2 :=
  (runD V_n06r47.down c_n06w199.down (by decide) (by decide))

private def F_n06r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (313, 4)]
private def I_n06r48 : List (ℕ × ℕ) := [(0, 1), (3, 540315185679132), (540315185679134, 540315185679135), (541178998925985, 541178998925986), (541178998925988, 1081494184605117), (1081494184605119, 1081494184605120)]
private def V_n06r48 : PLift (RootOK F_n06r48 I_n06r48 = true) := ⟨by decide +kernel⟩
private def c_n06w200 : PLift ((go 2 F_n06r48 (pp F_n06r48) (ps F_n06r48) 315 0 I_n06r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n47 : Ext F_n06r48 315 0 2 :=
  (runD V_n06r48.down c_n06w200.down (by decide) (by decide))

private def c_n06w201 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 315 317 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (317, 1)]
private def I_n06r49 : List (ℕ × ℕ) := [(0, 1), (3, 17843712), (17843714, 17843715), (17874045, 17874046), (17874048, 35717757), (35717759, 35717760)]
private def V_n06r49 : PLift (RootOK F_n06r49 I_n06r49 = true) := ⟨by decide +kernel⟩
private def c_n06w202 : PLift ((go 2 F_n06r49 (pp F_n06r49) (ps F_n06r49) 319 2237 I_n06r49 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w203 : PLift ((go 2 F_n06r49 (pp F_n06r49) (ps F_n06r49) 2237 0 I_n06r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n48 : Ext F_n06r49 319 0 2 :=
  (ext_split (runD V_n06r49.down c_n06w202.down (by decide) (by decide)) (runD V_n06r49.down c_n06w203.down (by decide) (by decide)))

private def F_n06r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (317, 2)]
private def I_n06r50 : List (ℕ × ℕ) := [(0, 1), (3, 5656569972), (5656569974, 5656569975), (5666072265, 5666072266), (5666072268, 11322642237), (11322642239, 11322642240)]
private def V_n06r50 : PLift (RootOK F_n06r50 I_n06r50 = true) := ⟨by decide +kernel⟩
private def c_n06w204 : PLift ((go 2 F_n06r50 (pp F_n06r50) (ps F_n06r50) 319 0 I_n06r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n49 : Ext F_n06r50 319 0 2 :=
  (runD V_n06r50.down c_n06w204.down (by decide) (by decide))

private def F_n06r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (317, 3)]
private def I_n06r51 : List (ℕ × ℕ) := [(0, 1), (3, 1793132794392), (1793132794394, 1793132794395), (1796144908005, 1796144908006), (1796144908008, 3589277702397), (3589277702399, 3589277702400)]
private def V_n06r51 : PLift (RootOK F_n06r51 I_n06r51 = true) := ⟨by decide +kernel⟩
private def c_n06w205 : PLift ((go 2 F_n06r51 (pp F_n06r51) (ps F_n06r51) 319 0 I_n06r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n50 : Ext F_n06r51 319 0 2 :=
  (runD V_n06r51.down c_n06w205.down (by decide) (by decide))

private def F_n06r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (317, 4)]
private def I_n06r52 : List (ℕ × ℕ) := [(0, 1), (3, 568423095935532), (568423095935534, 568423095935535), (569377935837585, 569377935837586), (569377935837588, 1137801031773117), (1137801031773119, 1137801031773120)]
private def V_n06r52 : PLift (RootOK F_n06r52 I_n06r52 = true) := ⟨by decide +kernel⟩
private def c_n06w206 : PLift ((go 2 F_n06r52 (pp F_n06r52) (ps F_n06r52) 319 0 I_n06r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n51 : Ext F_n06r52 319 0 2 :=
  (runD V_n06r52.down c_n06w206.down (by decide) (by decide))

private def c_n06w207 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 319 331 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (331, 1)]
private def I_n06r53 : List (ℕ × ℕ) := [(0, 1), (3, 18626802), (18626804, 18626805), (18663435, 18663436), (18663438, 37290237), (37290239, 37290240)]
private def V_n06r53 : PLift (RootOK F_n06r53 I_n06r53 = true) := ⟨by decide +kernel⟩
private def c_n06w208 : PLift ((go 2 F_n06r53 (pp F_n06r53) (ps F_n06r53) 333 2031 I_n06r53 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w209 : PLift ((go 2 F_n06r53 (pp F_n06r53) (ps F_n06r53) 2031 0 I_n06r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n52 : Ext F_n06r53 333 0 2 :=
  (ext_split (runD V_n06r53.down c_n06w208.down (by decide) (by decide)) (runD V_n06r53.down c_n06w209.down (by decide) (by decide)))

private def F_n06r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (331, 2)]
private def I_n06r54 : List (ℕ × ℕ) := [(0, 1), (3, 6165584772), (6165584774, 6165584775), (6177596985, 6177596986), (6177596988, 12343181757), (12343181759, 12343181760)]
private def V_n06r54 : PLift (RootOK F_n06r54 I_n06r54 = true) := ⟨by decide +kernel⟩
private def c_n06w210 : PLift ((go 2 F_n06r54 (pp F_n06r54) (ps F_n06r54) 333 0 I_n06r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n53 : Ext F_n06r54 333 0 2 :=
  (runD V_n06r54.down c_n06w210.down (by decide) (by decide))

private def F_n06r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (331, 3)]
private def I_n06r55 : List (ℕ × ℕ) := [(0, 1), (3, 2040808672842), (2040808672844, 2040808672845), (2044784602035, 2044784602036), (2044784602038, 4085593274877), (4085593274879, 4085593274880)]
private def V_n06r55 : PLift (RootOK F_n06r55 I_n06r55 = true) := ⟨by decide +kernel⟩
private def c_n06w211 : PLift ((go 2 F_n06r55 (pp F_n06r55) (ps F_n06r55) 333 0 I_n06r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n54 : Ext F_n06r55 333 0 2 :=
  (runD V_n06r55.down c_n06w211.down (by decide) (by decide))

private def F_n06r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (331, 4)]
private def I_n06r56 : List (ℕ × ℕ) := [(0, 1), (3, 675507670824012), (675507670824014, 675507670824015), (676823703273585, 676823703273586), (676823703273588, 1352331374097597), (1352331374097599, 1352331374097600)]
private def V_n06r56 : PLift (RootOK F_n06r56 I_n06r56 = true) := ⟨by decide +kernel⟩
private def c_n06w212 : PLift ((go 2 F_n06r56 (pp F_n06r56) (ps F_n06r56) 333 0 I_n06r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n55 : Ext F_n06r56 333 0 2 :=
  (runD V_n06r56.down c_n06w212.down (by decide) (by decide))

private def c_n06w213 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 333 337 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (337, 1)]
private def I_n06r57 : List (ℕ × ℕ) := [(0, 1), (3, 18962412), (18962414, 18962415), (19001745, 19001746), (19001748, 37964157), (37964159, 37964160)]
private def V_n06r57 : PLift (RootOK F_n06r57 I_n06r57 = true) := ⟨by decide +kernel⟩
private def c_n06w214 : PLift ((go 2 F_n06r57 (pp F_n06r57) (ps F_n06r57) 339 0 I_n06r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n56 : Ext F_n06r57 339 0 2 :=
  (runD V_n06r57.down c_n06w214.down (by decide) (by decide))

private def F_n06r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (337, 2)]
private def I_n06r58 : List (ℕ × ℕ) := [(0, 1), (3, 6390446172), (6390446174, 6390446175), (6403588065, 6403588066), (6403588068, 12794034237), (12794034239, 12794034240)]
private def V_n06r58 : PLift (RootOK F_n06r58 I_n06r58 = true) := ⟨by decide +kernel⟩
private def c_n06w215 : PLift ((go 2 F_n06r58 (pp F_n06r58) (ps F_n06r58) 339 0 I_n06r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n57 : Ext F_n06r58 339 0 2 :=
  (runD V_n06r58.down c_n06w215.down (by decide) (by decide))

private def F_n06r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (337, 3)]
private def I_n06r59 : List (ℕ × ℕ) := [(0, 1), (3, 2153580473292), (2153580473294, 2153580473295), (2158009177905, 2158009177906), (2158009177908, 4311589651197), (4311589651199, 4311589651200)]
private def V_n06r59 : PLift (RootOK F_n06r59 I_n06r59 = true) := ⟨by decide +kernel⟩
private def c_n06w216 : PLift ((go 2 F_n06r59 (pp F_n06r59) (ps F_n06r59) 339 0 I_n06r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n58 : Ext F_n06r59 339 0 2 :=
  (runD V_n06r59.down c_n06w216.down (by decide) (by decide))

private def F_n06r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (337, 4)]
private def I_n06r60 : List (ℕ × ℕ) := [(0, 1), (3, 725756619612732), (725756619612734, 725756619612735), (727249092953985, 727249092953986), (727249092953988, 1453005712566717), (1453005712566719, 1453005712566720)]
private def V_n06r60 : PLift (RootOK F_n06r60 I_n06r60 = true) := ⟨by decide +kernel⟩
private def c_n06w217 : PLift ((go 2 F_n06r60 (pp F_n06r60) (ps F_n06r60) 339 0 I_n06r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n59 : Ext F_n06r60 339 0 2 :=
  (runD V_n06r60.down c_n06w217.down (by decide) (by decide))

private def c_n06w218 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 339 347 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (347, 1)]
private def I_n06r61 : List (ℕ × ℕ) := [(0, 1), (3, 19521762), (19521764, 19521765), (19565595, 19565596), (19565598, 39087357), (39087359, 39087360)]
private def V_n06r61 : PLift (RootOK F_n06r61 I_n06r61 = true) := ⟨by decide +kernel⟩
private def c_n06w219 : PLift ((go 2 F_n06r61 (pp F_n06r61) (ps F_n06r61) 349 0 I_n06r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n60 : Ext F_n06r61 349 0 2 :=
  (runD V_n06r61.down c_n06w219.down (by decide) (by decide))

private def F_n06r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (347, 2)]
private def I_n06r62 : List (ℕ × ℕ) := [(0, 1), (3, 6774164772), (6774164774, 6774164775), (6789261465, 6789261466), (6789261468, 13563426237), (13563426239, 13563426240)]
private def V_n06r62 : PLift (RootOK F_n06r62 I_n06r62 = true) := ⟨by decide +kernel⟩
private def c_n06w220 : PLift ((go 2 F_n06r62 (pp F_n06r62) (ps F_n06r62) 349 0 I_n06r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n61 : Ext F_n06r62 349 0 2 :=
  (runD V_n06r62.down c_n06w220.down (by decide) (by decide))

private def F_n06r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (347, 3)]
private def I_n06r63 : List (ℕ × ℕ) := [(0, 1), (3, 2350635289242), (2350635289244, 2350635289245), (2355873728355, 2355873728356), (2355873728358, 4706509017597), (4706509017599, 4706509017600)]
private def V_n06r63 : PLift (RootOK F_n06r63 I_n06r63 = true) := ⟨by decide +kernel⟩
private def c_n06w221 : PLift ((go 2 F_n06r63 (pp F_n06r63) (ps F_n06r63) 349 0 I_n06r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n62 : Ext F_n06r63 349 0 2 :=
  (runD V_n06r63.down c_n06w221.down (by decide) (by decide))

private def F_n06r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (347, 4)]
private def I_n06r64 : List (ℕ × ℕ) := [(0, 1), (3, 815670445480332), (815670445480334, 815670445480335), (817488183739185, 817488183739186), (817488183739188, 1633158629219517), (1633158629219519, 1633158629219520)]
private def V_n06r64 : PLift (RootOK F_n06r64 I_n06r64 = true) := ⟨by decide +kernel⟩
private def c_n06w222 : PLift ((go 2 F_n06r64 (pp F_n06r64) (ps F_n06r64) 349 0 I_n06r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n63 : Ext F_n06r64 349 0 2 :=
  (runD V_n06r64.down c_n06w222.down (by decide) (by decide))

private def F_n06r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (349, 1)]
private def I_n06r65 : List (ℕ × ℕ) := [(0, 1), (3, 19633632), (19633634, 19633635), (19678365, 19678366), (19678368, 39311997), (39311999, 39312000)]
private def V_n06r65 : PLift (RootOK F_n06r65 I_n06r65 = true) := ⟨by decide +kernel⟩
private def c_n06w223 : PLift ((go 2 F_n06r65 (pp F_n06r65) (ps F_n06r65) 351 1749 I_n06r65 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w224 : PLift ((go 2 F_n06r65 (pp F_n06r65) (ps F_n06r65) 1749 0 I_n06r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n64 : Ext F_n06r65 351 0 2 :=
  (ext_split (runD V_n06r65.down c_n06w223.down (by decide) (by decide)) (runD V_n06r65.down c_n06w224.down (by decide) (by decide)))

private def F_n06r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (349, 2)]
private def I_n06r66 : List (ℕ × ℕ) := [(0, 1), (3, 6852250932), (6852250934, 6852250935), (6867749385, 6867749386), (6867749388, 13720000317), (13720000319, 13720000320)]
private def V_n06r66 : PLift (RootOK F_n06r66 I_n06r66 = true) := ⟨by decide +kernel⟩
private def c_n06w225 : PLift ((go 2 F_n06r66 (pp F_n06r66) (ps F_n06r66) 351 0 I_n06r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n65 : Ext F_n06r66 351 0 2 :=
  (runD V_n06r66.down c_n06w225.down (by decide) (by decide))

private def F_n06r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (349, 3)]
private def I_n06r67 : List (ℕ × ℕ) := [(0, 1), (3, 2391435688632), (2391435688634, 2391435688635), (2396844535365, 2396844535366), (2396844535368, 4788280223997), (4788280223999, 4788280224000)]
private def V_n06r67 : PLift (RootOK F_n06r67 I_n06r67 = true) := ⟨by decide +kernel⟩
private def c_n06w226 : PLift ((go 2 F_n06r67 (pp F_n06r67) (ps F_n06r67) 351 0 I_n06r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n66 : Ext F_n06r67 351 0 2 :=
  (runD V_n06r67.down c_n06w226.down (by decide) (by decide))

private def F_n06r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (349, 4)]
private def I_n06r68 : List (ℕ × ℕ) := [(0, 1), (3, 834611055445932), (834611055445934, 834611055445935), (836498742842385, 836498742842386), (836498742842388, 1671109798288317), (1671109798288319, 1671109798288320)]
private def V_n06r68 : PLift (RootOK F_n06r68 I_n06r68 = true) := ⟨by decide +kernel⟩
private def c_n06w227 : PLift ((go 2 F_n06r68 (pp F_n06r68) (ps F_n06r68) 351 0 I_n06r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n67 : Ext F_n06r68 351 0 2 :=
  (runD V_n06r68.down c_n06w227.down (by decide) (by decide))

private def c_n06w228 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 351 353 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (353, 1)]
private def I_n06r69 : List (ℕ × ℕ) := [(0, 1), (3, 19857372), (19857374, 19857375), (19903905, 19903906), (19903908, 39761277), (39761279, 39761280)]
private def V_n06r69 : PLift (RootOK F_n06r69 I_n06r69 = true) := ⟨by decide +kernel⟩
private def c_n06w229 : PLift ((go 2 F_n06r69 (pp F_n06r69) (ps F_n06r69) 355 0 I_n06r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n68 : Ext F_n06r69 355 0 2 :=
  (runD V_n06r69.down c_n06w229.down (by decide) (by decide))

private def F_n06r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (353, 2)]
private def I_n06r70 : List (ℕ × ℕ) := [(0, 1), (3, 7009765692), (7009765694, 7009765695), (7026078465, 7026078466), (7026078468, 14035844157), (14035844159, 14035844160)]
private def V_n06r70 : PLift (RootOK F_n06r70 I_n06r70 = true) := ⟨by decide +kernel⟩
private def c_n06w230 : PLift ((go 2 F_n06r70 (pp F_n06r70) (ps F_n06r70) 355 0 I_n06r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n69 : Ext F_n06r70 355 0 2 :=
  (runD V_n06r70.down c_n06w230.down (by decide) (by decide))

private def F_n06r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (353, 3)]
private def I_n06r71 : List (ℕ × ℕ) := [(0, 1), (3, 2474447402652), (2474447402654, 2474447402655), (2480205698145, 2480205698146), (2480205698148, 4954653100797), (4954653100799, 4954653100800)]
private def V_n06r71 : PLift (RootOK F_n06r71 I_n06r71 = true) := ⟨by decide +kernel⟩
private def c_n06w231 : PLift ((go 2 F_n06r71 (pp F_n06r71) (ps F_n06r71) 355 0 I_n06r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n70 : Ext F_n06r71 355 0 2 :=
  (runD V_n06r71.down c_n06w231.down (by decide) (by decide))

private def F_n06r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (353, 4)]
private def I_n06r72 : List (ℕ × ℕ) := [(0, 1), (3, 873479933249532), (873479933249534, 873479933249535), (875512611445185, 875512611445186), (875512611445188, 1748992544694717), (1748992544694719, 1748992544694720)]
private def V_n06r72 : PLift (RootOK F_n06r72 I_n06r72 = true) := ⟨by decide +kernel⟩
private def c_n06w232 : PLift ((go 2 F_n06r72 (pp F_n06r72) (ps F_n06r72) 355 0 I_n06r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n71 : Ext F_n06r72 355 0 2 :=
  (runD V_n06r72.down c_n06w232.down (by decide) (by decide))

private def c_n06w233 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 355 359 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (359, 1)]
private def I_n06r73 : List (ℕ × ℕ) := [(0, 1), (3, 20192982), (20192984, 20192985), (20242215, 20242216), (20242218, 40435197), (40435199, 40435200)]
private def V_n06r73 : PLift (RootOK F_n06r73 I_n06r73 = true) := ⟨by decide +kernel⟩
private def c_n06w234 : PLift ((go 2 F_n06r73 (pp F_n06r73) (ps F_n06r73) 361 1609 I_n06r73 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w235 : PLift ((go 2 F_n06r73 (pp F_n06r73) (ps F_n06r73) 1609 0 I_n06r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n72 : Ext F_n06r73 361 0 2 :=
  (ext_split (runD V_n06r73.down c_n06w234.down (by decide) (by decide)) (runD V_n06r73.down c_n06w235.down (by decide) (by decide)))

private def F_n06r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (359, 2)]
private def I_n06r74 : List (ℕ × ℕ) := [(0, 1), (3, 7249393932), (7249393934, 7249393935), (7266955185, 7266955186), (7266955188, 14516349117), (14516349119, 14516349120)]
private def V_n06r74 : PLift (RootOK F_n06r74 I_n06r74 = true) := ⟨by decide +kernel⟩
private def c_n06w236 : PLift ((go 2 F_n06r74 (pp F_n06r74) (ps F_n06r74) 361 0 I_n06r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n73 : Ext F_n06r74 361 0 2 :=
  (runD V_n06r74.down c_n06w236.down (by decide) (by decide))

private def F_n06r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (359, 3)]
private def I_n06r75 : List (ℕ × ℕ) := [(0, 1), (3, 2602532534982), (2602532534984, 2602532534985), (2608836911415, 2608836911416), (2608836911418, 5211369446397), (5211369446399, 5211369446400)]
private def V_n06r75 : PLift (RootOK F_n06r75 I_n06r75 = true) := ⟨by decide +kernel⟩
private def c_n06w237 : PLift ((go 2 F_n06r75 (pp F_n06r75) (ps F_n06r75) 361 0 I_n06r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n74 : Ext F_n06r75 361 0 2 :=
  (runD V_n06r75.down c_n06w237.down (by decide) (by decide))

private def F_n06r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (359, 4)]
private def I_n06r76 : List (ℕ × ℕ) := [(0, 1), (3, 934309180171932), (934309180171934, 934309180171935), (936572451197985, 936572451197986), (936572451197988, 1870881631369917), (1870881631369919, 1870881631369920)]
private def V_n06r76 : PLift (RootOK F_n06r76 I_n06r76 = true) := ⟨by decide +kernel⟩
private def c_n06w238 : PLift ((go 2 F_n06r76 (pp F_n06r76) (ps F_n06r76) 361 0 I_n06r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n75 : Ext F_n06r76 361 0 2 :=
  (runD V_n06r76.down c_n06w238.down (by decide) (by decide))

private def c_n06w239 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 361 367 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (367, 1)]
private def I_n06r77 : List (ℕ × ℕ) := [(0, 1), (3, 20640462), (20640464, 20640465), (20693295, 20693296), (20693298, 41333757), (41333759, 41333760)]
private def V_n06r77 : PLift (RootOK F_n06r77 I_n06r77 = true) := ⟨by decide +kernel⟩
private def c_n06w240 : PLift ((go 2 F_n06r77 (pp F_n06r77) (ps F_n06r77) 369 0 I_n06r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n76 : Ext F_n06r77 369 0 2 :=
  (runD V_n06r77.down c_n06w240.down (by decide) (by decide))

private def F_n06r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (367, 2)]
private def I_n06r78 : List (ℕ × ℕ) := [(0, 1), (3, 7575162972), (7575162974, 7575162975), (7594439265, 7594439266), (7594439268, 15169602237), (15169602239, 15169602240)]
private def V_n06r78 : PLift (RootOK F_n06r78 I_n06r78 = true) := ⟨by decide +kernel⟩
private def c_n06w241 : PLift ((go 2 F_n06r78 (pp F_n06r78) (ps F_n06r78) 369 0 I_n06r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n77 : Ext F_n06r78 369 0 2 :=
  (runD V_n06r78.down c_n06w241.down (by decide) (by decide))

private def F_n06r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (367, 3)]
private def I_n06r79 : List (ℕ × ℕ) := [(0, 1), (3, 2780084924142), (2780084924144, 2780084924145), (2787159210255, 2787159210256), (2787159210258, 5567244134397), (5567244134399, 5567244134400)]
private def V_n06r79 : PLift (RootOK F_n06r79 I_n06r79 = true) := ⟨by decide +kernel⟩
private def c_n06w242 : PLift ((go 2 F_n06r79 (pp F_n06r79) (ps F_n06r79) 369 0 I_n06r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n78 : Ext F_n06r79 369 0 2 :=
  (runD V_n06r79.down c_n06w242.down (by decide) (by decide))

private def F_n06r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (367, 4)]
private def I_n06r80 : List (ℕ × ℕ) := [(0, 1), (3, 1020291167273532), (1020291167273534, 1020291167273535), (1022887430163585, 1022887430163586), (1022887430163588, 2043178597437117), (2043178597437119, 2043178597437120)]
private def V_n06r80 : PLift (RootOK F_n06r80 I_n06r80 = true) := ⟨by decide +kernel⟩
private def c_n06w243 : PLift ((go 2 F_n06r80 (pp F_n06r80) (ps F_n06r80) 369 0 I_n06r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n79 : Ext F_n06r80 369 0 2 :=
  (runD V_n06r80.down c_n06w243.down (by decide) (by decide))

private def c_n06w244 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 369 373 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (373, 1)]
private def I_n06r81 : List (ℕ × ℕ) := [(0, 1), (3, 20976072), (20976074, 20976075), (21031605, 21031606), (21031608, 42007677), (42007679, 42007680)]
private def V_n06r81 : PLift (RootOK F_n06r81 I_n06r81 = true) := ⟨by decide +kernel⟩
private def c_n06w245 : PLift ((go 2 F_n06r81 (pp F_n06r81) (ps F_n06r81) 375 1513 I_n06r81 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w246 : PLift ((go 2 F_n06r81 (pp F_n06r81) (ps F_n06r81) 1513 0 I_n06r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n80 : Ext F_n06r81 375 0 2 :=
  (ext_split (runD V_n06r81.down c_n06w245.down (by decide) (by decide)) (runD V_n06r81.down c_n06w246.down (by decide) (by decide)))

private def F_n06r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (373, 2)]
private def I_n06r82 : List (ℕ × ℕ) := [(0, 1), (3, 7824188292), (7824188294, 7824188295), (7844788665, 7844788666), (7844788668, 15668976957), (15668976959, 15668976960)]
private def V_n06r82 : PLift (RootOK F_n06r82 I_n06r82 = true) := ⟨by decide +kernel⟩
private def c_n06w247 : PLift ((go 2 F_n06r82 (pp F_n06r82) (ps F_n06r82) 375 0 I_n06r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n81 : Ext F_n06r82 375 0 2 :=
  (runD V_n06r82.down c_n06w247.down (by decide) (by decide))

private def F_n06r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (373, 3)]
private def I_n06r83 : List (ℕ × ℕ) := [(0, 1), (3, 2918422346352), (2918422346354, 2918422346355), (2926106172045, 2926106172046), (2926106172048, 5844528518397), (5844528518399, 5844528518400)]
private def V_n06r83 : PLift (RootOK F_n06r83 I_n06r83 = true) := ⟨by decide +kernel⟩
private def c_n06w248 : PLift ((go 2 F_n06r83 (pp F_n06r83) (ps F_n06r83) 375 0 I_n06r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n82 : Ext F_n06r83 375 0 2 :=
  (runD V_n06r83.down c_n06w248.down (by decide) (by decide))

private def F_n06r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (373, 4)]
private def I_n06r84 : List (ℕ × ℕ) := [(0, 1), (3, 1088571535302732), (1088571535302734, 1088571535302735), (1091437602172785, 1091437602172786), (1091437602172788, 2180009137475517), (2180009137475519, 2180009137475520)]
private def V_n06r84 : PLift (RootOK F_n06r84 I_n06r84 = true) := ⟨by decide +kernel⟩
private def c_n06w249 : PLift ((go 2 F_n06r84 (pp F_n06r84) (ps F_n06r84) 375 0 I_n06r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n83 : Ext F_n06r84 375 0 2 :=
  (runD V_n06r84.down c_n06w249.down (by decide) (by decide))

private def c_n06w250 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 375 379 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (379, 1)]
private def I_n06r85 : List (ℕ × ℕ) := [(0, 1), (3, 21311682), (21311684, 21311685), (21369915, 21369916), (21369918, 42681597), (42681599, 42681600)]
private def V_n06r85 : PLift (RootOK F_n06r85 I_n06r85 = true) := ⟨by decide +kernel⟩
private def c_n06w251 : PLift ((go 2 F_n06r85 (pp F_n06r85) (ps F_n06r85) 381 0 I_n06r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n84 : Ext F_n06r85 381 0 2 :=
  (runD V_n06r85.down c_n06w251.down (by decide) (by decide))

private def F_n06r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (379, 2)]
private def I_n06r86 : List (ℕ × ℕ) := [(0, 1), (3, 8077240932), (8077240934, 8077240935), (8099197785, 8099197786), (8099197788, 16176438717), (16176438719, 16176438720)]
private def V_n06r86 : PLift (RootOK F_n06r86 I_n06r86 = true) := ⟨by decide +kernel⟩
private def c_n06w252 : PLift ((go 2 F_n06r86 (pp F_n06r86) (ps F_n06r86) 381 0 I_n06r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n85 : Ext F_n06r86 381 0 2 :=
  (runD V_n06r86.down c_n06w252.down (by decide) (by decide))

private def F_n06r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (379, 3)]
private def I_n06r87 : List (ℕ × ℕ) := [(0, 1), (3, 3061274426682), (3061274426684, 3061274426685), (3069595960515, 3069595960516), (3069595960518, 6130870387197), (6130870387199, 6130870387200)]
private def V_n06r87 : PLift (RootOK F_n06r87 I_n06r87 = true) := ⟨by decide +kernel⟩
private def c_n06w253 : PLift ((go 2 F_n06r87 (pp F_n06r87) (ps F_n06r87) 381 0 I_n06r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n86 : Ext F_n06r87 381 0 2 :=
  (runD V_n06r87.down c_n06w253.down (by decide) (by decide))

private def F_n06r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (379, 4)]
private def I_n06r88 : List (ℕ × ℕ) := [(0, 1), (3, 1160223007825932), (1160223007825934, 1160223007825935), (1163376869035185, 1163376869035186), (1163376869035188, 2323599876861117), (2323599876861119, 2323599876861120)]
private def V_n06r88 : PLift (RootOK F_n06r88 I_n06r88 = true) := ⟨by decide +kernel⟩
private def c_n06w254 : PLift ((go 2 F_n06r88 (pp F_n06r88) (ps F_n06r88) 381 0 I_n06r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n87 : Ext F_n06r88 381 0 2 :=
  (runD V_n06r88.down c_n06w254.down (by decide) (by decide))

private def c_n06w255 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 381 383 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (383, 1)]
private def I_n06r89 : List (ℕ × ℕ) := [(0, 1), (3, 21535422), (21535424, 21535425), (21595455, 21595456), (21595458, 43130877), (43130879, 43130880)]
private def V_n06r89 : PLift (RootOK F_n06r89 I_n06r89 = true) := ⟨by decide +kernel⟩
private def c_n06w256 : PLift ((go 2 F_n06r89 (pp F_n06r89) (ps F_n06r89) 385 0 I_n06r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n88 : Ext F_n06r89 385 0 2 :=
  (runD V_n06r89.down c_n06w256.down (by decide) (by decide))

private def F_n06r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (383, 2)]
private def I_n06r90 : List (ℕ × ℕ) := [(0, 1), (3, 8248180092), (8248180094, 8248180095), (8271059265, 8271059266), (8271059268, 16519239357), (16519239359, 16519239360)]
private def V_n06r90 : PLift (RootOK F_n06r90 I_n06r90 = true) := ⟨by decide +kernel⟩
private def c_n06w257 : PLift ((go 2 F_n06r90 (pp F_n06r90) (ps F_n06r90) 385 0 I_n06r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n89 : Ext F_n06r90 385 0 2 :=
  (runD V_n06r90.down c_n06w257.down (by decide) (by decide))

private def F_n06r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (383, 3)]
private def I_n06r91 : List (ℕ × ℕ) := [(0, 1), (3, 3159053088702), (3159053088704, 3159053088705), (3167815698495, 3167815698496), (3167815698498, 6326868787197), (6326868787199, 6326868787200)]
private def V_n06r91 : PLift (RootOK F_n06r91 I_n06r91 = true) := ⟨by decide +kernel⟩
private def c_n06w258 : PLift ((go 2 F_n06r91 (pp F_n06r91) (ps F_n06r91) 385 0 I_n06r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n90 : Ext F_n06r91 385 0 2 :=
  (runD V_n06r91.down c_n06w258.down (by decide) (by decide))

private def F_n06r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (383, 4)]
private def I_n06r92 : List (ℕ × ℕ) := [(0, 1), (3, 1209917333086332), (1209917333086334, 1209917333086335), (1213273412523585, 1213273412523586), (1213273412523588, 2423190745609917), (2423190745609919, 2423190745609920)]
private def V_n06r92 : PLift (RootOK F_n06r92 I_n06r92 = true) := ⟨by decide +kernel⟩
private def c_n06w259 : PLift ((go 2 F_n06r92 (pp F_n06r92) (ps F_n06r92) 385 0 I_n06r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n91 : Ext F_n06r92 385 0 2 :=
  (runD V_n06r92.down c_n06w259.down (by decide) (by decide))

private def c_n06w260 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 385 389 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (389, 1)]
private def I_n06r93 : List (ℕ × ℕ) := [(0, 1), (3, 21871032), (21871034, 21871035), (21933765, 21933766), (21933768, 43804797), (43804799, 43804800)]
private def V_n06r93 : PLift (RootOK F_n06r93 I_n06r93 = true) := ⟨by decide +kernel⟩
private def c_n06w261 : PLift ((go 2 F_n06r93 (pp F_n06r93) (ps F_n06r93) 391 0 I_n06r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n92 : Ext F_n06r93 391 0 2 :=
  (runD V_n06r93.down c_n06w261.down (by decide) (by decide))

private def F_n06r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (389, 2)]
private def I_n06r94 : List (ℕ × ℕ) := [(0, 1), (3, 8507944932), (8507944934, 8507944935), (8532234585, 8532234586), (8532234588, 17040179517), (17040179519, 17040179520)]
private def V_n06r94 : PLift (RootOK F_n06r94 I_n06r94 = true) := ⟨by decide +kernel⟩
private def c_n06w262 : PLift ((go 2 F_n06r94 (pp F_n06r94) (ps F_n06r94) 391 0 I_n06r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n93 : Ext F_n06r94 391 0 2 :=
  (runD V_n06r94.down c_n06w262.down (by decide) (by decide))

private def F_n06r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (389, 3)]
private def I_n06r95 : List (ℕ × ℕ) := [(0, 1), (3, 3309590692032), (3309590692034, 3309590692035), (3319039253565, 3319039253566), (3319039253568, 6628629945597), (6628629945599, 6628629945600)]
private def V_n06r95 : PLift (RootOK F_n06r95 I_n06r95 = true) := ⟨by decide +kernel⟩
private def c_n06w263 : PLift ((go 2 F_n06r95 (pp F_n06r95) (ps F_n06r95) 391 0 I_n06r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n94 : Ext F_n06r95 391 0 2 :=
  (runD V_n06r95.down c_n06w263.down (by decide) (by decide))

private def F_n06r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (389, 4)]
private def I_n06r96 : List (ℕ × ℕ) := [(0, 1), (3, 1287430779313932), (1287430779313934, 1287430779313935), (1291106269636785, 1291106269636786), (1291106269636788, 2578537048950717), (2578537048950719, 2578537048950720)]
private def V_n06r96 : PLift (RootOK F_n06r96 I_n06r96 = true) := ⟨by decide +kernel⟩
private def c_n06w264 : PLift ((go 2 F_n06r96 (pp F_n06r96) (ps F_n06r96) 391 0 I_n06r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n95 : Ext F_n06r96 391 0 2 :=
  (runD V_n06r96.down c_n06w264.down (by decide) (by decide))

private def c_n06w265 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 391 397 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (397, 1)]
private def I_n06r97 : List (ℕ × ℕ) := [(0, 1), (3, 22318512), (22318514, 22318515), (22384845, 22384846), (22384848, 44703357), (44703359, 44703360)]
private def V_n06r97 : PLift (RootOK F_n06r97 I_n06r97 = true) := ⟨by decide +kernel⟩
private def c_n06w266 : PLift ((go 2 F_n06r97 (pp F_n06r97) (ps F_n06r97) 399 0 I_n06r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n96 : Ext F_n06r97 399 0 2 :=
  (runD V_n06r97.down c_n06w266.down (by decide) (by decide))

private def F_n06r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (397, 2)]
private def I_n06r98 : List (ℕ × ℕ) := [(0, 1), (3, 8860562772), (8860562774, 8860562775), (8886783465, 8886783466), (8886783468, 17747346237), (17747346239, 17747346240)]
private def V_n06r98 : PLift (RootOK F_n06r98 I_n06r98 = true) := ⟨by decide +kernel⟩
private def c_n06w267 : PLift ((go 2 F_n06r98 (pp F_n06r98) (ps F_n06r98) 399 0 I_n06r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n97 : Ext F_n06r98 399 0 2 :=
  (runD V_n06r98.down c_n06w267.down (by decide) (by decide))

private def F_n06r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (397, 3)]
private def I_n06r99 : List (ℕ × ℕ) := [(0, 1), (3, 3517643533992), (3517643533994, 3517643533995), (3528053035605, 3528053035606), (3528053035608, 7045696569597), (7045696569599, 7045696569600)]
private def V_n06r99 : PLift (RootOK F_n06r99 I_n06r99 = true) := ⟨by decide +kernel⟩
private def c_n06w268 : PLift ((go 2 F_n06r99 (pp F_n06r99) (ps F_n06r99) 399 0 I_n06r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n98 : Ext F_n06r99 399 0 2 :=
  (runD V_n06r99.down c_n06w268.down (by decide) (by decide))

private def F_n06r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (397, 4)]
private def I_n06r100 : List (ℕ × ℕ) := [(0, 1), (3, 1396504483108332), (1396504483108334, 1396504483108335), (1400637055135185, 1400637055135186), (1400637055135188, 2797141538243517), (2797141538243519, 2797141538243520)]
private def V_n06r100 : PLift (RootOK F_n06r100 I_n06r100 = true) := ⟨by decide +kernel⟩
private def c_n06w269 : PLift ((go 2 F_n06r100 (pp F_n06r100) (ps F_n06r100) 399 0 I_n06r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n99 : Ext F_n06r100 399 0 2 :=
  (runD V_n06r100.down c_n06w269.down (by decide) (by decide))

private def c_n06w270 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 399 401 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (401, 1)]
private def I_n06r101 : List (ℕ × ℕ) := [(0, 1), (3, 22542252), (22542254, 22542255), (22610385, 22610386), (22610388, 45152637), (45152639, 45152640)]
private def V_n06r101 : PLift (RootOK F_n06r101 I_n06r101 = true) := ⟨by decide +kernel⟩
private def c_n06w271 : PLift ((go 2 F_n06r101 (pp F_n06r101) (ps F_n06r101) 403 0 I_n06r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n100 : Ext F_n06r101 403 0 2 :=
  (runD V_n06r101.down c_n06w271.down (by decide) (by decide))

private def F_n06r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (401, 2)]
private def I_n06r102 : List (ℕ × ℕ) := [(0, 1), (3, 9039556572), (9039556574, 9039556575), (9066764385, 9066764386), (9066764388, 18106320957), (18106320959, 18106320960)]
private def V_n06r102 : PLift (RootOK F_n06r102 I_n06r102 = true) := ⟨by decide +kernel⟩
private def c_n06w272 : PLift ((go 2 F_n06r102 (pp F_n06r102) (ps F_n06r102) 403 0 I_n06r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n101 : Ext F_n06r102 403 0 2 :=
  (runD V_n06r102.down c_n06w272.down (by decide) (by decide))

private def F_n06r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (401, 3)]
private def I_n06r103 : List (ℕ × ℕ) := [(0, 1), (3, 3624862298892), (3624862298894, 3624862298895), (3635772518385, 3635772518386), (3635772518388, 7260634817277), (7260634817279, 7260634817280)]
private def V_n06r103 : PLift (RootOK F_n06r103 I_n06r103 = true) := ⟨by decide +kernel⟩
private def c_n06w273 : PLift ((go 2 F_n06r103 (pp F_n06r103) (ps F_n06r103) 403 0 I_n06r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n102 : Ext F_n06r103 403 0 2 :=
  (runD V_n06r103.down c_n06w273.down (by decide) (by decide))

private def F_n06r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (401, 4)]
private def I_n06r104 : List (ℕ × ℕ) := [(0, 1), (3, 1453569781969212), (1453569781969214, 1453569781969215), (1457944779872385, 1457944779872386), (1457944779872388, 2911514561841597), (2911514561841599, 2911514561841600)]
private def V_n06r104 : PLift (RootOK F_n06r104 I_n06r104 = true) := ⟨by decide +kernel⟩
private def c_n06w274 : PLift ((go 2 F_n06r104 (pp F_n06r104) (ps F_n06r104) 403 0 I_n06r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n103 : Ext F_n06r104 403 0 2 :=
  (runD V_n06r104.down c_n06w274.down (by decide) (by decide))

private def c_n06w275 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 403 409 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (409, 1)]
private def I_n06r105 : List (ℕ × ℕ) := [(0, 1), (3, 22989732), (22989734, 22989735), (23061465, 23061466), (23061468, 46051197), (46051199, 46051200)]
private def V_n06r105 : PLift (RootOK F_n06r105 I_n06r105 = true) := ⟨by decide +kernel⟩
private def c_n06w276 : PLift ((go 2 F_n06r105 (pp F_n06r105) (ps F_n06r105) 411 0 I_n06r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n104 : Ext F_n06r105 411 0 2 :=
  (runD V_n06r105.down c_n06w276.down (by decide) (by decide))

private def F_n06r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (409, 2)]
private def I_n06r106 : List (ℕ × ℕ) := [(0, 1), (3, 9402913932), (9402913934, 9402913935), (9432139185, 9432139186), (9432139188, 18835053117), (18835053119, 18835053120)]
private def V_n06r106 : PLift (RootOK F_n06r106 I_n06r106 = true) := ⟨by decide +kernel⟩
private def c_n06w277 : PLift ((go 2 F_n06r106 (pp F_n06r106) (ps F_n06r106) 411 0 I_n06r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n105 : Ext F_n06r106 411 0 2 :=
  (runD V_n06r106.down c_n06w277.down (by decide) (by decide))

private def F_n06r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (409, 3)]
private def I_n06r107 : List (ℕ × ℕ) := [(0, 1), (3, 3845791911732), (3845791911734, 3845791911735), (3857744926665, 3857744926666), (3857744926668, 7703536838397), (7703536838399, 7703536838400)]
private def V_n06r107 : PLift (RootOK F_n06r107 I_n06r107 = true) := ⟨by decide +kernel⟩
private def c_n06w278 : PLift ((go 2 F_n06r107 (pp F_n06r107) (ps F_n06r107) 411 0 I_n06r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n106 : Ext F_n06r107 411 0 2 :=
  (runD V_n06r107.down c_n06w278.down (by decide) (by decide))

private def F_n06r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (409, 4)]
private def I_n06r108 : List (ℕ × ℕ) := [(0, 1), (3, 1572928892011932), (1572928892011934, 1572928892011935), (1577817675005985, 1577817675005986), (1577817675005988, 3150746567017917), (3150746567017919, 3150746567017920)]
private def V_n06r108 : PLift (RootOK F_n06r108 I_n06r108 = true) := ⟨by decide +kernel⟩
private def c_n06w279 : PLift ((go 2 F_n06r108 (pp F_n06r108) (ps F_n06r108) 411 0 I_n06r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n107 : Ext F_n06r108 411 0 2 :=
  (runD V_n06r108.down c_n06w279.down (by decide) (by decide))

private def c_n06w280 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 411 419 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (419, 1)]
private def I_n06r109 : List (ℕ × ℕ) := [(0, 1), (3, 23549082), (23549084, 23549085), (23625315, 23625316), (23625318, 47174397), (47174399, 47174400)]
private def V_n06r109 : PLift (RootOK F_n06r109 I_n06r109 = true) := ⟨by decide +kernel⟩
private def c_n06w281 : PLift ((go 2 F_n06r109 (pp F_n06r109) (ps F_n06r109) 421 0 I_n06r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n108 : Ext F_n06r109 421 0 2 :=
  (runD V_n06r109.down c_n06w281.down (by decide) (by decide))

private def F_n06r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (419, 2)]
private def I_n06r110 : List (ℕ × ℕ) := [(0, 1), (3, 9867178932), (9867178934, 9867178935), (9899006985, 9899006986), (9899006988, 19766185917), (19766185919, 19766185920)]
private def V_n06r110 : PLift (RootOK F_n06r110 I_n06r110 = true) := ⟨by decide +kernel⟩
private def c_n06w282 : PLift ((go 2 F_n06r110 (pp F_n06r110) (ps F_n06r110) 421 0 I_n06r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n109 : Ext F_n06r110 421 0 2 :=
  (runD V_n06r110.down c_n06w282.down (by decide) (by decide))

private def F_n06r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (419, 3)]
private def I_n06r111 : List (ℕ × ℕ) := [(0, 1), (3, 4134348086082), (4134348086084, 4134348086085), (4147683926715, 4147683926716), (4147683926718, 8282032012797), (8282032012799, 8282032012800)]
private def V_n06r111 : PLift (RootOK F_n06r111 I_n06r111 = true) := ⟨by decide +kernel⟩
private def c_n06w283 : PLift ((go 2 F_n06r111 (pp F_n06r111) (ps F_n06r111) 421 0 I_n06r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n110 : Ext F_n06r111 421 0 2 :=
  (runD V_n06r111.down c_n06w283.down (by decide) (by decide))

private def F_n06r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (419, 4)]
private def I_n06r112 : List (ℕ × ℕ) := [(0, 1), (3, 1732291848181932), (1732291848181934, 1732291848181935), (1737879565293585, 1737879565293586), (1737879565293588, 3470171413475517), (3470171413475519, 3470171413475520)]
private def V_n06r112 : PLift (RootOK F_n06r112 I_n06r112 = true) := ⟨by decide +kernel⟩
private def c_n06w284 : PLift ((go 2 F_n06r112 (pp F_n06r112) (ps F_n06r112) 421 0 I_n06r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n111 : Ext F_n06r112 421 0 2 :=
  (runD V_n06r112.down c_n06w284.down (by decide) (by decide))

private def F_n06r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (421, 1)]
private def I_n06r113 : List (ℕ × ℕ) := [(0, 1), (3, 23660952), (23660954, 23660955), (23738085, 23738086), (23738088, 47399037), (47399039, 47399040)]
private def V_n06r113 : PLift (RootOK F_n06r113 I_n06r113 = true) := ⟨by decide +kernel⟩
private def c_n06w285 : PLift ((go 2 F_n06r113 (pp F_n06r113) (ps F_n06r113) 423 0 I_n06r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n112 : Ext F_n06r113 423 0 2 :=
  (runD V_n06r113.down c_n06w285.down (by decide) (by decide))

private def F_n06r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (421, 2)]
private def I_n06r114 : List (ℕ × ℕ) := [(0, 1), (3, 9961374372), (9961374374, 9961374375), (9993733785, 9993733786), (9993733788, 19955108157), (19955108159, 19955108160)]
private def V_n06r114 : PLift (RootOK F_n06r114 I_n06r114 = true) := ⟨by decide +kernel⟩
private def c_n06w286 : PLift ((go 2 F_n06r114 (pp F_n06r114) (ps F_n06r114) 423 0 I_n06r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n113 : Ext F_n06r114 423 0 2 :=
  (runD V_n06r114.down c_n06w286.down (by decide) (by decide))

private def F_n06r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (421, 3)]
private def I_n06r115 : List (ℕ × ℕ) := [(0, 1), (3, 4193738724192), (4193738724194, 4193738724195), (4207361923485, 4207361923486), (4207361923488, 8401100647677), (8401100647679, 8401100647680)]
private def V_n06r115 : PLift (RootOK F_n06r115 I_n06r115 = true) := ⟨by decide +kernel⟩
private def c_n06w287 : PLift ((go 2 F_n06r115 (pp F_n06r115) (ps F_n06r115) 423 0 I_n06r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n114 : Ext F_n06r115 423 0 2 :=
  (runD V_n06r115.down c_n06w287.down (by decide) (by decide))

private def F_n06r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (421, 4)]
private def I_n06r116 : List (ℕ × ℕ) := [(0, 1), (3, 1765564002998412), (1765564002998414, 1765564002998415), (1771299369787185, 1771299369787186), (1771299369787188, 3536863372785597), (3536863372785599, 3536863372785600)]
private def V_n06r116 : PLift (RootOK F_n06r116 I_n06r116 = true) := ⟨by decide +kernel⟩
private def c_n06w288 : PLift ((go 2 F_n06r116 (pp F_n06r116) (ps F_n06r116) 423 0 I_n06r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n115 : Ext F_n06r116 423 0 2 :=
  (runD V_n06r116.down c_n06w288.down (by decide) (by decide))

private def c_n06w289 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 423 431 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (431, 1)]
private def I_n06r117 : List (ℕ × ℕ) := [(0, 1), (3, 24220302), (24220304, 24220305), (24301935, 24301936), (24301938, 48522237), (48522239, 48522240)]
private def V_n06r117 : PLift (RootOK F_n06r117 I_n06r117 = true) := ⟨by decide +kernel⟩
private def c_n06w290 : PLift ((go 2 F_n06r117 (pp F_n06r117) (ps F_n06r117) 433 0 I_n06r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n116 : Ext F_n06r117 433 0 2 :=
  (runD V_n06r117.down c_n06w290.down (by decide) (by decide))

private def F_n06r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (431, 2)]
private def I_n06r118 : List (ℕ × ℕ) := [(0, 1), (3, 10439063772), (10439063774, 10439063775), (10474133985, 10474133986), (10474133988, 20913197757), (20913197759, 20913197760)]
private def V_n06r118 : PLift (RootOK F_n06r118 I_n06r118 = true) := ⟨by decide +kernel⟩
private def c_n06w291 : PLift ((go 2 F_n06r118 (pp F_n06r118) (ps F_n06r118) 433 0 I_n06r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n117 : Ext F_n06r118 433 0 2 :=
  (runD V_n06r118.down c_n06w291.down (by decide) (by decide))

private def F_n06r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (431, 3)]
private def I_n06r119 : List (ℕ × ℕ) := [(0, 1), (3, 4499236599342), (4499236599344, 4499236599345), (4514351747535, 4514351747536), (4514351747538, 9013588346877), (9013588346879, 9013588346880)]
private def V_n06r119 : PLift (RootOK F_n06r119 I_n06r119 = true) := ⟨by decide +kernel⟩
private def c_n06w292 : PLift ((go 2 F_n06r119 (pp F_n06r119) (ps F_n06r119) 433 0 I_n06r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n118 : Ext F_n06r119 433 0 2 :=
  (runD V_n06r119.down c_n06w292.down (by decide) (by decide))

private def F_n06r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (431, 4)]
private def I_n06r120 : List (ℕ × ℕ) := [(0, 1), (3, 1939170974430012), (1939170974430014, 1939170974430015), (1945685603187585, 1945685603187586), (1945685603187588, 3884856577617597), (3884856577617599, 3884856577617600)]
private def V_n06r120 : PLift (RootOK F_n06r120 I_n06r120 = true) := ⟨by decide +kernel⟩
private def c_n06w293 : PLift ((go 2 F_n06r120 (pp F_n06r120) (ps F_n06r120) 433 0 I_n06r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n119 : Ext F_n06r120 433 0 2 :=
  (runD V_n06r120.down c_n06w293.down (by decide) (by decide))

private def F_n06r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (433, 1)]
private def I_n06r121 : List (ℕ × ℕ) := [(0, 1), (3, 24332172), (24332174, 24332175), (24414705, 24414706), (24414708, 48746877), (48746879, 48746880)]
private def V_n06r121 : PLift (RootOK F_n06r121 I_n06r121 = true) := ⟨by decide +kernel⟩
private def c_n06w294 : PLift ((go 2 F_n06r121 (pp F_n06r121) (ps F_n06r121) 435 0 I_n06r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n120 : Ext F_n06r121 435 0 2 :=
  (runD V_n06r121.down c_n06w294.down (by decide) (by decide))

private def F_n06r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (433, 2)]
private def I_n06r122 : List (ℕ × ℕ) := [(0, 1), (3, 10535944092), (10535944094, 10535944095), (10571567265, 10571567266), (10571567268, 21107511357), (21107511359, 21107511360)]
private def V_n06r122 : PLift (RootOK F_n06r122 I_n06r122 = true) := ⟨by decide +kernel⟩
private def c_n06w295 : PLift ((go 2 F_n06r122 (pp F_n06r122) (ps F_n06r122) 435 0 I_n06r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n121 : Ext F_n06r122 435 0 2 :=
  (runD V_n06r122.down c_n06w295.down (by decide) (by decide))

private def F_n06r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (433, 3)]
private def I_n06r123 : List (ℕ × ℕ) := [(0, 1), (3, 4562063905452), (4562063905454, 4562063905455), (4577488625745, 4577488625746), (4577488625748, 9139552531197), (9139552531199, 9139552531200)]
private def V_n06r123 : PLift (RootOK F_n06r123 I_n06r123 = true) := ⟨by decide +kernel⟩
private def c_n06w296 : PLift ((go 2 F_n06r123 (pp F_n06r123) (ps F_n06r123) 435 0 I_n06r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n122 : Ext F_n06r123 435 0 2 :=
  (runD V_n06r123.down c_n06w296.down (by decide) (by decide))

private def F_n06r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (433, 4)]
private def I_n06r124 : List (ℕ × ℕ) := [(0, 1), (3, 1975373671174332), (1975373671174334, 1975373671174335), (1982052574947585, 1982052574947586), (1982052574947588, 3957426246121917), (3957426246121919, 3957426246121920)]
private def V_n06r124 : PLift (RootOK F_n06r124 I_n06r124 = true) := ⟨by decide +kernel⟩
private def c_n06w297 : PLift ((go 2 F_n06r124 (pp F_n06r124) (ps F_n06r124) 435 0 I_n06r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n123 : Ext F_n06r124 435 0 2 :=
  (runD V_n06r124.down c_n06w297.down (by decide) (by decide))

private def c_n06w298 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 435 439 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (439, 1)]
private def I_n06r125 : List (ℕ × ℕ) := [(0, 1), (3, 24667782), (24667784, 24667785), (24753015, 24753016), (24753018, 49420797), (49420799, 49420800)]
private def V_n06r125 : PLift (RootOK F_n06r125 I_n06r125 = true) := ⟨by decide +kernel⟩
private def c_n06w299 : PLift ((go 2 F_n06r125 (pp F_n06r125) (ps F_n06r125) 441 0 I_n06r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n124 : Ext F_n06r125 441 0 2 :=
  (runD V_n06r125.down c_n06w299.down (by decide) (by decide))

private def F_n06r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (439, 2)]
private def I_n06r126 : List (ℕ × ℕ) := [(0, 1), (3, 10829269932), (10829269934, 10829269935), (10866573585, 10866573586), (10866573588, 21695843517), (21695843519, 21695843520)]
private def V_n06r126 : PLift (RootOK F_n06r126 I_n06r126 = true) := ⟨by decide +kernel⟩
private def c_n06w300 : PLift ((go 2 F_n06r126 (pp F_n06r126) (ps F_n06r126) 441 0 I_n06r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n125 : Ext F_n06r126 441 0 2 :=
  (runD V_n06r126.down c_n06w300.down (by decide) (by decide))

private def F_n06r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (439, 3)]
private def I_n06r127 : List (ℕ × ℕ) := [(0, 1), (3, 4754049613782), (4754049613784, 4754049613785), (4770425803815, 4770425803816), (4770425803818, 9524475417597), (9524475417599, 9524475417600)]
private def V_n06r127 : PLift (RootOK F_n06r127 I_n06r127 = true) := ⟨by decide +kernel⟩
private def c_n06w301 : PLift ((go 2 F_n06r127 (pp F_n06r127) (ps F_n06r127) 441 0 I_n06r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n126 : Ext F_n06r127 441 0 2 :=
  (runD V_n06r127.down c_n06w301.down (by decide) (by decide))

private def F_n06r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (439, 4)]
private def I_n06r128 : List (ℕ × ℕ) := [(0, 1), (3, 2087027780563932), (2087027780563934, 2087027780563935), (2094216927874785, 2094216927874786), (2094216927874788, 4181244708438717), (4181244708438719, 4181244708438720)]
private def V_n06r128 : PLift (RootOK F_n06r128 I_n06r128 = true) := ⟨by decide +kernel⟩
private def c_n06w302 : PLift ((go 2 F_n06r128 (pp F_n06r128) (ps F_n06r128) 441 0 I_n06r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n127 : Ext F_n06r128 441 0 2 :=
  (runD V_n06r128.down c_n06w302.down (by decide) (by decide))

private def c_n06w303 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 441 443 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (443, 1)]
private def I_n06r129 : List (ℕ × ℕ) := [(0, 1), (3, 24891522), (24891524, 24891525), (24978555, 24978556), (24978558, 49870077), (49870079, 49870080)]
private def V_n06r129 : PLift (RootOK F_n06r129 I_n06r129 = true) := ⟨by decide +kernel⟩
private def c_n06w304 : PLift ((go 2 F_n06r129 (pp F_n06r129) (ps F_n06r129) 445 0 I_n06r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n128 : Ext F_n06r129 445 0 2 :=
  (runD V_n06r129.down c_n06w304.down (by decide) (by decide))

private def F_n06r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (443, 2)]
private def I_n06r130 : List (ℕ × ℕ) := [(0, 1), (3, 11027057892), (11027057894, 11027057895), (11065499865, 11065499866), (11065499868, 22092557757), (22092557759, 22092557760)]
private def V_n06r130 : PLift (RootOK F_n06r130 I_n06r130 = true) := ⟨by decide +kernel⟩
private def c_n06w305 : PLift ((go 2 F_n06r130 (pp F_n06r130) (ps F_n06r130) 445 0 I_n06r130 [[343, 131, 185, 173, 96, 149, 75, 8, 2, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n129 : Ext F_n06r130 445 0 2 :=
  (runD V_n06r130.down c_n06w305.down (by decide) (by decide))

private def F_n06r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (443, 3)]
private def I_n06r131 : List (ℕ × ℕ) := [(0, 1), (3, 4884986759802), (4884986759804, 4884986759805), (4902016440195, 4902016440196), (4902016440198, 9787003199997), (9787003199999, 9787003200000)]
private def V_n06r131 : PLift (RootOK F_n06r131 I_n06r131 = true) := ⟨by decide +kernel⟩
private def c_n06w306 : PLift ((go 2 F_n06r131 (pp F_n06r131) (ps F_n06r131) 445 0 I_n06r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n130 : Ext F_n06r131 445 0 2 :=
  (runD V_n06r131.down c_n06w306.down (by decide) (by decide))

private def F_n06r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (443, 4)]
private def I_n06r132 : List (ℕ × ℕ) := [(0, 1), (3, 2164049134705932), (2164049134705934, 2164049134705935), (2171593283006385, 2171593283006386), (2171593283006388, 4335642417712317), (4335642417712319, 4335642417712320)]
private def V_n06r132 : PLift (RootOK F_n06r132 I_n06r132 = true) := ⟨by decide +kernel⟩
private def c_n06w307 : PLift ((go 2 F_n06r132 (pp F_n06r132) (ps F_n06r132) 445 0 I_n06r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n131 : Ext F_n06r132 445 0 2 :=
  (runD V_n06r132.down c_n06w307.down (by decide) (by decide))

private def c_n06w308 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 445 449 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (449, 1)]
private def I_n06r133 : List (ℕ × ℕ) := [(0, 1), (3, 25227132), (25227134, 25227135), (25316865, 25316866), (25316868, 50543997), (50543999, 50544000)]
private def V_n06r133 : PLift (RootOK F_n06r133 I_n06r133 = true) := ⟨by decide +kernel⟩
private def c_n06w309 : PLift ((go 2 F_n06r133 (pp F_n06r133) (ps F_n06r133) 451 0 I_n06r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n132 : Ext F_n06r133 451 0 2 :=
  (runD V_n06r133.down c_n06w309.down (by decide) (by decide))

private def F_n06r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (449, 2)]
private def I_n06r134 : List (ℕ × ℕ) := [(0, 1), (3, 11327095932), (11327095934, 11327095935), (11367272385, 11367272386), (11367272388, 22694368317), (22694368319, 22694368320)]
private def V_n06r134 : PLift (RootOK F_n06r134 I_n06r134 = true) := ⟨by decide +kernel⟩
private def c_n06w310 : PLift ((go 2 F_n06r134 (pp F_n06r134) (ps F_n06r134) 451 0 I_n06r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n133 : Ext F_n06r134 451 0 2 :=
  (runD V_n06r134.down c_n06w310.down (by decide) (by decide))

private def F_n06r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (449, 3)]
private def I_n06r135 : List (ℕ × ℕ) := [(0, 1), (3, 5085866187132), (5085866187134, 5085866187135), (5103905300865, 5103905300866), (5103905300868, 10189771487997), (10189771487999, 10189771488000)]
private def V_n06r135 : PLift (RootOK F_n06r135 I_n06r135 = true) := ⟨by decide +kernel⟩
private def c_n06w311 : PLift ((go 2 F_n06r135 (pp F_n06r135) (ps F_n06r135) 451 0 I_n06r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n134 : Ext F_n06r135 451 0 2 :=
  (runD V_n06r135.down c_n06w311.down (by decide) (by decide))

private def F_n06r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (449, 4)]
private def I_n06r136 : List (ℕ × ℕ) := [(0, 1), (3, 2283553918135932), (2283553918135934, 2283553918135935), (2291653480088385, 2291653480088386), (2291653480088388, 4575207398224317), (4575207398224319, 4575207398224320)]
private def V_n06r136 : PLift (RootOK F_n06r136 I_n06r136 = true) := ⟨by decide +kernel⟩
private def c_n06w312 : PLift ((go 2 F_n06r136 (pp F_n06r136) (ps F_n06r136) 451 0 I_n06r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n135 : Ext F_n06r136 451 0 2 :=
  (runD V_n06r136.down c_n06w312.down (by decide) (by decide))

private def c_n06w313 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 451 457 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (457, 1)]
private def I_n06r137 : List (ℕ × ℕ) := [(0, 1), (3, 25674612), (25674614, 25674615), (25767945, 25767946), (25767948, 51442557), (51442559, 51442560)]
private def V_n06r137 : PLift (RootOK F_n06r137 I_n06r137 = true) := ⟨by decide +kernel⟩
private def c_n06w314 : PLift ((go 2 F_n06r137 (pp F_n06r137) (ps F_n06r137) 459 0 I_n06r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n136 : Ext F_n06r137 459 0 2 :=
  (runD V_n06r137.down c_n06w314.down (by decide) (by decide))

private def F_n06r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (457, 2)]
private def I_n06r138 : List (ℕ × ℕ) := [(0, 1), (3, 11733411372), (11733411374, 11733411375), (11775950865, 11775950866), (11775950868, 23509362237), (23509362239, 23509362240)]
private def V_n06r138 : PLift (RootOK F_n06r138 I_n06r138 = true) := ⟨by decide +kernel⟩
private def c_n06w315 : PLift ((go 2 F_n06r138 (pp F_n06r138) (ps F_n06r138) 459 0 I_n06r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n137 : Ext F_n06r138 459 0 2 :=
  (runD V_n06r138.down c_n06w315.down (by decide) (by decide))

private def F_n06r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (457, 3)]
private def I_n06r139 : List (ℕ × ℕ) := [(0, 1), (3, 5362169110692), (5362169110694, 5362169110695), (5381609545305, 5381609545306), (5381609545308, 10743778655997), (10743778655999, 10743778656000)]
private def V_n06r139 : PLift (RootOK F_n06r139 I_n06r139 = true) := ⟨by decide +kernel⟩
private def c_n06w316 : PLift ((go 2 F_n06r139 (pp F_n06r139) (ps F_n06r139) 459 0 I_n06r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n138 : Ext F_n06r139 459 0 2 :=
  (runD V_n06r139.down c_n06w316.down (by decide) (by decide))

private def F_n06r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (457, 4)]
private def I_n06r140 : List (ℕ × ℕ) := [(0, 1), (3, 2450511283699932), (2450511283699934, 2450511283699935), (2459395562204385, 2459395562204386), (2459395562204388, 4909906845904317), (4909906845904319, 4909906845904320)]
private def V_n06r140 : PLift (RootOK F_n06r140 I_n06r140 = true) := ⟨by decide +kernel⟩
private def c_n06w317 : PLift ((go 2 F_n06r140 (pp F_n06r140) (ps F_n06r140) 459 0 I_n06r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n139 : Ext F_n06r140 459 0 2 :=
  (runD V_n06r140.down c_n06w317.down (by decide) (by decide))

private def c_n06w318 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 459 461 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (461, 1)]
private def I_n06r141 : List (ℕ × ℕ) := [(0, 1), (3, 25898352), (25898354, 25898355), (25993485, 25993486), (25993488, 51891837), (51891839, 51891840)]
private def V_n06r141 : PLift (RootOK F_n06r141 I_n06r141 = true) := ⟨by decide +kernel⟩
private def c_n06w319 : PLift ((go 2 F_n06r141 (pp F_n06r141) (ps F_n06r141) 463 0 I_n06r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n140 : Ext F_n06r141 463 0 2 :=
  (runD V_n06r141.down c_n06w319.down (by decide) (by decide))

private def F_n06r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (461, 2)]
private def I_n06r142 : List (ℕ × ℕ) := [(0, 1), (3, 11939253972), (11939253974, 11939253975), (11982996585, 11982996586), (11982996588, 23922250557), (23922250559, 23922250560)]
private def V_n06r142 : PLift (RootOK F_n06r142 I_n06r142 = true) := ⟨by decide +kernel⟩
private def c_n06w320 : PLift ((go 2 F_n06r142 (pp F_n06r142) (ps F_n06r142) 463 0 I_n06r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n141 : Ext F_n06r142 463 0 2 :=
  (runD V_n06r142.down c_n06w320.down (by decide) (by decide))

private def F_n06r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (461, 3)]
private def I_n06r143 : List (ℕ × ℕ) := [(0, 1), (3, 5503996194792), (5503996194794, 5503996194795), (5524161425685, 5524161425686), (5524161425688, 11028157620477), (11028157620479, 11028157620480)]
private def V_n06r143 : PLift (RootOK F_n06r143 I_n06r143 = true) := ⟨by decide +kernel⟩
private def c_n06w321 : PLift ((go 2 F_n06r143 (pp F_n06r143) (ps F_n06r143) 463 0 I_n06r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n142 : Ext F_n06r143 463 0 2 :=
  (runD V_n06r143.down c_n06w321.down (by decide) (by decide))

private def F_n06r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (461, 4)]
private def I_n06r144 : List (ℕ × ℕ) := [(0, 1), (3, 2537342245912812), (2537342245912814, 2537342245912815), (2546638417240785, 2546638417240786), (2546638417240788, 5083980663153597), (5083980663153599, 5083980663153600)]
private def V_n06r144 : PLift (RootOK F_n06r144 I_n06r144 = true) := ⟨by decide +kernel⟩
private def c_n06w322 : PLift ((go 2 F_n06r144 (pp F_n06r144) (ps F_n06r144) 463 0 I_n06r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n143 : Ext F_n06r144 463 0 2 :=
  (runD V_n06r144.down c_n06w322.down (by decide) (by decide))

private def F_n06r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (463, 1)]
private def I_n06r145 : List (ℕ × ℕ) := [(0, 1), (3, 26010222), (26010224, 26010225), (26106255, 26106256), (26106258, 52116477), (52116479, 52116480)]
private def V_n06r145 : PLift (RootOK F_n06r145 I_n06r145 = true) := ⟨by decide +kernel⟩
private def c_n06w323 : PLift ((go 2 F_n06r145 (pp F_n06r145) (ps F_n06r145) 465 0 I_n06r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n144 : Ext F_n06r145 465 0 2 :=
  (runD V_n06r145.down c_n06w323.down (by decide) (by decide))

private def F_n06r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (463, 2)]
private def I_n06r146 : List (ℕ × ℕ) := [(0, 1), (3, 12042846492), (12042846494, 12042846495), (12087196065, 12087196066), (12087196068, 24130042557), (24130042559, 24130042560)]
private def V_n06r146 : PLift (RootOK F_n06r146 I_n06r146 = true) := ⟨by decide +kernel⟩
private def c_n06w324 : PLift ((go 2 F_n06r146 (pp F_n06r146) (ps F_n06r146) 465 0 I_n06r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n145 : Ext F_n06r146 465 0 2 :=
  (runD V_n06r146.down c_n06w324.down (by decide) (by decide))

private def F_n06r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (463, 3)]
private def I_n06r147 : List (ℕ × ℕ) := [(0, 1), (3, 5575838039502), (5575838039504, 5575838039505), (5596371778095, 5596371778096), (5596371778098, 11172209817597), (11172209817599, 11172209817600)]
private def V_n06r147 : PLift (RootOK F_n06r147 I_n06r147 = true) := ⟨by decide +kernel⟩
private def c_n06w325 : PLift ((go 2 F_n06r147 (pp F_n06r147) (ps F_n06r147) 465 0 I_n06r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n146 : Ext F_n06r147 465 0 2 :=
  (runD V_n06r147.down c_n06w325.down (by decide) (by decide))

private def F_n06r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (463, 4)]
private def I_n06r148 : List (ℕ × ℕ) := [(0, 1), (3, 2581613012403132), (2581613012403134, 2581613012403135), (2591120133257985, 2591120133257986), (2591120133257988, 5172733145661117), (5172733145661119, 5172733145661120)]
private def V_n06r148 : PLift (RootOK F_n06r148 I_n06r148 = true) := ⟨by decide +kernel⟩
private def c_n06w326 : PLift ((go 2 F_n06r148 (pp F_n06r148) (ps F_n06r148) 465 0 I_n06r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n147 : Ext F_n06r148 465 0 2 :=
  (runD V_n06r148.down c_n06w326.down (by decide) (by decide))

private def c_n06w327 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 465 467 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (467, 1)]
private def I_n06r149 : List (ℕ × ℕ) := [(0, 1), (3, 26233962), (26233964, 26233965), (26331795, 26331796), (26331798, 52565757), (52565759, 52565760)]
private def V_n06r149 : PLift (RootOK F_n06r149 I_n06r149 = true) := ⟨by decide +kernel⟩
private def c_n06w328 : PLift ((go 2 F_n06r149 (pp F_n06r149) (ps F_n06r149) 469 0 I_n06r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n148 : Ext F_n06r149 469 0 2 :=
  (runD V_n06r149.down c_n06w328.down (by decide) (by decide))

private def F_n06r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (467, 2)]
private def I_n06r150 : List (ℕ × ℕ) := [(0, 1), (3, 12251373972), (12251373974, 12251373975), (12296948265, 12296948266), (12296948268, 24548322237), (24548322239, 24548322240)]
private def V_n06r150 : PLift (RootOK F_n06r150 I_n06r150 = true) := ⟨by decide +kernel⟩
private def c_n06w329 : PLift ((go 2 F_n06r150 (pp F_n06r150) (ps F_n06r150) 469 0 I_n06r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n149 : Ext F_n06r150 469 0 2 :=
  (runD V_n06r150.down c_n06w329.down (by decide) (by decide))

private def F_n06r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (467, 3)]
private def I_n06r151 : List (ℕ × ℕ) := [(0, 1), (3, 5721391758642), (5721391758644, 5721391758645), (5742674839755, 5742674839756), (5742674839758, 11464066598397), (11464066598399, 11464066598400)]
private def V_n06r151 : PLift (RootOK F_n06r151 I_n06r151 = true) := ⟨by decide +kernel⟩
private def c_n06w330 : PLift ((go 2 F_n06r151 (pp F_n06r151) (ps F_n06r151) 469 0 I_n06r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n150 : Ext F_n06r151 469 0 2 :=
  (runD V_n06r151.down c_n06w330.down (by decide) (by decide))

private def F_n06r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (467, 4)]
private def I_n06r152 : List (ℕ × ℕ) := [(0, 1), (3, 2671889951399532), (2671889951399534, 2671889951399535), (2681829150165585, 2681829150165586), (2681829150165588, 5353719101565117), (5353719101565119, 5353719101565120)]
private def V_n06r152 : PLift (RootOK F_n06r152 I_n06r152 = true) := ⟨by decide +kernel⟩
private def c_n06w331 : PLift ((go 2 F_n06r152 (pp F_n06r152) (ps F_n06r152) 469 0 I_n06r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n151 : Ext F_n06r152 469 0 2 :=
  (runD V_n06r152.down c_n06w331.down (by decide) (by decide))

private def c_n06w332 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 469 479 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (479, 1)]
private def I_n06r153 : List (ℕ × ℕ) := [(0, 1), (3, 26905182), (26905184, 26905185), (27008415, 27008416), (27008418, 53913597), (53913599, 53913600)]
private def V_n06r153 : PLift (RootOK F_n06r153 I_n06r153 = true) := ⟨by decide +kernel⟩
private def c_n06w333 : PLift ((go 2 F_n06r153 (pp F_n06r153) (ps F_n06r153) 481 0 I_n06r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n152 : Ext F_n06r153 481 0 2 :=
  (runD V_n06r153.down c_n06w333.down (by decide) (by decide))

private def F_n06r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (479, 2)]
private def I_n06r154 : List (ℕ × ℕ) := [(0, 1), (3, 12887695932), (12887695934, 12887695935), (12937030785, 12937030786), (12937030788, 25824726717), (25824726719, 25824726720)]
private def V_n06r154 : PLift (RootOK F_n06r154 I_n06r154 = true) := ⟨by decide +kernel⟩
private def c_n06w334 : PLift ((go 2 F_n06r154 (pp F_n06r154) (ps F_n06r154) 481 0 I_n06r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n153 : Ext F_n06r154 481 0 2 :=
  (runD V_n06r154.down c_n06w334.down (by decide) (by decide))

private def F_n06r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (479, 3)]
private def I_n06r155 : List (ℕ × ℕ) := [(0, 1), (3, 6173206465182), (6173206465184, 6173206465185), (6196837746015, 6196837746016), (6196837746018, 12370044211197), (12370044211199, 12370044211200)]
private def V_n06r155 : PLift (RootOK F_n06r155 I_n06r155 = true) := ⟨by decide +kernel⟩
private def c_n06w335 : PLift ((go 2 F_n06r155 (pp F_n06r155) (ps F_n06r155) 481 0 I_n06r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n154 : Ext F_n06r155 481 0 2 :=
  (runD V_n06r155.down c_n06w335.down (by decide) (by decide))

private def F_n06r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (479, 4)]
private def I_n06r156 : List (ℕ × ℕ) := [(0, 1), (3, 2956965896935932), (2956965896935934, 2956965896935935), (2968285280341185, 2968285280341186), (2968285280341188, 5925251177277117), (5925251177277119, 5925251177277120)]
private def V_n06r156 : PLift (RootOK F_n06r156 I_n06r156 = true) := ⟨by decide +kernel⟩
private def c_n06w336 : PLift ((go 2 F_n06r156 (pp F_n06r156) (ps F_n06r156) 481 0 I_n06r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n155 : Ext F_n06r156 481 0 2 :=
  (runD V_n06r156.down c_n06w336.down (by decide) (by decide))

private def c_n06w337 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 481 487 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (487, 1)]
private def I_n06r157 : List (ℕ × ℕ) := [(0, 1), (3, 27352662), (27352664, 27352665), (27459495, 27459496), (27459498, 54812157), (54812159, 54812160)]
private def V_n06r157 : PLift (RootOK F_n06r157 I_n06r157 = true) := ⟨by decide +kernel⟩
private def c_n06w338 : PLift ((go 2 F_n06r157 (pp F_n06r157) (ps F_n06r157) 489 0 I_n06r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n156 : Ext F_n06r157 489 0 2 :=
  (runD V_n06r157.down c_n06w338.down (by decide) (by decide))

private def F_n06r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (487, 2)]
private def I_n06r158 : List (ℕ × ℕ) := [(0, 1), (3, 13320860172), (13320860174, 13320860175), (13372774065, 13372774066), (13372774068, 26693634237), (26693634239, 26693634240)]
private def V_n06r158 : PLift (RootOK F_n06r158 I_n06r158 = true) := ⟨by decide +kernel⟩
private def c_n06w339 : PLift ((go 2 F_n06r158 (pp F_n06r158) (ps F_n06r158) 489 0 I_n06r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n157 : Ext F_n06r158 489 0 2 :=
  (runD V_n06r158.down c_n06w339.down (by decide) (by decide))

private def F_n06r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (487, 3)]
private def I_n06r159 : List (ℕ × ℕ) := [(0, 1), (3, 6487259017542), (6487259017544, 6487259017545), (6512540969655, 6512540969656), (6512540969658, 12999799987197), (12999799987199, 12999799987200)]
private def V_n06r159 : PLift (RootOK F_n06r159 I_n06r159 = true) := ⟨by decide +kernel⟩
private def c_n06w340 : PLift ((go 2 F_n06r159 (pp F_n06r159) (ps F_n06r159) 489 0 I_n06r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n158 : Ext F_n06r159 489 0 2 :=
  (runD V_n06r159.down c_n06w340.down (by decide) (by decide))

private def F_n06r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (487, 4)]
private def I_n06r160 : List (ℕ × ℕ) := [(0, 1), (3, 3159295141656732), (3159295141656734, 3159295141656735), (3171607452221985, 3171607452221986), (3171607452221988, 6330902593878717), (6330902593878719, 6330902593878720)]
private def V_n06r160 : PLift (RootOK F_n06r160 I_n06r160 = true) := ⟨by decide +kernel⟩
private def c_n06w341 : PLift ((go 2 F_n06r160 (pp F_n06r160) (ps F_n06r160) 489 0 I_n06r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n159 : Ext F_n06r160 489 0 2 :=
  (runD V_n06r160.down c_n06w341.down (by decide) (by decide))

private def c_n06w342 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 489 491 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (491, 1)]
private def I_n06r161 : List (ℕ × ℕ) := [(0, 1), (3, 27576402), (27576404, 27576405), (27685035, 27685036), (27685038, 55261437), (55261439, 55261440)]
private def V_n06r161 : PLift (RootOK F_n06r161 I_n06r161 = true) := ⟨by decide +kernel⟩
private def c_n06w343 : PLift ((go 2 F_n06r161 (pp F_n06r161) (ps F_n06r161) 493 0 I_n06r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n160 : Ext F_n06r161 493 0 2 :=
  (runD V_n06r161.down c_n06w343.down (by decide) (by decide))

private def F_n06r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (491, 2)]
private def I_n06r162 : List (ℕ × ℕ) := [(0, 1), (3, 13540127172), (13540127174, 13540127175), (13593352185, 13593352186), (13593352188, 27133479357), (27133479359, 27133479360)]
private def V_n06r162 : PLift (RootOK F_n06r162 I_n06r162 = true) := ⟨by decide +kernel⟩
private def c_n06w344 : PLift ((go 2 F_n06r162 (pp F_n06r162) (ps F_n06r162) 493 0 I_n06r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n161 : Ext F_n06r162 493 0 2 :=
  (runD V_n06r162.down c_n06w344.down (by decide) (by decide))

private def F_n06r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (491, 3)]
private def I_n06r163 : List (ℕ × ℕ) := [(0, 1), (3, 6648202555242), (6648202555244, 6648202555245), (6674335922835, 6674335922836), (6674335922838, 13322538478077), (13322538478079, 13322538478080)]
private def V_n06r163 : PLift (RootOK F_n06r163 I_n06r163 = true) := ⟨by decide +kernel⟩
private def c_n06w345 : PLift ((go 2 F_n06r163 (pp F_n06r163) (ps F_n06r163) 493 0 I_n06r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n162 : Ext F_n06r163 493 0 2 :=
  (runD V_n06r163.down c_n06w345.down (by decide) (by decide))

private def F_n06r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (491, 4)]
private def I_n06r164 : List (ℕ × ℕ) := [(0, 1), (3, 3264267454737612), (3264267454737614, 3264267454737615), (3277098938111985, 3277098938111986), (3277098938111988, 6541366392849597), (6541366392849599, 6541366392849600)]
private def V_n06r164 : PLift (RootOK F_n06r164 I_n06r164 = true) := ⟨by decide +kernel⟩
private def c_n06w346 : PLift ((go 2 F_n06r164 (pp F_n06r164) (ps F_n06r164) 493 0 I_n06r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n163 : Ext F_n06r164 493 0 2 :=
  (runD V_n06r164.down c_n06w346.down (by decide) (by decide))

private def c_n06w347 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 493 499 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (499, 1)]
private def I_n06r165 : List (ℕ × ℕ) := [(0, 1), (3, 28023882), (28023884, 28023885), (28136115, 28136116), (28136118, 56159997), (56159999, 56160000)]
private def V_n06r165 : PLift (RootOK F_n06r165 I_n06r165 = true) := ⟨by decide +kernel⟩
private def c_n06w348 : PLift ((go 2 F_n06r165 (pp F_n06r165) (ps F_n06r165) 501 0 I_n06r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n164 : Ext F_n06r165 501 0 2 :=
  (runD V_n06r165.down c_n06w348.down (by decide) (by decide))

private def F_n06r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (499, 2)]
private def I_n06r166 : List (ℕ × ℕ) := [(0, 1), (3, 13984030932), (13984030934, 13984030935), (14039921385, 14039921386), (14039921388, 28023952317), (28023952319, 28023952320)]
private def V_n06r166 : PLift (RootOK F_n06r166 I_n06r166 = true) := ⟨by decide +kernel⟩
private def c_n06w349 : PLift ((go 2 F_n06r166 (pp F_n06r166) (ps F_n06r166) 501 0 I_n06r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n165 : Ext F_n06r166 501 0 2 :=
  (runD V_n06r166.down c_n06w349.down (by decide) (by decide))

private def F_n06r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (499, 3)]
private def I_n06r167 : List (ℕ × ℕ) := [(0, 1), (3, 6978031548882), (6978031548884, 6978031548885), (7005920771115, 7005920771116), (7005920771118, 13983952319997), (13983952319999, 13983952320000)]
private def V_n06r167 : PLift (RootOK F_n06r167 I_n06r167 = true) := ⟨by decide +kernel⟩
private def c_n06w350 : PLift ((go 2 F_n06r167 (pp F_n06r167) (ps F_n06r167) 501 0 I_n06r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n166 : Ext F_n06r167 501 0 2 :=
  (runD V_n06r167.down c_n06w350.down (by decide) (by decide))

private def F_n06r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (499, 4)]
private def I_n06r168 : List (ℕ × ℕ) := [(0, 1), (3, 3482037743005932), (3482037743005934, 3482037743005935), (3495954464786385, 3495954464786386), (3495954464786388, 6977992207792317), (6977992207792319, 6977992207792320)]
private def V_n06r168 : PLift (RootOK F_n06r168 I_n06r168 = true) := ⟨by decide +kernel⟩
private def c_n06w351 : PLift ((go 2 F_n06r168 (pp F_n06r168) (ps F_n06r168) 501 0 I_n06r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n167 : Ext F_n06r168 501 0 2 :=
  (runD V_n06r168.down c_n06w351.down (by decide) (by decide))

private def c_n06w352 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 501 503 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (503, 1)]
private def I_n06r169 : List (ℕ × ℕ) := [(0, 1), (3, 28247622), (28247624, 28247625), (28361655, 28361656), (28361658, 56609277), (56609279, 56609280)]
private def V_n06r169 : PLift (RootOK F_n06r169 I_n06r169 = true) := ⟨by decide +kernel⟩
private def c_n06w353 : PLift ((go 2 F_n06r169 (pp F_n06r169) (ps F_n06r169) 505 0 I_n06r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n168 : Ext F_n06r169 505 0 2 :=
  (runD V_n06r169.down c_n06w353.down (by decide) (by decide))

private def F_n06r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (503, 2)]
private def I_n06r170 : List (ℕ × ℕ) := [(0, 1), (3, 14208667692), (14208667694, 14208667695), (14265912465, 14265912466), (14265912468, 28474580157), (28474580159, 28474580160)]
private def V_n06r170 : PLift (RootOK F_n06r170 I_n06r170 = true) := ⟨by decide +kernel⟩
private def c_n06w354 : PLift ((go 2 F_n06r170 (pp F_n06r170) (ps F_n06r170) 505 0 I_n06r170 [[262, 323, 369, 184, 94, 152, 79, 18, 8, 4, 6, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n169 : Ext F_n06r170 505 0 2 :=
  (runD V_n06r170.down c_n06w354.down (by decide) (by decide))

private def F_n06r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (503, 3)]
private def I_n06r171 : List (ℕ × ℕ) := [(0, 1), (3, 7146959962902), (7146959962904, 7146959962905), (7175753969895, 7175753969896), (7175753969898, 14322713932797), (14322713932799, 14322713932800)]
private def V_n06r171 : PLift (RootOK F_n06r171 I_n06r171 = true) := ⟨by decide +kernel⟩
private def c_n06w355 : PLift ((go 2 F_n06r171 (pp F_n06r171) (ps F_n06r171) 505 0 I_n06r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n170 : Ext F_n06r171 505 0 2 :=
  (runD V_n06r171.down c_n06w355.down (by decide) (by decide))

private def F_n06r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (503, 4)]
private def I_n06r172 : List (ℕ × ℕ) := [(0, 1), (3, 3594920861453532), (3594920861453534, 3594920861453535), (3609404246857185, 3609404246857186), (3609404246857188, 7204325108310717), (7204325108310719, 7204325108310720)]
private def V_n06r172 : PLift (RootOK F_n06r172 I_n06r172 = true) := ⟨by decide +kernel⟩
private def c_n06w356 : PLift ((go 2 F_n06r172 (pp F_n06r172) (ps F_n06r172) 505 0 I_n06r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n171 : Ext F_n06r172 505 0 2 :=
  (runD V_n06r172.down c_n06w356.down (by decide) (by decide))

private def c_n06w357 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 505 509 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (509, 1)]
private def I_n06r173 : List (ℕ × ℕ) := [(0, 1), (3, 28583232), (28583234, 28583235), (28699965, 28699966), (28699968, 57283197), (57283199, 57283200)]
private def V_n06r173 : PLift (RootOK F_n06r173 I_n06r173 = true) := ⟨by decide +kernel⟩
private def c_n06w358 : PLift ((go 2 F_n06r173 (pp F_n06r173) (ps F_n06r173) 511 0 I_n06r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n172 : Ext F_n06r173 511 0 2 :=
  (runD V_n06r173.down c_n06w358.down (by decide) (by decide))

private def F_n06r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (509, 2)]
private def I_n06r174 : List (ℕ × ℕ) := [(0, 1), (3, 14548978932), (14548978934, 14548978935), (14608282185, 14608282186), (14608282188, 29157261117), (29157261119, 29157261120)]
private def V_n06r174 : PLift (RootOK F_n06r174 I_n06r174 = true) := ⟨by decide +kernel⟩
private def c_n06w359 : PLift ((go 2 F_n06r174 (pp F_n06r174) (ps F_n06r174) 511 0 I_n06r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n173 : Ext F_n06r174 511 0 2 :=
  (runD V_n06r174.down c_n06w359.down (by decide) (by decide))

private def F_n06r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (509, 3)]
private def I_n06r175 : List (ℕ × ℕ) := [(0, 1), (3, 7405430390232), (7405430390234, 7405430390235), (7435615632165, 7435615632166), (7435615632168, 14841046022397), (14841046022399, 14841046022400)]
private def V_n06r175 : PLift (RootOK F_n06r175 I_n06r175 = true) := ⟨by decide +kernel⟩
private def c_n06w360 : PLift ((go 2 F_n06r175 (pp F_n06r175) (ps F_n06r175) 511 0 I_n06r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n174 : Ext F_n06r175 511 0 2 :=
  (runD V_n06r175.down c_n06w360.down (by decide) (by decide))

private def F_n06r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (509, 4)]
private def I_n06r176 : List (ℕ × ℕ) := [(0, 1), (3, 3769364068741932), (3769364068741934, 3769364068741935), (3784728356771985, 3784728356771986), (3784728356771988, 7554092425513917), (7554092425513919, 7554092425513920)]
private def V_n06r176 : PLift (RootOK F_n06r176 I_n06r176 = true) := ⟨by decide +kernel⟩
private def c_n06w361 : PLift ((go 2 F_n06r176 (pp F_n06r176) (ps F_n06r176) 511 0 I_n06r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n175 : Ext F_n06r176 511 0 2 :=
  (runD V_n06r176.down c_n06w361.down (by decide) (by decide))

private def c_n06w362 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 511 521 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (521, 1)]
private def I_n06r177 : List (ℕ × ℕ) := [(0, 1), (3, 29254452), (29254454, 29254455), (29376585, 29376586), (29376588, 58631037), (58631039, 58631040)]
private def V_n06r177 : PLift (RootOK F_n06r177 I_n06r177 = true) := ⟨by decide +kernel⟩
private def c_n06w363 : PLift ((go 2 F_n06r177 (pp F_n06r177) (ps F_n06r177) 523 0 I_n06r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n176 : Ext F_n06r177 523 0 2 :=
  (runD V_n06r177.down c_n06w363.down (by decide) (by decide))

private def F_n06r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (521, 2)]
private def I_n06r178 : List (ℕ × ℕ) := [(0, 1), (3, 15241683372), (15241683374, 15241683375), (15305200785, 15305200786), (15305200788, 30546884157), (30546884159, 30546884160)]
private def V_n06r178 : PLift (RootOK F_n06r178 I_n06r178 = true) := ⟨by decide +kernel⟩
private def c_n06w364 : PLift ((go 2 F_n06r178 (pp F_n06r178) (ps F_n06r178) 523 0 I_n06r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n177 : Ext F_n06r178 523 0 2 :=
  (runD V_n06r178.down c_n06w364.down (by decide) (by decide))

private def F_n06r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (521, 3)]
private def I_n06r179 : List (ℕ × ℕ) := [(0, 1), (3, 7940917150692), (7940917150694, 7940917150695), (7974009608985, 7974009608986), (7974009608988, 15914926759677), (15914926759679, 15914926759680)]
private def V_n06r179 : PLift (RootOK F_n06r179 I_n06r179 = true) := ⟨by decide +kernel⟩
private def c_n06w365 : PLift ((go 2 F_n06r179 (pp F_n06r179) (ps F_n06r179) 523 0 I_n06r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n178 : Ext F_n06r179 523 0 2 :=
  (runD V_n06r179.down c_n06w365.down (by decide) (by decide))

private def F_n06r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (523, 1)]
private def I_n06r180 : List (ℕ × ℕ) := [(0, 1), (3, 29366322), (29366324, 29366325), (29489355, 29489356), (29489358, 58855677), (58855679, 58855680)]
private def V_n06r180 : PLift (RootOK F_n06r180 I_n06r180 = true) := ⟨by decide +kernel⟩
private def c_n06w366 : PLift ((go 2 F_n06r180 (pp F_n06r180) (ps F_n06r180) 525 0 I_n06r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n179 : Ext F_n06r180 525 0 2 :=
  (runD V_n06r180.down c_n06w366.down (by decide) (by decide))

private def F_n06r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (523, 2)]
private def I_n06r181 : List (ℕ × ℕ) := [(0, 1), (3, 15358700292), (15358700294, 15358700295), (15422932665, 15422932666), (15422932668, 30781632957), (30781632959, 30781632960)]
private def V_n06r181 : PLift (RootOK F_n06r181 I_n06r181 = true) := ⟨by decide +kernel⟩
private def c_n06w367 : PLift ((go 2 F_n06r181 (pp F_n06r181) (ps F_n06r181) 525 0 I_n06r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n180 : Ext F_n06r181 525 0 2 :=
  (runD V_n06r181.down c_n06w367.down (by decide) (by decide))

private def F_n06r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (523, 3)]
private def I_n06r182 : List (ℕ × ℕ) := [(0, 1), (3, 8032600366602), (8032600366604, 8032600366605), (8066193783795, 8066193783796), (8066193783798, 16098794150397), (16098794150399, 16098794150400)]
private def V_n06r182 : PLift (RootOK F_n06r182 I_n06r182 = true) := ⟨by decide +kernel⟩
private def c_n06w368 : PLift ((go 2 F_n06r182 (pp F_n06r182) (ps F_n06r182) 525 0 I_n06r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n181 : Ext F_n06r182 525 0 2 :=
  (runD V_n06r182.down c_n06w368.down (by decide) (by decide))

private def c_n06w369 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 525 541 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (541, 1)]
private def I_n06r183 : List (ℕ × ℕ) := [(0, 1), (3, 30373152), (30373154, 30373155), (30504285, 30504286), (30504288, 60877437), (60877439, 60877440)]
private def V_n06r183 : PLift (RootOK F_n06r183 I_n06r183 = true) := ⟨by decide +kernel⟩
private def c_n06w370 : PLift ((go 2 F_n06r183 (pp F_n06r183) (ps F_n06r183) 543 0 I_n06r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n182 : Ext F_n06r183 543 0 2 :=
  (runD V_n06r183.down c_n06w370.down (by decide) (by decide))

private def F_n06r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (541, 2)]
private def I_n06r184 : List (ℕ × ℕ) := [(0, 1), (3, 16431989172), (16431989174, 16431989175), (16502818185, 16502818186), (16502818188, 32934807357), (32934807359, 32934807360)]
private def V_n06r184 : PLift (RootOK F_n06r184 I_n06r184 = true) := ⟨by decide +kernel⟩
private def c_n06w371 : PLift ((go 2 F_n06r184 (pp F_n06r184) (ps F_n06r184) 543 0 I_n06r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n183 : Ext F_n06r184 543 0 2 :=
  (runD V_n06r184.down c_n06w371.down (by decide) (by decide))

private def F_n06r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (541, 3)]
private def I_n06r185 : List (ℕ × ℕ) := [(0, 1), (3, 8889706255992), (8889706255994, 8889706255995), (8928024638085, 8928024638086), (8928024638088, 17817730894077), (17817730894079, 17817730894080)]
private def V_n06r185 : PLift (RootOK F_n06r185 I_n06r185 = true) := ⟨by decide +kernel⟩
private def c_n06w372 : PLift ((go 2 F_n06r185 (pp F_n06r185) (ps F_n06r185) 543 0 I_n06r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n184 : Ext F_n06r185 543 0 2 :=
  (runD V_n06r185.down c_n06w372.down (by decide) (by decide))

private def c_n06w373 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 543 547 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (547, 1)]
private def I_n06r186 : List (ℕ × ℕ) := [(0, 1), (3, 30708762), (30708764, 30708765), (30842595, 30842596), (30842598, 61551357), (61551359, 61551360)]
private def V_n06r186 : PLift (RootOK F_n06r186 I_n06r186 = true) := ⟨by decide +kernel⟩
private def c_n06w374 : PLift ((go 2 F_n06r186 (pp F_n06r186) (ps F_n06r186) 549 0 I_n06r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n185 : Ext F_n06r186 549 0 2 :=
  (runD V_n06r186.down c_n06w374.down (by decide) (by decide))

private def F_n06r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (547, 2)]
private def I_n06r187 : List (ℕ × ℕ) := [(0, 1), (3, 16797806772), (16797806774, 16797806775), (16870899465, 16870899466), (16870899468, 33668706237), (33668706239, 33668706240)]
private def V_n06r187 : PLift (RootOK F_n06r187 I_n06r187 = true) := ⟨by decide +kernel⟩
private def c_n06w375 : PLift ((go 2 F_n06r187 (pp F_n06r187) (ps F_n06r187) 549 0 I_n06r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n186 : Ext F_n06r187 549 0 2 :=
  (runD V_n06r187.down c_n06w375.down (by decide) (by decide))

private def F_n06r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (547, 3)]
private def I_n06r188 : List (ℕ × ℕ) := [(0, 1), (3, 9188400418242), (9188400418244, 9188400418245), (9228382007355, 9228382007356), (9228382007358, 18416782425597), (18416782425599, 18416782425600)]
private def V_n06r188 : PLift (RootOK F_n06r188 I_n06r188 = true) := ⟨by decide +kernel⟩
private def c_n06w376 : PLift ((go 2 F_n06r188 (pp F_n06r188) (ps F_n06r188) 549 0 I_n06r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n187 : Ext F_n06r188 549 0 2 :=
  (runD V_n06r188.down c_n06w376.down (by decide) (by decide))

private def c_n06w377 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 549 557 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (557, 1)]
private def I_n06r189 : List (ℕ × ℕ) := [(0, 1), (3, 31268112), (31268114, 31268115), (31406445, 31406446), (31406448, 62674557), (62674559, 62674560)]
private def V_n06r189 : PLift (RootOK F_n06r189 I_n06r189 = true) := ⟨by decide +kernel⟩
private def c_n06w378 : PLift ((go 2 F_n06r189 (pp F_n06r189) (ps F_n06r189) 559 0 I_n06r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n188 : Ext F_n06r189 559 0 2 :=
  (runD V_n06r189.down c_n06w378.down (by decide) (by decide))

private def F_n06r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (557, 2)]
private def I_n06r190 : List (ℕ × ℕ) := [(0, 1), (3, 17416452372), (17416452374, 17416452375), (17493389865, 17493389866), (17493389868, 34909842237), (34909842239, 34909842240)]
private def V_n06r190 : PLift (RootOK F_n06r190 I_n06r190 = true) := ⟨by decide +kernel⟩
private def c_n06w379 : PLift ((go 2 F_n06r190 (pp F_n06r190) (ps F_n06r190) 559 0 I_n06r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n189 : Ext F_n06r190 559 0 2 :=
  (runD V_n06r190.down c_n06w379.down (by decide) (by decide))

private def F_n06r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (557, 3)]
private def I_n06r191 : List (ℕ × ℕ) := [(0, 1), (3, 9700964085192), (9700964085194, 9700964085195), (9743818154805, 9743818154806), (9743818154808, 19444782239997), (19444782239999, 19444782240000)]
private def V_n06r191 : PLift (RootOK F_n06r191 I_n06r191 = true) := ⟨by decide +kernel⟩
private def c_n06w380 : PLift ((go 2 F_n06r191 (pp F_n06r191) (ps F_n06r191) 559 0 I_n06r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n190 : Ext F_n06r191 559 0 2 :=
  (runD V_n06r191.down c_n06w380.down (by decide) (by decide))

private def c_n06w381 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 559 563 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (563, 1)]
private def I_n06r192 : List (ℕ × ℕ) := [(0, 1), (3, 31603722), (31603724, 31603725), (31744755, 31744756), (31744758, 63348477), (63348479, 63348480)]
private def V_n06r192 : PLift (RootOK F_n06r192 I_n06r192 = true) := ⟨by decide +kernel⟩
private def c_n06w382 : PLift ((go 2 F_n06r192 (pp F_n06r192) (ps F_n06r192) 565 0 I_n06r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n191 : Ext F_n06r192 565 0 2 :=
  (runD V_n06r192.down c_n06w382.down (by decide) (by decide))

private def F_n06r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (563, 2)]
private def I_n06r193 : List (ℕ × ℕ) := [(0, 1), (3, 17793009492), (17793009494, 17793009495), (17872297065, 17872297066), (17872297068, 35665306557), (35665306559, 35665306560)]
private def V_n06r193 : PLift (RootOK F_n06r193 I_n06r193 = true) := ⟨by decide +kernel⟩
private def c_n06w383 : PLift ((go 2 F_n06r193 (pp F_n06r193) (ps F_n06r193) 565 0 I_n06r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n192 : Ext F_n06r193 565 0 2 :=
  (runD V_n06r193.down c_n06w383.down (by decide) (by decide))

private def F_n06r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (563, 3)]
private def I_n06r194 : List (ℕ × ℕ) := [(0, 1), (3, 10017464458002), (10017464458004, 10017464458005), (10062103247595, 10062103247596), (10062103247598, 20079567705597), (20079567705599, 20079567705600)]
private def V_n06r194 : PLift (RootOK F_n06r194 I_n06r194 = true) := ⟨by decide +kernel⟩
private def c_n06w384 : PLift ((go 2 F_n06r194 (pp F_n06r194) (ps F_n06r194) 565 0 I_n06r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n193 : Ext F_n06r194 565 0 2 :=
  (runD V_n06r194.down c_n06w384.down (by decide) (by decide))

private def c_n06w385 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 565 569 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (569, 1)]
private def I_n06r195 : List (ℕ × ℕ) := [(0, 1), (3, 31939332), (31939334, 31939335), (32083065, 32083066), (32083068, 64022397), (64022399, 64022400)]
private def V_n06r195 : PLift (RootOK F_n06r195 I_n06r195 = true) := ⟨by decide +kernel⟩
private def c_n06w386 : PLift ((go 2 F_n06r195 (pp F_n06r195) (ps F_n06r195) 571 0 I_n06r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n194 : Ext F_n06r195 571 0 2 :=
  (runD V_n06r195.down c_n06w386.down (by decide) (by decide))

private def F_n06r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (569, 2)]
private def I_n06r196 : List (ℕ × ℕ) := [(0, 1), (3, 18173593932), (18173593934, 18173593935), (18255263985, 18255263986), (18255263988, 36428857917), (36428857919, 36428857920)]
private def V_n06r196 : PLift (RootOK F_n06r196 I_n06r196 = true) := ⟨by decide +kernel⟩
private def c_n06w387 : PLift ((go 2 F_n06r196 (pp F_n06r196) (ps F_n06r196) 571 0 I_n06r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n195 : Ext F_n06r196 571 0 2 :=
  (runD V_n06r196.down c_n06w387.down (by decide) (by decide))

private def F_n06r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (569, 3)]
private def I_n06r197 : List (ℕ × ℕ) := [(0, 1), (3, 10340775061332), (10340775061334, 10340775061335), (10387245207465, 10387245207466), (10387245207468, 20728020268797), (20728020268799, 20728020268800)]
private def V_n06r197 : PLift (RootOK F_n06r197 I_n06r197 = true) := ⟨by decide +kernel⟩
private def c_n06w388 : PLift ((go 2 F_n06r197 (pp F_n06r197) (ps F_n06r197) 571 0 I_n06r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n196 : Ext F_n06r197 571 0 2 :=
  (runD V_n06r197.down c_n06w388.down (by decide) (by decide))

private def F_n06r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (571, 1)]
private def I_n06r198 : List (ℕ × ℕ) := [(0, 1), (3, 32051202), (32051204, 32051205), (32195835, 32195836), (32195838, 64247037), (64247039, 64247040)]
private def V_n06r198 : PLift (RootOK F_n06r198 I_n06r198 = true) := ⟨by decide +kernel⟩
private def c_n06w389 : PLift ((go 2 F_n06r198 (pp F_n06r198) (ps F_n06r198) 573 0 I_n06r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n197 : Ext F_n06r198 573 0 2 :=
  (runD V_n06r198.down c_n06w389.down (by decide) (by decide))

private def F_n06r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (571, 2)]
private def I_n06r199 : List (ℕ × ℕ) := [(0, 1), (3, 18301350372), (18301350374, 18301350375), (18383821785, 18383821786), (18383821788, 36685172157), (36685172159, 36685172160)]
private def V_n06r199 : PLift (RootOK F_n06r199 I_n06r199 = true) := ⟨by decide +kernel⟩
private def c_n06w390 : PLift ((go 2 F_n06r199 (pp F_n06r199) (ps F_n06r199) 573 0 I_n06r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n198 : Ext F_n06r199 573 0 2 :=
  (runD V_n06r199.down c_n06w390.down (by decide) (by decide))

private def F_n06r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (571, 3)]
private def I_n06r200 : List (ℕ × ℕ) := [(0, 1), (3, 10450071176442), (10450071176444, 10450071176445), (10497162239235, 10497162239236), (10497162239238, 20947233415677), (20947233415679, 20947233415680)]
private def V_n06r200 : PLift (RootOK F_n06r200 I_n06r200 = true) := ⟨by decide +kernel⟩
private def c_n06w391 : PLift ((go 2 F_n06r200 (pp F_n06r200) (ps F_n06r200) 573 0 I_n06r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n199 : Ext F_n06r200 573 0 2 :=
  (runD V_n06r200.down c_n06w391.down (by decide) (by decide))

private def c_n06w392 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 573 577 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (577, 1)]
private def I_n06r201 : List (ℕ × ℕ) := [(0, 1), (3, 32386812), (32386814, 32386815), (32534145, 32534146), (32534148, 64920957), (64920959, 64920960)]
private def V_n06r201 : PLift (RootOK F_n06r201 I_n06r201 = true) := ⟨by decide +kernel⟩
private def c_n06w393 : PLift ((go 2 F_n06r201 (pp F_n06r201) (ps F_n06r201) 579 0 I_n06r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n200 : Ext F_n06r201 579 0 2 :=
  (runD V_n06r201.down c_n06w393.down (by decide) (by decide))

private def F_n06r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (577, 2)]
private def I_n06r202 : List (ℕ × ℕ) := [(0, 1), (3, 18687304572), (18687304574, 18687304575), (18772201665, 18772201666), (18772201668, 37459506237), (37459506239, 37459506240)]
private def V_n06r202 : PLift (RootOK F_n06r202 I_n06r202 = true) := ⟨by decide +kernel⟩
private def c_n06w394 : PLift ((go 2 F_n06r202 (pp F_n06r202) (ps F_n06r202) 579 0 I_n06r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n201 : Ext F_n06r202 579 0 2 :=
  (runD V_n06r202.down c_n06w394.down (by decide) (by decide))

private def F_n06r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (577, 3)]
private def I_n06r203 : List (ℕ × ℕ) := [(0, 1), (3, 10782574852092), (10782574852094, 10782574852095), (10831560360705, 10831560360706), (10831560360708, 21614135212797), (21614135212799, 21614135212800)]
private def V_n06r203 : PLift (RootOK F_n06r203 I_n06r203 = true) := ⟨by decide +kernel⟩
private def c_n06w395 : PLift ((go 2 F_n06r203 (pp F_n06r203) (ps F_n06r203) 579 0 I_n06r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n202 : Ext F_n06r203 579 0 2 :=
  (runD V_n06r203.down c_n06w395.down (by decide) (by decide))

private def c_n06w396 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 579 587 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (587, 1)]
private def I_n06r204 : List (ℕ × ℕ) := [(0, 1), (3, 32946162), (32946164, 32946165), (33097995, 33097996), (33097998, 66044157), (66044159, 66044160)]
private def V_n06r204 : PLift (RootOK F_n06r204 I_n06r204 = true) := ⟨by decide +kernel⟩
private def c_n06w397 : PLift ((go 2 F_n06r204 (pp F_n06r204) (ps F_n06r204) 589 0 I_n06r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n203 : Ext F_n06r204 589 0 2 :=
  (runD V_n06r204.down c_n06w397.down (by decide) (by decide))

private def F_n06r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (587, 2)]
private def I_n06r205 : List (ℕ × ℕ) := [(0, 1), (3, 19339511172), (19339511174, 19339511175), (19428523065, 19428523066), (19428523068, 38768034237), (38768034239, 38768034240)]
private def V_n06r205 : PLift (RootOK F_n06r205 I_n06r205 = true) := ⟨by decide +kernel⟩
private def c_n06w398 : PLift ((go 2 F_n06r205 (pp F_n06r205) (ps F_n06r205) 589 0 I_n06r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n204 : Ext F_n06r205 589 0 2 :=
  (runD V_n06r205.down c_n06w398.down (by decide) (by decide))

private def F_n06r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (587, 3)]
private def I_n06r206 : List (ℕ × ℕ) := [(0, 1), (3, 11352293172042), (11352293172044, 11352293172045), (11404543039155, 11404543039156), (11404543039158, 22756836211197), (22756836211199, 22756836211200)]
private def V_n06r206 : PLift (RootOK F_n06r206 I_n06r206 = true) := ⟨by decide +kernel⟩
private def c_n06w399 : PLift ((go 2 F_n06r206 (pp F_n06r206) (ps F_n06r206) 589 0 I_n06r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n205 : Ext F_n06r206 589 0 2 :=
  (runD V_n06r206.down c_n06w399.down (by decide) (by decide))

private def c_n06w400 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 589 593 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (593, 1)]
private def I_n06r207 : List (ℕ × ℕ) := [(0, 1), (3, 33281772), (33281774, 33281775), (33436305, 33436306), (33436308, 66718077), (66718079, 66718080)]
private def V_n06r207 : PLift (RootOK F_n06r207 I_n06r207 = true) := ⟨by decide +kernel⟩
private def c_n06w401 : PLift ((go 2 F_n06r207 (pp F_n06r207) (ps F_n06r207) 595 0 I_n06r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n206 : Ext F_n06r207 595 0 2 :=
  (runD V_n06r207.down c_n06w401.down (by decide) (by decide))

private def F_n06r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (593, 2)]
private def I_n06r208 : List (ℕ × ℕ) := [(0, 1), (3, 19736204892), (19736204894, 19736204895), (19827728865, 19827728866), (19827728868, 39563933757), (39563933759, 39563933760)]
private def V_n06r208 : PLift (RootOK F_n06r208 I_n06r208 = true) := ⟨by decide +kernel⟩
private def c_n06w402 : PLift ((go 2 F_n06r208 (pp F_n06r208) (ps F_n06r208) 595 0 I_n06r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n207 : Ext F_n06r208 595 0 2 :=
  (runD V_n06r208.down c_n06w402.down (by decide) (by decide))

private def F_n06r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (593, 3)]
private def I_n06r209 : List (ℕ × ℕ) := [(0, 1), (3, 11703569615052), (11703569615054, 11703569615055), (11757843216945, 11757843216946), (11757843216948, 23461412831997), (23461412831999, 23461412832000)]
private def V_n06r209 : PLift (RootOK F_n06r209 I_n06r209 = true) := ⟨by decide +kernel⟩
private def c_n06w403 : PLift ((go 2 F_n06r209 (pp F_n06r209) (ps F_n06r209) 595 0 I_n06r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n208 : Ext F_n06r209 595 0 2 :=
  (runD V_n06r209.down c_n06w403.down (by decide) (by decide))

private def c_n06w404 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 595 599 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (599, 1)]
private def I_n06r210 : List (ℕ × ℕ) := [(0, 1), (3, 33617382), (33617384, 33617385), (33774615, 33774616), (33774618, 67391997), (67391999, 67392000)]
private def V_n06r210 : PLift (RootOK F_n06r210 I_n06r210 = true) := ⟨by decide +kernel⟩
private def c_n06w405 : PLift ((go 2 F_n06r210 (pp F_n06r210) (ps F_n06r210) 601 0 I_n06r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n209 : Ext F_n06r210 601 0 2 :=
  (runD V_n06r210.down c_n06w405.down (by decide) (by decide))

private def F_n06r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (599, 2)]
private def I_n06r211 : List (ℕ × ℕ) := [(0, 1), (3, 20136925932), (20136925934, 20136925935), (20230994385, 20230994386), (20230994388, 40367920317), (40367920319, 40367920320)]
private def V_n06r211 : PLift (RootOK F_n06r211 I_n06r211 = true) := ⟨by decide +kernel⟩
private def c_n06w406 : PLift ((go 2 F_n06r211 (pp F_n06r211) (ps F_n06r211) 601 0 I_n06r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n210 : Ext F_n06r211 601 0 2 :=
  (runD V_n06r211.down c_n06w406.down (by decide) (by decide))

private def F_n06r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (599, 3)]
private def I_n06r212 : List (ℕ × ℕ) := [(0, 1), (3, 12062018747382), (12062018747384, 12062018747385), (12118365636615, 12118365636616), (12118365636618, 24180384383997), (24180384383999, 24180384384000)]
private def V_n06r212 : PLift (RootOK F_n06r212 I_n06r212 = true) := ⟨by decide +kernel⟩
private def c_n06w407 : PLift ((go 2 F_n06r212 (pp F_n06r212) (ps F_n06r212) 601 0 I_n06r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n211 : Ext F_n06r212 601 0 2 :=
  (runD V_n06r212.down c_n06w407.down (by decide) (by decide))

private def F_n06r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (601, 1)]
private def I_n06r213 : List (ℕ × ℕ) := [(0, 1), (3, 33729252), (33729254, 33729255), (33887385, 33887386), (33887388, 67616637), (67616639, 67616640)]
private def V_n06r213 : PLift (RootOK F_n06r213 I_n06r213 = true) := ⟨by decide +kernel⟩
private def c_n06w408 : PLift ((go 2 F_n06r213 (pp F_n06r213) (ps F_n06r213) 603 0 I_n06r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n212 : Ext F_n06r213 603 0 2 :=
  (runD V_n06r213.down c_n06w408.down (by decide) (by decide))

private def F_n06r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (601, 2)]
private def I_n06r214 : List (ℕ × ℕ) := [(0, 1), (3, 20271394572), (20271394574, 20271394575), (20366318385, 20366318386), (20366318388, 40637712957), (40637712959, 40637712960)]
private def V_n06r214 : PLift (RootOK F_n06r214 I_n06r214 = true) := ⟨by decide +kernel⟩
private def c_n06w409 : PLift ((go 2 F_n06r214 (pp F_n06r214) (ps F_n06r214) 603 0 I_n06r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n213 : Ext F_n06r214 603 0 2 :=
  (runD V_n06r214.down c_n06w409.down (by decide) (by decide))

private def F_n06r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (601, 3)]
private def I_n06r215 : List (ℕ × ℕ) := [(0, 1), (3, 12183108251892), (12183108251894, 12183108251895), (12240157349385, 12240157349386), (12240157349388, 24423265601277), (24423265601279, 24423265601280)]
private def V_n06r215 : PLift (RootOK F_n06r215 I_n06r215 = true) := ⟨by decide +kernel⟩
private def c_n06w410 : PLift ((go 2 F_n06r215 (pp F_n06r215) (ps F_n06r215) 603 0 I_n06r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n214 : Ext F_n06r215 603 0 2 :=
  (runD V_n06r215.down c_n06w410.down (by decide) (by decide))

private def c_n06w411 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 603 607 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (607, 1)]
private def I_n06r216 : List (ℕ × ℕ) := [(0, 1), (3, 34064862), (34064864, 34064865), (34225695, 34225696), (34225698, 68290557), (68290559, 68290560)]
private def V_n06r216 : PLift (RootOK F_n06r216 I_n06r216 = true) := ⟨by decide +kernel⟩
private def c_n06w412 : PLift ((go 2 F_n06r216 (pp F_n06r216) (ps F_n06r216) 609 0 I_n06r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n215 : Ext F_n06r216 609 0 2 :=
  (runD V_n06r216.down c_n06w412.down (by decide) (by decide))

private def F_n06r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (607, 2)]
private def I_n06r217 : List (ℕ × ℕ) := [(0, 1), (3, 20677485372), (20677485374, 20677485375), (20774996865, 20774996866), (20774996868, 41452482237), (41452482239, 41452482240)]
private def V_n06r217 : PLift (RootOK F_n06r217 I_n06r217 = true) := ⟨by decide +kernel⟩
private def c_n06w413 : PLift ((go 2 F_n06r217 (pp F_n06r217) (ps F_n06r217) 609 0 I_n06r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n216 : Ext F_n06r217 609 0 2 :=
  (runD V_n06r217.down c_n06w413.down (by decide) (by decide))

private def F_n06r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (607, 3)]
private def I_n06r218 : List (ℕ × ℕ) := [(0, 1), (3, 12551233734942), (12551233734944, 12551233734945), (12610423097055, 12610423097056), (12610423097058, 25161656831997), (25161656831999, 25161656832000)]
private def V_n06r218 : PLift (RootOK F_n06r218 I_n06r218 = true) := ⟨by decide +kernel⟩
private def c_n06w414 : PLift ((go 2 F_n06r218 (pp F_n06r218) (ps F_n06r218) 609 0 I_n06r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n217 : Ext F_n06r218 609 0 2 :=
  (runD V_n06r218.down c_n06w414.down (by decide) (by decide))

private def c_n06w415 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 609 613 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (613, 1)]
private def I_n06r219 : List (ℕ × ℕ) := [(0, 1), (3, 34400472), (34400474, 34400475), (34564005, 34564006), (34564008, 68964477), (68964479, 68964480)]
private def V_n06r219 : PLift (RootOK F_n06r219 I_n06r219 = true) := ⟨by decide +kernel⟩
private def c_n06w416 : PLift ((go 2 F_n06r219 (pp F_n06r219) (ps F_n06r219) 615 0 I_n06r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n218 : Ext F_n06r219 615 0 2 :=
  (runD V_n06r219.down c_n06w416.down (by decide) (by decide))

private def F_n06r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (613, 2)]
private def I_n06r220 : List (ℕ × ℕ) := [(0, 1), (3, 21087603492), (21087603494, 21087603495), (21187735065, 21187735066), (21187735068, 42275338557), (42275338559, 42275338560)]
private def V_n06r220 : PLift (RootOK F_n06r220 I_n06r220 = true) := ⟨by decide +kernel⟩
private def c_n06w417 : PLift ((go 2 F_n06r220 (pp F_n06r220) (ps F_n06r220) 615 0 I_n06r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n219 : Ext F_n06r220 615 0 2 :=
  (runD V_n06r220.down c_n06w417.down (by decide) (by decide))

private def F_n06r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (613, 3)]
private def I_n06r221 : List (ℕ × ℕ) := [(0, 1), (3, 12926701054752), (12926701054754, 12926701054755), (12988081594845, 12988081594846), (12988081594848, 25914782649597), (25914782649599, 25914782649600)]
private def V_n06r221 : PLift (RootOK F_n06r221 I_n06r221 = true) := ⟨by decide +kernel⟩
private def c_n06w418 : PLift ((go 2 F_n06r221 (pp F_n06r221) (ps F_n06r221) 615 0 I_n06r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n220 : Ext F_n06r221 615 0 2 :=
  (runD V_n06r221.down c_n06w418.down (by decide) (by decide))

private def c_n06w419 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 615 617 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (617, 1)]
private def I_n06r222 : List (ℕ × ℕ) := [(0, 1), (3, 34624212), (34624214, 34624215), (34789545, 34789546), (34789548, 69413757), (69413759, 69413760)]
private def V_n06r222 : PLift (RootOK F_n06r222 I_n06r222 = true) := ⟨by decide +kernel⟩
private def c_n06w420 : PLift ((go 2 F_n06r222 (pp F_n06r222) (ps F_n06r222) 619 0 I_n06r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n221 : Ext F_n06r222 619 0 2 :=
  (runD V_n06r222.down c_n06w420.down (by decide) (by decide))

private def F_n06r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (617, 2)]
private def I_n06r223 : List (ℕ × ℕ) := [(0, 1), (3, 21363252972), (21363252974, 21363252975), (21465149265, 21465149266), (21465149268, 42828402237), (42828402239, 42828402240)]
private def V_n06r223 : PLift (RootOK F_n06r223 I_n06r223 = true) := ⟨by decide +kernel⟩
private def c_n06w421 : PLift ((go 2 F_n06r223 (pp F_n06r223) (ps F_n06r223) 619 0 I_n06r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n222 : Ext F_n06r223 619 0 2 :=
  (runD V_n06r223.down c_n06w421.down (by decide) (by decide))

private def F_n06r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (617, 3)]
private def I_n06r224 : List (ℕ × ℕ) := [(0, 1), (3, 13181127197892), (13181127197894, 13181127197895), (13243997096505, 13243997096506), (13243997096508, 26425124294397), (26425124294399, 26425124294400)]
private def V_n06r224 : PLift (RootOK F_n06r224 I_n06r224 = true) := ⟨by decide +kernel⟩
private def c_n06w422 : PLift ((go 2 F_n06r224 (pp F_n06r224) (ps F_n06r224) 619 0 I_n06r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n223 : Ext F_n06r224 619 0 2 :=
  (runD V_n06r224.down c_n06w422.down (by decide) (by decide))

private def F_n06r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (619, 1)]
private def I_n06r225 : List (ℕ × ℕ) := [(0, 1), (3, 34736082), (34736084, 34736085), (34902315, 34902316), (34902318, 69638397), (69638399, 69638400)]
private def V_n06r225 : PLift (RootOK F_n06r225 I_n06r225 = true) := ⟨by decide +kernel⟩
private def c_n06w423 : PLift ((go 2 F_n06r225 (pp F_n06r225) (ps F_n06r225) 621 0 I_n06r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n224 : Ext F_n06r225 621 0 2 :=
  (runD V_n06r225.down c_n06w423.down (by decide) (by decide))

private def F_n06r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (619, 2)]
private def I_n06r226 : List (ℕ × ℕ) := [(0, 1), (3, 21501748932), (21501748934, 21501748935), (21604532985, 21604532986), (21604532988, 43106281917), (43106281919, 43106281920)]
private def V_n06r226 : PLift (RootOK F_n06r226 I_n06r226 = true) := ⟨by decide +kernel⟩
private def c_n06w424 : PLift ((go 2 F_n06r226 (pp F_n06r226) (ps F_n06r226) 621 0 I_n06r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n225 : Ext F_n06r226 621 0 2 :=
  (runD V_n06r226.down c_n06w424.down (by decide) (by decide))

private def F_n06r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (619, 3)]
private def I_n06r227 : List (ℕ × ℕ) := [(0, 1), (3, 13309582703082), (13309582703084, 13309582703085), (13373205917715, 13373205917716), (13373205917718, 26682788620797), (26682788620799, 26682788620800)]
private def V_n06r227 : PLift (RootOK F_n06r227 I_n06r227 = true) := ⟨by decide +kernel⟩
private def c_n06w425 : PLift ((go 2 F_n06r227 (pp F_n06r227) (ps F_n06r227) 621 0 I_n06r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n226 : Ext F_n06r227 621 0 2 :=
  (runD V_n06r227.down c_n06w425.down (by decide) (by decide))

private def c_n06w426 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 621 631 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n06r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (631, 1)]
private def I_n06r228 : List (ℕ × ℕ) := [(0, 1), (3, 35407302), (35407304, 35407305), (35578935, 35578936), (35578938, 70986237), (70986239, 70986240)]
private def V_n06r228 : PLift (RootOK F_n06r228 I_n06r228 = true) := ⟨by decide +kernel⟩
private def c_n06w427 : PLift ((go 2 F_n06r228 (pp F_n06r228) (ps F_n06r228) 633 0 I_n06r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n227 : Ext F_n06r228 633 0 2 :=
  (runD V_n06r228.down c_n06w427.down (by decide) (by decide))

private def F_n06r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (631, 2)]
private def I_n06r229 : List (ℕ × ℕ) := [(0, 1), (3, 22342121772), (22342121774, 22342121775), (22450307985, 22450307986), (22450307988, 44792429757), (44792429759, 44792429760)]
private def V_n06r229 : PLift (RootOK F_n06r229 I_n06r229 = true) := ⟨by decide +kernel⟩
private def c_n06w428 : PLift ((go 2 F_n06r229 (pp F_n06r229) (ps F_n06r229) 633 0 I_n06r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n228 : Ext F_n06r229 633 0 2 :=
  (runD V_n06r229.down c_n06w428.down (by decide) (by decide))

private def F_n06r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 1), (631, 3)]
private def I_n06r230 : List (ℕ × ℕ) := [(0, 1), (3, 14097878952342), (14097878952344, 14097878952345), (14166144338535, 14166144338536), (14166144338538, 28264023290877), (28264023290879, 28264023290880)]
private def V_n06r230 : PLift (RootOK F_n06r230 I_n06r230 = true) := ⟨by decide +kernel⟩
private def c_n06w429 : PLift ((go 2 F_n06r230 (pp F_n06r230) (ps F_n06r230) 633 0 I_n06r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n229 : Ext F_n06r230 633 0 2 :=
  (runD V_n06r230.down c_n06w429.down (by decide) (by decide))

private def c_n06w430 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 633 643 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w431 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 643 647 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w432 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 647 653 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w433 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 653 659 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w434 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 659 661 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w435 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 661 673 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w436 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 673 677 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w437 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 677 683 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w438 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 683 701 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w439 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 701 727 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n06w440 : PLift ((go 3 F_n06r0 (pp F_n06r0) (ps F_n06r0) 727 0 I_n06r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n06n230 : Ext F_n06r0 181 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 251) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n0, n06n1, n06n2, n06n3]) (by decide)) (runD V_n06r0.down c_n06w101.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 257) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n4, n06n5, n06n6, n06n7]) (by decide)) (runD V_n06r0.down c_n06w122.down (by decide) (by decide))) (ext_split (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n8, n06n9, n06n10, n06n11]) (by decide)) (runD V_n06r0.down c_n06w134.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n12, n06n13, n06n14, n06n15]) (by decide)) (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n16, n06n17, n06n18, n06n19]) (by decide))) (ext_split (runD V_n06r0.down c_n06w153.down (by decide) (by decide)) (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n20, n06n21, n06n22, n06n23]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w161.down (by decide) (by decide)) (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n24, n06n25, n06n26, n06n27]) (by decide))) (ext_split (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n28, n06n29, n06n30, n06n31]) (by decide)) (runD V_n06r0.down c_n06w176.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n32, n06n33, n06n34, n06n35]) (by decide)) (runD V_n06r0.down c_n06w183.down (by decide) (by decide))) (ext_split (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n36, n06n37, n06n38, n06n39]) (by decide)) (runD V_n06r0.down c_n06w190.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n40, n06n41, n06n42, n06n43]) (by decide)) (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n44, n06n45, n06n46, n06n47]) (by decide))) (ext_split (runD V_n06r0.down c_n06w201.down (by decide) (by decide)) (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n48, n06n49, n06n50, n06n51]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w207.down (by decide) (by decide)) (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n52, n06n53, n06n54, n06n55]) (by decide))) (ext_split (runD V_n06r0.down c_n06w213.down (by decide) (by decide)) (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n56, n06n57, n06n58, n06n59]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w218.down (by decide) (by decide)) (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n60, n06n61, n06n62, n06n63]) (by decide))) (ext_split (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n64, n06n65, n06n66, n06n67]) (by decide)) (runD V_n06r0.down c_n06w228.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n68, n06n69, n06n70, n06n71]) (by decide)) (ext_split (runD V_n06r0.down c_n06w233.down (by decide) (by decide)) (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n72, n06n73, n06n74, n06n75]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w239.down (by decide) (by decide)) (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n76, n06n77, n06n78, n06n79]) (by decide))) (ext_split (runD V_n06r0.down c_n06w244.down (by decide) (by decide)) (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n80, n06n81, n06n82, n06n83]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w250.down (by decide) (by decide)) (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n84, n06n85, n06n86, n06n87]) (by decide))) (ext_split (runD V_n06r0.down c_n06w255.down (by decide) (by decide)) (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n88, n06n89, n06n90, n06n91]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w260.down (by decide) (by decide)) (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n92, n06n93, n06n94, n06n95]) (by decide))) (ext_split (runD V_n06r0.down c_n06w265.down (by decide) (by decide)) (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n96, n06n97, n06n98, n06n99]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w270.down (by decide) (by decide)) (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n100, n06n101, n06n102, n06n103]) (by decide))) (ext_split (runD V_n06r0.down c_n06w275.down (by decide) (by decide)) (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n104, n06n105, n06n106, n06n107]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w280.down (by decide) (by decide)) (ext_peel (p := 419) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n108, n06n109, n06n110, n06n111]) (by decide))) (ext_split (ext_peel (p := 421) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n112, n06n113, n06n114, n06n115]) (by decide)) (runD V_n06r0.down c_n06w289.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 431) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n116, n06n117, n06n118, n06n119]) (by decide)) (ext_peel (p := 433) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n120, n06n121, n06n122, n06n123]) (by decide))) (ext_split (runD V_n06r0.down c_n06w298.down (by decide) (by decide)) (ext_peel (p := 439) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n124, n06n125, n06n126, n06n127]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w303.down (by decide) (by decide)) (ext_peel (p := 443) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n128, n06n129, n06n130, n06n131]) (by decide))) (ext_split (runD V_n06r0.down c_n06w308.down (by decide) (by decide)) (ext_peel (p := 449) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n132, n06n133, n06n134, n06n135]) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w313.down (by decide) (by decide)) (ext_split (ext_peel (p := 457) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n136, n06n137, n06n138, n06n139]) (by decide)) (runD V_n06r0.down c_n06w318.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 461) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n140, n06n141, n06n142, n06n143]) (by decide)) (ext_peel (p := 463) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n144, n06n145, n06n146, n06n147]) (by decide))) (ext_split (runD V_n06r0.down c_n06w327.down (by decide) (by decide)) (ext_peel (p := 467) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n148, n06n149, n06n150, n06n151]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w332.down (by decide) (by decide)) (ext_peel (p := 479) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n152, n06n153, n06n154, n06n155]) (by decide))) (ext_split (runD V_n06r0.down c_n06w337.down (by decide) (by decide)) (ext_peel (p := 487) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n156, n06n157, n06n158, n06n159]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w342.down (by decide) (by decide)) (ext_peel (p := 491) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n160, n06n161, n06n162, n06n163]) (by decide))) (ext_split (runD V_n06r0.down c_n06w347.down (by decide) (by decide)) (ext_peel (p := 499) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n164, n06n165, n06n166, n06n167]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w352.down (by decide) (by decide)) (ext_peel (p := 503) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n168, n06n169, n06n170, n06n171]) (by decide))) (ext_split (runD V_n06r0.down c_n06w357.down (by decide) (by decide)) (ext_peel (p := 509) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n172, n06n173, n06n174, n06n175]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w362.down (by decide) (by decide)) (ext_peel (p := 521) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n176, n06n177, n06n178]) (by decide))) (ext_split (ext_peel (p := 523) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n179, n06n180, n06n181]) (by decide)) (runD V_n06r0.down c_n06w369.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 541) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n182, n06n183, n06n184]) (by decide)) (runD V_n06r0.down c_n06w373.down (by decide) (by decide))) (ext_split (ext_peel (p := 547) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n185, n06n186, n06n187]) (by decide)) (runD V_n06r0.down c_n06w377.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 557) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n188, n06n189, n06n190]) (by decide)) (runD V_n06r0.down c_n06w381.down (by decide) (by decide))) (ext_split (ext_peel (p := 563) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n191, n06n192, n06n193]) (by decide)) (runD V_n06r0.down c_n06w385.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 569) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n194, n06n195, n06n196]) (by decide)) (ext_split (ext_peel (p := 571) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n197, n06n198, n06n199]) (by decide)) (runD V_n06r0.down c_n06w392.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 577) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n200, n06n201, n06n202]) (by decide)) (runD V_n06r0.down c_n06w396.down (by decide) (by decide))) (ext_split (ext_peel (p := 587) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n203, n06n204, n06n205]) (by decide)) (runD V_n06r0.down c_n06w400.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 593) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n206, n06n207, n06n208]) (by decide)) (runD V_n06r0.down c_n06w404.down (by decide) (by decide))) (ext_split (ext_peel (p := 599) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n209, n06n210, n06n211]) (by decide)) (ext_peel (p := 601) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n212, n06n213, n06n214]) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w411.down (by decide) (by decide)) (ext_peel (p := 607) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n215, n06n216, n06n217]) (by decide))) (ext_split (runD V_n06r0.down c_n06w415.down (by decide) (by decide)) (ext_peel (p := 613) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n218, n06n219, n06n220]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w419.down (by decide) (by decide)) (ext_peel (p := 617) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n221, n06n222, n06n223]) (by decide))) (ext_split (ext_peel (p := 619) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n224, n06n225, n06n226]) (by decide)) (runD V_n06r0.down c_n06w426.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 631) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n06n227, n06n228, n06n229]) (by decide)) (runD V_n06r0.down c_n06w430.down (by decide) (by decide))) (ext_split (runD V_n06r0.down c_n06w431.down (by decide) (by decide)) (runD V_n06r0.down c_n06w432.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n06r0.down c_n06w433.down (by decide) (by decide)) (runD V_n06r0.down c_n06w434.down (by decide) (by decide))) (ext_split (runD V_n06r0.down c_n06w435.down (by decide) (by decide)) (runD V_n06r0.down c_n06w436.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n06r0.down c_n06w437.down (by decide) (by decide)) (runD V_n06r0.down c_n06w438.down (by decide) (by decide))) (ext_split (runD V_n06r0.down c_n06w439.down (by decide) (by decide)) (runD V_n06r0.down c_n06w440.down (by decide) (by decide)))))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (179, 1, true)] 181 0 3 (10 ^ 21) :=
  linkI (p := 179) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n06n230)

end Erdos470S173Ln06

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1]
  exact Erdos470S173Ln06.k_0
