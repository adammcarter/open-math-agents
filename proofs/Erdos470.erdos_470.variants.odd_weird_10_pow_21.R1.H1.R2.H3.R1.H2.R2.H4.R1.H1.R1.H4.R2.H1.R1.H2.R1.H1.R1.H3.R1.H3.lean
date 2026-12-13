import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H3.R1.H3: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln14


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

private def F_n14r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2)]
private def I_n14r0 : List (ℕ × ℕ) := [(0, 1), (3, 16921314), (16921316, 16921317), (17101035, 17101036), (17101038, 34022349), (34022351, 34022352)]
private def V_n14r0 : PLift (RootOK F_n14r0 I_n14r0 = true) := ⟨by decide +kernel⟩
private def c_n14w0 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 235 239 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (239, 1)]
private def I_n14r1 : List (ℕ × ℕ) := [(0, 1), (3, 4078217112), (4078217114, 4078217115), (4087147365, 4087147366), (4087147368, 8165364477), (8165364479, 8165364480)]
private def V_n14r1 : PLift (RootOK F_n14r1 I_n14r1 = true) := ⟨by decide +kernel⟩
private def c_n14w1 : PLift ((go 2 F_n14r1 (pp F_n14r1) (ps F_n14r1) 241 0 I_n14r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n0 : Ext F_n14r1 241 0 2 :=
  (runD V_n14r1.down c_n14w1.down (by decide) (by decide))

private def F_n14r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (239, 2)]
private def I_n14r2 : List (ℕ × ℕ) := [(0, 1), (3, 974727912834), (974727912836, 974727912837), (976828220235, 976828220236), (976828220238, 1951556133069), (1951556133071, 1951556133072)]
private def V_n14r2 : PLift (RootOK F_n14r2 I_n14r2 = true) := ⟨by decide +kernel⟩
private def c_n14w2 : PLift ((go 2 F_n14r2 (pp F_n14r2) (ps F_n14r2) 241 0 I_n14r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n1 : Ext F_n14r2 241 0 2 :=
  (runD V_n14r2.down c_n14w2.down (by decide) (by decide))

private def F_n14r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (239, 3)]
private def I_n14r3 : List (ℕ × ℕ) := [(0, 1), (3, 232960005190392), (232960005190394, 232960005190395), (233461944636165, 233461944636166), (233461944636168, 466421949826557), (466421949826559, 466421949826560)]
private def V_n14r3 : PLift (RootOK F_n14r3 I_n14r3 = true) := ⟨by decide +kernel⟩
private def c_n14w3 : PLift ((go 2 F_n14r3 (pp F_n14r3) (ps F_n14r3) 241 0 I_n14r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n2 : Ext F_n14r3 241 0 2 :=
  (runD V_n14r3.down c_n14w3.down (by decide) (by decide))

private def F_n14r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (241, 1)]
private def I_n14r4 : List (ℕ × ℕ) := [(0, 1), (3, 4112059746), (4112059748, 4112059749), (4121349435, 4121349436), (4121349438, 8233409181), (8233409183, 8233409184)]
private def V_n14r4 : PLift (RootOK F_n14r4 I_n14r4 = true) := ⟨by decide +kernel⟩
private def c_n14w4 : PLift ((go 2 F_n14r4 (pp F_n14r4) (ps F_n14r4) 243 0 I_n14r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n3 : Ext F_n14r4 243 0 2 :=
  (runD V_n14r4.down c_n14w4.down (by decide) (by decide))

private def F_n14r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (241, 2)]
private def I_n14r5 : List (ℕ × ℕ) := [(0, 1), (3, 991040421858), (991040421860, 991040421861), (993245213835, 993245213836), (993245213838, 1984285635693), (1984285635695, 1984285635696)]
private def V_n14r5 : PLift (RootOK F_n14r5 I_n14r5 = true) := ⟨by decide +kernel⟩
private def c_n14w5 : PLift ((go 2 F_n14r5 (pp F_n14r5) (ps F_n14r5) 243 0 I_n14r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n4 : Ext F_n14r5 243 0 2 :=
  (runD V_n14r5.down c_n14w5.down (by decide) (by decide))

private def F_n14r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (241, 3)]
private def I_n14r6 : List (ℕ × ℕ) := [(0, 1), (3, 238840775690850), (238840775690852, 238840775690853), (239372096534235, 239372096534236), (239372096534238, 478212872225085), (478212872225087, 478212872225088)]
private def V_n14r6 : PLift (RootOK F_n14r6 I_n14r6 = true) := ⟨by decide +kernel⟩
private def c_n14w6 : PLift ((go 2 F_n14r6 (pp F_n14r6) (ps F_n14r6) 243 0 I_n14r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n5 : Ext F_n14r6 243 0 2 :=
  (runD V_n14r6.down c_n14w6.down (by decide) (by decide))

private def c_n14w7 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 243 251 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (251, 1)]
private def I_n14r7 : List (ℕ × ℕ) := [(0, 1), (3, 4281272916), (4281272918, 4281272919), (4292359785, 4292359786), (4292359788, 8573632701), (8573632703, 8573632704)]
private def V_n14r7 : PLift (RootOK F_n14r7 I_n14r7 = true) := ⟨by decide +kernel⟩
private def c_n14w8 : PLift ((go 2 F_n14r7 (pp F_n14r7) (ps F_n14r7) 253 0 I_n14r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n6 : Ext F_n14r7 253 0 2 :=
  (runD V_n14r7.down c_n14w8.down (by decide) (by decide))

private def F_n14r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (251, 2)]
private def I_n14r8 : List (ℕ × ℕ) := [(0, 1), (3, 1074633525018), (1074633525020, 1074633525021), (1077382306035, 1077382306036), (1077382306038, 2152015831053), (2152015831055, 2152015831056)]
private def V_n14r8 : PLift (RootOK F_n14r8 I_n14r8 = true) := ⟨by decide +kernel⟩
private def c_n14w9 : PLift ((go 2 F_n14r8 (pp F_n14r8) (ps F_n14r8) 253 0 I_n14r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n7 : Ext F_n14r8 253 0 2 :=
  (runD V_n14r8.down c_n14w9.down (by decide) (by decide))

private def F_n14r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (251, 3)]
private def I_n14r9 : List (ℕ × ℕ) := [(0, 1), (3, 269733048802620), (269733048802622, 269733048802623), (270422958814785, 270422958814786), (270422958814788, 540156007617405), (540156007617407, 540156007617408)]
private def V_n14r9 : PLift (RootOK F_n14r9 I_n14r9 = true) := ⟨by decide +kernel⟩
private def c_n14w10 : PLift ((go 2 F_n14r9 (pp F_n14r9) (ps F_n14r9) 253 0 I_n14r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n8 : Ext F_n14r9 253 0 2 :=
  (runD V_n14r9.down c_n14w10.down (by decide) (by decide))

private def c_n14w11 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 253 257 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (257, 1)]
private def I_n14r10 : List (ℕ × ℕ) := [(0, 1), (3, 4382800818), (4382800820, 4382800821), (4394965995, 4394965996), (4394965998, 8777766813), (8777766815, 8777766816)]
private def V_n14r10 : PLift (RootOK F_n14r10 I_n14r10 = true) := ⟨by decide +kernel⟩
private def c_n14w12 : PLift ((go 2 F_n14r10 (pp F_n14r10) (ps F_n14r10) 259 0 I_n14r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n9 : Ext F_n14r10 259 0 2 :=
  (runD V_n14r10.down c_n14w12.down (by decide) (by decide))

private def F_n14r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (257, 2)]
private def I_n14r11 : List (ℕ × ℕ) := [(0, 1), (3, 1126413833346), (1126413833348, 1126413833349), (1129506260715, 1129506260716), (1129506260718, 2255920094061), (2255920094063, 2255920094064)]
private def V_n14r11 : PLift (RootOK F_n14r11 I_n14r11 = true) := ⟨by decide +kernel⟩
private def c_n14w13 : PLift ((go 2 F_n14r11 (pp F_n14r11) (ps F_n14r11) 259 0 I_n14r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n10 : Ext F_n14r11 259 0 2 :=
  (runD V_n14r11.down c_n14w13.down (by decide) (by decide))

private def F_n14r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (257, 3)]
private def I_n14r12 : List (ℕ × ℕ) := [(0, 1), (3, 289488389193042), (289488389193044, 289488389193045), (290283109003755, 290283109003756), (290283109003758, 579771498196797), (579771498196799, 579771498196800)]
private def V_n14r12 : PLift (RootOK F_n14r12 I_n14r12 = true) := ⟨by decide +kernel⟩
private def c_n14w14 : PLift ((go 2 F_n14r12 (pp F_n14r12) (ps F_n14r12) 259 0 I_n14r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n11 : Ext F_n14r12 259 0 2 :=
  (runD V_n14r12.down c_n14w14.down (by decide) (by decide))

private def c_n14w15 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 259 263 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (263, 1)]
private def I_n14r13 : List (ℕ × ℕ) := [(0, 1), (3, 4484328720), (4484328722, 4484328723), (4497572205, 4497572206), (4497572208, 8981900925), (8981900927, 8981900928)]
private def V_n14r13 : PLift (RootOK F_n14r13 I_n14r13 = true) := ⟨by decide +kernel⟩
private def c_n14w16 : PLift ((go 2 F_n14r13 (pp F_n14r13) (ps F_n14r13) 265 0 I_n14r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n12 : Ext F_n14r13 265 0 2 :=
  (runD V_n14r13.down c_n14w16.down (by decide) (by decide))

private def F_n14r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (263, 2)]
private def I_n14r14 : List (ℕ × ℕ) := [(0, 1), (3, 1179412476498), (1179412476500, 1179412476501), (1182861489915, 1182861489916), (1182861489918, 2362273966413), (2362273966415, 2362273966416)]
private def V_n14r14 : PLift (RootOK F_n14r14 I_n14r14 = true) := ⟨by decide +kernel⟩
private def c_n14w17 : PLift ((go 2 F_n14r14 (pp F_n14r14) (ps F_n14r14) 265 0 I_n14r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n13 : Ext F_n14r14 265 0 2 :=
  (runD V_n14r14.down c_n14w17.down (by decide) (by decide))

private def F_n14r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (263, 3)]
private def I_n14r15 : List (ℕ × ℕ) := [(0, 1), (3, 310185515342112), (310185515342114, 310185515342115), (311092571847645, 311092571847646), (311092571847648, 621278087189757), (621278087189759, 621278087189760)]
private def V_n14r15 : PLift (RootOK F_n14r15 I_n14r15 = true) := ⟨by decide +kernel⟩
private def c_n14w18 : PLift ((go 2 F_n14r15 (pp F_n14r15) (ps F_n14r15) 265 0 I_n14r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n14 : Ext F_n14r15 265 0 2 :=
  (runD V_n14r15.down c_n14w18.down (by decide) (by decide))

private def c_n14w19 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 265 269 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (269, 1)]
private def I_n14r16 : List (ℕ × ℕ) := [(0, 1), (3, 4585856622), (4585856624, 4585856625), (4600178415, 4600178416), (4600178418, 9186035037), (9186035039, 9186035040)]
private def V_n14r16 : PLift (RootOK F_n14r16 I_n14r16 = true) := ⟨by decide +kernel⟩
private def c_n14w20 : PLift ((go 2 F_n14r16 (pp F_n14r16) (ps F_n14r16) 271 0 I_n14r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n15 : Ext F_n14r16 271 0 2 :=
  (runD V_n14r16.down c_n14w20.down (by decide) (by decide))

private def F_n14r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (269, 2)]
private def I_n14r17 : List (ℕ × ℕ) := [(0, 1), (3, 1233629454474), (1233629454476, 1233629454477), (1237447993635, 1237447993636), (1237447993638, 2471077448109), (2471077448111, 2471077448112)]
private def V_n14r17 : PLift (RootOK F_n14r17 I_n14r17 = true) := ⟨by decide +kernel⟩
private def c_n14w21 : PLift ((go 2 F_n14r17 (pp F_n14r17) (ps F_n14r17) 271 0 I_n14r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n16 : Ext F_n14r17 271 0 2 :=
  (runD V_n14r17.down c_n14w21.down (by decide) (by decide))

private def F_n14r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (269, 3)]
private def I_n14r18 : List (ℕ × ℕ) := [(0, 1), (3, 331846357276662), (331846357276664, 331846357276665), (332873510287815, 332873510287816), (332873510287818, 664719867564477), (664719867564479, 664719867564480)]
private def V_n14r18 : PLift (RootOK F_n14r18 I_n14r18 = true) := ⟨by decide +kernel⟩
private def c_n14w22 : PLift ((go 2 F_n14r18 (pp F_n14r18) (ps F_n14r18) 271 0 I_n14r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n17 : Ext F_n14r18 271 0 2 :=
  (runD V_n14r18.down c_n14w22.down (by decide) (by decide))

private def F_n14r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (271, 1)]
private def I_n14r19 : List (ℕ × ℕ) := [(0, 1), (3, 4619699256), (4619699258, 4619699259), (4634380485, 4634380486), (4634380488, 9254079741), (9254079743, 9254079744)]
private def V_n14r19 : PLift (RootOK F_n14r19 I_n14r19 = true) := ⟨by decide +kernel⟩
private def c_n14w23 : PLift ((go 2 F_n14r19 (pp F_n14r19) (ps F_n14r19) 273 0 I_n14r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n18 : Ext F_n14r19 273 0 2 :=
  (runD V_n14r19.down c_n14w23.down (by decide) (by decide))

private def F_n14r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (271, 2)]
private def I_n14r20 : List (ℕ × ℕ) := [(0, 1), (3, 1251972521538), (1251972521540, 1251972521541), (1255917111435, 1255917111436), (1255917111438, 2507889632973), (2507889632975, 2507889632976)]
private def V_n14r20 : PLift (RootOK F_n14r20 I_n14r20 = true) := ⟨by decide +kernel⟩
private def c_n14w24 : PLift ((go 2 F_n14r20 (pp F_n14r20) (ps F_n14r20) 273 0 I_n14r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n19 : Ext F_n14r20 273 0 2 :=
  (runD V_n14r20.down c_n14w24.down (by decide) (by decide))

private def F_n14r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (271, 3)]
private def I_n14r21 : List (ℕ × ℕ) := [(0, 1), (3, 339284587359960), (339284587359962, 339284587359963), (340353537198885, 340353537198886), (340353537198888, 679638124558845), (679638124558847, 679638124558848)]
private def V_n14r21 : PLift (RootOK F_n14r21 I_n14r21 = true) := ⟨by decide +kernel⟩
private def c_n14w25 : PLift ((go 2 F_n14r21 (pp F_n14r21) (ps F_n14r21) 273 0 I_n14r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n20 : Ext F_n14r21 273 0 2 :=
  (runD V_n14r21.down c_n14w25.down (by decide) (by decide))

private def c_n14w26 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 273 277 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (277, 1)]
private def I_n14r22 : List (ℕ × ℕ) := [(0, 1), (3, 4721227158), (4721227160, 4721227161), (4736986695, 4736986696), (4736986698, 9458213853), (9458213855, 9458213856)]
private def V_n14r22 : PLift (RootOK F_n14r22 I_n14r22 = true) := ⟨by decide +kernel⟩
private def c_n14w27 : PLift ((go 2 F_n14r22 (pp F_n14r22) (ps F_n14r22) 279 0 I_n14r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n21 : Ext F_n14r22 279 0 2 :=
  (runD V_n14r22.down c_n14w27.down (by decide) (by decide))

private def F_n14r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (277, 2)]
private def I_n14r23 : List (ℕ × ℕ) := [(0, 1), (3, 1307813945946), (1307813945948, 1307813945949), (1312145314515, 1312145314516), (1312145314518, 2619959260461), (2619959260463, 2619959260464)]
private def V_n14r23 : PLift (RootOK F_n14r23 I_n14r23 = true) := ⟨by decide +kernel⟩
private def c_n14w28 : PLift ((go 2 F_n14r23 (pp F_n14r23) (ps F_n14r23) 279 0 I_n14r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n22 : Ext F_n14r23 279 0 2 :=
  (runD V_n14r23.down c_n14w28.down (by decide) (by decide))

private def F_n14r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (277, 3)]
private def I_n14r24 : List (ℕ × ℕ) := [(0, 1), (3, 362264497050222), (362264497050224, 362264497050225), (363464252120655, 363464252120656), (363464252120658, 725728749170877), (725728749170879, 725728749170880)]
private def V_n14r24 : PLift (RootOK F_n14r24 I_n14r24 = true) := ⟨by decide +kernel⟩
private def c_n14w29 : PLift ((go 2 F_n14r24 (pp F_n14r24) (ps F_n14r24) 279 0 I_n14r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n23 : Ext F_n14r24 279 0 2 :=
  (runD V_n14r24.down c_n14w29.down (by decide) (by decide))

private def c_n14w30 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 279 281 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (281, 1)]
private def I_n14r25 : List (ℕ × ℕ) := [(0, 1), (3, 4788912426), (4788912428, 4788912429), (4805390835, 4805390836), (4805390838, 9594303261), (9594303263, 9594303264)]
private def V_n14r25 : PLift (RootOK F_n14r25 I_n14r25 = true) := ⟨by decide +kernel⟩
private def c_n14w31 : PLift ((go 2 F_n14r25 (pp F_n14r25) (ps F_n14r25) 283 0 I_n14r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n24 : Ext F_n14r25 283 0 2 :=
  (runD V_n14r25.down c_n14w31.down (by decide) (by decide))

private def F_n14r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (281, 2)]
private def I_n14r26 : List (ℕ × ℕ) := [(0, 1), (3, 1345718414898), (1345718414900, 1345718414901), (1350314824635, 1350314824636), (1350314824638, 2696033239533), (2696033239535, 2696033239536)]
private def V_n14r26 : PLift (RootOK F_n14r26 I_n14r26 = true) := ⟨by decide +kernel⟩
private def c_n14w32 : PLift ((go 2 F_n14r26 (pp F_n14r26) (ps F_n14r26) 283 0 I_n14r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n25 : Ext F_n14r26 283 0 2 :=
  (runD V_n14r26.down c_n14w32.down (by decide) (by decide))

private def F_n14r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (281, 3)]
private def I_n14r27 : List (ℕ × ℕ) := [(0, 1), (3, 378146908609530), (378146908609532, 378146908609533), (379438465722435, 379438465722436), (379438465722438, 757585374331965), (757585374331967, 757585374331968)]
private def V_n14r27 : PLift (RootOK F_n14r27 I_n14r27 = true) := ⟨by decide +kernel⟩
private def c_n14w33 : PLift ((go 2 F_n14r27 (pp F_n14r27) (ps F_n14r27) 283 0 I_n14r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n26 : Ext F_n14r27 283 0 2 :=
  (runD V_n14r27.down c_n14w33.down (by decide) (by decide))

private def F_n14r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (283, 1)]
private def I_n14r28 : List (ℕ × ℕ) := [(0, 1), (3, 4822755060), (4822755062, 4822755063), (4839592905, 4839592906), (4839592908, 9662347965), (9662347967, 9662347968)]
private def V_n14r28 : PLift (RootOK F_n14r28 I_n14r28 = true) := ⟨by decide +kernel⟩
private def c_n14w34 : PLift ((go 2 F_n14r28 (pp F_n14r28) (ps F_n14r28) 285 0 I_n14r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n27 : Ext F_n14r28 285 0 2 :=
  (runD V_n14r28.down c_n14w34.down (by decide) (by decide))

private def F_n14r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (283, 2)]
private def I_n14r29 : List (ℕ × ℕ) := [(0, 1), (3, 1364873705178), (1364873705180, 1364873705181), (1369604792115, 1369604792116), (1369604792118, 2734478497293), (2734478497295, 2734478497296)]
private def V_n14r29 : PLift (RootOK F_n14r29 I_n14r29 = true) := ⟨by decide +kernel⟩
private def c_n14w35 : PLift ((go 2 F_n14r29 (pp F_n14r29) (ps F_n14r29) 285 0 I_n14r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n28 : Ext F_n14r29 285 0 2 :=
  (runD V_n14r29.down c_n14w35.down (by decide) (by decide))

private def F_n14r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (283, 3)]
private def I_n14r30 : List (ℕ × ℕ) := [(0, 1), (3, 386259292588572), (386259292588574, 386259292588575), (387598156168545, 387598156168546), (387598156168548, 773857448757117), (773857448757119, 773857448757120)]
private def V_n14r30 : PLift (RootOK F_n14r30 I_n14r30 = true) := ⟨by decide +kernel⟩
private def c_n14w36 : PLift ((go 2 F_n14r30 (pp F_n14r30) (ps F_n14r30) 285 0 I_n14r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n29 : Ext F_n14r30 285 0 2 :=
  (runD V_n14r30.down c_n14w36.down (by decide) (by decide))

private def c_n14w37 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 285 293 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (293, 1)]
private def I_n14r31 : List (ℕ × ℕ) := [(0, 1), (3, 4991968230), (4991968232, 4991968233), (5010603255, 5010603256), (5010603258, 10002571485), (10002571487, 10002571488)]
private def V_n14r31 : PLift (RootOK F_n14r31 I_n14r31 = true) := ⟨by decide +kernel⟩
private def c_n14w38 : PLift ((go 2 F_n14r31 (pp F_n14r31) (ps F_n14r31) 295 0 I_n14r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n30 : Ext F_n14r31 295 0 2 :=
  (runD V_n14r31.down c_n14w38.down (by decide) (by decide))

private def F_n14r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (293, 2)]
private def I_n14r32 : List (ℕ × ℕ) := [(0, 1), (3, 1462680714618), (1462680714620, 1462680714621), (1468106753715, 1468106753716), (1468106753718, 2930787468333), (2930787468335, 2930787468336)]
private def V_n14r32 : PLift (RootOK F_n14r32 I_n14r32 = true) := ⟨by decide +kernel⟩
private def c_n14w39 : PLift ((go 2 F_n14r32 (pp F_n14r32) (ps F_n14r32) 295 0 I_n14r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n31 : Ext F_n14r32 295 0 2 :=
  (runD V_n14r32.down c_n14w39.down (by decide) (by decide))

private def F_n14r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (293, 3)]
private def I_n14r33 : List (ℕ × ℕ) := [(0, 1), (3, 428565483406302), (428565483406304, 428565483406305), (430155278838495, 430155278838496), (430155278838498, 858720762244797), (858720762244799, 858720762244800)]
private def V_n14r33 : PLift (RootOK F_n14r33 I_n14r33 = true) := ⟨by decide +kernel⟩
private def c_n14w40 : PLift ((go 2 F_n14r33 (pp F_n14r33) (ps F_n14r33) 295 0 I_n14r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n32 : Ext F_n14r33 295 0 2 :=
  (runD V_n14r33.down c_n14w40.down (by decide) (by decide))

private def c_n14w41 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 295 307 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (307, 1)]
private def I_n14r34 : List (ℕ × ℕ) := [(0, 1), (3, 5228866668), (5228866670, 5228866671), (5250017745, 5250017746), (5250017748, 10478884413), (10478884415, 10478884416)]
private def V_n14r34 : PLift (RootOK F_n14r34 I_n14r34 = true) := ⟨by decide +kernel⟩
private def c_n14w42 : PLift ((go 2 F_n14r34 (pp F_n14r34) (ps F_n14r34) 309 0 I_n14r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n33 : Ext F_n14r34 309 0 2 :=
  (runD V_n14r34.down c_n14w42.down (by decide) (by decide))

private def F_n14r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (307, 2)]
private def I_n14r35 : List (ℕ × ℕ) := [(0, 1), (3, 1605296090346), (1605296090348, 1605296090349), (1611755447715, 1611755447716), (1611755447718, 3217051538061), (3217051538063, 3217051538064)]
private def V_n14r35 : PLift (RootOK F_n14r35 I_n14r35 = true) := ⟨by decide +kernel⟩
private def c_n14w43 : PLift ((go 2 F_n14r35 (pp F_n14r35) (ps F_n14r35) 309 0 I_n14r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n34 : Ext F_n14r35 309 0 2 :=
  (runD V_n14r35.down c_n14w43.down (by decide) (by decide))

private def F_n14r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (307, 3)]
private def I_n14r36 : List (ℕ × ℕ) := [(0, 1), (3, 492825933759492), (492825933759494, 492825933759495), (494808922448505, 494808922448506), (494808922448508, 987634856207997), (987634856207999, 987634856208000)]
private def V_n14r36 : PLift (RootOK F_n14r36 I_n14r36 = true) := ⟨by decide +kernel⟩
private def c_n14w44 : PLift ((go 2 F_n14r36 (pp F_n14r36) (ps F_n14r36) 309 0 I_n14r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n35 : Ext F_n14r36 309 0 2 :=
  (runD V_n14r36.down c_n14w44.down (by decide) (by decide))

private def c_n14w45 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 309 311 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (311, 1)]
private def I_n14r37 : List (ℕ × ℕ) := [(0, 1), (3, 5296551936), (5296551938, 5296551939), (5318421885, 5318421886), (5318421888, 10614973821), (10614973823, 10614973824)]
private def V_n14r37 : PLift (RootOK F_n14r37 I_n14r37 = true) := ⟨by decide +kernel⟩
private def c_n14w46 : PLift ((go 2 F_n14r37 (pp F_n14r37) (ps F_n14r37) 313 0 I_n14r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n36 : Ext F_n14r37 313 0 2 :=
  (runD V_n14r37.down c_n14w46.down (by decide) (by decide))

private def F_n14r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (311, 2)]
private def I_n14r38 : List (ℕ × ℕ) := [(0, 1), (3, 1647261675378), (1647261675380, 1647261675381), (1654029206235, 1654029206236), (1654029206238, 3301290881613), (3301290881615, 3301290881616)]
private def V_n14r38 : PLift (RootOK F_n14r38 I_n14r38 = true) := ⟨by decide +kernel⟩
private def c_n14w47 : PLift ((go 2 F_n14r38 (pp F_n14r38) (ps F_n14r38) 313 0 I_n14r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n37 : Ext F_n14r38 313 0 2 :=
  (runD V_n14r38.down c_n14w47.down (by decide) (by decide))

private def F_n14r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (311, 3)]
private def I_n14r39 : List (ℕ × ℕ) := [(0, 1), (3, 512298415065840), (512298415065842, 512298415065843), (514403083139085, 514403083139086), (514403083139088, 1026701498204925), (1026701498204927, 1026701498204928)]
private def V_n14r39 : PLift (RootOK F_n14r39 I_n14r39 = true) := ⟨by decide +kernel⟩
private def c_n14w48 : PLift ((go 2 F_n14r39 (pp F_n14r39) (ps F_n14r39) 313 0 I_n14r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n38 : Ext F_n14r39 313 0 2 :=
  (runD V_n14r39.down c_n14w48.down (by decide) (by decide))

private def F_n14r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (313, 1)]
private def I_n14r40 : List (ℕ × ℕ) := [(0, 1), (3, 5330394570), (5330394572, 5330394573), (5352623955, 5352623956), (5352623958, 10683018525), (10683018527, 10683018528)]
private def V_n14r40 : PLift (RootOK F_n14r40 I_n14r40 = true) := ⟨by decide +kernel⟩
private def c_n14w49 : PLift ((go 2 F_n14r40 (pp F_n14r40) (ps F_n14r40) 315 0 I_n14r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n39 : Ext F_n14r40 315 0 2 :=
  (runD V_n14r40.down c_n14w49.down (by decide) (by decide))

private def F_n14r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (313, 2)]
private def I_n14r41 : List (ℕ × ℕ) := [(0, 1), (3, 1668447523698), (1668447523700, 1668447523701), (1675371297915, 1675371297916), (1675371297918, 3343818821613), (3343818821615, 3343818821616)]
private def V_n14r41 : PLift (RootOK F_n14r41 I_n14r41 = true) := ⟨by decide +kernel⟩
private def c_n14w50 : PLift ((go 2 F_n14r41 (pp F_n14r41) (ps F_n14r41) 315 0 I_n14r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n40 : Ext F_n14r41 315 0 2 :=
  (runD V_n14r41.down c_n14w50.down (by decide) (by decide))

private def F_n14r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (313, 3)]
private def I_n14r42 : List (ℕ × ℕ) := [(0, 1), (3, 522224108940762), (522224108940764, 522224108940765), (524391216247395, 524391216247396), (524391216247398, 1046615325188157), (1046615325188159, 1046615325188160)]
private def V_n14r42 : PLift (RootOK F_n14r42 I_n14r42 = true) := ⟨by decide +kernel⟩
private def c_n14w51 : PLift ((go 2 F_n14r42 (pp F_n14r42) (ps F_n14r42) 315 0 I_n14r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n41 : Ext F_n14r42 315 0 2 :=
  (runD V_n14r42.down c_n14w51.down (by decide) (by decide))

private def c_n14w52 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 315 317 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (317, 1)]
private def I_n14r43 : List (ℕ × ℕ) := [(0, 1), (3, 5398079838), (5398079840, 5398079841), (5421028095, 5421028096), (5421028098, 10819107933), (10819107935, 10819107936)]
private def V_n14r43 : PLift (RootOK F_n14r43 I_n14r43 = true) := ⟨by decide +kernel⟩
private def c_n14w53 : PLift ((go 2 F_n14r43 (pp F_n14r43) (ps F_n14r43) 319 0 I_n14r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n42 : Ext F_n14r43 319 0 2 :=
  (runD V_n14r43.down c_n14w53.down (by decide) (by decide))

private def F_n14r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (317, 2)]
private def I_n14r44 : List (ℕ × ℕ) := [(0, 1), (3, 1711225331946), (1711225331948, 1711225331949), (1718465906115, 1718465906116), (1718465906118, 3429691238061), (3429691238063, 3429691238064)]
private def V_n14r44 : PLift (RootOK F_n14r44 I_n14r44 = true) := ⟨by decide +kernel⟩
private def c_n14w54 : PLift ((go 2 F_n14r44 (pp F_n14r44) (ps F_n14r44) 319 0 I_n14r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n43 : Ext F_n14r44 319 0 2 :=
  (runD V_n14r44.down c_n14w54.down (by decide) (by decide))

private def F_n14r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (317, 3)]
private def I_n14r45 : List (ℕ × ℕ) := [(0, 1), (3, 542458464250182), (542458464250184, 542458464250185), (544753692238455, 544753692238456), (544753692238458, 1087212156488637), (1087212156488639, 1087212156488640)]
private def V_n14r45 : PLift (RootOK F_n14r45 I_n14r45 = true) := ⟨by decide +kernel⟩
private def c_n14w55 : PLift ((go 2 F_n14r45 (pp F_n14r45) (ps F_n14r45) 319 0 I_n14r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n44 : Ext F_n14r45 319 0 2 :=
  (runD V_n14r45.down c_n14w55.down (by decide) (by decide))

private def c_n14w56 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 319 331 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (331, 1)]
private def I_n14r46 : List (ℕ × ℕ) := [(0, 1), (3, 5634978276), (5634978278, 5634978279), (5660442585, 5660442586), (5660442588, 11295420861), (11295420863, 11295420864)]
private def V_n14r46 : PLift (RootOK F_n14r46 I_n14r46 = true) := ⟨by decide +kernel⟩
private def c_n14w57 : PLift ((go 2 F_n14r46 (pp F_n14r46) (ps F_n14r46) 333 0 I_n14r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n45 : Ext F_n14r46 333 0 2 :=
  (runD V_n14r46.down c_n14w57.down (by decide) (by decide))

private def F_n14r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (331, 2)]
private def I_n14r47 : List (ℕ × ℕ) := [(0, 1), (3, 1865211832698), (1865211832700, 1865211832701), (1873606495635, 1873606495636), (1873606495638, 3738818328333), (3738818328335, 3738818328336)]
private def V_n14r47 : PLift (RootOK F_n14r47 I_n14r47 = true) := ⟨by decide +kernel⟩
private def c_n14w58 : PLift ((go 2 F_n14r47 (pp F_n14r47) (ps F_n14r47) 333 0 I_n14r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n46 : Ext F_n14r47 333 0 2 :=
  (runD V_n14r47.down c_n14w58.down (by decide) (by decide))

private def F_n14r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (331, 3)]
private def I_n14r48 : List (ℕ × ℕ) := [(0, 1), (3, 617385150646380), (617385150646382, 617385150646383), (620163750055185, 620163750055186), (620163750055188, 1237548900701565), (1237548900701567, 1237548900701568)]
private def V_n14r48 : PLift (RootOK F_n14r48 I_n14r48 = true) := ⟨by decide +kernel⟩
private def c_n14w59 : PLift ((go 2 F_n14r48 (pp F_n14r48) (ps F_n14r48) 333 0 I_n14r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n47 : Ext F_n14r48 333 0 2 :=
  (runD V_n14r48.down c_n14w59.down (by decide) (by decide))

private def c_n14w60 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 333 337 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (337, 1)]
private def I_n14r49 : List (ℕ × ℕ) := [(0, 1), (3, 5736506178), (5736506180, 5736506181), (5763048795, 5763048796), (5763048798, 11499554973), (11499554975, 11499554976)]
private def V_n14r49 : PLift (RootOK F_n14r49 I_n14r49 = true) := ⟨by decide +kernel⟩
private def c_n14w61 : PLift ((go 2 F_n14r49 (pp F_n14r49) (ps F_n14r49) 339 0 I_n14r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n48 : Ext F_n14r49 339 0 2 :=
  (runD V_n14r49.down c_n14w61.down (by decide) (by decide))

private def F_n14r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (337, 2)]
private def I_n14r50 : List (ℕ × ℕ) := [(0, 1), (3, 1933236605346), (1933236605348, 1933236605349), (1942147443915, 1942147443916), (1942147443918, 3875384049261), (3875384049263, 3875384049264)]
private def V_n14r50 : PLift (RootOK F_n14r50 I_n14r50 = true) := ⟨by decide +kernel⟩
private def c_n14w62 : PLift ((go 2 F_n14r50 (pp F_n14r50) (ps F_n14r50) 339 0 I_n14r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n49 : Ext F_n14r50 339 0 2 :=
  (runD V_n14r50.down c_n14w62.down (by decide) (by decide))

private def F_n14r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (337, 3)]
private def I_n14r51 : List (ℕ × ℕ) := [(0, 1), (3, 651500770024962), (651500770024964, 651500770024965), (654503688599355, 654503688599356), (654503688599358, 1306004458624317), (1306004458624319, 1306004458624320)]
private def V_n14r51 : PLift (RootOK F_n14r51 I_n14r51 = true) := ⟨by decide +kernel⟩
private def c_n14w63 : PLift ((go 2 F_n14r51 (pp F_n14r51) (ps F_n14r51) 339 0 I_n14r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n50 : Ext F_n14r51 339 0 2 :=
  (runD V_n14r51.down c_n14w63.down (by decide) (by decide))

private def c_n14w64 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 339 347 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (347, 1)]
private def I_n14r52 : List (ℕ × ℕ) := [(0, 1), (3, 5905719348), (5905719350, 5905719351), (5934059145, 5934059146), (5934059148, 11839778493), (11839778495, 11839778496)]
private def V_n14r52 : PLift (RootOK F_n14r52 I_n14r52 = true) := ⟨by decide +kernel⟩
private def c_n14w65 : PLift ((go 2 F_n14r52 (pp F_n14r52) (ps F_n14r52) 349 0 I_n14r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n51 : Ext F_n14r52 349 0 2 :=
  (runD V_n14r52.down c_n14w65.down (by decide) (by decide))

private def F_n14r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (347, 2)]
private def I_n14r53 : List (ℕ × ℕ) := [(0, 1), (3, 2049318637146), (2049318637148, 2049318637149), (2059118523315, 2059118523316), (2059118523318, 4108437160461), (4108437160463, 4108437160464)]
private def V_n14r53 : PLift (RootOK F_n14r53 I_n14r53 = true) := ⟨by decide +kernel⟩
private def c_n14w66 : PLift ((go 2 F_n14r53 (pp F_n14r53) (ps F_n14r53) 349 0 I_n14r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n52 : Ext F_n14r53 349 0 2 :=
  (runD V_n14r53.down c_n14w66.down (by decide) (by decide))

private def F_n14r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (347, 3)]
private def I_n14r54 : List (ℕ × ℕ) := [(0, 1), (3, 711113601113052), (711113601113054, 711113601113055), (714514127590305, 714514127590306), (714514127590308, 1425627728703357), (1425627728703359, 1425627728703360)]
private def V_n14r54 : PLift (RootOK F_n14r54 I_n14r54 = true) := ⟨by decide +kernel⟩
private def c_n14w67 : PLift ((go 2 F_n14r54 (pp F_n14r54) (ps F_n14r54) 349 0 I_n14r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n53 : Ext F_n14r54 349 0 2 :=
  (runD V_n14r54.down c_n14w67.down (by decide) (by decide))

private def F_n14r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (349, 1)]
private def I_n14r55 : List (ℕ × ℕ) := [(0, 1), (3, 5939561982), (5939561984, 5939561985), (5968261215, 5968261216), (5968261218, 11907823197), (11907823199, 11907823200)]
private def V_n14r55 : PLift (RootOK F_n14r55 I_n14r55 = true) := ⟨by decide +kernel⟩
private def c_n14w68 : PLift ((go 2 F_n14r55 (pp F_n14r55) (ps F_n14r55) 351 0 I_n14r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n54 : Ext F_n14r55 351 0 2 :=
  (runD V_n14r55.down c_n14w68.down (by decide) (by decide))

private def F_n14r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (349, 2)]
private def I_n14r56 : List (ℕ × ℕ) := [(0, 1), (3, 2072941155114), (2072941155116, 2072941155117), (2082923164035, 2082923164036), (2082923164038, 4155864319149), (4155864319151, 4155864319152)]
private def V_n14r56 : PLift (RootOK F_n14r56 I_n14r56 = true) := ⟨by decide +kernel⟩
private def c_n14w69 : PLift ((go 2 F_n14r56 (pp F_n14r56) (ps F_n14r56) 351 0 I_n14r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n55 : Ext F_n14r56 351 0 2 :=
  (runD V_n14r56.down c_n14w69.down (by decide) (by decide))

private def F_n14r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (349, 3)]
private def I_n14r57 : List (ℕ × ℕ) := [(0, 1), (3, 723456497158182), (723456497158184, 723456497158185), (726940184248215, 726940184248216), (726940184248218, 1450396681406397), (1450396681406399, 1450396681406400)]
private def V_n14r57 : PLift (RootOK F_n14r57 I_n14r57 = true) := ⟨by decide +kernel⟩
private def c_n14w70 : PLift ((go 2 F_n14r57 (pp F_n14r57) (ps F_n14r57) 351 0 I_n14r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n56 : Ext F_n14r57 351 0 2 :=
  (runD V_n14r57.down c_n14w70.down (by decide) (by decide))

private def c_n14w71 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 351 353 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (353, 1)]
private def I_n14r58 : List (ℕ × ℕ) := [(0, 1), (3, 6007247250), (6007247252, 6007247253), (6036665355, 6036665356), (6036665358, 12043912605), (12043912607, 12043912608)]
private def V_n14r58 : PLift (RootOK F_n14r58 I_n14r58 = true) := ⟨by decide +kernel⟩
private def c_n14w72 : PLift ((go 2 F_n14r58 (pp F_n14r58) (ps F_n14r58) 355 0 I_n14r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n57 : Ext F_n14r58 355 0 2 :=
  (runD V_n14r58.down c_n14w72.down (by decide) (by decide))

private def F_n14r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (353, 2)]
private def I_n14r59 : List (ℕ × ℕ) := [(0, 1), (3, 2120592302658), (2120592302660, 2120592302661), (2130942870315, 2130942870316), (2130942870318, 4251535172973), (4251535172975, 4251535172976)]
private def V_n14r59 : PLift (RootOK F_n14r59 I_n14r59 = true) := ⟨by decide +kernel⟩
private def c_n14w73 : PLift ((go 2 F_n14r59 (pp F_n14r59) (ps F_n14r59) 355 0 I_n14r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n58 : Ext F_n14r59 355 0 2 :=
  (runD V_n14r59.down c_n14w73.down (by decide) (by decide))

private def F_n14r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (353, 3)]
private def I_n14r60 : List (ℕ × ℕ) := [(0, 1), (3, 748569116861682), (748569116861684, 748569116861685), (752222833221195, 752222833221196), (752222833221198, 1500791950082877), (1500791950082879, 1500791950082880)]
private def V_n14r60 : PLift (RootOK F_n14r60 I_n14r60 = true) := ⟨by decide +kernel⟩
private def c_n14w74 : PLift ((go 2 F_n14r60 (pp F_n14r60) (ps F_n14r60) 355 0 I_n14r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n59 : Ext F_n14r60 355 0 2 :=
  (runD V_n14r60.down c_n14w74.down (by decide) (by decide))

private def c_n14w75 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 355 359 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (359, 1)]
private def I_n14r61 : List (ℕ × ℕ) := [(0, 1), (3, 6108775152), (6108775154, 6108775155), (6139271565, 6139271566), (6139271568, 12248046717), (12248046719, 12248046720)]
private def V_n14r61 : PLift (RootOK F_n14r61 I_n14r61 = true) := ⟨by decide +kernel⟩
private def c_n14w76 : PLift ((go 2 F_n14r61 (pp F_n14r61) (ps F_n14r61) 361 0 I_n14r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n60 : Ext F_n14r61 361 0 2 :=
  (runD V_n14r61.down c_n14w76.down (by decide) (by decide))

private def F_n14r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (359, 2)]
private def I_n14r62 : List (ℕ × ℕ) := [(0, 1), (3, 2193084302994), (2193084302996, 2193084302997), (2203998491835, 2203998491836), (2203998491838, 4397082794829), (4397082794831, 4397082794832)]
private def V_n14r62 : PLift (RootOK F_n14r62 I_n14r62 = true) := ⟨by decide +kernel⟩
private def c_n14w77 : PLift ((go 2 F_n14r62 (pp F_n14r62) (ps F_n14r62) 361 0 I_n14r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n61 : Ext F_n14r62 361 0 2 :=
  (runD V_n14r62.down c_n14w77.down (by decide) (by decide))

private def F_n14r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (359, 3)]
private def I_n14r63 : List (ℕ × ℕ) := [(0, 1), (3, 787317298798272), (787317298798274, 787317298798275), (791235458568765, 791235458568766), (791235458568768, 1578552757367037), (1578552757367039, 1578552757367040)]
private def V_n14r63 : PLift (RootOK F_n14r63 I_n14r63 = true) := ⟨by decide +kernel⟩
private def c_n14w78 : PLift ((go 2 F_n14r63 (pp F_n14r63) (ps F_n14r63) 361 0 I_n14r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n62 : Ext F_n14r63 361 0 2 :=
  (runD V_n14r63.down c_n14w78.down (by decide) (by decide))

private def c_n14w79 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 361 367 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (367, 1)]
private def I_n14r64 : List (ℕ × ℕ) := [(0, 1), (3, 6244145688), (6244145690, 6244145691), (6276079845, 6276079846), (6276079848, 12520225533), (12520225535, 12520225536)]
private def V_n14r64 : PLift (RootOK F_n14r64 I_n14r64 = true) := ⟨by decide +kernel⟩
private def c_n14w80 : PLift ((go 2 F_n14r64 (pp F_n14r64) (ps F_n14r64) 369 0 I_n14r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n63 : Ext F_n14r64 369 0 2 :=
  (runD V_n14r64.down c_n14w80.down (by decide) (by decide))

private def F_n14r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (367, 2)]
private def I_n14r65 : List (ℕ × ℕ) := [(0, 1), (3, 2291635490946), (2291635490948, 2291635490949), (2303321303115, 2303321303116), (2303321303118, 4594956794061), (4594956794063, 4594956794064)]
private def V_n14r65 : PLift (RootOK F_n14r65 I_n14r65 = true) := ⟨by decide +kernel⟩
private def c_n14w81 : PLift ((go 2 F_n14r65 (pp F_n14r65) (ps F_n14r65) 369 0 I_n14r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n64 : Ext F_n14r65 369 0 2 :=
  (runD V_n14r65.down c_n14w81.down (by decide) (by decide))

private def F_n14r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (367, 3)]
private def I_n14r66 : List (ℕ × ℕ) := [(0, 1), (3, 841030259200632), (841030259200634, 841030259200635), (845318918243205, 845318918243206), (845318918243208, 1686349177443837), (1686349177443839, 1686349177443840)]
private def V_n14r66 : PLift (RootOK F_n14r66 I_n14r66 = true) := ⟨by decide +kernel⟩
private def c_n14w82 : PLift ((go 2 F_n14r66 (pp F_n14r66) (ps F_n14r66) 369 0 I_n14r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n65 : Ext F_n14r66 369 0 2 :=
  (runD V_n14r66.down c_n14w82.down (by decide) (by decide))

private def c_n14w83 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 369 373 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (373, 1)]
private def I_n14r67 : List (ℕ × ℕ) := [(0, 1), (3, 6345673590), (6345673592, 6345673593), (6378686055, 6378686056), (6378686058, 12724359645), (12724359647, 12724359648)]
private def V_n14r67 : PLift (RootOK F_n14r67 I_n14r67 = true) := ⟨by decide +kernel⟩
private def c_n14w84 : PLift ((go 2 F_n14r67 (pp F_n14r67) (ps F_n14r67) 375 0 I_n14r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n66 : Ext F_n14r67 375 0 2 :=
  (runD V_n14r67.down c_n14w84.down (by decide) (by decide))

private def F_n14r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (373, 2)]
private def I_n14r68 : List (ℕ × ℕ) := [(0, 1), (3, 2366970272538), (2366970272540, 2366970272541), (2379249898515, 2379249898516), (2379249898518, 4746220171053), (4746220171055, 4746220171056)]
private def V_n14r68 : PLift (RootOK F_n14r68 I_n14r68 = true) := ⟨by decide +kernel⟩
private def c_n14w85 : PLift ((go 2 F_n14r68 (pp F_n14r68) (ps F_n14r68) 375 0 I_n14r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n67 : Ext F_n14r68 375 0 2 :=
  (runD V_n14r68.down c_n14w85.down (by decide) (by decide))

private def F_n14r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (373, 3)]
private def I_n14r69 : List (ℕ × ℕ) := [(0, 1), (3, 882879945680142), (882879945680144, 882879945680145), (887460212146095, 887460212146096), (887460212146098, 1770340157826237), (1770340157826239, 1770340157826240)]
private def V_n14r69 : PLift (RootOK F_n14r69 I_n14r69 = true) := ⟨by decide +kernel⟩
private def c_n14w86 : PLift ((go 2 F_n14r69 (pp F_n14r69) (ps F_n14r69) 375 0 I_n14r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n68 : Ext F_n14r69 375 0 2 :=
  (runD V_n14r69.down c_n14w86.down (by decide) (by decide))

private def c_n14w87 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 375 379 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (379, 1)]
private def I_n14r70 : List (ℕ × ℕ) := [(0, 1), (3, 6447201492), (6447201494, 6447201495), (6481292265, 6481292266), (6481292268, 12928493757), (12928493759, 12928493760)]
private def V_n14r70 : PLift (RootOK F_n14r70 I_n14r70 = true) := ⟨by decide +kernel⟩
private def c_n14w88 : PLift ((go 2 F_n14r70 (pp F_n14r70) (ps F_n14r70) 381 0 I_n14r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n69 : Ext F_n14r70 381 0 2 :=
  (runD V_n14r70.down c_n14w88.down (by decide) (by decide))

private def F_n14r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (379, 2)]
private def I_n14r71 : List (ℕ × ℕ) := [(0, 1), (3, 2443523388954), (2443523388956, 2443523388957), (2456409768435, 2456409768436), (2456409768438, 4899933157389), (4899933157391, 4899933157392)]
private def V_n14r71 : PLift (RootOK F_n14r71 I_n14r71 = true) := ⟨by decide +kernel⟩
private def c_n14w89 : PLift ((go 2 F_n14r71 (pp F_n14r71) (ps F_n14r71) 381 0 I_n14r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n70 : Ext F_n14r71 381 0 2 :=
  (runD V_n14r71.down c_n14w89.down (by decide) (by decide))

private def F_n14r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (379, 3)]
private def I_n14r72 : List (ℕ × ℕ) := [(0, 1), (3, 926095398437052), (926095398437054, 926095398437055), (930979302236865, 930979302236866), (930979302236868, 1857074700673917), (1857074700673919, 1857074700673920)]
private def V_n14r72 : PLift (RootOK F_n14r72 I_n14r72 = true) := ⟨by decide +kernel⟩
private def c_n14w90 : PLift ((go 2 F_n14r72 (pp F_n14r72) (ps F_n14r72) 381 0 I_n14r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n71 : Ext F_n14r72 381 0 2 :=
  (runD V_n14r72.down c_n14w90.down (by decide) (by decide))

private def c_n14w91 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 381 383 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (383, 1)]
private def I_n14r73 : List (ℕ × ℕ) := [(0, 1), (3, 6514886760), (6514886762, 6514886763), (6549696405, 6549696406), (6549696408, 13064583165), (13064583167, 13064583168)]
private def V_n14r73 : PLift (RootOK F_n14r73 I_n14r73 = true) := ⟨by decide +kernel⟩
private def c_n14w92 : PLift ((go 2 F_n14r73 (pp F_n14r73) (ps F_n14r73) 385 0 I_n14r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n72 : Ext F_n14r73 385 0 2 :=
  (runD V_n14r73.down c_n14w92.down (by decide) (by decide))

private def F_n14r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (383, 2)]
private def I_n14r74 : List (ℕ × ℕ) := [(0, 1), (3, 2495235652578), (2495235652580, 2495235652581), (2508533723115, 2508533723116), (2508533723118, 5003769375693), (5003769375695, 5003769375696)]
private def V_n14r74 : PLift (RootOK F_n14r74 I_n14r74 = true) := ⟨by decide +kernel⟩
private def c_n14w93 : PLift ((go 2 F_n14r74 (pp F_n14r74) (ps F_n14r74) 385 0 I_n14r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n73 : Ext F_n14r74 385 0 2 :=
  (runD V_n14r74.down c_n14w93.down (by decide) (by decide))

private def F_n14r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (383, 3)]
private def I_n14r75 : List (ℕ × ℕ) := [(0, 1), (3, 955675288960872), (955675288960874, 955675288960875), (960768415953045, 960768415953046), (960768415953048, 1916443704913917), (1916443704913919, 1916443704913920)]
private def V_n14r75 : PLift (RootOK F_n14r75 I_n14r75 = true) := ⟨by decide +kernel⟩
private def c_n14w94 : PLift ((go 2 F_n14r75 (pp F_n14r75) (ps F_n14r75) 385 0 I_n14r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n74 : Ext F_n14r75 385 0 2 :=
  (runD V_n14r75.down c_n14w94.down (by decide) (by decide))

private def c_n14w95 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 385 389 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (389, 1)]
private def I_n14r76 : List (ℕ × ℕ) := [(0, 1), (3, 6616414662), (6616414664, 6616414665), (6652302615, 6652302616), (6652302618, 13268717277), (13268717279, 13268717280)]
private def V_n14r76 : PLift (RootOK F_n14r76 I_n14r76 = true) := ⟨by decide +kernel⟩
private def c_n14w96 : PLift ((go 2 F_n14r76 (pp F_n14r76) (ps F_n14r76) 391 0 I_n14r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n75 : Ext F_n14r76 391 0 2 :=
  (runD V_n14r76.down c_n14w96.down (by decide) (by decide))

private def F_n14r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (389, 2)]
private def I_n14r77 : List (ℕ × ℕ) := [(0, 1), (3, 2573819327034), (2573819327036, 2573819327037), (2587745717235, 2587745717236), (2587745717238, 5161565044269), (5161565044271, 5161565044272)]
private def V_n14r77 : PLift (RootOK F_n14r77 I_n14r77 = true) := ⟨by decide +kernel⟩
private def c_n14w97 : PLift ((go 2 F_n14r77 (pp F_n14r77) (ps F_n14r77) 391 0 I_n14r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n76 : Ext F_n14r77 391 0 2 :=
  (runD V_n14r77.down c_n14w97.down (by decide) (by decide))

private def F_n14r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (389, 3)]
private def I_n14r78 : List (ℕ × ℕ) := [(0, 1), (3, 1001215752239742), (1001215752239744, 1001215752239745), (1006633084004415, 1006633084004416), (1006633084004418, 2007848836244157), (2007848836244159, 2007848836244160)]
private def V_n14r78 : PLift (RootOK F_n14r78 I_n14r78 = true) := ⟨by decide +kernel⟩
private def c_n14w98 : PLift ((go 2 F_n14r78 (pp F_n14r78) (ps F_n14r78) 391 0 I_n14r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n77 : Ext F_n14r78 391 0 2 :=
  (runD V_n14r78.down c_n14w98.down (by decide) (by decide))

private def c_n14w99 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 391 397 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (397, 1)]
private def I_n14r79 : List (ℕ × ℕ) := [(0, 1), (3, 6751785198), (6751785200, 6751785201), (6789110895, 6789110896), (6789110898, 13540896093), (13540896095, 13540896096)]
private def V_n14r79 : PLift (RootOK F_n14r79 I_n14r79 = true) := ⟨by decide +kernel⟩
private def c_n14w100 : PLift ((go 2 F_n14r79 (pp F_n14r79) (ps F_n14r79) 399 0 I_n14r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n78 : Ext F_n14r79 399 0 2 :=
  (runD V_n14r79.down c_n14w100.down (by decide) (by decide))

private def F_n14r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (397, 2)]
private def I_n14r80 : List (ℕ × ℕ) := [(0, 1), (3, 2680492747146), (2680492747148, 2680492747149), (2695277025315, 2695277025316), (2695277025318, 5375769772461), (5375769772463, 5375769772464)]
private def V_n14r80 : PLift (RootOK F_n14r80 I_n14r80 = true) := ⟨by decide +kernel⟩
private def c_n14w101 : PLift ((go 2 F_n14r80 (pp F_n14r80) (ps F_n14r80) 399 0 I_n14r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n79 : Ext F_n14r80 399 0 2 :=
  (runD V_n14r80.down c_n14w101.down (by decide) (by decide))

private def F_n14r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (397, 3)]
private def I_n14r81 : List (ℕ × ℕ) := [(0, 1), (3, 1064155654640502), (1064155654640504, 1064155654640505), (1070024979050055, 1070024979050056), (1070024979050058, 2134180633690557), (2134180633690559, 2134180633690560)]
private def V_n14r81 : PLift (RootOK F_n14r81 I_n14r81 = true) := ⟨by decide +kernel⟩
private def c_n14w102 : PLift ((go 2 F_n14r81 (pp F_n14r81) (ps F_n14r81) 399 0 I_n14r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n80 : Ext F_n14r81 399 0 2 :=
  (runD V_n14r81.down c_n14w102.down (by decide) (by decide))

private def c_n14w103 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 399 401 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (401, 1)]
private def I_n14r82 : List (ℕ × ℕ) := [(0, 1), (3, 6819470466), (6819470468, 6819470469), (6857515035, 6857515036), (6857515038, 13676985501), (13676985503, 13676985504)]
private def V_n14r82 : PLift (RootOK F_n14r82 I_n14r82 = true) := ⟨by decide +kernel⟩
private def c_n14w104 : PLift ((go 2 F_n14r82 (pp F_n14r82) (ps F_n14r82) 403 0 I_n14r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n81 : Ext F_n14r82 403 0 2 :=
  (runD V_n14r82.down c_n14w104.down (by decide) (by decide))

private def F_n14r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (401, 2)]
private def I_n14r83 : List (ℕ × ℕ) := [(0, 1), (3, 2734641680418), (2734641680420, 2734641680421), (2749863529035, 2749863529036), (2749863529038, 5484505209453), (5484505209455, 5484505209456)]
private def V_n14r83 : PLift (RootOK F_n14r83 I_n14r83 = true) := ⟨by decide +kernel⟩
private def c_n14w105 : PLift ((go 2 F_n14r83 (pp F_n14r83) (ps F_n14r83) 403 0 I_n14r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n82 : Ext F_n14r83 403 0 2 :=
  (runD V_n14r83.down c_n14w105.down (by decide) (by decide))

private def F_n14r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (401, 3)]
private def I_n14r84 : List (ℕ × ℕ) := [(0, 1), (3, 1096591347871170), (1096591347871172, 1096591347871173), (1102695275143035, 1102695275143036), (1102695275143038, 2199286623014205), (2199286623014207, 2199286623014208)]
private def V_n14r84 : PLift (RootOK F_n14r84 I_n14r84 = true) := ⟨by decide +kernel⟩
private def c_n14w106 : PLift ((go 2 F_n14r84 (pp F_n14r84) (ps F_n14r84) 403 0 I_n14r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n83 : Ext F_n14r84 403 0 2 :=
  (runD V_n14r84.down c_n14w106.down (by decide) (by decide))

private def c_n14w107 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 403 409 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (409, 1)]
private def I_n14r85 : List (ℕ × ℕ) := [(0, 1), (3, 6954841002), (6954841004, 6954841005), (6994323315, 6994323316), (6994323318, 13949164317), (13949164319, 13949164320)]
private def V_n14r85 : PLift (RootOK F_n14r85 I_n14r85 = true) := ⟨by decide +kernel⟩
private def c_n14w108 : PLift ((go 2 F_n14r85 (pp F_n14r85) (ps F_n14r85) 411 0 I_n14r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n84 : Ext F_n14r85 411 0 2 :=
  (runD V_n14r85.down c_n14w108.down (by decide) (by decide))

private def F_n14r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (409, 2)]
private def I_n14r86 : List (ℕ × ℕ) := [(0, 1), (3, 2844563993394), (2844563993396, 2844563993397), (2860678235835, 2860678235836), (2860678235838, 5705242229229), (5705242229231, 5705242229232)]
private def V_n14r86 : PLift (RootOK F_n14r86 I_n14r86 = true) := ⟨by decide +kernel⟩
private def c_n14w109 : PLift ((go 2 F_n14r86 (pp F_n14r86) (ps F_n14r86) 411 0 I_n14r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n85 : Ext F_n14r86 411 0 2 :=
  (runD V_n14r86.down c_n14w109.down (by decide) (by decide))

private def F_n14r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (409, 3)]
private def I_n14r87 : List (ℕ × ℕ) := [(0, 1), (3, 1163426707321722), (1163426707321724, 1163426707321725), (1170017398456515, 1170017398456516), (1170017398456518, 2333444105778237), (2333444105778239, 2333444105778240)]
private def V_n14r87 : PLift (RootOK F_n14r87 I_n14r87 = true) := ⟨by decide +kernel⟩
private def c_n14w110 : PLift ((go 2 F_n14r87 (pp F_n14r87) (ps F_n14r87) 411 0 I_n14r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n86 : Ext F_n14r87 411 0 2 :=
  (runD V_n14r87.down c_n14w110.down (by decide) (by decide))

private def c_n14w111 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 411 419 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (419, 1)]
private def I_n14r88 : List (ℕ × ℕ) := [(0, 1), (3, 7124054172), (7124054174, 7124054175), (7165333665, 7165333666), (7165333668, 14289387837), (14289387839, 14289387840)]
private def V_n14r88 : PLift (RootOK F_n14r88 I_n14r88 = true) := ⟨by decide +kernel⟩
private def c_n14w112 : PLift ((go 2 F_n14r88 (pp F_n14r88) (ps F_n14r88) 421 0 I_n14r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n87 : Ext F_n14r88 421 0 2 :=
  (runD V_n14r88.down c_n14w112.down (by decide) (by decide))

private def F_n14r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (419, 2)]
private def I_n14r89 : List (ℕ × ℕ) := [(0, 1), (3, 2985012721674), (2985012721676, 2985012721677), (3002274805635, 3002274805636), (3002274805638, 5987287527309), (5987287527311, 5987287527312)]
private def V_n14r89 : PLift (RootOK F_n14r89 I_n14r89 = true) := ⟨by decide +kernel⟩
private def c_n14w113 : PLift ((go 2 F_n14r89 (pp F_n14r89) (ps F_n14r89) 421 0 I_n14r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n88 : Ext F_n14r89 421 0 2 :=
  (runD V_n14r89.down c_n14w113.down (by decide) (by decide))

private def F_n14r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (419, 3)]
private def I_n14r90 : List (ℕ × ℕ) := [(0, 1), (3, 1250720364405012), (1250720364405014, 1250720364405015), (1257953143561065, 1257953143561066), (1257953143561068, 2508673507966077), (2508673507966079, 2508673507966080)]
private def V_n14r90 : PLift (RootOK F_n14r90 I_n14r90 = true) := ⟨by decide +kernel⟩
private def c_n14w114 : PLift ((go 2 F_n14r90 (pp F_n14r90) (ps F_n14r90) 421 0 I_n14r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n89 : Ext F_n14r90 421 0 2 :=
  (runD V_n14r90.down c_n14w114.down (by decide) (by decide))

private def F_n14r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (421, 1)]
private def I_n14r91 : List (ℕ × ℕ) := [(0, 1), (3, 7157896806), (7157896808, 7157896809), (7199535735, 7199535736), (7199535738, 14357432541), (14357432543, 14357432544)]
private def V_n14r91 : PLift (RootOK F_n14r91 I_n14r91 = true) := ⟨by decide +kernel⟩
private def c_n14w115 : PLift ((go 2 F_n14r91 (pp F_n14r91) (ps F_n14r91) 423 0 I_n14r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n90 : Ext F_n14r91 423 0 2 :=
  (runD V_n14r91.down c_n14w115.down (by decide) (by decide))

private def F_n14r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (421, 2)]
private def I_n14r92 : List (ℕ × ℕ) := [(0, 1), (3, 3013508578938), (3013508578940, 3013508578941), (3031004544435, 3031004544436), (3031004544438, 6044513123373), (6044513123375, 6044513123376)]
private def V_n14r92 : PLift (RootOK F_n14r92 I_n14r92 = true) := ⟨by decide +kernel⟩
private def c_n14w116 : PLift ((go 2 F_n14r92 (pp F_n14r92) (ps F_n14r92) 423 0 I_n14r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n91 : Ext F_n14r92 423 0 2 :=
  (runD V_n14r92.down c_n14w116.down (by decide) (by decide))

private def F_n14r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (421, 3)]
private def I_n14r93 : List (ℕ × ℕ) := [(0, 1), (3, 1268687145756510), (1268687145756512, 1268687145756513), (1276052913207135, 1276052913207136), (1276052913207138, 2544740058963645), (2544740058963647, 2544740058963648)]
private def V_n14r93 : PLift (RootOK F_n14r93 I_n14r93 = true) := ⟨by decide +kernel⟩
private def c_n14w117 : PLift ((go 2 F_n14r93 (pp F_n14r93) (ps F_n14r93) 423 0 I_n14r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n92 : Ext F_n14r93 423 0 2 :=
  (runD V_n14r93.down c_n14w117.down (by decide) (by decide))

private def c_n14w118 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 423 431 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (431, 1)]
private def I_n14r94 : List (ℕ × ℕ) := [(0, 1), (3, 7327109976), (7327109978, 7327109979), (7370546085, 7370546086), (7370546088, 14697656061), (14697656063, 14697656064)]
private def V_n14r94 : PLift (RootOK F_n14r94 I_n14r94 = true) := ⟨by decide +kernel⟩
private def c_n14w119 : PLift ((go 2 F_n14r94 (pp F_n14r94) (ps F_n14r94) 433 0 I_n14r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n93 : Ext F_n14r94 433 0 2 :=
  (runD V_n14r94.down c_n14w119.down (by decide) (by decide))

private def F_n14r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (431, 2)]
private def I_n14r95 : List (ℕ × ℕ) := [(0, 1), (3, 3158018423298), (3158018423300, 3158018423301), (3176705362635, 3176705362636), (3176705362638, 6334723785933), (6334723785935, 6334723785936)]
private def V_n14r95 : PLift (RootOK F_n14r95 I_n14r95 = true) := ⟨by decide +kernel⟩
private def c_n14w120 : PLift ((go 2 F_n14r95 (pp F_n14r95) (ps F_n14r95) 433 0 I_n14r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n94 : Ext F_n14r95 433 0 2 :=
  (runD V_n14r95.down c_n14w120.down (by decide) (by decide))

private def F_n14r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (431, 3)]
private def I_n14r96 : List (ℕ × ℕ) := [(0, 1), (3, 1361105974465080), (1361105974465082, 1361105974465083), (1369160011295685, 1369160011295686), (1369160011295688, 2730265985760765), (2730265985760767, 2730265985760768)]
private def V_n14r96 : PLift (RootOK F_n14r96 I_n14r96 = true) := ⟨by decide +kernel⟩
private def c_n14w121 : PLift ((go 2 F_n14r96 (pp F_n14r96) (ps F_n14r96) 433 0 I_n14r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n95 : Ext F_n14r96 433 0 2 :=
  (runD V_n14r96.down c_n14w121.down (by decide) (by decide))

private def F_n14r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (433, 1)]
private def I_n14r97 : List (ℕ × ℕ) := [(0, 1), (3, 7360952610), (7360952612, 7360952613), (7404748155, 7404748156), (7404748158, 14765700765), (14765700767, 14765700768)]
private def V_n14r97 : PLift (RootOK F_n14r97 I_n14r97 = true) := ⟨by decide +kernel⟩
private def c_n14w122 : PLift ((go 2 F_n14r97 (pp F_n14r97) (ps F_n14r97) 435 0 I_n14r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n96 : Ext F_n14r97 435 0 2 :=
  (runD V_n14r97.down c_n14w122.down (by decide) (by decide))

private def F_n14r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (433, 2)]
private def I_n14r98 : List (ℕ × ℕ) := [(0, 1), (3, 3187326503778), (3187326503780, 3187326503781), (3206255951115, 3206255951116), (3206255951118, 6393582454893), (6393582454895, 6393582454896)]
private def V_n14r98 : PLift (RootOK F_n14r98 I_n14r98 = true) := ⟨by decide +kernel⟩
private def c_n14w123 : PLift ((go 2 F_n14r98 (pp F_n14r98) (ps F_n14r98) 435 0 I_n14r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n97 : Ext F_n14r98 435 0 2 :=
  (runD V_n14r98.down c_n14w123.down (by decide) (by decide))

private def F_n14r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (433, 3)]
private def I_n14r99 : List (ℕ × ℕ) := [(0, 1), (3, 1380112410159522), (1380112410159524, 1380112410159525), (1388308826832795, 1388308826832796), (1388308826832798, 2768421236992317), (2768421236992319, 2768421236992320)]
private def V_n14r99 : PLift (RootOK F_n14r99 I_n14r99 = true) := ⟨by decide +kernel⟩
private def c_n14w124 : PLift ((go 2 F_n14r99 (pp F_n14r99) (ps F_n14r99) 435 0 I_n14r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n98 : Ext F_n14r99 435 0 2 :=
  (runD V_n14r99.down c_n14w124.down (by decide) (by decide))

private def c_n14w125 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 435 439 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (439, 1)]
private def I_n14r100 : List (ℕ × ℕ) := [(0, 1), (3, 7462480512), (7462480514, 7462480515), (7507354365, 7507354366), (7507354368, 14969834877), (14969834879, 14969834880)]
private def V_n14r100 : PLift (RootOK F_n14r100 I_n14r100 = true) := ⟨by decide +kernel⟩
private def c_n14w126 : PLift ((go 2 F_n14r100 (pp F_n14r100) (ps F_n14r100) 441 0 I_n14r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n99 : Ext F_n14r100 441 0 2 :=
  (runD V_n14r100.down c_n14w126.down (by decide) (by decide))

private def F_n14r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (439, 2)]
private def I_n14r101 : List (ℕ × ℕ) := [(0, 1), (3, 3276062968434), (3276062968436, 3276062968437), (3295728566235, 3295728566236), (3295728566238, 6571791534669), (6571791534671, 6571791534672)]
private def V_n14r101 : PLift (RootOK F_n14r101 I_n14r101 = true) := ⟨by decide +kernel⟩
private def c_n14w127 : PLift ((go 2 F_n14r101 (pp F_n14r101) (ps F_n14r101) 441 0 I_n14r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n100 : Ext F_n14r101 441 0 2 :=
  (runD V_n14r101.down c_n14w127.down (by decide) (by decide))

private def F_n14r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (439, 3)]
private def I_n14r102 : List (ℕ × ℕ) := [(0, 1), (3, 1438191677166192), (1438191677166194, 1438191677166195), (1446824840577165, 1446824840577166), (1446824840577168, 2885016517743357), (2885016517743359, 2885016517743360)]
private def V_n14r102 : PLift (RootOK F_n14r102 I_n14r102 = true) := ⟨by decide +kernel⟩
private def c_n14w128 : PLift ((go 2 F_n14r102 (pp F_n14r102) (ps F_n14r102) 441 0 I_n14r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n101 : Ext F_n14r102 441 0 2 :=
  (runD V_n14r102.down c_n14w128.down (by decide) (by decide))

private def c_n14w129 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 441 443 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (443, 1)]
private def I_n14r103 : List (ℕ × ℕ) := [(0, 1), (3, 7530165780), (7530165782, 7530165783), (7575758505, 7575758506), (7575758508, 15105924285), (15105924287, 15105924288)]
private def V_n14r103 : PLift (RootOK F_n14r103 I_n14r103 = true) := ⟨by decide +kernel⟩
private def c_n14w130 : PLift ((go 2 F_n14r103 (pp F_n14r103) (ps F_n14r103) 445 0 I_n14r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n102 : Ext F_n14r103 445 0 2 :=
  (runD V_n14r103.down c_n14w130.down (by decide) (by decide))

private def F_n14r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (443, 2)]
private def I_n14r104 : List (ℕ × ℕ) := [(0, 1), (3, 3335897464218), (3335897464220, 3335897464221), (3356061017715, 3356061017716), (3356061017718, 6691958481933), (6691958481935, 6691958481936)]
private def V_n14r104 : PLift (RootOK F_n14r104 I_n14r104 = true) := ⟨by decide +kernel⟩
private def c_n14w131 : PLift ((go 2 F_n14r104 (pp F_n14r104) (ps F_n14r104) 445 0 I_n14r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n103 : Ext F_n14r104 445 0 2 :=
  (runD V_n14r104.down c_n14w131.down (by decide) (by decide))

private def F_n14r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 2), (443, 3)]
private def I_n14r105 : List (ℕ × ℕ) := [(0, 1), (3, 1477802610672252), (1477802610672254, 1477802610672255), (1486735030847745, 1486735030847746), (1486735030847748, 2964537641519997), (2964537641519999, 2964537641520000)]
private def V_n14r105 : PLift (RootOK F_n14r105 I_n14r105 = true) := ⟨by decide +kernel⟩
private def c_n14w132 : PLift ((go 2 F_n14r105 (pp F_n14r105) (ps F_n14r105) 445 0 I_n14r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n104 : Ext F_n14r105 445 0 2 :=
  (runD V_n14r105.down c_n14w132.down (by decide) (by decide))

private def c_n14w133 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 445 457 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w134 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 457 461 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w135 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 461 463 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w136 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 463 467 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w137 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 467 479 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w138 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 479 487 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w139 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 487 491 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w140 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 491 499 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w141 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 499 503 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w142 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 503 521 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w143 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 521 547 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w144 : PLift ((go 3 F_n14r0 (pp F_n14r0) (ps F_n14r0) 547 0 I_n14r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n105 : Ext F_n14r0 235 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n14r0.down c_n14w0.down (by decide) (by decide)) (ext_peel (p := 239) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n0, n14n1, n14n2]) (by decide))) (ext_split (ext_peel (p := 241) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n3, n14n4, n14n5]) (by decide)) (runD V_n14r0.down c_n14w7.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 251) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n6, n14n7, n14n8]) (by decide)) (runD V_n14r0.down c_n14w11.down (by decide) (by decide))) (ext_split (ext_peel (p := 257) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n9, n14n10, n14n11]) (by decide)) (ext_split (runD V_n14r0.down c_n14w15.down (by decide) (by decide)) (ext_peel (p := 263) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n12, n14n13, n14n14]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n14r0.down c_n14w19.down (by decide) (by decide)) (ext_peel (p := 269) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n15, n14n16, n14n17]) (by decide))) (ext_split (ext_peel (p := 271) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n18, n14n19, n14n20]) (by decide)) (runD V_n14r0.down c_n14w26.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 277) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n21, n14n22, n14n23]) (by decide)) (runD V_n14r0.down c_n14w30.down (by decide) (by decide))) (ext_split (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n24, n14n25, n14n26]) (by decide)) (ext_split (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n27, n14n28, n14n29]) (by decide)) (runD V_n14r0.down c_n14w37.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n30, n14n31, n14n32]) (by decide)) (runD V_n14r0.down c_n14w41.down (by decide) (by decide))) (ext_split (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n33, n14n34, n14n35]) (by decide)) (runD V_n14r0.down c_n14w45.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n36, n14n37, n14n38]) (by decide)) (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n39, n14n40, n14n41]) (by decide))) (ext_split (runD V_n14r0.down c_n14w52.down (by decide) (by decide)) (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n42, n14n43, n14n44]) (by decide)) (runD V_n14r0.down c_n14w56.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n45, n14n46, n14n47]) (by decide)) (runD V_n14r0.down c_n14w60.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n48, n14n49, n14n50]) (by decide)) (ext_split (runD V_n14r0.down c_n14w64.down (by decide) (by decide)) (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n51, n14n52, n14n53]) (by decide))))) (ext_split (ext_split (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n54, n14n55, n14n56]) (by decide)) (runD V_n14r0.down c_n14w71.down (by decide) (by decide))) (ext_split (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n57, n14n58, n14n59]) (by decide)) (ext_split (runD V_n14r0.down c_n14w75.down (by decide) (by decide)) (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n60, n14n61, n14n62]) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n14r0.down c_n14w79.down (by decide) (by decide)) (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n63, n14n64, n14n65]) (by decide))) (ext_split (runD V_n14r0.down c_n14w83.down (by decide) (by decide)) (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n66, n14n67, n14n68]) (by decide)))) (ext_split (ext_split (runD V_n14r0.down c_n14w87.down (by decide) (by decide)) (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n69, n14n70, n14n71]) (by decide))) (ext_split (runD V_n14r0.down c_n14w91.down (by decide) (by decide)) (ext_split (ext_peel (p := 383) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n72, n14n73, n14n74]) (by decide)) (runD V_n14r0.down c_n14w95.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 389) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n75, n14n76, n14n77]) (by decide)) (runD V_n14r0.down c_n14w99.down (by decide) (by decide))) (ext_split (ext_peel (p := 397) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n78, n14n79, n14n80]) (by decide)) (ext_split (runD V_n14r0.down c_n14w103.down (by decide) (by decide)) (ext_peel (p := 401) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n81, n14n82, n14n83]) (by decide))))) (ext_split (ext_split (runD V_n14r0.down c_n14w107.down (by decide) (by decide)) (ext_peel (p := 409) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n84, n14n85, n14n86]) (by decide))) (ext_split (runD V_n14r0.down c_n14w111.down (by decide) (by decide)) (ext_split (ext_peel (p := 419) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n87, n14n88, n14n89]) (by decide)) (ext_peel (p := 421) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n90, n14n91, n14n92]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n14r0.down c_n14w118.down (by decide) (by decide)) (ext_peel (p := 431) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n93, n14n94, n14n95]) (by decide))) (ext_split (ext_peel (p := 433) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n96, n14n97, n14n98]) (by decide)) (runD V_n14r0.down c_n14w125.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 439) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n99, n14n100, n14n101]) (by decide)) (runD V_n14r0.down c_n14w129.down (by decide) (by decide))) (ext_split (ext_peel (p := 443) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n102, n14n103, n14n104]) (by decide)) (ext_split (runD V_n14r0.down c_n14w133.down (by decide) (by decide)) (runD V_n14r0.down c_n14w134.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n14r0.down c_n14w135.down (by decide) (by decide)) (runD V_n14r0.down c_n14w136.down (by decide) (by decide))) (ext_split (runD V_n14r0.down c_n14w137.down (by decide) (by decide)) (ext_split (runD V_n14r0.down c_n14w138.down (by decide) (by decide)) (runD V_n14r0.down c_n14w139.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n14r0.down c_n14w140.down (by decide) (by decide)) (runD V_n14r0.down c_n14w141.down (by decide) (by decide))) (ext_split (runD V_n14r0.down c_n14w142.down (by decide) (by decide)) (ext_split (runD V_n14r0.down c_n14w143.down (by decide) (by decide)) (runD V_n14r0.down c_n14w144.down (by decide) (by decide)))))))))

private def F_n14r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3)]
private def I_n14r106 : List (ℕ × ℕ) := [(0, 1), (3, 3942667482), (3942667484, 3942667485), (3984541155, 3984541156), (3984541158, 7927208637), (7927208639, 7927208640)]
private def V_n14r106 : PLift (RootOK F_n14r106 I_n14r106 = true) := ⟨by decide +kernel⟩
private def c_n14w145 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 235 239 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (239, 1)]
private def I_n14r107 : List (ℕ × ℕ) := [(0, 1), (3, 950224737552), (950224737554, 950224737555), (952305336045, 952305336046), (952305336048, 1902530073597), (1902530073599, 1902530073600)]
private def V_n14r107 : PLift (RootOK F_n14r107 I_n14r107 = true) := ⟨by decide +kernel⟩
private def c_n14w146 : PLift ((go 2 F_n14r107 (pp F_n14r107) (ps F_n14r107) 241 0 I_n14r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n106 : Ext F_n14r107 241 0 2 :=
  (runD V_n14r107.down c_n14w146.down (by decide) (by decide))

private def F_n14r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (239, 2)]
private def I_n14r108 : List (ℕ × ℕ) := [(0, 1), (3, 227111639484282), (227111639484284, 227111639484285), (227600975314755, 227600975314756), (227600975314758, 454712614799037), (454712614799039, 454712614799040)]
private def V_n14r108 : PLift (RootOK F_n14r108 I_n14r108 = true) := ⟨by decide +kernel⟩
private def c_n14w147 : PLift ((go 2 F_n14r108 (pp F_n14r108) (ps F_n14r108) 241 0 I_n14r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n107 : Ext F_n14r108 241 0 2 :=
  (runD V_n14r108.down c_n14w147.down (by decide) (by decide))

private def F_n14r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (241, 1)]
private def I_n14r109 : List (ℕ × ℕ) := [(0, 1), (3, 958110072522), (958110072524, 958110072525), (960274418355, 960274418356), (960274418358, 1918384490877), (1918384490879, 1918384490880)]
private def V_n14r109 : PLift (RootOK F_n14r109 I_n14r109 = true) := ⟨by decide +kernel⟩
private def c_n14w148 : PLift ((go 2 F_n14r109 (pp F_n14r109) (ps F_n14r109) 243 0 I_n14r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n108 : Ext F_n14r109 243 0 2 :=
  (runD V_n14r109.down c_n14w148.down (by decide) (by decide))

private def F_n14r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (241, 2)]
private def I_n14r110 : List (ℕ × ℕ) := [(0, 1), (3, 230912454687162), (230912454687164, 230912454687165), (231426134823555, 231426134823556), (231426134823558, 462338589510717), (462338589510719, 462338589510720)]
private def V_n14r110 : PLift (RootOK F_n14r110 I_n14r110 = true) := ⟨by decide +kernel⟩
private def c_n14w149 : PLift ((go 2 F_n14r110 (pp F_n14r110) (ps F_n14r110) 243 0 I_n14r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n109 : Ext F_n14r110 243 0 2 :=
  (runD V_n14r110.down c_n14w149.down (by decide) (by decide))

private def c_n14w150 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 243 251 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (251, 1)]
private def I_n14r111 : List (ℕ × ℕ) := [(0, 1), (3, 997536747372), (997536747374, 997536747375), (1000119829905, 1000119829906), (1000119829908, 1997656577277), (1997656577279, 1997656577280)]
private def V_n14r111 : PLift (RootOK F_n14r111 I_n14r111 = true) := ⟨by decide +kernel⟩
private def c_n14w151 : PLift ((go 2 F_n14r111 (pp F_n14r111) (ps F_n14r111) 253 0 I_n14r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n110 : Ext F_n14r111 253 0 2 :=
  (runD V_n14r111.down c_n14w151.down (by decide) (by decide))

private def F_n14r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (251, 2)]
private def I_n14r112 : List (ℕ × ℕ) := [(0, 1), (3, 250389650799762), (250389650799764, 250389650799765), (251030077306155, 251030077306156), (251030077306158, 501419728105917), (501419728105919, 501419728105920)]
private def V_n14r112 : PLift (RootOK F_n14r112 I_n14r112 = true) := ⟨by decide +kernel⟩
private def c_n14w152 : PLift ((go 2 F_n14r112 (pp F_n14r112) (ps F_n14r112) 253 0 I_n14r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n111 : Ext F_n14r112 253 0 2 :=
  (runD V_n14r112.down c_n14w152.down (by decide) (by decide))

private def c_n14w153 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 253 257 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (257, 1)]
private def I_n14r113 : List (ℕ × ℕ) := [(0, 1), (3, 1021192752282), (1021192752284, 1021192752285), (1024027076835, 1024027076836), (1024027076838, 2045219829117), (2045219829119, 2045219829120)]
private def V_n14r113 : PLift (RootOK F_n14r113 I_n14r113 = true) := ⟨by decide +kernel⟩
private def c_n14w154 : PLift ((go 2 F_n14r113 (pp F_n14r113) (ps F_n14r113) 259 0 I_n14r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n112 : Ext F_n14r113 259 0 2 :=
  (runD V_n14r113.down c_n14w154.down (by decide) (by decide))

private def F_n14r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (257, 2)]
private def I_n14r114 : List (ℕ × ℕ) := [(0, 1), (3, 262454464545882), (262454464545884, 262454464545885), (263174958746595, 263174958746596), (263174958746598, 525629423292477), (525629423292479, 525629423292480)]
private def V_n14r114 : PLift (RootOK F_n14r114 I_n14r114 = true) := ⟨by decide +kernel⟩
private def c_n14w155 : PLift ((go 2 F_n14r114 (pp F_n14r114) (ps F_n14r114) 259 0 I_n14r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n113 : Ext F_n14r114 259 0 2 :=
  (runD V_n14r114.down c_n14w155.down (by decide) (by decide))

private def c_n14w156 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 259 263 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (263, 1)]
private def I_n14r115 : List (ℕ × ℕ) := [(0, 1), (3, 1044848757192), (1044848757194, 1044848757195), (1047934323765, 1047934323766), (1047934323768, 2092783080957), (2092783080959, 2092783080960)]
private def V_n14r115 : PLift (RootOK F_n14r115 I_n14r115 = true) := ⟨by decide +kernel⟩
private def c_n14w157 : PLift ((go 2 F_n14r115 (pp F_n14r115) (ps F_n14r115) 265 0 I_n14r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n114 : Ext F_n14r115 265 0 2 :=
  (runD V_n14r115.down c_n14w157.down (by decide) (by decide))

private def F_n14r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (263, 2)]
private def I_n14r116 : List (ℕ × ℕ) := [(0, 1), (3, 274803150350922), (274803150350924, 274803150350925), (275606727150195, 275606727150196), (275606727150198, 550409877501117), (550409877501119, 550409877501120)]
private def V_n14r116 : PLift (RootOK F_n14r116 I_n14r116 = true) := ⟨by decide +kernel⟩
private def c_n14w158 : PLift ((go 2 F_n14r116 (pp F_n14r116) (ps F_n14r116) 265 0 I_n14r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n115 : Ext F_n14r116 265 0 2 :=
  (runD V_n14r116.down c_n14w158.down (by decide) (by decide))

private def c_n14w159 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 265 269 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (269, 1)]
private def I_n14r117 : List (ℕ × ℕ) := [(0, 1), (3, 1068504762102), (1068504762104, 1068504762105), (1071841570695, 1071841570696), (1071841570698, 2140346332797), (2140346332799, 2140346332800)]
private def V_n14r117 : PLift (RootOK F_n14r117 I_n14r117 = true) := ⟨by decide +kernel⟩
private def c_n14w160 : PLift ((go 2 F_n14r117 (pp F_n14r117) (ps F_n14r117) 271 0 I_n14r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n116 : Ext F_n14r117 271 0 2 :=
  (runD V_n14r117.down c_n14w160.down (by decide) (by decide))

private def F_n14r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (269, 2)]
private def I_n14r118 : List (ℕ × ℕ) := [(0, 1), (3, 287435708214882), (287435708214884, 287435708214885), (288325382516955, 288325382516956), (288325382516958, 575761090731837), (575761090731839, 575761090731840)]
private def V_n14r118 : PLift (RootOK F_n14r118 I_n14r118 = true) := ⟨by decide +kernel⟩
private def c_n14w161 : PLift ((go 2 F_n14r118 (pp F_n14r118) (ps F_n14r118) 271 0 I_n14r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n117 : Ext F_n14r118 271 0 2 :=
  (runD V_n14r118.down c_n14w161.down (by decide) (by decide))

private def F_n14r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (271, 1)]
private def I_n14r119 : List (ℕ × ℕ) := [(0, 1), (3, 1076390097072), (1076390097074, 1076390097075), (1079810653005, 1079810653006), (1079810653008, 2156200750077), (2156200750079, 2156200750080)]
private def V_n14r119 : PLift (RootOK F_n14r119 I_n14r119 = true) := ⟨by decide +kernel⟩
private def c_n14w162 : PLift ((go 2 F_n14r119 (pp F_n14r119) (ps F_n14r119) 273 0 I_n14r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n118 : Ext F_n14r119 273 0 2 :=
  (runD V_n14r119.down c_n14w162.down (by decide) (by decide))

private def F_n14r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (271, 2)]
private def I_n14r120 : List (ℕ × ℕ) := [(0, 1), (3, 291709643515962), (291709643515964, 291709643515965), (292628686964355, 292628686964356), (292628686964358, 584338330480317), (584338330480319, 584338330480320)]
private def V_n14r120 : PLift (RootOK F_n14r120 I_n14r120 = true) := ⟨by decide +kernel⟩
private def c_n14w163 : PLift ((go 2 F_n14r120 (pp F_n14r120) (ps F_n14r120) 273 0 I_n14r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n119 : Ext F_n14r120 273 0 2 :=
  (runD V_n14r120.down c_n14w163.down (by decide) (by decide))

private def c_n14w164 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 273 277 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (277, 1)]
private def I_n14r121 : List (ℕ × ℕ) := [(0, 1), (3, 1100046101982), (1100046101984, 1100046101985), (1103717899935, 1103717899936), (1103717899938, 2203764001917), (2203764001919, 2203764001920)]
private def V_n14r121 : PLift (RootOK F_n14r121 I_n14r121 = true) := ⟨by decide +kernel⟩
private def c_n14w165 : PLift ((go 2 F_n14r121 (pp F_n14r121) (ps F_n14r121) 279 0 I_n14r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n120 : Ext F_n14r121 279 0 2 :=
  (runD V_n14r121.down c_n14w165.down (by decide) (by decide))

private def F_n14r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (277, 2)]
private def I_n14r122 : List (ℕ × ℕ) := [(0, 1), (3, 304720697458482), (304720697458484, 304720697458485), (305729858281995, 305729858281996), (305729858281998, 610450555740477), (610450555740479, 610450555740480)]
private def V_n14r122 : PLift (RootOK F_n14r122 I_n14r122 = true) := ⟨by decide +kernel⟩
private def c_n14w166 : PLift ((go 2 F_n14r122 (pp F_n14r122) (ps F_n14r122) 279 0 I_n14r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n121 : Ext F_n14r122 279 0 2 :=
  (runD V_n14r122.down c_n14w166.down (by decide) (by decide))

private def c_n14w167 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 279 281 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (281, 1)]
private def I_n14r123 : List (ℕ × ℕ) := [(0, 1), (3, 1115816771922), (1115816771924, 1115816771925), (1119656064555, 1119656064556), (1119656064558, 2235472836477), (2235472836479, 2235472836480)]
private def V_n14r123 : PLift (RootOK F_n14r123 I_n14r123 = true) := ⟨by decide +kernel⟩
private def c_n14w168 : PLift ((go 2 F_n14r123 (pp F_n14r123) (ps F_n14r123) 283 0 I_n14r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n122 : Ext F_n14r123 283 0 2 :=
  (runD V_n14r123.down c_n14w168.down (by decide) (by decide))

private def F_n14r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (281, 2)]
private def I_n14r124 : List (ℕ × ℕ) := [(0, 1), (3, 313552440119562), (313552440119564, 313552440119565), (314623354139955, 314623354139956), (314623354139958, 628175794259517), (628175794259519, 628175794259520)]
private def V_n14r124 : PLift (RootOK F_n14r124 I_n14r124 = true) := ⟨by decide +kernel⟩
private def c_n14w169 : PLift ((go 2 F_n14r124 (pp F_n14r124) (ps F_n14r124) 283 0 I_n14r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n123 : Ext F_n14r124 283 0 2 :=
  (runD V_n14r124.down c_n14w169.down (by decide) (by decide))

private def F_n14r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (283, 1)]
private def I_n14r125 : List (ℕ × ℕ) := [(0, 1), (3, 1123702106892), (1123702106894, 1123702106895), (1127625146865, 1127625146866), (1127625146868, 2251327253757), (2251327253759, 2251327253760)]
private def V_n14r125 : PLift (RootOK F_n14r125 I_n14r125 = true) := ⟨by decide +kernel⟩
private def c_n14w170 : PLift ((go 2 F_n14r125 (pp F_n14r125) (ps F_n14r125) 285 0 I_n14r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n124 : Ext F_n14r125 285 0 2 :=
  (runD V_n14r125.down c_n14w170.down (by decide) (by decide))

private def F_n14r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (283, 2)]
private def I_n14r126 : List (ℕ × ℕ) := [(0, 1), (3, 318015623459922), (318015623459924, 318015623459925), (319117916562795, 319117916562796), (319117916562798, 637133540022717), (637133540022719, 637133540022720)]
private def V_n14r126 : PLift (RootOK F_n14r126 I_n14r126 = true) := ⟨by decide +kernel⟩
private def c_n14w171 : PLift ((go 2 F_n14r126 (pp F_n14r126) (ps F_n14r126) 285 0 I_n14r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n125 : Ext F_n14r126 285 0 2 :=
  (runD V_n14r126.down c_n14w171.down (by decide) (by decide))

private def c_n14w172 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 285 293 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (293, 1)]
private def I_n14r127 : List (ℕ × ℕ) := [(0, 1), (3, 1163128781742), (1163128781744, 1163128781745), (1167470558415, 1167470558416), (1167470558418, 2330599340157), (2330599340159, 2330599340160)]
private def V_n14r127 : PLift (RootOK F_n14r127 I_n14r127 = true) := ⟨by decide +kernel⟩
private def c_n14w173 : PLift ((go 2 F_n14r127 (pp F_n14r127) (ps F_n14r127) 295 0 I_n14r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n126 : Ext F_n14r127 295 0 2 :=
  (runD V_n14r127.down c_n14w173.down (by decide) (by decide))

private def F_n14r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (293, 2)]
private def I_n14r128 : List (ℕ × ℕ) := [(0, 1), (3, 340804660259922), (340804660259924, 340804660259925), (342068873615595, 342068873615596), (342068873615598, 682873533875517), (682873533875519, 682873533875520)]
private def V_n14r128 : PLift (RootOK F_n14r128 I_n14r128 = true) := ⟨by decide +kernel⟩
private def c_n14w174 : PLift ((go 2 F_n14r128 (pp F_n14r128) (ps F_n14r128) 295 0 I_n14r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n127 : Ext F_n14r128 295 0 2 :=
  (runD V_n14r128.down c_n14w174.down (by decide) (by decide))

private def c_n14w175 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 295 307 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (307, 1)]
private def I_n14r129 : List (ℕ × ℕ) := [(0, 1), (3, 1218326126532), (1218326126534, 1218326126535), (1223254134585, 1223254134586), (1223254134588, 2441580261117), (2441580261119, 2441580261120)]
private def V_n14r129 : PLift (RootOK F_n14r129 I_n14r129 = true) := ⟨by decide +kernel⟩
private def c_n14w176 : PLift ((go 2 F_n14r129 (pp F_n14r129) (ps F_n14r129) 309 0 I_n14r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n128 : Ext F_n14r129 309 0 2 :=
  (runD V_n14r129.down c_n14w176.down (by decide) (by decide))

private def F_n14r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (307, 2)]
private def I_n14r130 : List (ℕ × ℕ) := [(0, 1), (3, 374034048054882), (374034048054884, 374034048054885), (375539019317595, 375539019317596), (375539019317598, 749573067372477), (749573067372479, 749573067372480)]
private def V_n14r130 : PLift (RootOK F_n14r130 I_n14r130 = true) := ⟨by decide +kernel⟩
private def c_n14w177 : PLift ((go 2 F_n14r130 (pp F_n14r130) (ps F_n14r130) 309 0 I_n14r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n129 : Ext F_n14r130 309 0 2 :=
  (runD V_n14r130.down c_n14w177.down (by decide) (by decide))

private def c_n14w178 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 309 311 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (311, 1)]
private def I_n14r131 : List (ℕ × ℕ) := [(0, 1), (3, 1234096796472), (1234096796474, 1234096796475), (1239192299205, 1239192299206), (1239192299208, 2473289095677), (2473289095679, 2473289095680)]
private def V_n14r131 : PLift (RootOK F_n14r131 I_n14r131 = true) := ⟨by decide +kernel⟩
private def c_n14w179 : PLift ((go 2 F_n14r131 (pp F_n14r131) (ps F_n14r131) 313 0 I_n14r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n130 : Ext F_n14r131 313 0 2 :=
  (runD V_n14r131.down c_n14w179.down (by decide) (by decide))

private def F_n14r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (311, 2)]
private def I_n14r132 : List (ℕ × ℕ) := [(0, 1), (3, 383812030912362), (383812030912364, 383812030912365), (385388805052755, 385388805052756), (385388805052758, 769200835965117), (769200835965119, 769200835965120)]
private def V_n14r132 : PLift (RootOK F_n14r132 I_n14r132 = true) := ⟨by decide +kernel⟩
private def c_n14w180 : PLift ((go 2 F_n14r132 (pp F_n14r132) (ps F_n14r132) 313 0 I_n14r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n131 : Ext F_n14r132 313 0 2 :=
  (runD V_n14r132.down c_n14w180.down (by decide) (by decide))

private def F_n14r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (313, 1)]
private def I_n14r133 : List (ℕ × ℕ) := [(0, 1), (3, 1241982131442), (1241982131444, 1241982131445), (1247161381515, 1247161381516), (1247161381518, 2489143512957), (2489143512959, 2489143512960)]
private def V_n14r133 : PLift (RootOK F_n14r133 I_n14r133 = true) := ⟨by decide +kernel⟩
private def c_n14w181 : PLift ((go 2 F_n14r133 (pp F_n14r133) (ps F_n14r133) 315 0 I_n14r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n132 : Ext F_n14r133 315 0 2 :=
  (runD V_n14r133.down c_n14w181.down (by decide) (by decide))

private def F_n14r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (313, 2)]
private def I_n14r134 : List (ℕ × ℕ) := [(0, 1), (3, 388748334350922), (388748334350924, 388748334350925), (390361512414195, 390361512414196), (390361512414198, 779109846765117), (779109846765119, 779109846765120)]
private def V_n14r134 : PLift (RootOK F_n14r134 I_n14r134 = true) := ⟨by decide +kernel⟩
private def c_n14w182 : PLift ((go 2 F_n14r134 (pp F_n14r134) (ps F_n14r134) 315 0 I_n14r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n133 : Ext F_n14r134 315 0 2 :=
  (runD V_n14r134.down c_n14w182.down (by decide) (by decide))

private def c_n14w183 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 315 317 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (317, 1)]
private def I_n14r135 : List (ℕ × ℕ) := [(0, 1), (3, 1257752801382), (1257752801384, 1257752801385), (1263099546135, 1263099546136), (1263099546138, 2520852347517), (2520852347519, 2520852347520)]
private def V_n14r135 : PLift (RootOK F_n14r135 I_n14r135 = true) := ⟨by decide +kernel⟩
private def c_n14w184 : PLift ((go 2 F_n14r135 (pp F_n14r135) (ps F_n14r135) 319 0 I_n14r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n134 : Ext F_n14r135 319 0 2 :=
  (runD V_n14r135.down c_n14w184.down (by decide) (by decide))

private def F_n14r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (317, 2)]
private def I_n14r136 : List (ℕ × ℕ) := [(0, 1), (3, 398715565247682), (398715565247684, 398715565247685), (400402556124795, 400402556124796), (400402556124798, 799118121372477), (799118121372479, 799118121372480)]
private def V_n14r136 : PLift (RootOK F_n14r136 I_n14r136 = true) := ⟨by decide +kernel⟩
private def c_n14w185 : PLift ((go 2 F_n14r136 (pp F_n14r136) (ps F_n14r136) 319 0 I_n14r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n135 : Ext F_n14r136 319 0 2 :=
  (runD V_n14r136.down c_n14w185.down (by decide) (by decide))

private def c_n14w186 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 319 331 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (331, 1)]
private def I_n14r137 : List (ℕ × ℕ) := [(0, 1), (3, 1312950146172), (1312950146174, 1312950146175), (1318883122305, 1318883122306), (1318883122308, 2631833268477), (2631833268479, 2631833268480)]
private def V_n14r137 : PLift (RootOK F_n14r137 I_n14r137 = true) := ⟨by decide +kernel⟩
private def c_n14w187 : PLift ((go 2 F_n14r137 (pp F_n14r137) (ps F_n14r137) 333 0 I_n14r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n136 : Ext F_n14r137 333 0 2 :=
  (runD V_n14r137.down c_n14w187.down (by decide) (by decide))

private def F_n14r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (331, 2)]
private def I_n14r138 : List (ℕ × ℕ) := [(0, 1), (3, 434594425592562), (434594425592564, 434594425592565), (436550313482955, 436550313482956), (436550313482958, 871144739075517), (871144739075519, 871144739075520)]
private def V_n14r138 : PLift (RootOK F_n14r138 I_n14r138 = true) := ⟨by decide +kernel⟩
private def c_n14w188 : PLift ((go 2 F_n14r138 (pp F_n14r138) (ps F_n14r138) 333 0 I_n14r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n137 : Ext F_n14r138 333 0 2 :=
  (runD V_n14r138.down c_n14w188.down (by decide) (by decide))

private def c_n14w189 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 333 337 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (337, 1)]
private def I_n14r139 : List (ℕ × ℕ) := [(0, 1), (3, 1336606151082), (1336606151084, 1336606151085), (1342790369235, 1342790369236), (1342790369238, 2679396520317), (2679396520319, 2679396520320)]
private def V_n14r139 : PLift (RootOK F_n14r139 I_n14r139 = true) := ⟨by decide +kernel⟩
private def c_n14w190 : PLift ((go 2 F_n14r139 (pp F_n14r139) (ps F_n14r139) 339 0 I_n14r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n138 : Ext F_n14r139 339 0 2 :=
  (runD V_n14r139.down c_n14w190.down (by decide) (by decide))

private def F_n14r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (337, 2)]
private def I_n14r140 : List (ℕ × ℕ) := [(0, 1), (3, 450444200124282), (450444200124284, 450444200124285), (452520354432195, 452520354432196), (452520354432198, 902964554556477), (902964554556479, 902964554556480)]
private def V_n14r140 : PLift (RootOK F_n14r140 I_n14r140 = true) := ⟨by decide +kernel⟩
private def c_n14w191 : PLift ((go 2 F_n14r140 (pp F_n14r140) (ps F_n14r140) 339 0 I_n14r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n139 : Ext F_n14r140 339 0 2 :=
  (runD V_n14r140.down c_n14w191.down (by decide) (by decide))

private def c_n14w192 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 339 347 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (347, 1)]
private def I_n14r141 : List (ℕ × ℕ) := [(0, 1), (3, 1376032825932), (1376032825934, 1376032825935), (1382635780785, 1382635780786), (1382635780788, 2758668606717), (2758668606719, 2758668606720)]
private def V_n14r141 : PLift (RootOK F_n14r141 I_n14r141 = true) := ⟨by decide +kernel⟩
private def c_n14w193 : PLift ((go 2 F_n14r141 (pp F_n14r141) (ps F_n14r141) 349 0 I_n14r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n140 : Ext F_n14r141 349 0 2 :=
  (runD V_n14r141.down c_n14w193.down (by decide) (by decide))

private def F_n14r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (347, 2)]
private def I_n14r142 : List (ℕ × ℕ) := [(0, 1), (3, 477491317808082), (477491317808084, 477491317808085), (479774615932395, 479774615932396), (479774615932398, 957265933740477), (957265933740479, 957265933740480)]
private def V_n14r142 : PLift (RootOK F_n14r142 I_n14r142 = true) := ⟨by decide +kernel⟩
private def c_n14w194 : PLift ((go 2 F_n14r142 (pp F_n14r142) (ps F_n14r142) 349 0 I_n14r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n141 : Ext F_n14r142 349 0 2 :=
  (runD V_n14r142.down c_n14w194.down (by decide) (by decide))

private def F_n14r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (349, 1)]
private def I_n14r143 : List (ℕ × ℕ) := [(0, 1), (3, 1383918160902), (1383918160904, 1383918160905), (1390604863095, 1390604863096), (1390604863098, 2774523023997), (2774523023999, 2774523024000)]
private def V_n14r143 : PLift (RootOK F_n14r143 I_n14r143 = true) := ⟨by decide +kernel⟩
private def c_n14w195 : PLift ((go 2 F_n14r143 (pp F_n14r143) (ps F_n14r143) 351 0 I_n14r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n142 : Ext F_n14r143 351 0 2 :=
  (runD V_n14r143.down c_n14w195.down (by decide) (by decide))

private def F_n14r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (349, 2)]
private def I_n14r144 : List (ℕ × ℕ) := [(0, 1), (3, 482995365364482), (482995365364484, 482995365364485), (485321097220155, 485321097220156), (485321097220158, 968316462584637), (968316462584639, 968316462584640)]
private def V_n14r144 : PLift (RootOK F_n14r144 I_n14r144 = true) := ⟨by decide +kernel⟩
private def c_n14w196 : PLift ((go 2 F_n14r144 (pp F_n14r144) (ps F_n14r144) 351 0 I_n14r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n143 : Ext F_n14r144 351 0 2 :=
  (runD V_n14r144.down c_n14w196.down (by decide) (by decide))

private def c_n14w197 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 351 353 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (353, 1)]
private def I_n14r145 : List (ℕ × ℕ) := [(0, 1), (3, 1399688830842), (1399688830844, 1399688830845), (1406543027715, 1406543027716), (1406543027718, 2806231858557), (2806231858559, 2806231858560)]
private def V_n14r145 : PLift (RootOK F_n14r145 I_n14r145 = true) := ⟨by decide +kernel⟩
private def c_n14w198 : PLift ((go 2 F_n14r145 (pp F_n14r145) (ps F_n14r145) 355 0 I_n14r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n144 : Ext F_n14r145 355 0 2 :=
  (runD V_n14r145.down c_n14w198.down (by decide) (by decide))

private def F_n14r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (353, 2)]
private def I_n14r146 : List (ℕ × ℕ) := [(0, 1), (3, 494098084496922), (494098084496924, 494098084496925), (496509688783395, 496509688783396), (496509688783398, 990607773280317), (990607773280319, 990607773280320)]
private def V_n14r146 : PLift (RootOK F_n14r146 I_n14r146 = true) := ⟨by decide +kernel⟩
private def c_n14w199 : PLift ((go 2 F_n14r146 (pp F_n14r146) (ps F_n14r146) 355 0 I_n14r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n145 : Ext F_n14r146 355 0 2 :=
  (runD V_n14r146.down c_n14w199.down (by decide) (by decide))

private def c_n14w200 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 355 359 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (359, 1)]
private def I_n14r147 : List (ℕ × ℕ) := [(0, 1), (3, 1423344835752), (1423344835754, 1423344835755), (1430450274645, 1430450274646), (1430450274648, 2853795110397), (2853795110399, 2853795110400)]
private def V_n14r147 : PLift (RootOK F_n14r147 I_n14r147 = true) := ⟨by decide +kernel⟩
private def c_n14w201 : PLift ((go 2 F_n14r147 (pp F_n14r147) (ps F_n14r147) 361 0 I_n14r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n146 : Ext F_n14r147 361 0 2 :=
  (runD V_n14r147.down c_n14w201.down (by decide) (by decide))

private def F_n14r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (359, 2)]
private def I_n14r148 : List (ℕ × ℕ) := [(0, 1), (3, 510988723244682), (510988723244684, 510988723244685), (513531648597555, 513531648597556), (513531648597558, 1024520371842237), (1024520371842239, 1024520371842240)]
private def V_n14r148 : PLift (RootOK F_n14r148 I_n14r148 = true) := ⟨by decide +kernel⟩
private def c_n14w202 : PLift ((go 2 F_n14r148 (pp F_n14r148) (ps F_n14r148) 361 0 I_n14r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n147 : Ext F_n14r148 361 0 2 :=
  (runD V_n14r148.down c_n14w202.down (by decide) (by decide))

private def c_n14w203 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 361 367 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (367, 1)]
private def I_n14r149 : List (ℕ × ℕ) := [(0, 1), (3, 1454886175632), (1454886175634, 1454886175635), (1462326603885, 1462326603886), (1462326603888, 2917212779517), (2917212779519, 2917212779520)]
private def V_n14r149 : PLift (RootOK F_n14r149 I_n14r149 = true) := ⟨by decide +kernel⟩
private def c_n14w204 : PLift ((go 2 F_n14r149 (pp F_n14r149) (ps F_n14r149) 369 0 I_n14r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n148 : Ext F_n14r149 369 0 2 :=
  (runD V_n14r149.down c_n14w204.down (by decide) (by decide))

private def F_n14r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (367, 2)]
private def I_n14r150 : List (ℕ × ℕ) := [(0, 1), (3, 533951153666682), (533951153666684, 533951153666685), (536673863625795, 536673863625796), (536673863625798, 1070625017292477), (1070625017292479, 1070625017292480)]
private def V_n14r150 : PLift (RootOK F_n14r150 I_n14r150 = true) := ⟨by decide +kernel⟩
private def c_n14w205 : PLift ((go 2 F_n14r150 (pp F_n14r150) (ps F_n14r150) 369 0 I_n14r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n149 : Ext F_n14r150 369 0 2 :=
  (runD V_n14r150.down c_n14w205.down (by decide) (by decide))

private def c_n14w206 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 369 373 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (373, 1)]
private def I_n14r151 : List (ℕ × ℕ) := [(0, 1), (3, 1478542180542), (1478542180544, 1478542180545), (1486233850815, 1486233850816), (1486233850818, 2964776031357), (2964776031359, 2964776031360)]
private def V_n14r151 : PLift (RootOK F_n14r151 I_n14r151 = true) := ⟨by decide +kernel⟩
private def c_n14w207 : PLift ((go 2 F_n14r151 (pp F_n14r151) (ps F_n14r151) 375 0 I_n14r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n150 : Ext F_n14r151 375 0 2 :=
  (runD V_n14r151.down c_n14w207.down (by decide) (by decide))

private def F_n14r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (373, 2)]
private def I_n14r152 : List (ℕ × ℕ) := [(0, 1), (3, 551504160551922), (551504160551924, 551504160551925), (554365226353995, 554365226353996), (554365226353998, 1105869386905917), (1105869386905919, 1105869386905920)]
private def V_n14r152 : PLift (RootOK F_n14r152 I_n14r152 = true) := ⟨by decide +kernel⟩
private def c_n14w208 : PLift ((go 2 F_n14r152 (pp F_n14r152) (ps F_n14r152) 375 0 I_n14r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n151 : Ext F_n14r152 375 0 2 :=
  (runD V_n14r152.down c_n14w208.down (by decide) (by decide))

private def c_n14w209 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 375 379 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (379, 1)]
private def I_n14r153 : List (ℕ × ℕ) := [(0, 1), (3, 1502198185452), (1502198185454, 1502198185455), (1510141097745, 1510141097746), (1510141097748, 3012339283197), (3012339283199, 3012339283200)]
private def V_n14r153 : PLift (RootOK F_n14r153 I_n14r153 = true) := ⟨by decide +kernel⟩
private def c_n14w210 : PLift ((go 2 F_n14r153 (pp F_n14r153) (ps F_n14r153) 381 0 I_n14r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n152 : Ext F_n14r153 381 0 2 :=
  (runD V_n14r153.down c_n14w210.down (by decide) (by decide))

private def F_n14r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (379, 2)]
private def I_n14r154 : List (ℕ × ℕ) := [(0, 1), (3, 569341039496082), (569341039496084, 569341039496085), (572343476045355, 572343476045356), (572343476045358, 1141684515541437), (1141684515541439, 1141684515541440)]
private def V_n14r154 : PLift (RootOK F_n14r154 I_n14r154 = true) := ⟨by decide +kernel⟩
private def c_n14w211 : PLift ((go 2 F_n14r154 (pp F_n14r154) (ps F_n14r154) 381 0 I_n14r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n153 : Ext F_n14r154 381 0 2 :=
  (runD V_n14r154.down c_n14w211.down (by decide) (by decide))

private def c_n14w212 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 381 383 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (383, 1)]
private def I_n14r155 : List (ℕ × ℕ) := [(0, 1), (3, 1517968855392), (1517968855394, 1517968855395), (1526079262365, 1526079262366), (1526079262368, 3044048117757), (3044048117759, 3044048117760)]
private def V_n14r155 : PLift (RootOK F_n14r155 I_n14r155 = true) := ⟨by decide +kernel⟩
private def c_n14w213 : PLift ((go 2 F_n14r155 (pp F_n14r155) (ps F_n14r155) 385 0 I_n14r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n154 : Ext F_n14r155 385 0 2 :=
  (runD V_n14r155.down c_n14w213.down (by decide) (by decide))

private def F_n14r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (383, 2)]
private def I_n14r156 : List (ℕ × ℕ) := [(0, 1), (3, 581389998824922), (581389998824924, 581389998824925), (584488357485795, 584488357485796), (584488357485798, 1165878356310717), (1165878356310719, 1165878356310720)]
private def V_n14r156 : PLift (RootOK F_n14r156 I_n14r156 = true) := ⟨by decide +kernel⟩
private def c_n14w214 : PLift ((go 2 F_n14r156 (pp F_n14r156) (ps F_n14r156) 385 0 I_n14r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n155 : Ext F_n14r156 385 0 2 :=
  (runD V_n14r156.down c_n14w214.down (by decide) (by decide))

private def c_n14w215 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 385 389 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (389, 1)]
private def I_n14r157 : List (ℕ × ℕ) := [(0, 1), (3, 1541624860302), (1541624860304, 1541624860305), (1549986509295, 1549986509296), (1549986509298, 3091611369597), (3091611369599, 3091611369600)]
private def V_n14r157 : PLift (RootOK F_n14r157 I_n14r157 = true) := ⟨by decide +kernel⟩
private def c_n14w216 : PLift ((go 2 F_n14r157 (pp F_n14r157) (ps F_n14r157) 391 0 I_n14r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n156 : Ext F_n14r157 391 0 2 :=
  (runD V_n14r157.down c_n14w216.down (by decide) (by decide))

private def F_n14r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 3), (389, 2)]
private def I_n14r158 : List (ℕ × ℕ) := [(0, 1), (3, 599699997867282), (599699997867284, 599699997867285), (602944752115755, 602944752115756), (602944752115758, 1202644749983037), (1202644749983039, 1202644749983040)]
private def V_n14r158 : PLift (RootOK F_n14r158 I_n14r158 = true) := ⟨by decide +kernel⟩
private def c_n14w217 : PLift ((go 2 F_n14r158 (pp F_n14r158) (ps F_n14r158) 391 0 I_n14r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n157 : Ext F_n14r158 391 0 2 :=
  (runD V_n14r158.down c_n14w217.down (by decide) (by decide))

private def c_n14w218 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 391 401 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w219 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 401 409 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w220 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 409 419 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w221 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 419 421 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w222 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 421 431 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w223 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 431 433 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w224 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 433 439 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w225 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 439 443 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w226 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 443 449 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w227 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 449 457 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w228 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 457 461 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w229 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 461 463 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w230 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 463 467 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w231 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 467 487 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w232 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 487 499 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w233 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 499 521 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w234 : PLift ((go 3 F_n14r106 (pp F_n14r106) (ps F_n14r106) 521 0 I_n14r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n158 : Ext F_n14r106 235 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n14r106.down c_n14w145.down (by decide) (by decide)) (ext_peel (p := 239) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n106, n14n107]) (by decide))) (ext_split (ext_peel (p := 241) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n108, n14n109]) (by decide)) (runD V_n14r106.down c_n14w150.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 251) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n110, n14n111]) (by decide)) (runD V_n14r106.down c_n14w153.down (by decide) (by decide))) (ext_split (ext_peel (p := 257) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n112, n14n113]) (by decide)) (runD V_n14r106.down c_n14w156.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 263) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n114, n14n115]) (by decide)) (runD V_n14r106.down c_n14w159.down (by decide) (by decide))) (ext_split (ext_peel (p := 269) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n116, n14n117]) (by decide)) (ext_peel (p := 271) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n118, n14n119]) (by decide)))) (ext_split (ext_split (runD V_n14r106.down c_n14w164.down (by decide) (by decide)) (ext_peel (p := 277) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n120, n14n121]) (by decide))) (ext_split (runD V_n14r106.down c_n14w167.down (by decide) (by decide)) (ext_peel (p := 281) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n122, n14n123]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 283) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n124, n14n125]) (by decide)) (runD V_n14r106.down c_n14w172.down (by decide) (by decide))) (ext_split (ext_peel (p := 293) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n126, n14n127]) (by decide)) (runD V_n14r106.down c_n14w175.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 307) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n128, n14n129]) (by decide)) (runD V_n14r106.down c_n14w178.down (by decide) (by decide))) (ext_split (ext_peel (p := 311) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n130, n14n131]) (by decide)) (ext_peel (p := 313) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n132, n14n133]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n14r106.down c_n14w183.down (by decide) (by decide)) (ext_peel (p := 317) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n134, n14n135]) (by decide))) (ext_split (runD V_n14r106.down c_n14w186.down (by decide) (by decide)) (ext_peel (p := 331) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n136, n14n137]) (by decide)))) (ext_split (ext_split (runD V_n14r106.down c_n14w189.down (by decide) (by decide)) (ext_peel (p := 337) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n138, n14n139]) (by decide))) (ext_split (runD V_n14r106.down c_n14w192.down (by decide) (by decide)) (ext_peel (p := 347) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n140, n14n141]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 349) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n142, n14n143]) (by decide)) (runD V_n14r106.down c_n14w197.down (by decide) (by decide))) (ext_split (ext_peel (p := 353) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n144, n14n145]) (by decide)) (runD V_n14r106.down c_n14w200.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 359) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n146, n14n147]) (by decide)) (runD V_n14r106.down c_n14w203.down (by decide) (by decide))) (ext_split (ext_peel (p := 367) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n148, n14n149]) (by decide)) (runD V_n14r106.down c_n14w206.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 373) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n150, n14n151]) (by decide)) (runD V_n14r106.down c_n14w209.down (by decide) (by decide))) (ext_split (ext_peel (p := 379) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n152, n14n153]) (by decide)) (runD V_n14r106.down c_n14w212.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 383) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n154, n14n155]) (by decide)) (runD V_n14r106.down c_n14w215.down (by decide) (by decide))) (ext_split (ext_peel (p := 389) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n156, n14n157]) (by decide)) (runD V_n14r106.down c_n14w218.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n14r106.down c_n14w219.down (by decide) (by decide)) (runD V_n14r106.down c_n14w220.down (by decide) (by decide))) (ext_split (runD V_n14r106.down c_n14w221.down (by decide) (by decide)) (runD V_n14r106.down c_n14w222.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r106.down c_n14w223.down (by decide) (by decide)) (runD V_n14r106.down c_n14w224.down (by decide) (by decide))) (ext_split (runD V_n14r106.down c_n14w225.down (by decide) (by decide)) (runD V_n14r106.down c_n14w226.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n14r106.down c_n14w227.down (by decide) (by decide)) (runD V_n14r106.down c_n14w228.down (by decide) (by decide))) (ext_split (runD V_n14r106.down c_n14w229.down (by decide) (by decide)) (runD V_n14r106.down c_n14w230.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r106.down c_n14w231.down (by decide) (by decide)) (runD V_n14r106.down c_n14w232.down (by decide) (by decide))) (ext_split (runD V_n14r106.down c_n14w233.down (by decide) (by decide)) (runD V_n14r106.down c_n14w234.down (by decide) (by decide))))))))

private def F_n14r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 4)]
private def I_n14r159 : List (ℕ × ℕ) := [(0, 1), (3, 918641524626), (918641524628, 918641524629), (928398089115, 928398089116), (928398089118, 1847039613741), (1847039613743, 1847039613744)]
private def V_n14r159 : PLift (RootOK F_n14r159 I_n14r159 = true) := ⟨by decide +kernel⟩
private def c_n14w235 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 235 241 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w236 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 241 251 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w237 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 251 257 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w238 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 257 263 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w239 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 263 269 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w240 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 269 271 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w241 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 271 277 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w242 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 277 281 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w243 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 281 283 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w244 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 283 293 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w245 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 293 307 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w246 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 307 311 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w247 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 311 313 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w248 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 313 317 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w249 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 317 331 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w250 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 331 337 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w251 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 337 347 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w252 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 347 349 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w253 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 349 353 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w254 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 353 359 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w255 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 359 367 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w256 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 367 373 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w257 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 373 379 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w258 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 379 383 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w259 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 383 397 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w260 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 397 409 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w261 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 409 421 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w262 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 421 433 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w263 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 433 449 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w264 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 449 463 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w265 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 463 491 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w266 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 491 563 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w267 : PLift ((go 3 F_n14r159 (pp F_n14r159) (ps F_n14r159) 563 0 I_n14r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n159 : Ext F_n14r159 235 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n14r159.down c_n14w235.down (by decide) (by decide)) (runD V_n14r159.down c_n14w236.down (by decide) (by decide))) (ext_split (runD V_n14r159.down c_n14w237.down (by decide) (by decide)) (runD V_n14r159.down c_n14w238.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r159.down c_n14w239.down (by decide) (by decide)) (runD V_n14r159.down c_n14w240.down (by decide) (by decide))) (ext_split (runD V_n14r159.down c_n14w241.down (by decide) (by decide)) (runD V_n14r159.down c_n14w242.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n14r159.down c_n14w243.down (by decide) (by decide)) (runD V_n14r159.down c_n14w244.down (by decide) (by decide))) (ext_split (runD V_n14r159.down c_n14w245.down (by decide) (by decide)) (runD V_n14r159.down c_n14w246.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r159.down c_n14w247.down (by decide) (by decide)) (runD V_n14r159.down c_n14w248.down (by decide) (by decide))) (ext_split (runD V_n14r159.down c_n14w249.down (by decide) (by decide)) (runD V_n14r159.down c_n14w250.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n14r159.down c_n14w251.down (by decide) (by decide)) (runD V_n14r159.down c_n14w252.down (by decide) (by decide))) (ext_split (runD V_n14r159.down c_n14w253.down (by decide) (by decide)) (runD V_n14r159.down c_n14w254.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r159.down c_n14w255.down (by decide) (by decide)) (runD V_n14r159.down c_n14w256.down (by decide) (by decide))) (ext_split (runD V_n14r159.down c_n14w257.down (by decide) (by decide)) (runD V_n14r159.down c_n14w258.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n14r159.down c_n14w259.down (by decide) (by decide)) (runD V_n14r159.down c_n14w260.down (by decide) (by decide))) (ext_split (runD V_n14r159.down c_n14w261.down (by decide) (by decide)) (runD V_n14r159.down c_n14w262.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r159.down c_n14w263.down (by decide) (by decide)) (runD V_n14r159.down c_n14w264.down (by decide) (by decide))) (ext_split (runD V_n14r159.down c_n14w265.down (by decide) (by decide)) (ext_split (runD V_n14r159.down c_n14w266.down (by decide) (by decide)) (runD V_n14r159.down c_n14w267.down (by decide) (by decide))))))))

private def F_n14r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1)]
private def I_n14r160 : List (ℕ × ℕ) := [(0, 1), (3, 86214), (86216, 86217), (87255, 87256), (87258, 173469), (173471, 173472)]
private def V_n14r160 : PLift (RootOK F_n14r160 I_n14r160 = true) := ⟨by decide +kernel⟩
private def c_n14w268 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 279 281 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (281, 1)]
private def I_n14r161 : List (ℕ × ℕ) := [(0, 1), (3, 24400446), (24400448, 24400449), (24518655, 24518656), (24518658, 48919101), (48919103, 48919104)]
private def V_n14r161 : PLift (RootOK F_n14r161 I_n14r161 = true) := ⟨by decide +kernel⟩
private def c_n14w269 : PLift ((go 2 F_n14r161 (pp F_n14r161) (ps F_n14r161) 283 0 I_n14r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n160 : Ext F_n14r161 283 0 2 :=
  (runD V_n14r161.down c_n14w269.down (by decide) (by decide))

private def F_n14r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (281, 2)]
private def I_n14r162 : List (ℕ × ℕ) := [(0, 1), (3, 6856699638), (6856699640, 6856699641), (6889742055, 6889742056), (6889742058, 13746441693), (13746441695, 13746441696)]
private def V_n14r162 : PLift (RootOK F_n14r162 I_n14r162 = true) := ⟨by decide +kernel⟩
private def c_n14w270 : PLift ((go 2 F_n14r162 (pp F_n14r162) (ps F_n14r162) 283 0 I_n14r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n161 : Ext F_n14r162 283 0 2 :=
  (runD V_n14r162.down c_n14w270.down (by decide) (by decide))

private def F_n14r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (281, 3)]
private def I_n14r163 : List (ℕ × ℕ) := [(0, 1), (3, 1926732772590), (1926732772592, 1926732772593), (1936017517455, 1936017517456), (1936017517458, 3862750290045), (3862750290047, 3862750290048)]
private def V_n14r163 : PLift (RootOK F_n14r163 I_n14r163 = true) := ⟨by decide +kernel⟩
private def c_n14w271 : PLift ((go 2 F_n14r163 (pp F_n14r163) (ps F_n14r163) 283 0 I_n14r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n162 : Ext F_n14r163 283 0 2 :=
  (runD V_n14r163.down c_n14w271.down (by decide) (by decide))

private def F_n14r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (281, 4)]
private def I_n14r164 : List (ℕ × ℕ) := [(0, 1), (3, 541411909272102), (541411909272104, 541411909272105), (544020922404855, 544020922404856), (544020922404858, 1085432831676957), (1085432831676959, 1085432831676960)]
private def V_n14r164 : PLift (RootOK F_n14r164 I_n14r164 = true) := ⟨by decide +kernel⟩
private def c_n14w272 : PLift ((go 2 F_n14r164 (pp F_n14r164) (ps F_n14r164) 283 0 I_n14r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n163 : Ext F_n14r164 283 0 2 :=
  (runD V_n14r164.down c_n14w272.down (by decide) (by decide))

private def F_n14r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (283, 1)]
private def I_n14r165 : List (ℕ × ℕ) := [(0, 1), (3, 24572880), (24572882, 24572883), (24693165, 24693166), (24693168, 49266045), (49266047, 49266048)]
private def V_n14r165 : PLift (RootOK F_n14r165 I_n14r165 = true) := ⟨by decide +kernel⟩
private def c_n14w273 : PLift ((go 2 F_n14r165 (pp F_n14r165) (ps F_n14r165) 285 0 I_n14r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n164 : Ext F_n14r165 285 0 2 :=
  (runD V_n14r165.down c_n14w273.down (by decide) (by decide))

private def F_n14r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (283, 2)]
private def I_n14r166 : List (ℕ × ℕ) := [(0, 1), (3, 6954299358), (6954299360, 6954299361), (6988165695, 6988165696), (6988165698, 13942465053), (13942465055, 13942465056)]
private def V_n14r166 : PLift (RootOK F_n14r166 I_n14r166 = true) := ⟨by decide +kernel⟩
private def c_n14w274 : PLift ((go 2 F_n14r166 (pp F_n14r166) (ps F_n14r166) 285 0 I_n14r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n165 : Ext F_n14r166 285 0 2 :=
  (runD V_n14r166.down c_n14w274.down (by decide) (by decide))

private def F_n14r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (283, 3)]
private def I_n14r167 : List (ℕ × ℕ) := [(0, 1), (3, 1968066892632), (1968066892634, 1968066892635), (1977650891685, 1977650891686), (1977650891688, 3945717784317), (3945717784319, 3945717784320)]
private def V_n14r167 : PLift (RootOK F_n14r167 I_n14r167 = true) := ⟨by decide +kernel⟩
private def c_n14w275 : PLift ((go 2 F_n14r167 (pp F_n14r167) (ps F_n14r167) 285 0 I_n14r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n166 : Ext F_n14r167 285 0 2 :=
  (runD V_n14r167.down c_n14w275.down (by decide) (by decide))

private def F_n14r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (283, 4)]
private def I_n14r168 : List (ℕ × ℕ) := [(0, 1), (3, 556962930789174), (556962930789176, 556962930789177), (559675202346855, 559675202346856), (559675202346858, 1116638133136029), (1116638133136031, 1116638133136032)]
private def V_n14r168 : PLift (RootOK F_n14r168 I_n14r168 = true) := ⟨by decide +kernel⟩
private def c_n14w276 : PLift ((go 2 F_n14r168 (pp F_n14r168) (ps F_n14r168) 285 0 I_n14r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n167 : Ext F_n14r168 285 0 2 :=
  (runD V_n14r168.down c_n14w276.down (by decide) (by decide))

private def c_n14w277 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 285 293 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (293, 1)]
private def I_n14r169 : List (ℕ × ℕ) := [(0, 1), (3, 25435050), (25435052, 25435053), (25565715, 25565716), (25565718, 51000765), (51000767, 51000768)]
private def V_n14r169 : PLift (RootOK F_n14r169 I_n14r169 = true) := ⟨by decide +kernel⟩
private def c_n14w278 : PLift ((go 2 F_n14r169 (pp F_n14r169) (ps F_n14r169) 295 0 I_n14r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n168 : Ext F_n14r169 295 0 2 :=
  (runD V_n14r169.down c_n14w278.down (by decide) (by decide))

private def F_n14r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (293, 2)]
private def I_n14r170 : List (ℕ × ℕ) := [(0, 1), (3, 7452643998), (7452644000, 7452644001), (7490754495, 7490754496), (7490754498, 14943398493), (14943398495, 14943398496)]
private def V_n14r170 : PLift (RootOK F_n14r170 I_n14r170 = true) := ⟨by decide +kernel⟩
private def c_n14w279 : PLift ((go 2 F_n14r170 (pp F_n14r170) (ps F_n14r170) 295 0 I_n14r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n169 : Ext F_n14r170 295 0 2 :=
  (runD V_n14r170.down c_n14w279.down (by decide) (by decide))

private def F_n14r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (293, 3)]
private def I_n14r171 : List (ℕ × ℕ) := [(0, 1), (3, 2183624865762), (2183624865764, 2183624865765), (2194791067035, 2194791067036), (2194791067038, 4378415932797), (4378415932799, 4378415932800)]
private def V_n14r171 : PLift (RootOK F_n14r171 I_n14r171 = true) := ⟨by decide +kernel⟩
private def c_n14w280 : PLift ((go 2 F_n14r171 (pp F_n14r171) (ps F_n14r171) 295 0 I_n14r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n170 : Ext F_n14r171 295 0 2 :=
  (runD V_n14r171.down c_n14w280.down (by decide) (by decide))

private def F_n14r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (293, 4)]
private def I_n14r172 : List (ℕ × ℕ) := [(0, 1), (3, 639802085842614), (639802085842616, 639802085842617), (643073782641255, 643073782641256), (643073782641258, 1282875868483869), (1282875868483871, 1282875868483872)]
private def V_n14r172 : PLift (RootOK F_n14r172 I_n14r172 = true) := ⟨by decide +kernel⟩
private def c_n14w281 : PLift ((go 2 F_n14r172 (pp F_n14r172) (ps F_n14r172) 295 0 I_n14r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n171 : Ext F_n14r172 295 0 2 :=
  (runD V_n14r172.down c_n14w281.down (by decide) (by decide))

private def c_n14w282 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 295 307 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (307, 1)]
private def I_n14r173 : List (ℕ × ℕ) := [(0, 1), (3, 26642088), (26642090, 26642091), (26787285, 26787286), (26787288, 53429373), (53429375, 53429376)]
private def V_n14r173 : PLift (RootOK F_n14r173 I_n14r173 = true) := ⟨by decide +kernel⟩
private def c_n14w283 : PLift ((go 2 F_n14r173 (pp F_n14r173) (ps F_n14r173) 309 0 I_n14r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n172 : Ext F_n14r173 309 0 2 :=
  (runD V_n14r173.down c_n14w283.down (by decide) (by decide))

private def F_n14r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (307, 2)]
private def I_n14r174 : List (ℕ × ℕ) := [(0, 1), (3, 8179295406), (8179295408, 8179295409), (8223696495, 8223696496), (8223696498, 16402991901), (16402991903, 16402991904)]
private def V_n14r174 : PLift (RootOK F_n14r174 I_n14r174 = true) := ⟨by decide +kernel⟩
private def c_n14w284 : PLift ((go 2 F_n14r174 (pp F_n14r174) (ps F_n14r174) 309 0 I_n14r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n173 : Ext F_n14r174 309 0 2 :=
  (runD V_n14r174.down c_n14w284.down (by decide) (by decide))

private def F_n14r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (307, 3)]
private def I_n14r175 : List (ℕ × ℕ) := [(0, 1), (3, 2511043864032), (2511043864034, 2511043864035), (2524674823965, 2524674823966), (2524674823968, 5035718687997), (5035718687999, 5035718688000)]
private def V_n14r175 : PLift (RootOK F_n14r175 I_n14r175 = true) := ⟨by decide +kernel⟩
private def c_n14w285 : PLift ((go 2 F_n14r175 (pp F_n14r175) (ps F_n14r175) 309 0 I_n14r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n174 : Ext F_n14r175 309 0 2 :=
  (runD V_n14r175.down c_n14w285.down (by decide) (by decide))

private def F_n14r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (307, 4)]
private def I_n14r176 : List (ℕ × ℕ) := [(0, 1), (3, 770890466432214), (770890466432216, 770890466432217), (775075170957255, 775075170957256), (775075170957258, 1545965637389469), (1545965637389471, 1545965637389472)]
private def V_n14r176 : PLift (RootOK F_n14r176 I_n14r176 = true) := ⟨by decide +kernel⟩
private def c_n14w286 : PLift ((go 2 F_n14r176 (pp F_n14r176) (ps F_n14r176) 309 0 I_n14r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n175 : Ext F_n14r176 309 0 2 :=
  (runD V_n14r176.down c_n14w286.down (by decide) (by decide))

private def c_n14w287 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 309 311 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (311, 1)]
private def I_n14r177 : List (ℕ × ℕ) := [(0, 1), (3, 26986956), (26986958, 26986959), (27136305, 27136306), (27136308, 54123261), (54123263, 54123264)]
private def V_n14r177 : PLift (RootOK F_n14r177 I_n14r177 = true) := ⟨by decide +kernel⟩
private def c_n14w288 : PLift ((go 2 F_n14r177 (pp F_n14r177) (ps F_n14r177) 313 0 I_n14r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n176 : Ext F_n14r177 313 0 2 :=
  (runD V_n14r177.down c_n14w288.down (by decide) (by decide))

private def F_n14r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (311, 2)]
private def I_n14r178 : List (ℕ × ℕ) := [(0, 1), (3, 8393117718), (8393117720, 8393117721), (8439390855, 8439390856), (8439390858, 16832508573), (16832508575, 16832508576)]
private def V_n14r178 : PLift (RootOK F_n14r178 I_n14r178 = true) := ⟨by decide +kernel⟩
private def c_n14w289 : PLift ((go 2 F_n14r178 (pp F_n14r178) (ps F_n14r178) 313 0 I_n14r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n177 : Ext F_n14r178 313 0 2 :=
  (runD V_n14r178.down c_n14w289.down (by decide) (by decide))

private def F_n14r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (311, 3)]
private def I_n14r179 : List (ℕ × ℕ) := [(0, 1), (3, 2610259784700), (2610259784702, 2610259784703), (2624650555905, 2624650555906), (2624650555908, 5234910340605), (5234910340607, 5234910340608)]
private def V_n14r179 : PLift (RootOK F_n14r179 I_n14r179 = true) := ⟨by decide +kernel⟩
private def c_n14w290 : PLift ((go 2 F_n14r179 (pp F_n14r179) (ps F_n14r179) 313 0 I_n14r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n178 : Ext F_n14r179 313 0 2 :=
  (runD V_n14r179.down c_n14w290.down (by decide) (by decide))

private def F_n14r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (311, 4)]
private def I_n14r180 : List (ℕ × ℕ) := [(0, 1), (3, 811790793216102), (811790793216104, 811790793216105), (816266322886455, 816266322886456), (816266322886458, 1628057116102557), (1628057116102559, 1628057116102560)]
private def V_n14r180 : PLift (RootOK F_n14r180 I_n14r180 = true) := ⟨by decide +kernel⟩
private def c_n14w291 : PLift ((go 2 F_n14r180 (pp F_n14r180) (ps F_n14r180) 313 0 I_n14r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n179 : Ext F_n14r180 313 0 2 :=
  (runD V_n14r180.down c_n14w291.down (by decide) (by decide))

private def F_n14r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (313, 1)]
private def I_n14r181 : List (ℕ × ℕ) := [(0, 1), (3, 27159390), (27159392, 27159393), (27310815, 27310816), (27310818, 54470205), (54470207, 54470208)]
private def V_n14r181 : PLift (RootOK F_n14r181 I_n14r181 = true) := ⟨by decide +kernel⟩
private def c_n14w292 : PLift ((go 2 F_n14r181 (pp F_n14r181) (ps F_n14r181) 315 0 I_n14r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n180 : Ext F_n14r181 315 0 2 :=
  (runD V_n14r181.down c_n14w292.down (by decide) (by decide))

private def F_n14r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (313, 2)]
private def I_n14r182 : List (ℕ × ℕ) := [(0, 1), (3, 8501063478), (8501063480, 8501063481), (8548285095, 8548285096), (8548285098, 17049348573), (17049348575, 17049348576)]
private def V_n14r182 : PLift (RootOK F_n14r182 I_n14r182 = true) := ⟨by decide +kernel⟩
private def c_n14w293 : PLift ((go 2 F_n14r182 (pp F_n14r182) (ps F_n14r182) 315 0 I_n14r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n181 : Ext F_n14r182 315 0 2 :=
  (runD V_n14r182.down c_n14w293.down (by decide) (by decide))

private def F_n14r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (313, 3)]
private def I_n14r183 : List (ℕ × ℕ) := [(0, 1), (3, 2660833043022), (2660833043024, 2660833043025), (2675613234735, 2675613234736), (2675613234738, 5336446277757), (5336446277759, 5336446277760)]
private def V_n14r183 : PLift (RootOK F_n14r183 I_n14r183 = true) := ⟨by decide +kernel⟩
private def c_n14w294 : PLift ((go 2 F_n14r183 (pp F_n14r183) (ps F_n14r183) 315 0 I_n14r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n182 : Ext F_n14r183 315 0 2 :=
  (runD V_n14r183.down c_n14w294.down (by decide) (by decide))

private def F_n14r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (313, 4)]
private def I_n14r184 : List (ℕ × ℕ) := [(0, 1), (3, 832840742640294), (832840742640296, 832840742640297), (837466942472055, 837466942472056), (837466942472058, 1670307685112349), (1670307685112351, 1670307685112352)]
private def V_n14r184 : PLift (RootOK F_n14r184 I_n14r184 = true) := ⟨by decide +kernel⟩
private def c_n14w295 : PLift ((go 2 F_n14r184 (pp F_n14r184) (ps F_n14r184) 315 0 I_n14r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n183 : Ext F_n14r184 315 0 2 :=
  (runD V_n14r184.down c_n14w295.down (by decide) (by decide))

private def c_n14w296 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 315 317 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (317, 1)]
private def I_n14r185 : List (ℕ × ℕ) := [(0, 1), (3, 27504258), (27504260, 27504261), (27659835, 27659836), (27659838, 55164093), (55164095, 55164096)]
private def V_n14r185 : PLift (RootOK F_n14r185 I_n14r185 = true) := ⟨by decide +kernel⟩
private def c_n14w297 : PLift ((go 2 F_n14r185 (pp F_n14r185) (ps F_n14r185) 319 0 I_n14r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n184 : Ext F_n14r185 319 0 2 :=
  (runD V_n14r185.down c_n14w297.down (by decide) (by decide))

private def F_n14r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (317, 2)]
private def I_n14r186 : List (ℕ × ℕ) := [(0, 1), (3, 8719024206), (8719024208, 8719024209), (8768167695, 8768167696), (8768167698, 17487191901), (17487191903, 17487191904)]
private def V_n14r186 : PLift (RootOK F_n14r186 I_n14r186 = true) := ⟨by decide +kernel⟩
private def c_n14w298 : PLift ((go 2 F_n14r186 (pp F_n14r186) (ps F_n14r186) 319 0 I_n14r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n185 : Ext F_n14r186 319 0 2 :=
  (runD V_n14r186.down c_n14w298.down (by decide) (by decide))

private def F_n14r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (317, 3)]
private def I_n14r187 : List (ℕ × ℕ) := [(0, 1), (3, 2763930847722), (2763930847724, 2763930847725), (2779509159315, 2779509159316), (2779509159318, 5543440007037), (5543440007039, 5543440007040)]
private def V_n14r187 : PLift (RootOK F_n14r187 I_n14r187 = true) := ⟨by decide +kernel⟩
private def c_n14w299 : PLift ((go 2 F_n14r187 (pp F_n14r187) (ps F_n14r187) 319 0 I_n14r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n186 : Ext F_n14r187 319 0 2 :=
  (runD V_n14r187.down c_n14w299.down (by decide) (by decide))

private def F_n14r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (317, 4)]
private def I_n14r188 : List (ℕ × ℕ) := [(0, 1), (3, 876166078902294), (876166078902296, 876166078902297), (881104403502855, 881104403502856), (881104403502858, 1757270482405149), (1757270482405151, 1757270482405152)]
private def V_n14r188 : PLift (RootOK F_n14r188 I_n14r188 = true) := ⟨by decide +kernel⟩
private def c_n14w300 : PLift ((go 2 F_n14r188 (pp F_n14r188) (ps F_n14r188) 319 0 I_n14r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n187 : Ext F_n14r188 319 0 2 :=
  (runD V_n14r188.down c_n14w300.down (by decide) (by decide))

private def c_n14w301 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 319 331 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (331, 1)]
private def I_n14r189 : List (ℕ × ℕ) := [(0, 1), (3, 28711296), (28711298, 28711299), (28881405, 28881406), (28881408, 57592701), (57592703, 57592704)]
private def V_n14r189 : PLift (RootOK F_n14r189 I_n14r189 = true) := ⟨by decide +kernel⟩
private def c_n14w302 : PLift ((go 2 F_n14r189 (pp F_n14r189) (ps F_n14r189) 333 0 I_n14r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n188 : Ext F_n14r189 333 0 2 :=
  (runD V_n14r189.down c_n14w302.down (by decide) (by decide))

private def F_n14r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (331, 2)]
private def I_n14r190 : List (ℕ × ℕ) := [(0, 1), (3, 9503613438), (9503613440, 9503613441), (9559745055, 9559745056), (9559745058, 19063358493), (19063358495, 19063358496)]
private def V_n14r190 : PLift (RootOK F_n14r190 I_n14r190 = true) := ⟨by decide +kernel⟩
private def c_n14w303 : PLift ((go 2 F_n14r190 (pp F_n14r190) (ps F_n14r190) 333 0 I_n14r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n189 : Ext F_n14r190 333 0 2 :=
  (runD V_n14r190.down c_n14w303.down (by decide) (by decide))

private def F_n14r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (331, 3)]
private def I_n14r191 : List (ℕ × ℕ) := [(0, 1), (3, 3145696222440), (3145696222442, 3145696222443), (3164275613205, 3164275613206), (3164275613208, 6309971835645), (6309971835647, 6309971835648)]
private def V_n14r191 : PLift (RootOK F_n14r191 I_n14r191 = true) := ⟨by decide +kernel⟩
private def c_n14w304 : PLift ((go 2 F_n14r191 (pp F_n14r191) (ps F_n14r191) 333 0 I_n14r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n190 : Ext F_n14r191 333 0 2 :=
  (runD V_n14r191.down c_n14w304.down (by decide) (by decide))

private def F_n14r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (331, 4)]
private def I_n14r192 : List (ℕ × ℕ) := [(0, 1), (3, 1041225449802102), (1041225449802104, 1041225449802105), (1047375227970855, 1047375227970856), (1047375227970858, 2088600677772957), (2088600677772959, 2088600677772960)]
private def V_n14r192 : PLift (RootOK F_n14r192 I_n14r192 = true) := ⟨by decide +kernel⟩
private def c_n14w305 : PLift ((go 2 F_n14r192 (pp F_n14r192) (ps F_n14r192) 333 0 I_n14r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n191 : Ext F_n14r192 333 0 2 :=
  (runD V_n14r192.down c_n14w305.down (by decide) (by decide))

private def c_n14w306 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 333 337 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (337, 1)]
private def I_n14r193 : List (ℕ × ℕ) := [(0, 1), (3, 29228598), (29228600, 29228601), (29404935, 29404936), (29404938, 58633533), (58633535, 58633536)]
private def V_n14r193 : PLift (RootOK F_n14r193 I_n14r193 = true) := ⟨by decide +kernel⟩
private def c_n14w307 : PLift ((go 2 F_n14r193 (pp F_n14r193) (ps F_n14r193) 339 0 I_n14r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n192 : Ext F_n14r193 339 0 2 :=
  (runD V_n14r193.down c_n14w307.down (by decide) (by decide))

private def F_n14r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (337, 2)]
private def I_n14r194 : List (ℕ × ℕ) := [(0, 1), (3, 9850212006), (9850212008, 9850212009), (9909463095, 9909463096), (9909463098, 19759675101), (19759675103, 19759675104)]
private def V_n14r194 : PLift (RootOK F_n14r194 I_n14r194 = true) := ⟨by decide +kernel⟩
private def c_n14w308 : PLift ((go 2 F_n14r194 (pp F_n14r194) (ps F_n14r194) 339 0 I_n14r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n193 : Ext F_n14r194 339 0 2 :=
  (runD V_n14r194.down c_n14w308.down (by decide) (by decide))

private def F_n14r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (337, 3)]
private def I_n14r195 : List (ℕ × ℕ) := [(0, 1), (3, 3319521620502), (3319521620504, 3319521620505), (3339489063015, 3339489063016), (3339489063018, 6659010683517), (6659010683519, 6659010683520)]
private def V_n14r195 : PLift (RootOK F_n14r195 I_n14r195 = true) := ⟨by decide +kernel⟩
private def c_n14w309 : PLift ((go 2 F_n14r195 (pp F_n14r195) (ps F_n14r195) 339 0 I_n14r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n194 : Ext F_n14r195 339 0 2 :=
  (runD V_n14r195.down c_n14w309.down (by decide) (by decide))

private def F_n14r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (337, 4)]
private def I_n14r196 : List (ℕ × ℕ) := [(0, 1), (3, 1118678786283654), (1118678786283656, 1118678786283657), (1125407814236055, 1125407814236056), (1125407814236058, 2244086600519709), (2244086600519711, 2244086600519712)]
private def V_n14r196 : PLift (RootOK F_n14r196 I_n14r196 = true) := ⟨by decide +kernel⟩
private def c_n14w310 : PLift ((go 2 F_n14r196 (pp F_n14r196) (ps F_n14r196) 339 0 I_n14r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n195 : Ext F_n14r196 339 0 2 :=
  (runD V_n14r196.down c_n14w310.down (by decide) (by decide))

private def c_n14w311 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 339 347 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (347, 1)]
private def I_n14r197 : List (ℕ × ℕ) := [(0, 1), (3, 30090768), (30090770, 30090771), (30277485, 30277486), (30277488, 60368253), (60368255, 60368256)]
private def V_n14r197 : PLift (RootOK F_n14r197 I_n14r197 = true) := ⟨by decide +kernel⟩
private def c_n14w312 : PLift ((go 2 F_n14r197 (pp F_n14r197) (ps F_n14r197) 349 0 I_n14r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n196 : Ext F_n14r197 349 0 2 :=
  (runD V_n14r197.down c_n14w312.down (by decide) (by decide))

private def F_n14r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (347, 2)]
private def I_n14r198 : List (ℕ × ℕ) := [(0, 1), (3, 10441671006), (10441671008, 10441671009), (10506287295, 10506287296), (10506287298, 20947958301), (20947958303, 20947958304)]
private def V_n14r198 : PLift (RootOK F_n14r198 I_n14r198 = true) := ⟨by decide +kernel⟩
private def c_n14w313 : PLift ((go 2 F_n14r198 (pp F_n14r198) (ps F_n14r198) 349 0 I_n14r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n197 : Ext F_n14r198 349 0 2 :=
  (runD V_n14r198.down c_n14w313.down (by decide) (by decide))

private def F_n14r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (347, 3)]
private def I_n14r199 : List (ℕ × ℕ) := [(0, 1), (3, 3623260013592), (3623260013594, 3623260013595), (3645681691365, 3645681691366), (3645681691368, 7268941704957), (7268941704959, 7268941704960)]
private def V_n14r199 : PLift (RootOK F_n14r199 I_n14r199 = true) := ⟨by decide +kernel⟩
private def c_n14w314 : PLift ((go 2 F_n14r199 (pp F_n14r199) (ps F_n14r199) 349 0 I_n14r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n198 : Ext F_n14r199 349 0 2 :=
  (runD V_n14r199.down c_n14w314.down (by decide) (by decide))

private def F_n14r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (347, 4)]
private def I_n14r200 : List (ℕ × ℕ) := [(0, 1), (3, 1257271224890934), (1257271224890936, 1257271224890937), (1265051546903655, 1265051546903656), (1265051546903658, 2522322771794589), (2522322771794591, 2522322771794592)]
private def V_n14r200 : PLift (RootOK F_n14r200 I_n14r200 = true) := ⟨by decide +kernel⟩
private def c_n14w315 : PLift ((go 2 F_n14r200 (pp F_n14r200) (ps F_n14r200) 349 0 I_n14r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n199 : Ext F_n14r200 349 0 2 :=
  (runD V_n14r200.down c_n14w315.down (by decide) (by decide))

private def F_n14r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (349, 1)]
private def I_n14r201 : List (ℕ × ℕ) := [(0, 1), (3, 30263202), (30263204, 30263205), (30451995, 30451996), (30451998, 60715197), (60715199, 60715200)]
private def V_n14r201 : PLift (RootOK F_n14r201 I_n14r201 = true) := ⟨by decide +kernel⟩
private def c_n14w316 : PLift ((go 2 F_n14r201 (pp F_n14r201) (ps F_n14r201) 351 0 I_n14r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n200 : Ext F_n14r201 351 0 2 :=
  (runD V_n14r201.down c_n14w316.down (by decide) (by decide))

private def F_n14r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (349, 2)]
private def I_n14r202 : List (ℕ × ℕ) := [(0, 1), (3, 10562032014), (10562032016, 10562032017), (10627746255, 10627746256), (10627746258, 21189778269), (21189778271, 21189778272)]
private def V_n14r202 : PLift (RootOK F_n14r202 I_n14r202 = true) := ⟨by decide +kernel⟩
private def c_n14w317 : PLift ((go 2 F_n14r202 (pp F_n14r202) (ps F_n14r202) 351 0 I_n14r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n201 : Ext F_n14r202 351 0 2 :=
  (runD V_n14r202.down c_n14w317.down (by decide) (by decide))

private def F_n14r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (349, 3)]
private def I_n14r203 : List (ℕ × ℕ) := [(0, 1), (3, 3686149347402), (3686149347404, 3686149347405), (3709083442995, 3709083442996), (3709083442998, 7395232790397), (7395232790399, 7395232790400)]
private def V_n14r203 : PLift (RootOK F_n14r203 I_n14r203 = true) := ⟨by decide +kernel⟩
private def c_n14w318 : PLift ((go 2 F_n14r203 (pp F_n14r203) (ps F_n14r203) 351 0 I_n14r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n202 : Ext F_n14r203 351 0 2 :=
  (runD V_n14r203.down c_n14w318.down (by decide) (by decide))

private def F_n14r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (349, 4)]
private def I_n14r204 : List (ℕ × ℕ) := [(0, 1), (3, 1286466122417814), (1286466122417816, 1286466122417817), (1294470121605255, 1294470121605256), (1294470121605258, 2580936244023069), (2580936244023071, 2580936244023072)]
private def V_n14r204 : PLift (RootOK F_n14r204 I_n14r204 = true) := ⟨by decide +kernel⟩
private def c_n14w319 : PLift ((go 2 F_n14r204 (pp F_n14r204) (ps F_n14r204) 351 0 I_n14r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n203 : Ext F_n14r204 351 0 2 :=
  (runD V_n14r204.down c_n14w319.down (by decide) (by decide))

private def c_n14w320 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 351 353 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (353, 1)]
private def I_n14r205 : List (ℕ × ℕ) := [(0, 1), (3, 30608070), (30608072, 30608073), (30801015, 30801016), (30801018, 61409085), (61409087, 61409088)]
private def V_n14r205 : PLift (RootOK F_n14r205 I_n14r205 = true) := ⟨by decide +kernel⟩
private def c_n14w321 : PLift ((go 2 F_n14r205 (pp F_n14r205) (ps F_n14r205) 355 0 I_n14r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n204 : Ext F_n14r205 355 0 2 :=
  (runD V_n14r205.down c_n14w321.down (by decide) (by decide))

private def F_n14r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (353, 2)]
private def I_n14r206 : List (ℕ × ℕ) := [(0, 1), (3, 10804823238), (10804823240, 10804823241), (10872758295, 10872758296), (10872758298, 21677581533), (21677581535, 21677581536)]
private def V_n14r206 : PLift (RootOK F_n14r206 I_n14r206 = true) := ⟨by decide +kernel⟩
private def c_n14w322 : PLift ((go 2 F_n14r206 (pp F_n14r206) (ps F_n14r206) 355 0 I_n14r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n205 : Ext F_n14r206 355 0 2 :=
  (runD V_n14r206.down c_n14w322.down (by decide) (by decide))

private def F_n14r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (353, 3)]
private def I_n14r207 : List (ℕ × ℕ) := [(0, 1), (3, 3814102777542), (3814102777544, 3814102777545), (3838083678135, 3838083678136), (3838083678138, 7652186455677), (7652186455679, 7652186455680)]
private def V_n14r207 : PLift (RootOK F_n14r207 I_n14r207 = true) := ⟨by decide +kernel⟩
private def c_n14w323 : PLift ((go 2 F_n14r207 (pp F_n14r207) (ps F_n14r207) 355 0 I_n14r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n206 : Ext F_n14r207 355 0 2 :=
  (runD V_n14r207.down c_n14w323.down (by decide) (by decide))

private def F_n14r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (353, 4)]
private def I_n14r208 : List (ℕ × ℕ) := [(0, 1), (3, 1346378280646854), (1346378280646856, 1346378280646857), (1354843538381655, 1354843538381656), (1354843538381658, 2701221819028509), (2701221819028511, 2701221819028512)]
private def V_n14r208 : PLift (RootOK F_n14r208 I_n14r208 = true) := ⟨by decide +kernel⟩
private def c_n14w324 : PLift ((go 2 F_n14r208 (pp F_n14r208) (ps F_n14r208) 355 0 I_n14r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n207 : Ext F_n14r208 355 0 2 :=
  (runD V_n14r208.down c_n14w324.down (by decide) (by decide))

private def c_n14w325 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 355 359 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (359, 1)]
private def I_n14r209 : List (ℕ × ℕ) := [(0, 1), (3, 31125372), (31125374, 31125375), (31324545, 31324546), (31324548, 62449917), (62449919, 62449920)]
private def V_n14r209 : PLift (RootOK F_n14r209 I_n14r209 = true) := ⟨by decide +kernel⟩
private def c_n14w326 : PLift ((go 2 F_n14r209 (pp F_n14r209) (ps F_n14r209) 361 0 I_n14r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n208 : Ext F_n14r209 361 0 2 :=
  (runD V_n14r209.down c_n14w326.down (by decide) (by decide))

private def F_n14r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (359, 2)]
private def I_n14r210 : List (ℕ × ℕ) := [(0, 1), (3, 11174183094), (11174183096, 11174183097), (11245511655, 11245511656), (11245511658, 22419694749), (22419694751, 22419694752)]
private def V_n14r210 : PLift (RootOK F_n14r210 I_n14r210 = true) := ⟨by decide +kernel⟩
private def c_n14w327 : PLift ((go 2 F_n14r210 (pp F_n14r210) (ps F_n14r210) 361 0 I_n14r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n209 : Ext F_n14r210 361 0 2 :=
  (runD V_n14r210.down c_n14w327.down (by decide) (by decide))

private def F_n14r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (359, 3)]
private def I_n14r211 : List (ℕ × ℕ) := [(0, 1), (3, 4011531905292), (4011531905294, 4011531905295), (4037138684145, 4037138684146), (4037138684148, 8048670589437), (8048670589439, 8048670589440)]
private def V_n14r211 : PLift (RootOK F_n14r211 I_n14r211 = true) := ⟨by decide +kernel⟩
private def c_n14w328 : PLift ((go 2 F_n14r211 (pp F_n14r211) (ps F_n14r211) 361 0 I_n14r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n210 : Ext F_n14r211 361 0 2 :=
  (runD V_n14r211.down c_n14w328.down (by decide) (by decide))

private def F_n14r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (359, 4)]
private def I_n14r212 : List (ℕ × ℕ) := [(0, 1), (3, 1440139954174374), (1440139954174376, 1440139954174377), (1449332787608055, 1449332787608056), (1449332787608058, 2889472741782429), (2889472741782431, 2889472741782432)]
private def V_n14r212 : PLift (RootOK F_n14r212 I_n14r212 = true) := ⟨by decide +kernel⟩
private def c_n14w329 : PLift ((go 2 F_n14r212 (pp F_n14r212) (ps F_n14r212) 361 0 I_n14r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n211 : Ext F_n14r212 361 0 2 :=
  (runD V_n14r212.down c_n14w329.down (by decide) (by decide))

private def c_n14w330 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 361 367 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (367, 1)]
private def I_n14r213 : List (ℕ × ℕ) := [(0, 1), (3, 31815108), (31815110, 31815111), (32022585, 32022586), (32022588, 63837693), (63837695, 63837696)]
private def V_n14r213 : PLift (RootOK F_n14r213 I_n14r213 = true) := ⟨by decide +kernel⟩
private def c_n14w331 : PLift ((go 2 F_n14r213 (pp F_n14r213) (ps F_n14r213) 369 0 I_n14r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n212 : Ext F_n14r213 369 0 2 :=
  (runD V_n14r213.down c_n14w331.down (by decide) (by decide))

private def F_n14r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (367, 2)]
private def I_n14r214 : List (ℕ × ℕ) := [(0, 1), (3, 11676319206), (11676319208, 11676319209), (11752288695, 11752288696), (11752288698, 23428607901), (23428607903, 23428607904)]
private def V_n14r214 : PLift (RootOK F_n14r214 I_n14r214 = true) := ⟨by decide +kernel⟩
private def c_n14w332 : PLift ((go 2 F_n14r214 (pp F_n14r214) (ps F_n14r214) 369 0 I_n14r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n213 : Ext F_n14r214 369 0 2 :=
  (runD V_n14r214.down c_n14w332.down (by decide) (by decide))

private def F_n14r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (367, 3)]
private def I_n14r215 : List (ℕ × ℕ) := [(0, 1), (3, 4285209323172), (4285209323174, 4285209323175), (4313089951065, 4313089951066), (4313089951068, 8598299274237), (8598299274239, 8598299274240)]
private def V_n14r215 : PLift (RootOK F_n14r215 I_n14r215 = true) := ⟨by decide +kernel⟩
private def c_n14w333 : PLift ((go 2 F_n14r215 (pp F_n14r215) (ps F_n14r215) 369 0 I_n14r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n214 : Ext F_n14r215 369 0 2 :=
  (runD V_n14r215.down c_n14w333.down (by decide) (by decide))

private def F_n14r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (367, 4)]
private def I_n14r216 : List (ℕ × ℕ) := [(0, 1), (3, 1572671821778694), (1572671821778696, 1572671821778697), (1582904012040855, 1582904012040856), (1582904012040858, 3155575833819549), (3155575833819551, 3155575833819552)]
private def V_n14r216 : PLift (RootOK F_n14r216 I_n14r216 = true) := ⟨by decide +kernel⟩
private def c_n14w334 : PLift ((go 2 F_n14r216 (pp F_n14r216) (ps F_n14r216) 369 0 I_n14r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n215 : Ext F_n14r216 369 0 2 :=
  (runD V_n14r216.down c_n14w334.down (by decide) (by decide))

private def c_n14w335 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 369 373 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (373, 1)]
private def I_n14r217 : List (ℕ × ℕ) := [(0, 1), (3, 32332410), (32332412, 32332413), (32546115, 32546116), (32546118, 64878525), (64878527, 64878528)]
private def V_n14r217 : PLift (RootOK F_n14r217 I_n14r217 = true) := ⟨by decide +kernel⟩
private def c_n14w336 : PLift ((go 2 F_n14r217 (pp F_n14r217) (ps F_n14r217) 375 0 I_n14r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n216 : Ext F_n14r217 375 0 2 :=
  (runD V_n14r217.down c_n14w336.down (by decide) (by decide))

private def F_n14r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (373, 2)]
private def I_n14r218 : List (ℕ × ℕ) := [(0, 1), (3, 12060163518), (12060163520, 12060163521), (12139700895, 12139700896), (12139700898, 24199864413), (24199864415, 24199864416)]
private def V_n14r218 : PLift (RootOK F_n14r218 I_n14r218 = true) := ⟨by decide +kernel⟩
private def c_n14w337 : PLift ((go 2 F_n14r218 (pp F_n14r218) (ps F_n14r218) 375 0 I_n14r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n217 : Ext F_n14r218 375 0 2 :=
  (runD V_n14r218.down c_n14w337.down (by decide) (by decide))

private def F_n14r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (373, 3)]
private def I_n14r219 : List (ℕ × ℕ) := [(0, 1), (3, 4498441166802), (4498441166804, 4498441166805), (4528108433835, 4528108433836), (4528108433838, 9026549600637), (9026549600639, 9026549600640)]
private def V_n14r219 : PLift (RootOK F_n14r219 I_n14r219 = true) := ⟨by decide +kernel⟩
private def c_n14w338 : PLift ((go 2 F_n14r219 (pp F_n14r219) (ps F_n14r219) 375 0 I_n14r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n218 : Ext F_n14r219 375 0 2 :=
  (runD V_n14r219.down c_n14w338.down (by decide) (by decide))

private def F_n14r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (373, 4)]
private def I_n14r220 : List (ℕ × ℕ) := [(0, 1), (3, 1677918555391734), (1677918555391736, 1677918555391737), (1688984445820455, 1688984445820456), (1688984445820458, 3366903001212189), (3366903001212191, 3366903001212192)]
private def V_n14r220 : PLift (RootOK F_n14r220 I_n14r220 = true) := ⟨by decide +kernel⟩
private def c_n14w339 : PLift ((go 2 F_n14r220 (pp F_n14r220) (ps F_n14r220) 375 0 I_n14r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n219 : Ext F_n14r220 375 0 2 :=
  (runD V_n14r220.down c_n14w339.down (by decide) (by decide))

private def c_n14w340 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 375 379 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (379, 1)]
private def I_n14r221 : List (ℕ × ℕ) := [(0, 1), (3, 32849712), (32849714, 32849715), (33069645, 33069646), (33069648, 65919357), (65919359, 65919360)]
private def V_n14r221 : PLift (RootOK F_n14r221 I_n14r221 = true) := ⟨by decide +kernel⟩
private def c_n14w341 : PLift ((go 2 F_n14r221 (pp F_n14r221) (ps F_n14r221) 381 0 I_n14r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n220 : Ext F_n14r221 381 0 2 :=
  (runD V_n14r221.down c_n14w341.down (by decide) (by decide))

private def F_n14r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (379, 2)]
private def I_n14r222 : List (ℕ × ℕ) := [(0, 1), (3, 12450215454), (12450215456, 12450215457), (12533395455, 12533395456), (12533395458, 24983610909), (24983610911, 24983610912)]
private def V_n14r222 : PLift (RootOK F_n14r222 I_n14r222 = true) := ⟨by decide +kernel⟩
private def c_n14w342 : PLift ((go 2 F_n14r222 (pp F_n14r222) (ps F_n14r222) 381 0 I_n14r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n221 : Ext F_n14r222 381 0 2 :=
  (runD V_n14r222.down c_n14w342.down (by decide) (by decide))

private def F_n14r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (379, 3)]
private def I_n14r223 : List (ℕ × ℕ) := [(0, 1), (3, 4718631831672), (4718631831674, 4718631831675), (4750156877445, 4750156877446), (4750156877448, 9468788709117), (9468788709119, 9468788709120)]
private def V_n14r223 : PLift (RootOK F_n14r223 I_n14r223 = true) := ⟨by decide +kernel⟩
private def c_n14w343 : PLift ((go 2 F_n14r223 (pp F_n14r223) (ps F_n14r223) 381 0 I_n14r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n222 : Ext F_n14r223 381 0 2 :=
  (runD V_n14r223.down c_n14w343.down (by decide) (by decide))

private def F_n14r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (379, 4)]
private def I_n14r224 : List (ℕ × ℕ) := [(0, 1), (3, 1788361464378294), (1788361464378296, 1788361464378297), (1800309456551655, 1800309456551656), (1800309456551658, 3588670920929949), (3588670920929951, 3588670920929952)]
private def V_n14r224 : PLift (RootOK F_n14r224 I_n14r224 = true) := ⟨by decide +kernel⟩
private def c_n14w344 : PLift ((go 2 F_n14r224 (pp F_n14r224) (ps F_n14r224) 381 0 I_n14r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n223 : Ext F_n14r224 381 0 2 :=
  (runD V_n14r224.down c_n14w344.down (by decide) (by decide))

private def c_n14w345 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 381 383 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (383, 1)]
private def I_n14r225 : List (ℕ × ℕ) := [(0, 1), (3, 33194580), (33194582, 33194583), (33418665, 33418666), (33418668, 66613245), (66613247, 66613248)]
private def V_n14r225 : PLift (RootOK F_n14r225 I_n14r225 = true) := ⟨by decide +kernel⟩
private def c_n14w346 : PLift ((go 2 F_n14r225 (pp F_n14r225) (ps F_n14r225) 385 0 I_n14r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n224 : Ext F_n14r225 385 0 2 :=
  (runD V_n14r225.down c_n14w346.down (by decide) (by decide))

private def F_n14r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (383, 2)]
private def I_n14r226 : List (ℕ × ℕ) := [(0, 1), (3, 12713698758), (12713698760, 12713698761), (12799348695, 12799348696), (12799348698, 25513047453), (25513047455, 25513047456)]
private def V_n14r226 : PLift (RootOK F_n14r226 I_n14r226 = true) := ⟨by decide +kernel⟩
private def c_n14w347 : PLift ((go 2 F_n14r226 (pp F_n14r226) (ps F_n14r226) 385 0 I_n14r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n225 : Ext F_n14r226 385 0 2 :=
  (runD V_n14r226.down c_n14w347.down (by decide) (by decide))

private def F_n14r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (383, 3)]
private def I_n14r227 : List (ℕ × ℕ) := [(0, 1), (3, 4869346798932), (4869346798934, 4869346798935), (4902150550185, 4902150550186), (4902150550188, 9771497349117), (9771497349119, 9771497349120)]
private def V_n14r227 : PLift (RootOK F_n14r227 I_n14r227 = true) := ⟨by decide +kernel⟩
private def c_n14w348 : PLift ((go 2 F_n14r227 (pp F_n14r227) (ps F_n14r227) 385 0 I_n14r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n226 : Ext F_n14r227 385 0 2 :=
  (runD V_n14r227.down c_n14w348.down (by decide) (by decide))

private def F_n14r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (383, 4)]
private def I_n14r228 : List (ℕ × ℕ) := [(0, 1), (3, 1864959824165574), (1864959824165576, 1864959824165577), (1877523660720855, 1877523660720856), (1877523660720858, 3742483484886429), (3742483484886431, 3742483484886432)]
private def V_n14r228 : PLift (RootOK F_n14r228 I_n14r228 = true) := ⟨by decide +kernel⟩
private def c_n14w349 : PLift ((go 2 F_n14r228 (pp F_n14r228) (ps F_n14r228) 385 0 I_n14r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n227 : Ext F_n14r228 385 0 2 :=
  (runD V_n14r228.down c_n14w349.down (by decide) (by decide))

private def c_n14w350 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 385 389 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (389, 1)]
private def I_n14r229 : List (ℕ × ℕ) := [(0, 1), (3, 33711882), (33711884, 33711885), (33942195, 33942196), (33942198, 67654077), (67654079, 67654080)]
private def V_n14r229 : PLift (RootOK F_n14r229 I_n14r229 = true) := ⟨by decide +kernel⟩
private def c_n14w351 : PLift ((go 2 F_n14r229 (pp F_n14r229) (ps F_n14r229) 391 0 I_n14r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n228 : Ext F_n14r229 391 0 2 :=
  (runD V_n14r229.down c_n14w351.down (by decide) (by decide))

private def F_n14r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (389, 2)]
private def I_n14r230 : List (ℕ × ℕ) := [(0, 1), (3, 13114096734), (13114096736, 13114096737), (13203513855, 13203513856), (13203513858, 26317610589), (26317610591, 26317610592)]
private def V_n14r230 : PLift (RootOK F_n14r230 I_n14r230 = true) := ⟨by decide +kernel⟩
private def c_n14w352 : PLift ((go 2 F_n14r230 (pp F_n14r230) (ps F_n14r230) 391 0 I_n14r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n229 : Ext F_n14r230 391 0 2 :=
  (runD V_n14r230.down c_n14w352.down (by decide) (by decide))

private def F_n14r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (389, 3)]
private def I_n14r231 : List (ℕ × ℕ) := [(0, 1), (3, 5101383804162), (5101383804164, 5101383804165), (5136166889595, 5136166889596), (5136166889598, 10237550693757), (10237550693759, 10237550693760)]
private def V_n14r231 : PLift (RootOK F_n14r231 I_n14r231 = true) := ⟨by decide +kernel⟩
private def c_n14w353 : PLift ((go 2 F_n14r231 (pp F_n14r231) (ps F_n14r231) 391 0 I_n14r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n230 : Ext F_n14r231 391 0 2 :=
  (runD V_n14r231.down c_n14w353.down (by decide) (by decide))

private def F_n14r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (389, 4)]
private def I_n14r232 : List (ℕ × ℕ) := [(0, 1), (3, 1984438299993654), (1984438299993656, 1984438299993657), (1997968920052455, 1997968920052456), (1997968920052458, 3982407220046109), (3982407220046111, 3982407220046112)]
private def V_n14r232 : PLift (RootOK F_n14r232 I_n14r232 = true) := ⟨by decide +kernel⟩
private def c_n14w354 : PLift ((go 2 F_n14r232 (pp F_n14r232) (ps F_n14r232) 391 0 I_n14r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n231 : Ext F_n14r232 391 0 2 :=
  (runD V_n14r232.down c_n14w354.down (by decide) (by decide))

private def c_n14w355 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 391 397 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r233 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (397, 1)]
private def I_n14r233 : List (ℕ × ℕ) := [(0, 1), (3, 34401618), (34401620, 34401621), (34640235, 34640236), (34640238, 69041853), (69041855, 69041856)]
private def V_n14r233 : PLift (RootOK F_n14r233 I_n14r233 = true) := ⟨by decide +kernel⟩
private def c_n14w356 : PLift ((go 2 F_n14r233 (pp F_n14r233) (ps F_n14r233) 399 0 I_n14r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n232 : Ext F_n14r233 399 0 2 :=
  (runD V_n14r233.down c_n14w356.down (by decide) (by decide))

private def F_n14r234 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (397, 2)]
private def I_n14r234 : List (ℕ × ℕ) := [(0, 1), (3, 13657617006), (13657617008, 13657617009), (13752173295, 13752173296), (13752173298, 27409790301), (27409790303, 27409790304)]
private def V_n14r234 : PLift (RootOK F_n14r234 I_n14r234 = true) := ⟨by decide +kernel⟩
private def c_n14w357 : PLift ((go 2 F_n14r234 (pp F_n14r234) (ps F_n14r234) 399 0 I_n14r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n233 : Ext F_n14r234 399 0 2 :=
  (runD V_n14r234.down c_n14w357.down (by decide) (by decide))

private def F_n14r235 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (397, 3)]
private def I_n14r235 : List (ℕ × ℕ) := [(0, 1), (3, 5422074126042), (5422074126044, 5422074126045), (5459612798115, 5459612798116), (5459612798118, 10881686924157), (10881686924159, 10881686924160)]
private def V_n14r235 : PLift (RootOK F_n14r235 I_n14r235 = true) := ⟨by decide +kernel⟩
private def c_n14w358 : PLift ((go 2 F_n14r235 (pp F_n14r235) (ps F_n14r235) 399 0 I_n14r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n234 : Ext F_n14r235 399 0 2 :=
  (runD V_n14r235.down c_n14w358.down (by decide) (by decide))

private def F_n14r236 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (397, 4)]
private def I_n14r236 : List (ℕ × ℕ) := [(0, 1), (3, 2152563428213334), (2152563428213336, 2152563428213337), (2167466280851655, 2167466280851656), (2167466280851658, 4320029709064989), (4320029709064991, 4320029709064992)]
private def V_n14r236 : PLift (RootOK F_n14r236 I_n14r236 = true) := ⟨by decide +kernel⟩
private def c_n14w359 : PLift ((go 2 F_n14r236 (pp F_n14r236) (ps F_n14r236) 399 0 I_n14r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n235 : Ext F_n14r236 399 0 2 :=
  (runD V_n14r236.down c_n14w359.down (by decide) (by decide))

private def c_n14w360 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 399 401 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r237 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (401, 1)]
private def I_n14r237 : List (ℕ × ℕ) := [(0, 1), (3, 34746486), (34746488, 34746489), (34989255, 34989256), (34989258, 69735741), (69735743, 69735744)]
private def V_n14r237 : PLift (RootOK F_n14r237 I_n14r237 = true) := ⟨by decide +kernel⟩
private def c_n14w361 : PLift ((go 2 F_n14r237 (pp F_n14r237) (ps F_n14r237) 403 0 I_n14r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n236 : Ext F_n14r237 403 0 2 :=
  (runD V_n14r237.down c_n14w361.down (by decide) (by decide))

private def F_n14r238 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (401, 2)]
private def I_n14r238 : List (ℕ × ℕ) := [(0, 1), (3, 13933515558), (13933515560, 13933515561), (14030691255, 14030691256), (14030691258, 27964206813), (27964206815, 27964206816)]
private def V_n14r238 : PLift (RootOK F_n14r238 I_n14r238 = true) := ⟨by decide +kernel⟩
private def c_n14w362 : PLift ((go 2 F_n14r238 (pp F_n14r238) (ps F_n14r238) 403 0 I_n14r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n237 : Ext F_n14r238 403 0 2 :=
  (runD V_n14r238.down c_n14w362.down (by decide) (by decide))

private def F_n14r239 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (401, 3)]
private def I_n14r239 : List (ℕ × ℕ) := [(0, 1), (3, 5587339913430), (5587339913432, 5587339913433), (5626307193255, 5626307193256), (5626307193258, 11213647106685), (11213647106687, 11213647106688)]
private def V_n14r239 : PLift (RootOK F_n14r239 I_n14r239 = true) := ⟨by decide +kernel⟩
private def c_n14w363 : PLift ((go 2 F_n14r239 (pp F_n14r239) (ps F_n14r239) 403 0 I_n14r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n238 : Ext F_n14r239 403 0 2 :=
  (runD V_n14r239.down c_n14w363.down (by decide) (by decide))

private def F_n14r240 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (401, 4)]
private def I_n14r240 : List (ℕ × ℕ) := [(0, 1), (3, 2240523305460102), (2240523305460104, 2240523305460105), (2256149184495255, 2256149184495256), (2256149184495258, 4496672489955357), (4496672489955359, 4496672489955360)]
private def V_n14r240 : PLift (RootOK F_n14r240 I_n14r240 = true) := ⟨by decide +kernel⟩
private def c_n14w364 : PLift ((go 2 F_n14r240 (pp F_n14r240) (ps F_n14r240) 403 0 I_n14r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n239 : Ext F_n14r240 403 0 2 :=
  (runD V_n14r240.down c_n14w364.down (by decide) (by decide))

private def c_n14w365 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 403 409 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r241 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (409, 1)]
private def I_n14r241 : List (ℕ × ℕ) := [(0, 1), (3, 35436222), (35436224, 35436225), (35687295, 35687296), (35687298, 71123517), (71123519, 71123520)]
private def V_n14r241 : PLift (RootOK F_n14r241 I_n14r241 = true) := ⟨by decide +kernel⟩
private def c_n14w366 : PLift ((go 2 F_n14r241 (pp F_n14r241) (ps F_n14r241) 411 0 I_n14r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n240 : Ext F_n14r241 411 0 2 :=
  (runD V_n14r241.down c_n14w366.down (by decide) (by decide))

private def F_n14r242 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (409, 2)]
private def I_n14r242 : List (ℕ × ℕ) := [(0, 1), (3, 14493589494), (14493589496, 14493589497), (14596103655, 14596103656), (14596103658, 29089693149), (29089693151, 29089693152)]
private def V_n14r242 : PLift (RootOK F_n14r242 I_n14r242 = true) := ⟨by decide +kernel⟩
private def c_n14w367 : PLift ((go 2 F_n14r242 (pp F_n14r242) (ps F_n14r242) 411 0 I_n14r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n241 : Ext F_n14r242 411 0 2 :=
  (runD V_n14r242.down c_n14w367.down (by decide) (by decide))

private def F_n14r243 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (409, 3)]
private def I_n14r243 : List (ℕ × ℕ) := [(0, 1), (3, 5927878277742), (5927878277744, 5927878277745), (5969806394895, 5969806394896), (5969806394898, 11897684672637), (11897684672639, 11897684672640)]
private def V_n14r243 : PLift (RootOK F_n14r243 I_n14r243 = true) := ⟨by decide +kernel⟩
private def c_n14w368 : PLift ((go 2 F_n14r243 (pp F_n14r243) (ps F_n14r243) 411 0 I_n14r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n242 : Ext F_n14r243 411 0 2 :=
  (runD V_n14r243.down c_n14w368.down (by decide) (by decide))

private def F_n14r244 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 1), (409, 4)]
private def I_n14r244 : List (ℕ × ℕ) := [(0, 1), (3, 2424502215771174), (2424502215771176, 2424502215771177), (2441650815512055, 2441650815512056), (2441650815512058, 4866153031283229), (4866153031283231, 4866153031283232)]
private def V_n14r244 : PLift (RootOK F_n14r244 I_n14r244 = true) := ⟨by decide +kernel⟩
private def c_n14w369 : PLift ((go 2 F_n14r244 (pp F_n14r244) (ps F_n14r244) 411 0 I_n14r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n243 : Ext F_n14r244 411 0 2 :=
  (runD V_n14r244.down c_n14w369.down (by decide) (by decide))

private def c_n14w370 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 411 421 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w371 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 421 431 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w372 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 431 433 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w373 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 433 439 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w374 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 439 443 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w375 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 443 449 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w376 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 449 461 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w377 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 461 479 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w378 : PLift ((go 3 F_n14r160 (pp F_n14r160) (ps F_n14r160) 479 0 I_n14r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n244 : Ext F_n14r160 279 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n14r160.down c_n14w268.down (by decide) (by decide)) (ext_split (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n160, n14n161, n14n162, n14n163]) (by decide)) (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n164, n14n165, n14n166, n14n167]) (by decide)))) (ext_split (runD V_n14r160.down c_n14w277.down (by decide) (by decide)) (ext_split (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n168, n14n169, n14n170, n14n171]) (by decide)) (runD V_n14r160.down c_n14w282.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n172, n14n173, n14n174, n14n175]) (by decide)) (ext_split (runD V_n14r160.down c_n14w287.down (by decide) (by decide)) (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n176, n14n177, n14n178, n14n179]) (by decide)))) (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n180, n14n181, n14n182, n14n183]) (by decide)) (ext_split (runD V_n14r160.down c_n14w296.down (by decide) (by decide)) (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n184, n14n185, n14n186, n14n187]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n14r160.down c_n14w301.down (by decide) (by decide)) (ext_split (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n188, n14n189, n14n190, n14n191]) (by decide)) (runD V_n14r160.down c_n14w306.down (by decide) (by decide)))) (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n192, n14n193, n14n194, n14n195]) (by decide)) (ext_split (runD V_n14r160.down c_n14w311.down (by decide) (by decide)) (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n196, n14n197, n14n198, n14n199]) (by decide))))) (ext_split (ext_split (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n200, n14n201, n14n202, n14n203]) (by decide)) (ext_split (runD V_n14r160.down c_n14w320.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n204, n14n205, n14n206, n14n207]) (by decide)))) (ext_split (runD V_n14r160.down c_n14w325.down (by decide) (by decide)) (ext_split (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n208, n14n209, n14n210, n14n211]) (by decide)) (runD V_n14r160.down c_n14w330.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n212, n14n213, n14n214, n14n215]) (by decide)) (ext_split (runD V_n14r160.down c_n14w335.down (by decide) (by decide)) (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n216, n14n217, n14n218, n14n219]) (by decide)))) (ext_split (runD V_n14r160.down c_n14w340.down (by decide) (by decide)) (ext_split (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n220, n14n221, n14n222, n14n223]) (by decide)) (runD V_n14r160.down c_n14w345.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n224, n14n225, n14n226, n14n227]) (by decide)) (ext_split (runD V_n14r160.down c_n14w350.down (by decide) (by decide)) (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n228, n14n229, n14n230, n14n231]) (by decide)))) (ext_split (runD V_n14r160.down c_n14w355.down (by decide) (by decide)) (ext_split (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n232, n14n233, n14n234, n14n235]) (by decide)) (runD V_n14r160.down c_n14w360.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n236, n14n237, n14n238, n14n239]) (by decide)) (ext_split (runD V_n14r160.down c_n14w365.down (by decide) (by decide)) (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n240, n14n241, n14n242, n14n243]) (by decide)))) (ext_split (runD V_n14r160.down c_n14w370.down (by decide) (by decide)) (ext_split (runD V_n14r160.down c_n14w371.down (by decide) (by decide)) (runD V_n14r160.down c_n14w372.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n14r160.down c_n14w373.down (by decide) (by decide)) (ext_split (runD V_n14r160.down c_n14w374.down (by decide) (by decide)) (runD V_n14r160.down c_n14w375.down (by decide) (by decide)))) (ext_split (runD V_n14r160.down c_n14w376.down (by decide) (by decide)) (ext_split (runD V_n14r160.down c_n14w377.down (by decide) (by decide)) (runD V_n14r160.down c_n14w378.down (by decide) (by decide))))))))

private def F_n14r245 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2)]
private def I_n14r245 : List (ℕ × ℕ) := [(0, 1), (3, 23882730), (23882732, 23882733), (24169635, 24169636), (24169638, 48052365), (48052367, 48052368)]
private def V_n14r245 : PLift (RootOK F_n14r245 I_n14r245 = true) := ⟨by decide +kernel⟩
private def c_n14w379 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 279 281 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r246 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (281, 1)]
private def I_n14r246 : List (ℕ × ℕ) := [(0, 1), (3, 6759100338), (6759100340, 6759100341), (6791667435, 6791667436), (6791667438, 13550767773), (13550767775, 13550767776)]
private def V_n14r246 : PLift (RootOK F_n14r246 I_n14r246 = true) := ⟨by decide +kernel⟩
private def c_n14w380 : PLift ((go 2 F_n14r246 (pp F_n14r246) (ps F_n14r246) 283 0 I_n14r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n245 : Ext F_n14r246 283 0 2 :=
  (runD V_n14r246.down c_n14w380.down (by decide) (by decide))

private def F_n14r247 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (281, 2)]
private def I_n14r247 : List (ℕ × ℕ) := [(0, 1), (3, 1899355248186), (1899355248188, 1899355248189), (1908458549235, 1908458549236), (1908458549238, 3807813797421), (3807813797423, 3807813797424)]
private def V_n14r247 : PLift (RootOK F_n14r247 I_n14r247 = true) := ⟨by decide +kernel⟩
private def c_n14w381 : PLift ((go 2 F_n14r247 (pp F_n14r247) (ps F_n14r247) 283 0 I_n14r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n246 : Ext F_n14r247 283 0 2 :=
  (runD V_n14r247.down c_n14w381.down (by decide) (by decide))

private def F_n14r248 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (281, 3)]
private def I_n14r248 : List (ℕ × ℕ) := [(0, 1), (3, 533718872793474), (533718872793476, 533718872793477), (536276852335035, 536276852335036), (536276852335038, 1069995725128509), (1069995725128511, 1069995725128512)]
private def V_n14r248 : PLift (RootOK F_n14r248 I_n14r248 = true) := ⟨by decide +kernel⟩
private def c_n14w382 : PLift ((go 2 F_n14r248 (pp F_n14r248) (ps F_n14r248) 283 0 I_n14r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n247 : Ext F_n14r248 283 0 2 :=
  (runD V_n14r248.down c_n14w382.down (by decide) (by decide))

private def F_n14r249 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (283, 1)]
private def I_n14r249 : List (ℕ × ℕ) := [(0, 1), (3, 6806865804), (6806865806, 6806865807), (6840006705, 6840006706), (6840006708, 13646872509), (13646872511, 13646872512)]
private def V_n14r249 : PLift (RootOK F_n14r249 I_n14r249 = true) := ⟨by decide +kernel⟩
private def c_n14w383 : PLift ((go 2 F_n14r249 (pp F_n14r249) (ps F_n14r249) 285 0 I_n14r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n248 : Ext F_n14r249 285 0 2 :=
  (runD V_n14r249.down c_n14w383.down (by decide) (by decide))

private def F_n14r250 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (283, 2)]
private def I_n14r250 : List (ℕ × ℕ) := [(0, 1), (3, 1926391075746), (1926391075748, 1926391075749), (1935721897515, 1935721897516), (1935721897518, 3862112973261), (3862112973263, 3862112973264)]
private def V_n14r250 : PLift (RootOK F_n14r250 I_n14r250 = true) := ⟨by decide +kernel⟩
private def c_n14w384 : PLift ((go 2 F_n14r250 (pp F_n14r250) (ps F_n14r250) 285 0 I_n14r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n249 : Ext F_n14r250 285 0 2 :=
  (runD V_n14r250.down c_n14w384.down (by decide) (by decide))

private def F_n14r251 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (283, 3)]
private def I_n14r251 : List (ℕ × ℕ) := [(0, 1), (3, 545168722489332), (545168722489334, 545168722489335), (547809296996745, 547809296996746), (547809296996748, 1092978019486077), (1092978019486079, 1092978019486080)]
private def V_n14r251 : PLift (RootOK F_n14r251 I_n14r251 = true) := ⟨by decide +kernel⟩
private def c_n14w385 : PLift ((go 2 F_n14r251 (pp F_n14r251) (ps F_n14r251) 285 0 I_n14r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n250 : Ext F_n14r251 285 0 2 :=
  (runD V_n14r251.down c_n14w385.down (by decide) (by decide))

private def c_n14w386 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 285 293 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r252 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (293, 1)]
private def I_n14r252 : List (ℕ × ℕ) := [(0, 1), (3, 7045693134), (7045693136, 7045693137), (7081703055, 7081703056), (7081703058, 14127396189), (14127396191, 14127396192)]
private def V_n14r252 : PLift (RootOK F_n14r252 I_n14r252 = true) := ⟨by decide +kernel⟩
private def c_n14w387 : PLift ((go 2 F_n14r252 (pp F_n14r252) (ps F_n14r252) 295 0 I_n14r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n251 : Ext F_n14r252 295 0 2 :=
  (runD V_n14r252.down c_n14w387.down (by decide) (by decide))

private def F_n14r253 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (293, 2)]
private def I_n14r253 : List (ℕ × ℕ) := [(0, 1), (3, 2064436141506), (2064436141508, 2064436141509), (2074938995115, 2074938995116), (2074938995118, 4139375136621), (4139375136623, 4139375136624)]
private def V_n14r253 : PLift (RootOK F_n14r253 I_n14r253 = true) := ⟨by decide +kernel⟩
private def c_n14w388 : PLift ((go 2 F_n14r253 (pp F_n14r253) (ps F_n14r253) 295 0 I_n14r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n252 : Ext F_n14r253 295 0 2 :=
  (runD V_n14r253.down c_n14w388.down (by decide) (by decide))

private def F_n14r254 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (293, 3)]
private def I_n14r254 : List (ℕ × ℕ) := [(0, 1), (3, 604879837514502), (604879837514504, 604879837514505), (607957125568695, 607957125568696), (607957125568698, 1212836963083197), (1212836963083199, 1212836963083200)]
private def V_n14r254 : PLift (RootOK F_n14r254 I_n14r254 = true) := ⟨by decide +kernel⟩
private def c_n14w389 : PLift ((go 2 F_n14r254 (pp F_n14r254) (ps F_n14r254) 295 0 I_n14r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n253 : Ext F_n14r254 295 0 2 :=
  (runD V_n14r254.down c_n14w389.down (by decide) (by decide))

private def c_n14w390 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 295 307 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r255 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (307, 1)]
private def I_n14r255 : List (ℕ × ℕ) := [(0, 1), (3, 7380051396), (7380051398, 7380051399), (7420077945, 7420077946), (7420077948, 14800129341), (14800129343, 14800129344)]
private def V_n14r255 : PLift (RootOK F_n14r255 I_n14r255 = true) := ⟨by decide +kernel⟩
private def c_n14w391 : PLift ((go 2 F_n14r255 (pp F_n14r255) (ps F_n14r255) 309 0 I_n14r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n254 : Ext F_n14r255 309 0 2 :=
  (runD V_n14r255.down c_n14w391.down (by decide) (by decide))

private def F_n14r256 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (307, 2)]
private def I_n14r256 : List (ℕ × ℕ) := [(0, 1), (3, 2265723831858), (2265723831860, 2265723831861), (2277963929115, 2277963929116), (2277963929118, 4543687760973), (4543687760975, 4543687760976)]
private def V_n14r256 : PLift (RootOK F_n14r256 I_n14r256 = true) := ⟨by decide +kernel⟩
private def c_n14w392 : PLift ((go 2 F_n14r256 (pp F_n14r256) (ps F_n14r256) 309 0 I_n14r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n255 : Ext F_n14r256 309 0 2 :=
  (runD V_n14r256.down c_n14w392.down (by decide) (by decide))

private def F_n14r257 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (307, 3)]
private def I_n14r257 : List (ℕ × ℕ) := [(0, 1), (3, 695577264433692), (695577264433694, 695577264433695), (699334926238305, 699334926238306), (699334926238308, 1394912190671997), (1394912190671999, 1394912190672000)]
private def V_n14r257 : PLift (RootOK F_n14r257 I_n14r257 = true) := ⟨by decide +kernel⟩
private def c_n14w393 : PLift ((go 2 F_n14r257 (pp F_n14r257) (ps F_n14r257) 309 0 I_n14r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n256 : Ext F_n14r257 309 0 2 :=
  (runD V_n14r257.down c_n14w393.down (by decide) (by decide))

private def c_n14w394 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 309 311 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r258 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (311, 1)]
private def I_n14r258 : List (ℕ × ℕ) := [(0, 1), (3, 7475582328), (7475582330, 7475582331), (7516756485, 7516756486), (7516756488, 14992338813), (14992338815, 14992338816)]
private def V_n14r258 : PLift (RootOK F_n14r258 I_n14r258 = true) := ⟨by decide +kernel⟩
private def c_n14w395 : PLift ((go 2 F_n14r258 (pp F_n14r258) (ps F_n14r258) 313 0 I_n14r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n257 : Ext F_n14r258 313 0 2 :=
  (runD V_n14r258.down c_n14w395.down (by decide) (by decide))

private def F_n14r259 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (311, 2)]
private def I_n14r259 : List (ℕ × ℕ) := [(0, 1), (3, 2324954157306), (2324954157308, 2324954157309), (2337711266835, 2337711266836), (2337711266838, 4662665424141), (4662665424143, 4662665424144)]
private def V_n14r259 : PLift (RootOK F_n14r259 I_n14r259 = true) := ⟨by decide +kernel⟩
private def c_n14w396 : PLift ((go 2 F_n14r259 (pp F_n14r259) (ps F_n14r259) 313 0 I_n14r259 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n258 : Ext F_n14r259 313 0 2 :=
  (runD V_n14r259.down c_n14w396.down (by decide) (by decide))

private def F_n14r260 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (311, 3)]
private def I_n14r260 : List (ℕ × ℕ) := [(0, 1), (3, 723060790975464), (723060790975466, 723060790975467), (727028203985685, 727028203985686), (727028203985688, 1450088994961149), (1450088994961151, 1450088994961152)]
private def V_n14r260 : PLift (RootOK F_n14r260 I_n14r260 = true) := ⟨by decide +kernel⟩
private def c_n14w397 : PLift ((go 2 F_n14r260 (pp F_n14r260) (ps F_n14r260) 313 0 I_n14r260 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n259 : Ext F_n14r260 313 0 2 :=
  (runD V_n14r260.down c_n14w397.down (by decide) (by decide))

private def F_n14r261 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (313, 1)]
private def I_n14r261 : List (ℕ × ℕ) := [(0, 1), (3, 7523347794), (7523347796, 7523347797), (7565095755, 7565095756), (7565095758, 15088443549), (15088443551, 15088443552)]
private def V_n14r261 : PLift (RootOK F_n14r261 I_n14r261 = true) := ⟨by decide +kernel⟩
private def c_n14w398 : PLift ((go 2 F_n14r261 (pp F_n14r261) (ps F_n14r261) 315 0 I_n14r261 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n260 : Ext F_n14r261 315 0 2 :=
  (runD V_n14r261.down c_n14w398.down (by decide) (by decide))

private def F_n14r262 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (313, 2)]
private def I_n14r262 : List (ℕ × ℕ) := [(0, 1), (3, 2354855912826), (2354855912828, 2354855912829), (2367874971315, 2367874971316), (2367874971318, 4722730884141), (4722730884143, 4722730884144)]
private def V_n14r262 : PLift (RootOK F_n14r262 I_n14r262 = true) := ⟨by decide +kernel⟩
private def c_n14w399 : PLift ((go 2 F_n14r262 (pp F_n14r262) (ps F_n14r262) 315 0 I_n14r262 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n261 : Ext F_n14r262 315 0 2 :=
  (runD V_n14r262.down c_n14w399.down (by decide) (by decide))

private def F_n14r263 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (313, 3)]
private def I_n14r263 : List (ℕ × ℕ) := [(0, 1), (3, 737069948767842), (737069948767844, 737069948767845), (741144866021595, 741144866021596), (741144866021598, 1478214814789437), (1478214814789439, 1478214814789440)]
private def V_n14r263 : PLift (RootOK F_n14r263 I_n14r263 = true) := ⟨by decide +kernel⟩
private def c_n14w400 : PLift ((go 2 F_n14r263 (pp F_n14r263) (ps F_n14r263) 315 0 I_n14r263 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n262 : Ext F_n14r263 315 0 2 :=
  (runD V_n14r263.down c_n14w400.down (by decide) (by decide))

private def c_n14w401 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 315 317 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r264 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (317, 1)]
private def I_n14r264 : List (ℕ × ℕ) := [(0, 1), (3, 7618878726), (7618878728, 7618878729), (7661774295, 7661774296), (7661774298, 15280653021), (15280653023, 15280653024)]
private def V_n14r264 : PLift (RootOK F_n14r264 I_n14r264 = true) := ⟨by decide +kernel⟩
private def c_n14w402 : PLift ((go 2 F_n14r264 (pp F_n14r264) (ps F_n14r264) 319 0 I_n14r264 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n263 : Ext F_n14r264 319 0 2 :=
  (runD V_n14r264.down c_n14w402.down (by decide) (by decide))

private def F_n14r265 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (317, 2)]
private def I_n14r265 : List (ℕ × ℕ) := [(0, 1), (3, 2415232609458), (2415232609460, 2415232609461), (2428782451515, 2428782451516), (2428782451518, 4844015060973), (4844015060975, 4844015060976)]
private def V_n14r265 : PLift (RootOK F_n14r265 I_n14r265 = true) := ⟨by decide +kernel⟩
private def c_n14w403 : PLift ((go 2 F_n14r265 (pp F_n14r265) (ps F_n14r265) 319 0 I_n14r265 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n264 : Ext F_n14r265 319 0 2 :=
  (runD V_n14r265.down c_n14w403.down (by decide) (by decide))

private def F_n14r266 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (317, 3)]
private def I_n14r266 : List (ℕ × ℕ) := [(0, 1), (3, 765628785251502), (765628785251504, 765628785251505), (769924037130255, 769924037130256), (769924037130258, 1535552822381757), (1535552822381759, 1535552822381760)]
private def V_n14r266 : PLift (RootOK F_n14r266 I_n14r266 = true) := ⟨by decide +kernel⟩
private def c_n14w404 : PLift ((go 2 F_n14r266 (pp F_n14r266) (ps F_n14r266) 319 0 I_n14r266 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n265 : Ext F_n14r266 319 0 2 :=
  (runD V_n14r266.down c_n14w404.down (by decide) (by decide))

private def c_n14w405 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 319 331 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r267 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (331, 1)]
private def I_n14r267 : List (ℕ × ℕ) := [(0, 1), (3, 7953236988), (7953236990, 7953236991), (8000149185, 8000149186), (8000149188, 15953386173), (15953386175, 15953386176)]
private def V_n14r267 : PLift (RootOK F_n14r267 I_n14r267 = true) := ⟨by decide +kernel⟩
private def c_n14w406 : PLift ((go 2 F_n14r267 (pp F_n14r267) (ps F_n14r267) 333 0 I_n14r267 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n266 : Ext F_n14r267 333 0 2 :=
  (runD V_n14r267.down c_n14w406.down (by decide) (by decide))

private def F_n14r268 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (331, 2)]
private def I_n14r268 : List (ℕ × ℕ) := [(0, 1), (3, 2632569496386), (2632569496388, 2632569496389), (2648049380235, 2648049380236), (2648049380238, 5280618876621), (5280618876623, 5280618876624)]
private def V_n14r268 : PLift (RootOK F_n14r268 I_n14r268 = true) := ⟨by decide +kernel⟩
private def c_n14w407 : PLift ((go 2 F_n14r268 (pp F_n14r268) (ps F_n14r268) 333 0 I_n14r268 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n267 : Ext F_n14r268 333 0 2 :=
  (runD V_n14r268.down c_n14w407.down (by decide) (by decide))

private def F_n14r269 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (331, 3)]
private def I_n14r269 : List (ℕ × ℕ) := [(0, 1), (3, 871380551357124), (871380551357126, 871380551357127), (876504344857785, 876504344857786), (876504344857788, 1747884896214909), (1747884896214911, 1747884896214912)]
private def V_n14r269 : PLift (RootOK F_n14r269 I_n14r269 = true) := ⟨by decide +kernel⟩
private def c_n14w408 : PLift ((go 2 F_n14r269 (pp F_n14r269) (ps F_n14r269) 333 0 I_n14r269 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n268 : Ext F_n14r269 333 0 2 :=
  (runD V_n14r269.down c_n14w408.down (by decide) (by decide))

private def c_n14w409 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 333 337 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r270 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (337, 1)]
private def I_n14r270 : List (ℕ × ℕ) := [(0, 1), (3, 8096533386), (8096533388, 8096533389), (8145166995, 8145166996), (8145166998, 16241700381), (16241700383, 16241700384)]
private def V_n14r270 : PLift (RootOK F_n14r270 I_n14r270 = true) := ⟨by decide +kernel⟩
private def c_n14w410 : PLift ((go 2 F_n14r270 (pp F_n14r270) (ps F_n14r270) 339 0 I_n14r270 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n269 : Ext F_n14r270 339 0 2 :=
  (runD V_n14r270.down c_n14w410.down (by decide) (by decide))

private def F_n14r271 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (337, 2)]
private def I_n14r271 : List (ℕ × ℕ) := [(0, 1), (3, 2728579804458), (2728579804460, 2728579804461), (2744921277315, 2744921277316), (2744921277318, 5473501081773), (5473501081775, 5473501081776)]
private def V_n14r271 : PLift (RootOK F_n14r271 I_n14r271 = true) := ⟨by decide +kernel⟩
private def c_n14w411 : PLift ((go 2 F_n14r271 (pp F_n14r271) (ps F_n14r271) 339 0 I_n14r271 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n270 : Ext F_n14r271 339 0 2 :=
  (runD V_n14r271.down c_n14w411.down (by decide) (by decide))

private def F_n14r272 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (337, 3)]
private def I_n14r272 : List (ℕ × ℕ) := [(0, 1), (3, 919531442155722), (919531442155724, 919531442155725), (925038470455155, 925038470455156), (925038470455158, 1844569912610877), (1844569912610879, 1844569912610880)]
private def V_n14r272 : PLift (RootOK F_n14r272 I_n14r272 = true) := ⟨by decide +kernel⟩
private def c_n14w412 : PLift ((go 2 F_n14r272 (pp F_n14r272) (ps F_n14r272) 339 0 I_n14r272 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n271 : Ext F_n14r272 339 0 2 :=
  (runD V_n14r272.down c_n14w412.down (by decide) (by decide))

private def c_n14w413 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 339 347 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r273 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (347, 1)]
private def I_n14r273 : List (ℕ × ℕ) := [(0, 1), (3, 8335360716), (8335360718, 8335360719), (8386863345, 8386863346), (8386863348, 16722224061), (16722224063, 16722224064)]
private def V_n14r273 : PLift (RootOK F_n14r273 I_n14r273 = true) := ⟨by decide +kernel⟩
private def c_n14w414 : PLift ((go 2 F_n14r273 (pp F_n14r273) (ps F_n14r273) 349 0 I_n14r273 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n272 : Ext F_n14r273 349 0 2 :=
  (runD V_n14r273.down c_n14w414.down (by decide) (by decide))

private def F_n14r274 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (347, 2)]
private def I_n14r274 : List (ℕ × ℕ) := [(0, 1), (3, 2892418221858), (2892418221860, 2892418221861), (2910241580715, 2910241580716), (2910241580718, 5802659802573), (5802659802575, 5802659802576)]
private def V_n14r274 : PLift (RootOK F_n14r274 I_n14r274 = true) := ⟨by decide +kernel⟩
private def c_n14w415 : PLift ((go 2 F_n14r274 (pp F_n14r274) (ps F_n14r274) 349 0 I_n14r274 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n273 : Ext F_n14r274 349 0 2 :=
  (runD V_n14r274.down c_n14w415.down (by decide) (by decide))

private def F_n14r275 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (347, 3)]
private def I_n14r275 : List (ℕ × ℕ) := [(0, 1), (3, 1003669171038132), (1003669171038134, 1003669171038135), (1009853828508105, 1009853828508106), (1009853828508108, 2013522999546237), (2013522999546239, 2013522999546240)]
private def V_n14r275 : PLift (RootOK F_n14r275 I_n14r275 = true) := ⟨by decide +kernel⟩
private def c_n14w416 : PLift ((go 2 F_n14r275 (pp F_n14r275) (ps F_n14r275) 349 0 I_n14r275 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n274 : Ext F_n14r275 349 0 2 :=
  (runD V_n14r275.down c_n14w416.down (by decide) (by decide))

private def F_n14r276 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (349, 1)]
private def I_n14r276 : List (ℕ × ℕ) := [(0, 1), (3, 8383126182), (8383126184, 8383126185), (8435202615, 8435202616), (8435202618, 16818328797), (16818328799, 16818328800)]
private def V_n14r276 : PLift (RootOK F_n14r276 I_n14r276 = true) := ⟨by decide +kernel⟩
private def c_n14w417 : PLift ((go 2 F_n14r276 (pp F_n14r276) (ps F_n14r276) 351 0 I_n14r276 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n275 : Ext F_n14r276 351 0 2 :=
  (runD V_n14r276.down c_n14w417.down (by decide) (by decide))

private def F_n14r277 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (349, 2)]
private def I_n14r277 : List (ℕ × ℕ) := [(0, 1), (3, 2925759090930), (2925759090932, 2925759090933), (2943885712635, 2943885712636), (2943885712638, 5869644803565), (5869644803567, 5869644803568)]
private def V_n14r277 : PLift (RootOK F_n14r277 I_n14r277 = true) := ⟨by decide +kernel⟩
private def c_n14w418 : PLift ((go 2 F_n14r277 (pp F_n14r277) (ps F_n14r277) 351 0 I_n14r277 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n276 : Ext F_n14r277 351 0 2 :=
  (runD V_n14r277.down c_n14w418.down (by decide) (by decide))

private def F_n14r278 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (349, 3)]
private def I_n14r278 : List (ℕ × ℕ) := [(0, 1), (3, 1021089970787982), (1021089970787984, 1021089970787985), (1027416113709615, 1027416113709616), (1027416113709618, 2048506084497597), (2048506084497599, 2048506084497600)]
private def V_n14r278 : PLift (RootOK F_n14r278 I_n14r278 = true) := ⟨by decide +kernel⟩
private def c_n14w419 : PLift ((go 2 F_n14r278 (pp F_n14r278) (ps F_n14r278) 351 0 I_n14r278 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n277 : Ext F_n14r278 351 0 2 :=
  (runD V_n14r278.down c_n14w419.down (by decide) (by decide))

private def c_n14w420 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 351 353 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r279 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (353, 1)]
private def I_n14r279 : List (ℕ × ℕ) := [(0, 1), (3, 8478657114), (8478657116, 8478657117), (8531881155, 8531881156), (8531881158, 17010538269), (17010538271, 17010538272)]
private def V_n14r279 : PLift (RootOK F_n14r279 I_n14r279 = true) := ⟨by decide +kernel⟩
private def c_n14w421 : PLift ((go 2 F_n14r279 (pp F_n14r279) (ps F_n14r279) 355 0 I_n14r279 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n278 : Ext F_n14r279 355 0 2 :=
  (runD V_n14r279.down c_n14w421.down (by decide) (by decide))

private def F_n14r280 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (353, 2)]
private def I_n14r280 : List (ℕ × ℕ) := [(0, 1), (3, 2993014014666), (2993014014668, 2993014014669), (3011754047715, 3011754047716), (3011754047718, 6004768062381), (6004768062383, 6004768062384)]
private def V_n14r280 : PLift (RootOK F_n14r280 I_n14r280 = true) := ⟨by decide +kernel⟩
private def c_n14w422 : PLift ((go 2 F_n14r280 (pp F_n14r280) (ps F_n14r280) 355 0 I_n14r280 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n279 : Ext F_n14r280 355 0 2 :=
  (runD V_n14r280.down c_n14w422.down (by decide) (by decide))

private def F_n14r281 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (353, 3)]
private def I_n14r281 : List (ℕ × ℕ) := [(0, 1), (3, 1056533995230522), (1056533995230524, 1056533995230525), (1063149178843395, 1063149178843396), (1063149178843398, 2119683174073917), (2119683174073919, 2119683174073920)]
private def V_n14r281 : PLift (RootOK F_n14r281 I_n14r281 = true) := ⟨by decide +kernel⟩
private def c_n14w423 : PLift ((go 2 F_n14r281 (pp F_n14r281) (ps F_n14r281) 355 0 I_n14r281 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n280 : Ext F_n14r281 355 0 2 :=
  (runD V_n14r281.down c_n14w423.down (by decide) (by decide))

private def c_n14w424 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 355 359 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r282 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (359, 1)]
private def I_n14r282 : List (ℕ × ℕ) := [(0, 1), (3, 8621953512), (8621953514, 8621953515), (8676898965, 8676898966), (8676898968, 17298852477), (17298852479, 17298852480)]
private def V_n14r282 : PLift (RootOK F_n14r282 I_n14r282 = true) := ⟨by decide +kernel⟩
private def c_n14w425 : PLift ((go 2 F_n14r282 (pp F_n14r282) (ps F_n14r282) 361 0 I_n14r282 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n281 : Ext F_n14r282 361 0 2 :=
  (runD V_n14r282.down c_n14w425.down (by decide) (by decide))

private def F_n14r283 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (359, 2)]
private def I_n14r283 : List (ℕ × ℕ) := [(0, 1), (3, 3095329364250), (3095329364252, 3095329364253), (3115006728435, 3115006728436), (3115006728438, 6210336092685), (6210336092687, 6210336092688)]
private def V_n14r283 : PLift (RootOK F_n14r283 I_n14r283 = true) := ⟨by decide +kernel⟩
private def c_n14w426 : PLift ((go 2 F_n14r283 (pp F_n14r283) (ps F_n14r283) 361 0 I_n14r283 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n282 : Ext F_n14r283 361 0 2 :=
  (runD V_n14r283.down c_n14w426.down (by decide) (by decide))

private def F_n14r284 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (359, 3)]
private def I_n14r284 : List (ℕ × ℕ) := [(0, 1), (3, 1111223289819192), (1111223289819194, 1111223289819195), (1118287415508165, 1118287415508166), (1118287415508168, 2229510705327357), (2229510705327359, 2229510705327360)]
private def V_n14r284 : PLift (RootOK F_n14r284 I_n14r284 = true) := ⟨by decide +kernel⟩
private def c_n14w427 : PLift ((go 2 F_n14r284 (pp F_n14r284) (ps F_n14r284) 361 0 I_n14r284 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n283 : Ext F_n14r284 361 0 2 :=
  (runD V_n14r284.down c_n14w427.down (by decide) (by decide))

private def c_n14w428 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 361 367 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r285 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (367, 1)]
private def I_n14r285 : List (ℕ × ℕ) := [(0, 1), (3, 8813015376), (8813015378, 8813015379), (8870256045, 8870256046), (8870256048, 17683271421), (17683271423, 17683271424)]
private def V_n14r285 : PLift (RootOK F_n14r285 I_n14r285 = true) := ⟨by decide +kernel⟩
private def c_n14w429 : PLift ((go 2 F_n14r285 (pp F_n14r285) (ps F_n14r285) 369 0 I_n14r285 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n284 : Ext F_n14r285 369 0 2 :=
  (runD V_n14r285.down c_n14w429.down (by decide) (by decide))

private def F_n14r286 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (367, 2)]
private def I_n14r286 : List (ℕ × ℕ) := [(0, 1), (3, 3234424696458), (3234424696460, 3234424696461), (3255383968515, 3255383968516), (3255383968518, 6489808664973), (6489808664975, 6489808664976)]
private def V_n14r286 : PLift (RootOK F_n14r286 I_n14r286 = true) := ⟨by decide +kernel⟩
private def c_n14w430 : PLift ((go 2 F_n14r286 (pp F_n14r286) (ps F_n14r286) 369 0 I_n14r286 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n285 : Ext F_n14r286 369 0 2 :=
  (runD V_n14r286.down c_n14w430.down (by decide) (by decide))

private def F_n14r287 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (367, 3)]
private def I_n14r287 : List (ℕ × ℕ) := [(0, 1), (3, 1187033911653552), (1187033911653554, 1187033911653555), (1194725916445005, 1194725916445006), (1194725916445008, 2381759828098557), (2381759828098559, 2381759828098560)]
private def V_n14r287 : PLift (RootOK F_n14r287 I_n14r287 = true) := ⟨by decide +kernel⟩
private def c_n14w431 : PLift ((go 2 F_n14r287 (pp F_n14r287) (ps F_n14r287) 369 0 I_n14r287 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n286 : Ext F_n14r287 369 0 2 :=
  (runD V_n14r287.down c_n14w431.down (by decide) (by decide))

private def c_n14w432 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 369 373 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r288 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (373, 1)]
private def I_n14r288 : List (ℕ × ℕ) := [(0, 1), (3, 8956311774), (8956311776, 8956311777), (9015273855, 9015273856), (9015273858, 17971585629), (17971585631, 17971585632)]
private def V_n14r288 : PLift (RootOK F_n14r288 I_n14r288 = true) := ⟨by decide +kernel⟩
private def c_n14w433 : PLift ((go 2 F_n14r288 (pp F_n14r288) (ps F_n14r288) 375 0 I_n14r288 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n287 : Ext F_n14r288 375 0 2 :=
  (runD V_n14r288.down c_n14w433.down (by decide) (by decide))

private def F_n14r289 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (373, 2)]
private def I_n14r289 : List (ℕ × ℕ) := [(0, 1), (3, 3340752345186), (3340752345188, 3340752345189), (3362697147915, 3362697147916), (3362697147918, 6703449493101), (6703449493103, 6703449493104)]
private def V_n14r289 : PLift (RootOK F_n14r289 I_n14r289 = true) := ⟨by decide +kernel⟩
private def c_n14w434 : PLift ((go 2 F_n14r289 (pp F_n14r289) (ps F_n14r289) 375 0 I_n14r289 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n288 : Ext F_n14r289 375 0 2 :=
  (runD V_n14r289.down c_n14w434.down (by decide) (by decide))

private def F_n14r290 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (373, 3)]
private def I_n14r290 : List (ℕ × ℕ) := [(0, 1), (3, 1246100672807862), (1246100672807864, 1246100672807865), (1254286036172295, 1254286036172296), (1254286036172298, 2500386708980157), (2500386708980159, 2500386708980160)]
private def V_n14r290 : PLift (RootOK F_n14r290 I_n14r290 = true) := ⟨by decide +kernel⟩
private def c_n14w435 : PLift ((go 2 F_n14r290 (pp F_n14r290) (ps F_n14r290) 375 0 I_n14r290 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n289 : Ext F_n14r290 375 0 2 :=
  (runD V_n14r290.down c_n14w435.down (by decide) (by decide))

private def c_n14w436 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 375 379 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r291 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (379, 1)]
private def I_n14r291 : List (ℕ × ℕ) := [(0, 1), (3, 9099608172), (9099608174, 9099608175), (9160291665, 9160291666), (9160291668, 18259899837), (18259899839, 18259899840)]
private def V_n14r291 : PLift (RootOK F_n14r291 I_n14r291 = true) := ⟨by decide +kernel⟩
private def c_n14w437 : PLift ((go 2 F_n14r291 (pp F_n14r291) (ps F_n14r291) 381 0 I_n14r291 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n290 : Ext F_n14r291 381 0 2 :=
  (runD V_n14r291.down c_n14w437.down (by decide) (by decide))

private def F_n14r292 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (379, 2)]
private def I_n14r292 : List (ℕ × ℕ) := [(0, 1), (3, 3448799550690), (3448799550692, 3448799550693), (3471750541035, 3471750541036), (3471750541038, 6920550091725), (6920550091727, 6920550091728)]
private def V_n14r292 : PLift (RootOK F_n14r292 I_n14r292 = true) := ⟨by decide +kernel⟩
private def c_n14w438 : PLift ((go 2 F_n14r292 (pp F_n14r292) (ps F_n14r292) 381 0 I_n14r292 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n291 : Ext F_n14r292 381 0 2 :=
  (runD V_n14r292.down c_n14w438.down (by decide) (by decide))

private def F_n14r293 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (379, 3)]
private def I_n14r293 : List (ℕ × ℕ) := [(0, 1), (3, 1307095077765012), (1307095077765014, 1307095077765015), (1315793455052265, 1315793455052266), (1315793455052268, 2622888532817277), (2622888532817279, 2622888532817280)]
private def V_n14r293 : PLift (RootOK F_n14r293 I_n14r293 = true) := ⟨by decide +kernel⟩
private def c_n14w439 : PLift ((go 2 F_n14r293 (pp F_n14r293) (ps F_n14r293) 381 0 I_n14r293 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n292 : Ext F_n14r293 381 0 2 :=
  (runD V_n14r293.down c_n14w439.down (by decide) (by decide))

private def c_n14w440 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 381 383 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r294 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (383, 1)]
private def I_n14r294 : List (ℕ × ℕ) := [(0, 1), (3, 9195139104), (9195139106, 9195139107), (9256970205, 9256970206), (9256970208, 18452109309), (18452109311, 18452109312)]
private def V_n14r294 : PLift (RootOK F_n14r294 I_n14r294 = true) := ⟨by decide +kernel⟩
private def c_n14w441 : PLift ((go 2 F_n14r294 (pp F_n14r294) (ps F_n14r294) 385 0 I_n14r294 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n293 : Ext F_n14r294 385 0 2 :=
  (runD V_n14r294.down c_n14w441.down (by decide) (by decide))

private def F_n14r295 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (383, 2)]
private def I_n14r295 : List (ℕ × ℕ) := [(0, 1), (3, 3521786330346), (3521786330348, 3521786330349), (3545419588515, 3545419588516), (3545419588518, 7067205918861), (7067205918863, 7067205918864)]
private def V_n14r295 : PLift (RootOK F_n14r295 I_n14r295 = true) := ⟨by decide +kernel⟩
private def c_n14w442 : PLift ((go 2 F_n14r295 (pp F_n14r295) (ps F_n14r295) 385 0 I_n14r295 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n294 : Ext F_n14r295 385 0 2 :=
  (runD V_n14r295.down c_n14w442.down (by decide) (by decide))

private def F_n14r296 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 2), (383, 3)]
private def I_n14r296 : List (ℕ × ℕ) := [(0, 1), (3, 1348844212576032), (1348844212576034, 1348844212576035), (1357895702401245, 1357895702401246), (1357895702401248, 2706739914977277), (2706739914977279, 2706739914977280)]
private def V_n14r296 : PLift (RootOK F_n14r296 I_n14r296 = true) := ⟨by decide +kernel⟩
private def c_n14w443 : PLift ((go 2 F_n14r296 (pp F_n14r296) (ps F_n14r296) 385 0 I_n14r296 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n295 : Ext F_n14r296 385 0 2 :=
  (runD V_n14r296.down c_n14w443.down (by decide) (by decide))

private def c_n14w444 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 385 397 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w445 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 397 401 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w446 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 401 409 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w447 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 409 419 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w448 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 419 421 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w449 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 421 431 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w450 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 431 433 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w451 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 433 439 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w452 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 439 449 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w453 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 449 461 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w454 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 461 479 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w455 : PLift ((go 3 F_n14r245 (pp F_n14r245) (ps F_n14r245) 479 0 I_n14r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n296 : Ext F_n14r245 279 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n14r245.down c_n14w379.down (by decide) (by decide)) (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n245, n14n246, n14n247]) (by decide))) (ext_split (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n248, n14n249, n14n250]) (by decide)) (ext_split (runD V_n14r245.down c_n14w386.down (by decide) (by decide)) (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n251, n14n252, n14n253]) (by decide))))) (ext_split (ext_split (runD V_n14r245.down c_n14w390.down (by decide) (by decide)) (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n254, n14n255, n14n256]) (by decide))) (ext_split (runD V_n14r245.down c_n14w394.down (by decide) (by decide)) (ext_split (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n257, n14n258, n14n259]) (by decide)) (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n260, n14n261, n14n262]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n14r245.down c_n14w401.down (by decide) (by decide)) (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n263, n14n264, n14n265]) (by decide))) (ext_split (runD V_n14r245.down c_n14w405.down (by decide) (by decide)) (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n266, n14n267, n14n268]) (by decide)) (runD V_n14r245.down c_n14w409.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n269, n14n270, n14n271]) (by decide)) (ext_split (runD V_n14r245.down c_n14w413.down (by decide) (by decide)) (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n272, n14n273, n14n274]) (by decide)))) (ext_split (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n275, n14n276, n14n277]) (by decide)) (ext_split (runD V_n14r245.down c_n14w420.down (by decide) (by decide)) (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n278, n14n279, n14n280]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n14r245.down c_n14w424.down (by decide) (by decide)) (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n281, n14n282, n14n283]) (by decide))) (ext_split (runD V_n14r245.down c_n14w428.down (by decide) (by decide)) (ext_split (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n284, n14n285, n14n286]) (by decide)) (runD V_n14r245.down c_n14w432.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n287, n14n288, n14n289]) (by decide)) (ext_split (runD V_n14r245.down c_n14w436.down (by decide) (by decide)) (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n290, n14n291, n14n292]) (by decide)))) (ext_split (runD V_n14r245.down c_n14w440.down (by decide) (by decide)) (ext_split (ext_peel (p := 383) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n293, n14n294, n14n295]) (by decide)) (runD V_n14r245.down c_n14w444.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n14r245.down c_n14w445.down (by decide) (by decide)) (runD V_n14r245.down c_n14w446.down (by decide) (by decide))) (ext_split (runD V_n14r245.down c_n14w447.down (by decide) (by decide)) (ext_split (runD V_n14r245.down c_n14w448.down (by decide) (by decide)) (runD V_n14r245.down c_n14w449.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n14r245.down c_n14w450.down (by decide) (by decide)) (ext_split (runD V_n14r245.down c_n14w451.down (by decide) (by decide)) (runD V_n14r245.down c_n14w452.down (by decide) (by decide)))) (ext_split (runD V_n14r245.down c_n14w453.down (by decide) (by decide)) (ext_split (runD V_n14r245.down c_n14w454.down (by decide) (by decide)) (runD V_n14r245.down c_n14w455.down (by decide) (by decide))))))))

private def F_n14r297 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3)]
private def I_n14r297 : List (ℕ × ℕ) := [(0, 1), (3, 6615517662), (6615517664, 6615517665), (6694988895, 6694988896), (6694988898, 13310506557), (13310506559, 13310506560)]
private def V_n14r297 : PLift (RootOK F_n14r297 I_n14r297 = true) := ⟨by decide +kernel⟩
private def c_n14w456 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 279 281 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r298 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (281, 1)]
private def I_n14r298 : List (ℕ × ℕ) := [(0, 1), (3, 1872270970422), (1872270970424, 1872270970425), (1881291879495, 1881291879496), (1881291879498, 3753562849917), (3753562849919, 3753562849920)]
private def V_n14r298 : PLift (RootOK F_n14r298 I_n14r298 = true) := ⟨by decide +kernel⟩
private def c_n14w457 : PLift ((go 2 F_n14r298 (pp F_n14r298) (ps F_n14r298) 283 0 I_n14r298 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n297 : Ext F_n14r298 283 0 2 :=
  (runD V_n14r298.down c_n14w457.down (by decide) (by decide))

private def F_n14r299 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (281, 2)]
private def I_n14r299 : List (ℕ × ℕ) := [(0, 1), (3, 526121453195982), (526121453195984, 526121453195985), (528643018138095, 528643018138096), (528643018138098, 1054764471334077), (1054764471334079, 1054764471334080)]
private def V_n14r299 : PLift (RootOK F_n14r299 I_n14r299 = true) := ⟨by decide +kernel⟩
private def c_n14w458 : PLift ((go 2 F_n14r299 (pp F_n14r299) (ps F_n14r299) 283 0 I_n14r299 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n298 : Ext F_n14r299 283 0 2 :=
  (runD V_n14r299.down c_n14w458.down (by decide) (by decide))

private def F_n14r300 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (283, 1)]
private def I_n14r300 : List (ℕ × ℕ) := [(0, 1), (3, 1885502005752), (1885502005754, 1885502005755), (1894681857285, 1894681857286), (1894681857288, 3780183863037), (3780183863039, 3780183863040)]
private def V_n14r300 : PLift (RootOK F_n14r300 I_n14r300 = true) := ⟨by decide +kernel⟩
private def c_n14w459 : PLift ((go 2 F_n14r300 (pp F_n14r300) (ps F_n14r300) 285 0 I_n14r300 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n299 : Ext F_n14r300 285 0 2 :=
  (runD V_n14r300.down c_n14w459.down (by decide) (by decide))

private def F_n14r301 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (283, 2)]
private def I_n14r301 : List (ℕ × ℕ) := [(0, 1), (3, 533610378135222), (533610378135224, 533610378135225), (536194965611655, 536194965611656), (536194965611658, 1069805343746877), (1069805343746879, 1069805343746880)]
private def V_n14r301 : PLift (RootOK F_n14r301 I_n14r301 = true) := ⟨by decide +kernel⟩
private def c_n14w460 : PLift ((go 2 F_n14r301 (pp F_n14r301) (ps F_n14r301) 285 0 I_n14r301 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n300 : Ext F_n14r301 285 0 2 :=
  (runD V_n14r301.down c_n14w460.down (by decide) (by decide))

private def c_n14w461 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 285 293 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r302 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (293, 1)]
private def I_n14r302 : List (ℕ × ℕ) := [(0, 1), (3, 1951657182402), (1951657182404, 1951657182405), (1961631746235, 1961631746236), (1961631746238, 3913288928637), (3913288928639, 3913288928640)]
private def V_n14r302 : PLift (RootOK F_n14r302 I_n14r302 = true) := ⟨by decide +kernel⟩
private def c_n14w462 : PLift ((go 2 F_n14r302 (pp F_n14r302) (ps F_n14r302) 295 0 I_n14r302 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n301 : Ext F_n14r302 295 0 2 :=
  (runD V_n14r302.down c_n14w462.down (by decide) (by decide))

private def F_n14r303 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (293, 2)]
private def I_n14r303 : List (ℕ × ℕ) := [(0, 1), (3, 571848864951222), (571848864951224, 571848864951225), (574758101646855, 574758101646856), (574758101646858, 1146606966598077), (1146606966598079, 1146606966598080)]
private def V_n14r303 : PLift (RootOK F_n14r303 I_n14r303 = true) := ⟨by decide +kernel⟩
private def c_n14w463 : PLift ((go 2 F_n14r303 (pp F_n14r303) (ps F_n14r303) 295 0 I_n14r303 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n302 : Ext F_n14r303 295 0 2 :=
  (runD V_n14r303.down c_n14w463.down (by decide) (by decide))

private def c_n14w464 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 295 307 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r304 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (307, 1)]
private def I_n14r304 : List (ℕ × ℕ) := [(0, 1), (3, 2044274429712), (2044274429714, 2044274429715), (2055361590765, 2055361590766), (2055361590768, 4099636020477), (4099636020479, 4099636020480)]
private def V_n14r304 : PLift (RootOK F_n14r304 I_n14r304 = true) := ⟨by decide +kernel⟩
private def c_n14w465 : PLift ((go 2 F_n14r304 (pp F_n14r304) (ps F_n14r304) 309 0 I_n14r304 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n303 : Ext F_n14r304 309 0 2 :=
  (runD V_n14r304.down c_n14w465.down (by decide) (by decide))

private def F_n14r305 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (307, 2)]
private def I_n14r305 : List (ℕ × ℕ) := [(0, 1), (3, 627605560429062), (627605560429064, 627605560429065), (630996008364855, 630996008364856), (630996008364858, 1258601568793917), (1258601568793919, 1258601568793920)]
private def V_n14r305 : PLift (RootOK F_n14r305 I_n14r305 = true) := ⟨by decide +kernel⟩
private def c_n14w466 : PLift ((go 2 F_n14r305 (pp F_n14r305) (ps F_n14r305) 309 0 I_n14r305 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n304 : Ext F_n14r305 309 0 2 :=
  (runD V_n14r305.down c_n14w466.down (by decide) (by decide))

private def c_n14w467 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 309 311 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r306 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (311, 1)]
private def I_n14r306 : List (ℕ × ℕ) := [(0, 1), (3, 2070736500372), (2070736500374, 2070736500375), (2082141546345, 2082141546346), (2082141546348, 4152878046717), (4152878046719, 4152878046720)]
private def V_n14r306 : PLift (RootOK F_n14r306 I_n14r306 = true) := ⟨by decide +kernel⟩
private def c_n14w468 : PLift ((go 2 F_n14r306 (pp F_n14r306) (ps F_n14r306) 313 0 I_n14r306 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n305 : Ext F_n14r306 313 0 2 :=
  (runD V_n14r306.down c_n14w468.down (by decide) (by decide))

private def F_n14r307 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (311, 2)]
private def I_n14r307 : List (ℕ × ℕ) := [(0, 1), (3, 644012362123182), (644012362123184, 644012362123185), (647546020913295, 647546020913296), (647546020913298, 1291558383036477), (1291558383036479, 1291558383036480)]
private def V_n14r307 : PLift (RootOK F_n14r307 I_n14r307 = true) := ⟨by decide +kernel⟩
private def c_n14w469 : PLift ((go 2 F_n14r307 (pp F_n14r307) (ps F_n14r307) 313 0 I_n14r307 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n306 : Ext F_n14r307 313 0 2 :=
  (runD V_n14r307.down c_n14w469.down (by decide) (by decide))

private def F_n14r308 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (313, 1)]
private def I_n14r308 : List (ℕ × ℕ) := [(0, 1), (3, 2083967535702), (2083967535704, 2083967535705), (2095531524135, 2095531524136), (2095531524138, 4179499059837), (4179499059839, 4179499059840)]
private def V_n14r308 : PLift (RootOK F_n14r308 I_n14r308 = true) := ⟨by decide +kernel⟩
private def c_n14w470 : PLift ((go 2 F_n14r308 (pp F_n14r308) (ps F_n14r308) 315 0 I_n14r308 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n307 : Ext F_n14r308 315 0 2 :=
  (runD V_n14r308.down c_n14w470.down (by decide) (by decide))

private def F_n14r309 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (313, 2)]
private def I_n14r309 : List (ℕ × ℕ) := [(0, 1), (3, 652295149182222), (652295149182224, 652295149182225), (655901367054255, 655901367054256), (655901367054258, 1308196516236477), (1308196516236479, 1308196516236480)]
private def V_n14r309 : PLift (RootOK F_n14r309 I_n14r309 = true) := ⟨by decide +kernel⟩
private def c_n14w471 : PLift ((go 2 F_n14r309 (pp F_n14r309) (ps F_n14r309) 315 0 I_n14r309 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n308 : Ext F_n14r309 315 0 2 :=
  (runD V_n14r309.down c_n14w471.down (by decide) (by decide))

private def c_n14w472 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 315 317 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r310 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (317, 1)]
private def I_n14r310 : List (ℕ × ℕ) := [(0, 1), (3, 2110429606362), (2110429606364, 2110429606365), (2122311479715, 2122311479716), (2122311479718, 4232741086077), (4232741086079, 4232741086080)]
private def V_n14r310 : PLift (RootOK F_n14r310 I_n14r310 = true) := ⟨by decide +kernel⟩
private def c_n14w473 : PLift ((go 2 F_n14r310 (pp F_n14r310) (ps F_n14r310) 319 0 I_n14r310 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n309 : Ext F_n14r310 319 0 2 :=
  (runD V_n14r310.down c_n14w473.down (by decide) (by decide))

private def F_n14r311 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (317, 2)]
private def I_n14r311 : List (ℕ × ℕ) := [(0, 1), (3, 669019495724262), (669019495724264, 669019495724265), (672772739069655, 672772739069656), (672772739069658, 1341792234793917), (1341792234793919, 1341792234793920)]
private def V_n14r311 : PLift (RootOK F_n14r311 I_n14r311 = true) := ⟨by decide +kernel⟩
private def c_n14w474 : PLift ((go 2 F_n14r311 (pp F_n14r311) (ps F_n14r311) 319 0 I_n14r311 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n310 : Ext F_n14r311 319 0 2 :=
  (runD V_n14r311.down c_n14w474.down (by decide) (by decide))

private def c_n14w475 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 319 331 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n14r312 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (331, 1)]
private def I_n14r312 : List (ℕ × ℕ) := [(0, 1), (3, 2203046853672), (2203046853674, 2203046853675), (2216041324245, 2216041324246), (2216041324248, 4419088177917), (4419088177919, 4419088177920)]
private def V_n14r312 : PLift (RootOK F_n14r312 I_n14r312 = true) := ⟨by decide +kernel⟩
private def c_n14w476 : PLift ((go 2 F_n14r312 (pp F_n14r312) (ps F_n14r312) 333 0 I_n14r312 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n311 : Ext F_n14r312 333 0 2 :=
  (runD V_n14r312.down c_n14w476.down (by decide) (by decide))

private def F_n14r313 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 3), (331, 2)]
private def I_n14r313 : List (ℕ × ℕ) := [(0, 1), (3, 729221819072982), (729221819072984, 729221819072985), (733509678325095, 733509678325096), (733509678325098, 1462731497398077), (1462731497398079, 1462731497398080)]
private def V_n14r313 : PLift (RootOK F_n14r313 I_n14r313 = true) := ⟨by decide +kernel⟩
private def c_n14w477 : PLift ((go 2 F_n14r313 (pp F_n14r313) (ps F_n14r313) 333 0 I_n14r313 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n312 : Ext F_n14r313 333 0 2 :=
  (runD V_n14r313.down c_n14w477.down (by decide) (by decide))

private def c_n14w478 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 333 347 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w479 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 347 349 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w480 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 349 353 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w481 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 353 359 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w482 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 359 367 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w483 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 367 373 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w484 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 373 379 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w485 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 379 383 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w486 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 383 389 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w487 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 389 397 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w488 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 397 401 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w489 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 401 419 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w490 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 419 431 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w491 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 431 443 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w492 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 443 463 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w493 : PLift ((go 3 F_n14r297 (pp F_n14r297) (ps F_n14r297) 463 0 I_n14r297 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n313 : Ext F_n14r297 279 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_n14r297.down c_n14w456.down (by decide) (by decide)) (ext_split (ext_peel (p := 281) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n297, n14n298]) (by decide)) (ext_peel (p := 283) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n299, n14n300]) (by decide)))) (ext_split (ext_split (runD V_n14r297.down c_n14w461.down (by decide) (by decide)) (ext_peel (p := 293) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n301, n14n302]) (by decide))) (ext_split (runD V_n14r297.down c_n14w464.down (by decide) (by decide)) (ext_peel (p := 307) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n303, n14n304]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n14r297.down c_n14w467.down (by decide) (by decide)) (ext_peel (p := 311) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n305, n14n306]) (by decide))) (ext_split (ext_peel (p := 313) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n307, n14n308]) (by decide)) (runD V_n14r297.down c_n14w472.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 317) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n309, n14n310]) (by decide)) (runD V_n14r297.down c_n14w475.down (by decide) (by decide))) (ext_split (ext_peel (p := 331) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14n311, n14n312]) (by decide)) (runD V_n14r297.down c_n14w478.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n14r297.down c_n14w479.down (by decide) (by decide)) (ext_split (runD V_n14r297.down c_n14w480.down (by decide) (by decide)) (runD V_n14r297.down c_n14w481.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r297.down c_n14w482.down (by decide) (by decide)) (runD V_n14r297.down c_n14w483.down (by decide) (by decide))) (ext_split (runD V_n14r297.down c_n14w484.down (by decide) (by decide)) (runD V_n14r297.down c_n14w485.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n14r297.down c_n14w486.down (by decide) (by decide)) (runD V_n14r297.down c_n14w487.down (by decide) (by decide))) (ext_split (runD V_n14r297.down c_n14w488.down (by decide) (by decide)) (runD V_n14r297.down c_n14w489.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r297.down c_n14w490.down (by decide) (by decide)) (runD V_n14r297.down c_n14w491.down (by decide) (by decide))) (ext_split (runD V_n14r297.down c_n14w492.down (by decide) (by decide)) (runD V_n14r297.down c_n14w493.down (by decide) (by decide)))))))

private def F_n14r314 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (277, 4)]
private def I_n14r314 : List (ℕ × ℕ) := [(0, 1), (3, 1832498393826), (1832498393828, 1832498393829), (1854511923915, 1854511923916), (1854511923918, 3687010317741), (3687010317743, 3687010317744)]
private def V_n14r314 : PLift (RootOK F_n14r314 I_n14r314 = true) := ⟨by decide +kernel⟩
private def c_n14w494 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 279 283 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w495 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 283 293 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w496 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 293 307 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w497 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 307 311 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w498 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 311 317 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w499 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 317 337 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w500 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 337 349 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w501 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 349 359 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w502 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 359 373 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w503 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 373 389 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w504 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 389 419 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w505 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 419 449 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n14w506 : PLift ((go 3 F_n14r314 (pp F_n14r314) (ps F_n14r314) 449 0 I_n14r314 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n14n314 : Ext F_n14r314 279 0 3 :=
  (ext_split (ext_split (ext_split (runD V_n14r314.down c_n14w494.down (by decide) (by decide)) (ext_split (runD V_n14r314.down c_n14w495.down (by decide) (by decide)) (runD V_n14r314.down c_n14w496.down (by decide) (by decide)))) (ext_split (runD V_n14r314.down c_n14w497.down (by decide) (by decide)) (ext_split (runD V_n14r314.down c_n14w498.down (by decide) (by decide)) (runD V_n14r314.down c_n14w499.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n14r314.down c_n14w500.down (by decide) (by decide)) (ext_split (runD V_n14r314.down c_n14w501.down (by decide) (by decide)) (runD V_n14r314.down c_n14w502.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n14r314.down c_n14w503.down (by decide) (by decide)) (runD V_n14r314.down c_n14w504.down (by decide) (by decide))) (ext_split (runD V_n14r314.down c_n14w505.down (by decide) (by decide)) (runD V_n14r314.down c_n14w506.down (by decide) (by decide))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (233, 2, false)] 235 0 3 (10 ^ 21) :=
  linkI (p := 233) (a := 2) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n14n105, n14n158, n14n159]) e hae)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (277, 1, false)] 279 0 3 (10 ^ 21) :=
  linkI (p := 277) (a := 1) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n14n244, n14n296, n14n313, n14n314]) e hae)

end Erdos470S173Ln14

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1.H3]
  exact ⟨Erdos470S173Ln14.k_0, Erdos470S173Ln14.k_1⟩
