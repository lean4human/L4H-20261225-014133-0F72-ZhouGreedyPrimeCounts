import Target

private def isPrimeB (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d ≤ 1) || p % d != 0)

private theorem zhouPrime_iff_isPrimeB (p : Nat) : zhouPrime p ↔ isPrimeB p = true := by
  constructor
  · rintro ⟨hp, hdvd⟩
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp, fun d hd => ?_⟩
    by_cases h1 : d ≤ 1
    · exact Or.inl h1
    · refine Or.inr fun hmod => ?_
      have hd' : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd d hd' with rfl | rfl <;> omega
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    refine ⟨h.1, fun d hd => ?_⟩
    have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
    by_cases heq : d = p
    · exact Or.inr heq
    · have hlt : d < p := by omega
      have h0 : d ≠ 0 := by
        intro hzero
        subst hzero
        rcases hd with ⟨c, hc⟩
        omega
      rcases h.2 d hlt with h1 | hmod
      · exact Or.inl (by omega)
      · exact absurd (Nat.mod_eq_zero_of_dvd hd) hmod

private def is3SmoothB (m : Nat) : Bool :=
  (List.range 9).any (fun a => (List.range 6).any (fun b => m == 2 ^ a * 3 ^ b))

private theorem is3SmoothB_sound {m : Nat} (h : is3SmoothB m = true) :
    ∃ a b : Nat, m = 2 ^ a * 3 ^ b := by
  simp only [is3SmoothB, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  rcases h with ⟨a, _, b, _, hm⟩
  exact ⟨a, b, hm⟩

private theorem is3SmoothB_complete {m : Nat} (hm : m ≤ 173)
    (h : ∃ a b : Nat, m = 2 ^ a * 3 ^ b) : is3SmoothB m = true := by
  rcases h with ⟨a, b, rfl⟩
  simp only [is3SmoothB, List.any_eq_true, List.mem_range, beq_iff_eq]
  have ha : a < 9 := by
    rcases Nat.lt_or_ge a 9 with hlt | hge
    · exact hlt
    · have h1 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by omega)
      have h2 : 2 ^ 9 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hge
      have h3 : 2 ^ a ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_right _ h1
      omega
  have hb : b < 6 := by
    rcases Nat.lt_or_ge b 6 with hlt | hge
    · exact hlt
    · have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
      have h2 : 3 ^ 6 ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hge
      have h3 : 3 ^ b ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_left _ h1
      omega
  exact ⟨a, ha, b, hb, rfl⟩

private def seqList : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 137, 139, 151, 157,
   163, 167, 173]

private def seqFn (i : Nat) : Nat := seqList.getD i 0

private def checkStepB (i : Nat) : Bool :=
  let p := seqFn i
  let q := seqFn (i + 1)
  decide (p < q) && decide (q ≤ 173) && isPrimeB q && is3SmoothB (q - p) &&
    (List.range (q - p - 1)).all (fun d =>
      let r := p + 1 + d
      !(isPrimeB r && is3SmoothB (r - p)))

private theorem checkSeq_ok : (List.range 37).all checkStepB = true := by decide

private theorem seq_step (i : Nat) (hi : i < 37) :
    zhouEligible (seqFn i) (seqFn (i + 1)) ∧
      ∀ r : Nat, zhouEligible (seqFn i) r → seqFn (i + 1) ≤ r := by
  have hstep : checkStepB i = true :=
    List.all_eq_true.mp checkSeq_ok i (List.mem_range.mpr hi)
  simp only [checkStepB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff] at hstep
  rcases hstep with ⟨⟨⟨⟨hlt, hle173⟩, hpr⟩, hsm⟩, hmin⟩
  refine ⟨⟨hlt, (zhouPrime_iff_isPrimeB _).mpr hpr, is3SmoothB_sound hsm⟩, fun r hr => ?_⟩
  rcases Nat.lt_or_ge r (seqFn (i + 1)) with hrlt | hle
  · exfalso
    rcases hr with ⟨hpr_lt, hr_prime, hr_sm⟩
    have hd : r - (seqFn i + 1) < seqFn (i + 1) - seqFn i - 1 := by omega
    have hbad := hmin (r - (seqFn i + 1)) hd
    have hreq : seqFn i + 1 + (r - (seqFn i + 1)) = r := by omega
    rw [hreq] at hbad
    have h1 : isPrimeB r = true := (zhouPrime_iff_isPrimeB r).mp hr_prime
    have h2 : is3SmoothB (r - seqFn i) = true := is3SmoothB_complete (by omega) hr_sm
    rcases hbad with h1' | h2'
    · rw [h1] at h1'; cases h1'
    · rw [h2] at h2'; cases h2'
  · exact hle

private theorem seqFn_zero : seqFn 0 = 2 := by decide
private theorem seqFn_37 : seqFn 37 = 173 := by decide
private theorem seqList_len : seqList.length = 38 := by decide

private theorem f_eq_seq {k : Nat} {f : Nat → Nat}
    (hf0 : f 0 = 2)
    (hstep : ∀ i : Nat, i < k → zhouEligible (f i) (f (i + 1)) ∧
      ∀ r : Nat, zhouEligible (f i) r → f (i + 1) ≤ r) :
    ∀ i : Nat, i ≤ k → i ≤ 37 → f i = seqFn i := by
  intro i
  induction i with
  | zero =>
    intro _ _
    rw [hf0, seqFn_zero]
  | succ i ih =>
    intro hik hi37
    have hfi : f i = seqFn i := ih (by omega) (by omega)
    have h1 := hstep i (by omega)
    have h2 := seq_step i (by omega)
    rw [hfi] at h1
    exact Nat.le_antisymm (h1.2 (seqFn (i + 1)) h2.1) (h2.2 (f (i + 1)) h1.1)

private theorem f_mono {k : Nat} {f : Nat → Nat}
    (hstep : ∀ i : Nat, i < k → f i < f (i + 1)) :
    ∀ i j : Nat, i ≤ j → j ≤ k → f i ≤ f j := by
  intro i j hij hjk
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact Nat.le_refl _
    · have h1 : f i ≤ f j := ih (by omega) (by omega)
      have h2 : f j < f (j + 1) := hstep j (by omega)
      omega

private theorem zhouTerm_iff_mem (p : Nat) (hp : p ≤ 170) :
    zhouTerm p ↔ p ∈ seqList := by
  constructor
  · rintro ⟨k, f, hf0, hfk, hstep⟩
    have hk : k < 37 := by
      rcases Nat.lt_or_ge k 37 with hlt | hge
      · exact hlt
      · have h37 : f 37 = 173 := by
          rw [f_eq_seq hf0 hstep 37 hge (Nat.le_refl 37), seqFn_37]
        have hle : f 37 ≤ f k :=
          f_mono (fun i hi => (hstep i hi).1.1) 37 k hge (Nat.le_refl k)
        omega
    have hfk' : f k = seqFn k := f_eq_seq hf0 hstep k (Nat.le_refl k) (by omega)
    rw [← hfk, hfk']
    have hlt : k < seqList.length := by rw [seqList_len]; omega
    simp only [seqFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  · intro hmem
    rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
    have hk37 : k ≤ 37 := by rw [seqList_len] at hk; omega
    refine ⟨k, seqFn, seqFn_zero, ?_, fun i hi => seq_step i (by omega)⟩
    simp only [seqFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hget

private def validPs (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun p => seqList.contains p && seqList.contains (2 * n - p))

private def targetCounts : List Nat :=
  [0,1,1,1,2,1,2,2,2,2,3,3,3,2,3,2,4,4,2,3,4,3,4,5,4,3,5,3,4,6,3,5,6,2,
   5,6,5,5,7,4,5,8,5,4,9,4,5,7,3,6,8,5,6,8,6,7,10,6,6,12,4,5,10,3,6,8,5,
   5,7,6,8,10,5,5,11,3,7,9,4,7,9,4,5,11,8]

private theorem counts_match :
    (List.range targetCounts.length).all
      (fun i => (validPs (i + 1)).length == targetCounts.getD i 0) = true := by
  decide

theorem wishpool_solution : wishpool_target_prop := by
  intro i
  refine ⟨validPs (i.val + 1), ?_, ?_, ?_⟩
  · exact List.Pairwise.filter _ List.nodup_range
  · have hi : i.val < targetCounts.length := i.isLt
    have hm := List.all_eq_true.mp counts_match i.val (List.mem_range.mpr hi)
    simp only [beq_iff_eq] at hm
    rw [hm]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  · intro p
    have hi : i.val < 85 := i.isLt
    simp only [validPs, List.mem_filter, List.mem_range, Bool.and_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨hp, hp1, hp2⟩
      have hpn : p ≤ i.val + 1 := by omega
      exact ⟨hpn, (zhouTerm_iff_mem p (by omega)).mpr hp1,
        (zhouTerm_iff_mem (2 * (i.val + 1) - p) (by omega)).mpr hp2⟩
    · rintro ⟨hpn, hp1, hp2⟩
      exact ⟨by omega, (zhouTerm_iff_mem p (by omega)).mp hp1,
        (zhouTerm_iff_mem (2 * (i.val + 1) - p) (by omega)).mp hp2⟩
