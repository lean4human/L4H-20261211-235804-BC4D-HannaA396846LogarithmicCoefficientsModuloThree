import Target

private def bc4dPair : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | n + 2 =>
      let s : ℤ := Finset.sum (Finset.univ : Finset (Fin (n + 1))) (fun k =>
        (bc4dPair (k.val + 1)).1 * (bc4dPair (n + 1 - k.val)).2)
      ((4 * ((n + 2 : ℤ) ^ 2) - 1) * s, (4 * (n + 2 : ℤ)) * s)

private def bc4dA (n : ℕ) : ℤ := (bc4dPair n).1
private def bc4dH (n : ℕ) : ℤ := (bc4dPair n).2

private lemma bc4dA_zero : bc4dA 0 = 0 := by simp [bc4dA, bc4dPair]
private lemma bc4dA_one : bc4dA 1 = 1 := by simp [bc4dA, bc4dPair]
private lemma bc4dH_zero : bc4dH 0 = 1 := by simp [bc4dH, bc4dPair]
private lemma bc4dH_one : bc4dH 1 = 1 := by simp [bc4dH, bc4dPair]

private lemma sum_Ico_eq_sum_fin {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    Finset.sum (Finset.Ico 1 (m + 2)) f =
      Finset.sum (Finset.univ : Finset (Fin (m + 1))) (fun k => f (k.val + 1)) := by
  symm
  refine Finset.sum_bij (fun (k : Fin (m + 1)) _ => k.val + 1) ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_Ico]
    omega
  · intro a _ b _ h
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro k _
    rfl

private lemma bc4dA_rec (m : ℕ) :
    bc4dA (m + 2) = (4 * ((m + 2 : ℕ) : ℤ) ^ 2 - 1) *
      Finset.sum (Finset.Ico 1 (m + 2)) (fun k => bc4dA k * bc4dH (m + 2 - k)) := by
  rw [sum_Ico_eq_sum_fin]
  have hsub : ∀ k : Fin (m + 1), m + 2 - (k.val + 1) = m + 1 - k.val := fun k => by omega
  simp_rw [hsub]
  simp only [bc4dA, bc4dH, bc4dPair]
  push_cast
  rfl

private lemma bc4dH_rec (m : ℕ) :
    bc4dH (m + 2) = (4 * ((m + 2 : ℕ) : ℤ)) *
      Finset.sum (Finset.Ico 1 (m + 2)) (fun k => bc4dA k * bc4dH (m + 2 - k)) := by
  rw [sum_Ico_eq_sum_fin]
  have hsub : ∀ k : Fin (m + 1), m + 2 - (k.val + 1) = m + 1 - k.val := fun k => by omega
  simp_rw [hsub]
  simp only [bc4dA, bc4dH, bc4dPair]
  push_cast
  rfl

private lemma bc4dH_eq_rat (n : ℕ) :
    (bc4dH n : ℚ) =
      if n = 0 then 1
      else if n = 1 then 1
      else (4 * (n : ℚ)) / (4 * (n : ℚ) ^ 2 - 1) * (bc4dA n : ℚ) := by
  match n with
  | 0 => simp [bc4dH_zero]
  | 1 => simp [bc4dH_one]
  | m + 2 =>
      have hne0 : m + 2 ≠ 0 := by omega
      have hne1 : m + 2 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      have hne : (4 * ((m : ℚ) + 2) ^ 2 - 1) ≠ 0 := by
        have h1 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
        nlinarith
      rw [bc4dA_rec m, bc4dH_rec m]
      push_cast
      field_simp [hne]

private lemma bc4d_conv (n : ℕ) :
    Finset.sum (Finset.range (n + 1)) (fun k => (bc4dA k : ℚ) * (bc4dH (n - k) : ℚ)) =
      (n : ℚ) * (bc4dH n : ℚ) := by
  match n with
  | 0 => simp [bc4dA_zero, bc4dH_zero]
  | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [bc4dA_zero, bc4dA_one, bc4dH_zero, bc4dH_one]
  | m + 2 =>
      have hsplit : Finset.sum (Finset.range (m + 3))
          (fun k => (bc4dA k : ℚ) * (bc4dH (m + 2 - k) : ℚ)) =
          (bc4dA 0 : ℚ) * (bc4dH (m + 2) : ℚ) +
          Finset.sum (Finset.Ico 1 (m + 2)) (fun k => (bc4dA k : ℚ) * (bc4dH (m + 2 - k) : ℚ)) +
          (bc4dA (m + 2) : ℚ) * (bc4dH 0 : ℚ) := by
        rw [Finset.sum_range_succ]
        have hIco : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (m + 2)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hIco, Finset.sum_insert (by simp)]
        simp
      rw [hsplit, bc4dA_zero, bc4dH_zero, bc4dA_rec m, bc4dH_rec m]
      push_cast
      ring

private lemma bc4d_satisfies :
    let h : PowerSeries ℚ := PowerSeries.mk fun n =>
      if n = 0 then 1
      else if n = 1 then 1
      else (4 * (n : ℚ)) / (4 * (n : ℚ) ^ 2 - 1) * (bc4dA n : ℚ)
    (bc4dA 0 : ℚ) = 0 ∧ (bc4dA 1 : ℚ) = 1 ∧
      PowerSeries.mk (fun n => (bc4dA n : ℚ)) * h =
        PowerSeries.X * PowerSeries.derivative (R := ℚ) h := by
  refine ⟨by simp [bc4dA_zero], by simp [bc4dA_one], ?_⟩
  ext n
  have hh : ∀ j : ℕ, (if j = 0 then (1 : ℚ) else if j = 1 then 1
      else (4 * (j : ℚ)) / (4 * (j : ℚ) ^ 2 - 1) * (bc4dA j : ℚ)) = (bc4dH j : ℚ) :=
    fun j => (bc4dH_eq_rat j).symm
  match n with
  | 0 =>
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_zero_X_mul]
      simp [bc4dA_zero]
  | m + 1 =>
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [PowerSeries.coeff_mk]
      simp_rw [hh]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (bc4dA i : ℚ) * (bc4dH j : ℚ))]
      rw [bc4d_conv (m + 1)]
      push_cast
      ring

private lemma bc4d_unique (a : ℕ → ℤ)
    (hsat :
      let h : PowerSeries ℚ := PowerSeries.mk fun n =>
        if n = 0 then 1
        else if n = 1 then 1
        else (4 * (n : ℚ)) / (4 * (n : ℚ) ^ 2 - 1) * (a n : ℚ)
      (a 0 : ℚ) = 0 ∧ (a 1 : ℚ) = 1 ∧
        PowerSeries.mk (fun n => (a n : ℚ)) * h =
          PowerSeries.X * PowerSeries.derivative (R := ℚ) h) :
    ∀ n : ℕ, a n = bc4dA n := by
  rcases hsat with ⟨ha0, ha1, heq⟩
  have h0 : a 0 = 0 := by exact_mod_cast ha0
  have h1 : a 1 = 1 := by exact_mod_cast ha1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [bc4dA_zero]; exact h0
    | 1 => rw [bc4dA_one]; exact h1
    | m + 2 =>
      have hcoeff := congrArg (PowerSeries.coeff (m + 2)) heq
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hcoeff
      simp only [PowerSeries.coeff_mk] at hcoeff
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (a i : ℚ) * (if j = 0 then 1 else if j = 1 then 1 else (4 * (j : ℚ)) / (4 * (j : ℚ) ^ 2 - 1) * (a j : ℚ)))] at hcoeff
      have hsplit : Finset.sum (Finset.range (m + 3))
          (fun k => (a k : ℚ) * (if m + 2 - k = 0 then 1 else if m + 2 - k = 1 then 1 else (4 * ((m + 2 - k : ℕ) : ℚ)) / (4 * ((m + 2 - k : ℕ) : ℚ) ^ 2 - 1) * (a (m + 2 - k) : ℚ))) =
          Finset.sum (Finset.Ico 1 (m + 2))
            (fun k => (a k : ℚ) * (if m + 2 - k = 0 then 1 else if m + 2 - k = 1 then 1 else (4 * ((m + 2 - k : ℕ) : ℚ)) / (4 * ((m + 2 - k : ℕ) : ℚ) ^ 2 - 1) * (a (m + 2 - k) : ℚ))) +
          (a (m + 2) : ℚ) := by
        rw [Finset.sum_range_succ]
        have hIco : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (m + 2)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hIco, Finset.sum_insert (by simp)]
        simp [h0]
      rw [hsplit] at hcoeff
      have hsum_eq : Finset.sum (Finset.Ico 1 (m + 2))
          (fun k => (a k : ℚ) * (if m + 2 - k = 0 then 1 else if m + 2 - k = 1 then 1 else (4 * ((m + 2 - k : ℕ) : ℚ)) / (4 * ((m + 2 - k : ℕ) : ℚ) ^ 2 - 1) * (a (m + 2 - k) : ℚ))) =
          Finset.sum (Finset.Ico 1 (m + 2)) (fun k => (bc4dA k : ℚ) * (bc4dH (m + 2 - k) : ℚ)) := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk2 : k < m + 2 := (Finset.mem_Ico.mp hk).2
        have hsub : m + 2 - k < m + 2 := by omega
        rw [ih k hk2, ih (m + 2 - k) hsub, ← bc4dH_eq_rat (m + 2 - k)]
      rw [hsum_eq] at hcoeff
      have hne0 : m + 1 + 1 ≠ 0 := by omega
      have hne1 : m + 1 + 1 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte] at hcoeff
      have h3 : (m + 1 + 1 : ℕ) = m + 2 := by omega
      rw [h3] at hcoeff
      have hne : (4 * ((m + 2 : ℕ) : ℚ) ^ 2 - 1) ≠ 0 := by
        have h2 : (2 : ℚ) ≤ ((m + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        nlinarith
      have hA_rat : (a (m + 2) : ℚ) = (bc4dA (m + 2) : ℚ) := by
        rw [bc4dA_rec m]
        have hcast : ((m + 1 : ℕ) : ℚ) + 1 = ((m + 2 : ℕ) : ℚ) := by push_cast; ring
        rw [hcast] at hcoeff
        field_simp [hne] at hcoeff
        push_cast at hcoeff ⊢
        nlinarith
      exact_mod_cast hA_rat

private def isPow3 (n : ℕ) : Prop := ∃ k : ℕ, n = 3 ^ k

private noncomputable def bMod3 (n : ℕ) : ZMod 3 :=
  @ite (ZMod 3) (isPow3 n) (Classical.propDecidable (isPow3 n)) 1 0

private lemma bMod3_zero : bMod3 0 = 0 := by
  have h : ¬ isPow3 0 := by
    rintro ⟨k, hk⟩
    have : 0 < 3 ^ k := pow_pos (by norm_num) k
    omega
  simp [bMod3, h]

private lemma bMod3_one : bMod3 1 = 1 := by
  have h : isPow3 1 := ⟨0, by norm_num⟩
  simp [bMod3, h]

private lemma bMod3_mul_three (n : ℕ) : bMod3 (3 * n) = bMod3 n := by
  have hiff : isPow3 (3 * n) ↔ isPow3 n := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
          refine ⟨k', ?_⟩
          rw [pow_succ'] at hk
          omega
    · rintro ⟨k, rfl⟩
      exact ⟨k + 1, by rw [pow_succ']⟩
  by_cases h : isPow3 n
  · have h3 : isPow3 (3 * n) := hiff.mpr h
    simp [bMod3, h, h3]
  · have h3 : ¬ isPow3 (3 * n) := fun hc => h (hiff.mp hc)
    simp [bMod3, h, h3]

private lemma bMod3_of_not_dvd {n : ℕ} (hn : 2 ≤ n) (hnd : n % 3 ≠ 0) : bMod3 n = 0 := by
  have h : ¬ isPow3 n := by
    rintro ⟨k, rfl⟩
    cases k with
    | zero => omega
    | succ k' =>
        rw [pow_succ'] at hnd
        omega
  simp [bMod3, h]

private noncomputable def g1Mod3 : ℕ → ZMod 3
  | 0 => 1
  | n + 1 => Finset.sum (Finset.univ : Finset (Fin (n + 1))) (fun k =>
      g1Mod3 k.val * bMod3 (n + 1 - k.val))

private lemma g1Mod3_succ (n : ℕ) :
    g1Mod3 (n + 1) = Finset.sum (Finset.range (n + 1)) (fun k => g1Mod3 k * bMod3 (n + 1 - k)) := by
  rw [g1Mod3, Fin.sum_univ_eq_sum_range (fun k => g1Mod3 k * bMod3 (n + 1 - k)) (n + 1)]

private noncomputable def g2Mod3 (n : ℕ) : ZMod 3 := -bMod3 (n + 1)

private noncomputable def hMod3 (n : ℕ) : ZMod 3 :=
  if n = 0 then 1
  else if n % 3 = 0 then 0
  else if n % 3 = 1 then g1Mod3 (n / 3)
  else g2Mod3 (n / 3)

private lemma zmod3_cube (x : ZMod 3) : x ^ 3 = x := by
  fin_cases x <;> rfl

private lemma poly_sum_cube {ι : Type*} (s : Finset ι) (F : ι → Polynomial (ZMod 3)) :
    (Finset.sum s F) ^ 3 = Finset.sum s (fun i => (F i) ^ 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

private lemma coeff_pow3_zmod3 (f : PowerSeries (ZMod 3)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 3) =
      if n % 3 = 0 then PowerSeries.coeff (n / 3) f else 0 := by
  have htrunc : PowerSeries.coeff n (f ^ 3) = ((f.trunc (n + 1)) ^ 3).coeff n := by
    have h1 : ∀ g : PowerSeries (ZMod 3), ∀ k ≤ n,
        PowerSeries.coeff k g = (g.trunc (n + 1)).coeff k := by
      intro g k hk
      rw [PowerSeries.coeff_trunc]
      simp [Nat.lt_succ_of_le hk]
    have hmul : ∀ g₁ g₂ : PowerSeries (ZMod 3), ∀ k ≤ n,
        PowerSeries.coeff k (g₁ * g₂) = ((g₁.trunc (n + 1)) * (g₂.trunc (n + 1))).coeff k := by
      intro g₁ g₂ k hk
      rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hp_eq : p.1 + p.2 = k := by simpa using hp
      have hp1 : p.1 ≤ n := by omega
      have hp2 : p.2 ≤ n := by omega
      rw [h1 g₁ p.1 hp1, h1 g₂ p.2 hp2]
    rw [pow_succ, pow_two, pow_succ, pow_two]
    rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hp_eq : p.1 + p.2 = n := by simpa using hp
    have hp1 : p.1 ≤ n := by omega
    have hp2 : p.2 ≤ n := by omega
    rw [hmul f f p.1 hp1, h1 f p.2 hp2]
  rw [htrunc]
  let P : Polynomial (ZMod 3) := f.trunc (n + 1)
  have hP : P = Finset.sum (Finset.range (n + 1)) (fun i =>
      Polynomial.C (PowerSeries.coeff i f) * Polynomial.X ^ i) := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [PowerSeries.coeff_trunc]
    by_cases hk : k < n + 1
    · simp only [hk, ↓reduceIte]
      symm
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        have hkb : k ≠ b := Ne.symm hbk
        simp [hkb]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · simp only [hk, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero ?_
      intro b hb
      have hbk : k ≠ b := by
        have := Finset.mem_range.mp hb
        omega
      simp [hbk]
  change (P ^ 3).coeff n = _
  rw [hP, poly_sum_cube, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((Polynomial.C (PowerSeries.coeff i f) * Polynomial.X ^ i) ^ 3).coeff n =
        if n = 3 * i then PowerSeries.coeff i f else 0 := by
    intro i _
    rw [mul_pow, ← map_pow, zmod3_cube, ← pow_mul, mul_comm i 3,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases h3 : n % 3 = 0
  · simp only [h3, ↓reduceIte]
    have hmem : n / 3 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n / 3)]
    · have hmul3 : n = 3 * (n / 3) := by omega
      rw [if_pos hmul3]
    · intro b _ hb
      have hne3 : n ≠ 3 * b := by omega
      rw [if_neg hne3]
    · intro hnot
      exact absurd hmem hnot
  · simp only [h3, ↓reduceIte]
    refine Finset.sum_eq_zero ?_
    intro b _
    have hne3 : n ≠ 3 * b := by omega
    rw [if_neg hne3]

private lemma bPs_cube :
    (PowerSeries.mk bMod3) ^ 3 = PowerSeries.mk bMod3 - PowerSeries.X := by
  ext n
  rw [coeff_pow3_zmod3, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  match n with
  | 0 => simp [bMod3_zero]
  | 1 => simp [bMod3_one]
  | m + 2 =>
      have hne1 : m + 2 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, sub_zero]
      by_cases h3 : (m + 2) % 3 = 0
      · simp only [h3, ↓reduceIte, PowerSeries.coeff_mk]
        have heq : 3 * ((m + 2) / 3) = m + 2 := by omega
        conv_rhs => rw [← heq]
        exact (bMod3_mul_three ((m + 2) / 3)).symm
      · simp only [h3, ↓reduceIte, PowerSeries.coeff_mk]
        exact (bMod3_of_not_dvd (by omega) h3).symm

private lemma g1_mul_one_sub_b :
    PowerSeries.mk g1Mod3 * (1 - PowerSeries.mk bMod3) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_one]
  match n with
  | 0 => simp [g1Mod3, bMod3_zero]
  | m + 1 =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      simp_rw [PowerSeries.coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g1Mod3 i * bMod3 j)]
      rw [Finset.sum_range_succ, Nat.sub_self, bMod3_zero, mul_zero, add_zero]
      rw [g1Mod3_succ, sub_self]

private lemma X_mul_g2 :
    PowerSeries.X * PowerSeries.mk g2Mod3 = -PowerSeries.mk bMod3 := by
  ext n
  match n with
  | 0 => simp [bMod3_zero]
  | m + 1 =>
      rw [PowerSeries.coeff_succ_X_mul, map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rfl

private lemma g1_add_b_mul_g2 :
    PowerSeries.mk g1Mod3 + PowerSeries.mk bMod3 * PowerSeries.mk g2Mod3 =
      (2 : ZMod 3) • PowerSeries.mk g2Mod3 := by
  let B := PowerSeries.mk bMod3
  let G1 := PowerSeries.mk g1Mod3
  let G2 := PowerSeries.mk g2Mod3
  have hX : PowerSeries.X = B * (1 - B) * (1 + B) := by
    have hc := bPs_cube
    have h1 : PowerSeries.X = B - B ^ 3 := by
      calc PowerSeries.X = B - (B - PowerSeries.X) := by ring
      _ = B - B ^ 3 := by rw [← hc]
    rw [h1]
    ring
  have hXg1 : PowerSeries.X * G1 = PowerSeries.X * (-(1 + B) * G2) := by
    calc PowerSeries.X * G1
        = B * (1 - B) * (1 + B) * G1 := by rw [hX]
      _ = B * (1 + B) * (G1 * (1 - B)) := by ring
      _ = B * (1 + B) * 1 := by rw [g1_mul_one_sub_b]
      _ = -(-B) * (1 + B) := by ring
      _ = -(PowerSeries.X * G2) * (1 + B) := by rw [← X_mul_g2]
      _ = PowerSeries.X * (-(1 + B) * G2) := by ring
  have hg1_eq : G1 = -(1 + B) * G2 := by
    ext n
    have h := congrArg (PowerSeries.coeff (n + 1)) hXg1
    rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at h
  change G1 + B * G2 = (2 : ZMod 3) • G2
  rw [hg1_eq]
  have hring : -(1 + B) * G2 + B * G2 = (-1 : ZMod 3) • G2 := by
    simp only [neg_smul, one_smul]
    ring
  rw [hring]
  have h2neg : (-1 : ZMod 3) = (2 : ZMod 3) := by decide
  rw [h2neg]

private lemma sum_b_h_split (n : ℕ) (hn : 1 ≤ n) :
    Finset.sum (Finset.range (n + 1)) (fun k => bMod3 k * hMod3 (n - k)) =
      hMod3 (n - 1) +
      Finset.sum (Finset.range (n / 3 + 1)) (fun j => bMod3 j * hMod3 (n - 3 * j)) := by
  have h0 : Finset.sum (Finset.range (n + 1)) (fun k => bMod3 k * hMod3 (n - k)) =
      bMod3 1 * hMod3 (n - 1) +
      Finset.sum ((Finset.range (n + 1)).filter (fun k => k % 3 = 0))
        (fun k => bMod3 k * hMod3 (n - k)) := by
    have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h1mem]
    congr 1
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_erase.mpr ⟨by omega, hk.1⟩
    · intro k hk hnot
      rw [Finset.mem_erase] at hk
      rw [Finset.mem_filter] at hnot
      have hnd : k % 3 ≠ 0 := fun h3 => hnot ⟨hk.2, h3⟩
      have hk2 : 2 ≤ k := by omega
      rw [bMod3_of_not_dvd hk2 hnd, zero_mul]
  rw [h0, bMod3_one, one_mul]
  congr 1
  refine Finset.sum_bij (fun k _ => k / 3) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨3 * j, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hk3 : 3 * (k / 3) = k := by omega
    conv_lhs => rw [← hk3]
    rw [bMod3_mul_three]

private lemma b_h_conv_mod3 (n : ℕ) (hn : 2 ≤ n) :
    Finset.sum (Finset.range (n + 1)) (fun k => bMod3 k * hMod3 (n - k)) =
      (n : ZMod 3) * hMod3 n := by
  rw [sum_b_h_split n (by omega)]
  have hmod := Nat.div_add_mod n 3
  set q := n / 3
  set r := n % 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · have hq1 : 1 ≤ q := by omega
    have hn_eq : n = 3 * q := by omega
    have h1 : hMod3 (n - 1) = g2Mod3 (q - 1) := by
      have hne0 : n - 1 ≠ 0 := by omega
      have hnm3 : (n - 1) % 3 = 2 := by omega
      have hndiv : (n - 1) / 3 = q - 1 := by omega
      simp [hMod3, hne0, hnm3, hndiv]
    have h2 : Finset.sum (Finset.range (q + 1)) (fun j => bMod3 j * hMod3 (n - 3 * j)) =
        bMod3 q := by
      rw [Finset.sum_eq_single q]
      · have : n - 3 * q = 0 := by omega
        rw [this]
        simp [hMod3]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hsub0 : n - 3 * j ≠ 0 := by omega
        have hsub3 : (n - 3 * j) % 3 = 0 := by omega
        simp [hMod3, hsub0, hsub3]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hnot
    have h3 : (n : ZMod 3) = 0 := by
      rw [hn_eq]
      push_cast
      have : (3 : ZMod 3) = 0 := rfl
      rw [this, zero_mul]
    rw [h1, h2, h3, zero_mul]
    simp only [g2Mod3]
    have : q - 1 + 1 = q := by omega
    rw [this, neg_add_cancel]
  · have hq1 : 1 ≤ q := by omega
    have hn_eq : n = 3 * q + 1 := by omega
    have h1 : hMod3 (n - 1) = 0 := by
      have hne0 : n - 1 ≠ 0 := by omega
      have hnm3 : (n - 1) % 3 = 0 := by omega
      simp [hMod3, hne0, hnm3]
    have h2 : Finset.sum (Finset.range (q + 1)) (fun j => bMod3 j * hMod3 (n - 3 * j)) =
        Finset.sum (Finset.range (q + 1)) (fun j => bMod3 j * g1Mod3 (q - j)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_range] at hj
      have hne0 : n - 3 * j ≠ 0 := by omega
      have hmod1 : (n - 3 * j) % 3 = 1 := by omega
      have hdiv : (n - 3 * j) / 3 = q - j := by omega
      simp [hMod3, hne0, hmod1, hdiv]
    have h3 : Finset.sum (Finset.range (q + 1)) (fun j => bMod3 j * g1Mod3 (q - j)) =
        g1Mod3 q := by
      have hc := congrArg (PowerSeries.coeff q) g1_mul_one_sub_b
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
          PowerSeries.coeff_one] at hc
      have hqne0 : q ≠ 0 := by omega
      simp only [hqne0, ↓reduceIte] at hc
      simp_rw [PowerSeries.coeff_mk] at hc
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g1Mod3 i * bMod3 j)] at hc
      have hcomm : Finset.sum (Finset.range (q + 1)) (fun j => bMod3 j * g1Mod3 (q - j)) =
          Finset.sum (Finset.range (q + 1)) (fun i => g1Mod3 i * bMod3 (q - i)) := by
        refine Finset.sum_bij (fun j _ => q - j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj ⊢
          omega
        · intro a ha b hb hab
          rw [Finset.mem_range] at ha hb
          omega
        · intro i hi
          rw [Finset.mem_range] at hi
          exact ⟨q - i, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_range] at hj
          have : q - (q - j) = j := by omega
          rw [this, mul_comm]
      rw [hcomm]
      exact (sub_eq_zero.mp hc).symm
    have h4 : (n : ZMod 3) = 1 := by
      rw [hn_eq]
      push_cast
      have : (3 : ZMod 3) = 0 := rfl
      rw [this, zero_mul, zero_add]
    have h5 : hMod3 n = g1Mod3 q := by
      have hne0 : n ≠ 0 := by omega
      have hmod1 : n % 3 = 1 := hr1
      simp [hMod3, hne0, hmod1, q]
    rw [h1, zero_add, h2, h3, h4, one_mul, h5]
  · have hn_eq : n = 3 * q + 2 := by omega
    have h1 : hMod3 (n - 1) = g1Mod3 q := by
      have hne0 : n - 1 ≠ 0 := by omega
      have hnm3 : (n - 1) % 3 = 1 := by omega
      have hndiv : (n - 1) / 3 = q := by omega
      simp [hMod3, hne0, hnm3, hndiv]
    have h2 : Finset.sum (Finset.range (q + 1)) (fun j => bMod3 j * hMod3 (n - 3 * j)) =
        Finset.sum (Finset.range (q + 1)) (fun j => bMod3 j * g2Mod3 (q - j)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_range] at hj
      have hne0 : n - 3 * j ≠ 0 := by omega
      have hmod2 : (n - 3 * j) % 3 = 2 := by omega
      have hdiv : (n - 3 * j) / 3 = q - j := by omega
      simp [hMod3, hne0, hmod2, hdiv]
    have h3 : g1Mod3 q + Finset.sum (Finset.range (q + 1)) (fun j => bMod3 j * g2Mod3 (q - j)) =
        (2 : ZMod 3) * g2Mod3 q := by
      have hc := congrArg (PowerSeries.coeff q) g1_add_b_mul_g2
      rw [map_add, map_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
          PowerSeries.coeff_mk, smul_eq_mul] at hc
      simp_rw [PowerSeries.coeff_mk] at hc
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => bMod3 i * g2Mod3 j)] at hc
      exact hc
    have h4 : (n : ZMod 3) = 2 := by
      rw [hn_eq]
      push_cast
      have : (3 : ZMod 3) = 0 := rfl
      rw [this, zero_mul, zero_add]
    have h5 : hMod3 n = g2Mod3 q := by
      have hne0 : n ≠ 0 := by omega
      have hmod2 : n % 3 = 2 := hr2
      simp [hMod3, hne0, hmod2, q]
    rw [h1, h2, h3, h4, h5]

private lemma bc4d_mod3 (n : ℕ) :
    (bc4dA n : ZMod 3) = bMod3 n ∧ (bc4dH n : ZMod 3) = hMod3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [bc4dA_zero, bc4dH_zero, bMod3_zero, hMod3]
    | 1 => simp [bc4dA_one, bc4dH_one, bMod3_one, hMod3, g1Mod3]
    | m + 2 =>
      have hconv := b_h_conv_mod3 (m + 2) (by omega)
      have hsplit : Finset.sum (Finset.range (m + 3)) (fun k => bMod3 k * hMod3 (m + 2 - k)) =
          Finset.sum (Finset.Ico 1 (m + 2)) (fun k => bMod3 k * hMod3 (m + 2 - k)) +
          bMod3 (m + 2) := by
        rw [Finset.sum_range_succ]
        have hIco : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (m + 2)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hIco, Finset.sum_insert (by simp)]
        simp [bMod3_zero, hMod3]
      rw [hsplit] at hconv
      have hs_eq : ((Finset.sum (Finset.Ico 1 (m + 2)) (fun k => bc4dA k * bc4dH (m + 2 - k)) : ℤ) : ZMod 3) =
          ((m + 2 : ℕ) : ZMod 3) * hMod3 (m + 2) - bMod3 (m + 2) := by
        rw [Int.cast_sum]
        have hcongr : Finset.sum (Finset.Ico 1 (m + 2))
            (fun k => ((bc4dA k * bc4dH (m + 2 - k) : ℤ) : ZMod 3)) =
            Finset.sum (Finset.Ico 1 (m + 2)) (fun k => bMod3 k * hMod3 (m + 2 - k)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk2 : k < m + 2 := (Finset.mem_Ico.mp hk).2
          have hsub : m + 2 - k < m + 2 := by omega
          rw [Int.cast_mul, (ih k hk2).1, (ih (m + 2 - k) hsub).2]
        rw [hcongr]
        exact eq_sub_of_add_eq hconv
      have hA_mod : (bc4dA (m + 2) : ZMod 3) =
          (4 * ((m + 2 : ℕ) : ZMod 3) ^ 2 - 1) *
            (((m + 2 : ℕ) : ZMod 3) * hMod3 (m + 2) - bMod3 (m + 2)) := by
        rw [bc4dA_rec m, Int.cast_mul, hs_eq]
        push_cast
        rfl
      have hH_mod : (bc4dH (m + 2) : ZMod 3) =
          (4 * ((m + 2 : ℕ) : ZMod 3)) *
            (((m + 2 : ℕ) : ZMod 3) * hMod3 (m + 2) - bMod3 (m + 2)) := by
        rw [bc4dH_rec m, Int.cast_mul, hs_eq]
        push_cast
        rfl
      have h4 : (4 : ZMod 3) = 1 := by decide
      rw [h4, one_mul] at hA_mod hH_mod
      by_cases h3 : (m + 2) % 3 = 0
      · have hn0 : ((m + 2 : ℕ) : ZMod 3) = 0 := by
          have : ∃ q, m + 2 = 3 * q := ⟨(m + 2) / 3, by omega⟩
          rcases this with ⟨q, hq⟩
          rw [hq]
          push_cast
          have : (3 : ZMod 3) = 0 := rfl
          rw [this, zero_mul]
        have hh0 : hMod3 (m + 2) = 0 := by
          simp [hMod3, h3]
        rw [hn0] at hA_mod hH_mod
        refine ⟨?_, ?_⟩
        · rw [hA_mod]
          ring
        · rw [hH_mod, hh0]
          ring
      · have hb0 : bMod3 (m + 2) = 0 := bMod3_of_not_dvd (by omega) h3
        have hn_sq : ((m + 2 : ℕ) : ZMod 3) ^ 2 = 1 := by
          have hmod : (m + 2) % 3 = 1 ∨ (m + 2) % 3 = 2 := by omega
          have hdiv := Nat.div_add_mod (m + 2) 3
          rcases hmod with h1 | h2
          · have : ((m + 2 : ℕ) : ZMod 3) = 1 := by
              rw [← hdiv, h1]
              push_cast
              have : (3 : ZMod 3) = 0 := rfl
              rw [this, zero_mul, zero_add]
            rw [this]; norm_num
          · have : ((m + 2 : ℕ) : ZMod 3) = 2 := by
              rw [← hdiv, h2]
              push_cast
              have : (3 : ZMod 3) = 0 := rfl
              rw [this, zero_mul, zero_add]
            rw [this]; decide
        rw [hb0, sub_zero] at hA_mod hH_mod
        refine ⟨?_, ?_⟩
        · rw [hA_mod, hn_sq, sub_self, zero_mul, hb0]
        · rw [hH_mod]
          calc ((m + 2 : ℕ) : ZMod 3) * (((m + 2 : ℕ) : ZMod 3) * hMod3 (m + 2))
              = ((m + 2 : ℕ) : ZMod 3) ^ 2 * hMod3 (m + 2) := by ring
            _ = 1 * hMod3 (m + 2) := by rw [hn_sq]
            _ = hMod3 (m + 2) := one_mul _

private lemma int_emod_three_of_zmod (x : ℤ) (r : ℕ) (hr : r < 3)
    (h : (x : ZMod 3) = (r : ZMod 3)) : x % 3 = (r : ℤ) := by
  have h1 : ((x % 3 : ℤ) : ZMod 3) = (r : ZMod 3) := by
    rw [← h]
    have hdiv : 3 * (x / 3) + x % 3 = x := Int.mul_ediv_add_emod x 3
    have := congrArg (Int.cast (R := ZMod 3)) hdiv
    push_cast at this
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, zero_mul, zero_add] at this
    exact this
  have hlt : x % 3 < 3 := Int.emod_lt_of_pos x (by norm_num)
  have hge : 0 ≤ x % 3 := Int.emod_nonneg x (by norm_num)
  interval_cases hval : (x % 3) <;> interval_cases r <;> simp_all
  all_goals exact absurd h1 (by decide)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨bc4dA, bc4d_satisfies⟩, ?_⟩
  intro a hsat n hn
  have ha : a n = bc4dA n := bc4d_unique a hsat n
  have hmod : (a n : ZMod 3) = bMod3 n := by
    rw [ha]
    exact (bc4d_mod3 n).1
  by_cases hp : ∃ k : ℕ, n = 3 ^ k
  · have hb : bMod3 n = 1 := by simp [bMod3, isPow3, hp]
    rw [hb] at hmod
    have hem : a n % 3 = 1 := int_emod_three_of_zmod (a n) 1 (by norm_num) (by simpa using hmod)
    exact ⟨⟨fun _ => hp, fun _ => hem⟩, fun hnp => absurd hp hnp⟩
  · have hb : bMod3 n = 0 := by simp [bMod3, isPow3, hp]
    rw [hb] at hmod
    have hem : a n % 3 = 0 := int_emod_three_of_zmod (a n) 0 (by norm_num) (by simpa using hmod)
    exact ⟨⟨fun h1 => by omega, fun h => absurd h hp⟩, fun _ => hem⟩
