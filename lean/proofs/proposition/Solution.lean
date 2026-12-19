import Target

/-!
Disproof at order two. The frozen memo table is copied below with the order fixed
to two, so `ManeOrderTwo.poly n` is the target's polynomial with index `n`.
For order two the backward sequence `A m = F (1 - m)` satisfies
`A (m + 2) = A m - X * A (m + 1)`. At `z = I * sqrt 2` (so `z ^ 2 = -2`) its values
repeat with period eight and vanish at every `m = 4 t + 1`. Hence every index
`n = -(4 t + 4)` has the root `z` with parameter `j = 2`, and these polynomials are
nonzero because their values at `1` are signed Fibonacci numbers. The index set is
therefore infinite, which refutes the finiteness clause.
-/

/-- The target's memo table with the order fixed to two. -/
noncomputable def ManeOrderTwo.history : ℕ → ℕ → Polynomial ℂ :=
  Nat.rec (motive := fun _ => ℕ → Polynomial ℂ)
    (fun _ => 0)
    (fun m earlier i =>
      if i = m then
        if m = 0 then 1
        else if m < 2 then 0
        else
          earlier (m - 2) -
            Finset.sum (Finset.range (2 - 1)) (fun j =>
              Polynomial.X ^ (j + 1) * earlier (m - (j + 1)))
      else earlier i)

/-- The target's polynomial with index `n`, for order two. -/
noncomputable def ManeOrderTwo.poly (n : ℤ) : Polynomial ℂ :=
  let m := (1 - n).toNat
  ManeOrderTwo.history (m + 1) m

/-- The stored entry `A m = F (1 - m)`. -/
noncomputable def ManeOrderTwo.A (m : ℕ) : Polynomial ℂ :=
  ManeOrderTwo.history (m + 1) m

theorem ManeOrderTwo.history_succ (m i : ℕ) :
    ManeOrderTwo.history (m + 1) i =
      if i = m then
        (if m = 0 then 1
        else if m < 2 then 0
        else
          ManeOrderTwo.history m (m - 2) -
            Finset.sum (Finset.range (2 - 1)) (fun j =>
              Polynomial.X ^ (j + 1) * ManeOrderTwo.history m (m - (j + 1))))
      else ManeOrderTwo.history m i := rfl

/-- Earlier entries of the table are never overwritten. -/
theorem ManeOrderTwo.history_lt : ∀ M i : ℕ, i < M →
    ManeOrderTwo.history M i = ManeOrderTwo.A i := by
  intro M
  induction M with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ M ih =>
    intro i hi
    by_cases him : i = M
    · subst him; rfl
    · rw [ManeOrderTwo.history_succ, ite_eq_right him]
      exact ih i (by omega)

theorem ManeOrderTwo.A_zero : ManeOrderTwo.A 0 = 1 := by
  rw [ManeOrderTwo.A, ManeOrderTwo.history_succ]
  simp

theorem ManeOrderTwo.A_one : ManeOrderTwo.A 1 = 0 := by
  rw [ManeOrderTwo.A, ManeOrderTwo.history_succ]
  simp

theorem ManeOrderTwo.A_rec (m : ℕ) :
    ManeOrderTwo.A (m + 2) = ManeOrderTwo.A m - Polynomial.X * ManeOrderTwo.A (m + 1) := by
  rw [ManeOrderTwo.A, ManeOrderTwo.history_succ, ite_eq_left rfl, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, zero_add, pow_one,
    show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    ManeOrderTwo.history_lt (m + 2) m (by omega),
    ManeOrderTwo.history_lt (m + 2) (m + 1) (by omega)]

theorem ManeOrderTwo.eval_rec (x : ℂ) (m : ℕ) :
    (ManeOrderTwo.A (m + 2)).eval x =
      (ManeOrderTwo.A m).eval x - x * (ManeOrderTwo.A (m + 1)).eval x := by
  rw [ManeOrderTwo.A_rec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

/-- The root `z = I * sqrt 2`, with `z ^ 2 = -2`. -/
noncomputable def ManeOrderTwo.z : ℂ := Complex.I * (Real.sqrt 2 : ℂ)

theorem ManeOrderTwo.z_sq : ManeOrderTwo.z ^ 2 = -2 := by
  rw [ManeOrderTwo.z, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  push_cast
  ring

/-- At `z` the entries `4 t + 1` vanish and the entries `4 t + 2` are `(-1) ^ t`. -/
theorem ManeOrderTwo.eval_z (t : ℕ) :
    (ManeOrderTwo.A (4 * t + 1)).eval ManeOrderTwo.z = 0 ∧
      (ManeOrderTwo.A (4 * t + 2)).eval ManeOrderTwo.z = (-1) ^ t := by
  induction t with
  | zero =>
    refine ⟨by simp [ManeOrderTwo.A_one], ?_⟩
    have e := ManeOrderTwo.eval_rec ManeOrderTwo.z 0
    simp only [ManeOrderTwo.A_zero, ManeOrderTwo.A_one, zero_add, Polynomial.eval_one,
      Polynomial.eval_zero, mul_zero, sub_zero] at e
    simpa using e
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have e3 : (ManeOrderTwo.A (4 * t + 3)).eval ManeOrderTwo.z =
        (ManeOrderTwo.A (4 * t + 1)).eval ManeOrderTwo.z -
          ManeOrderTwo.z * (ManeOrderTwo.A (4 * t + 2)).eval ManeOrderTwo.z :=
      ManeOrderTwo.eval_rec ManeOrderTwo.z (4 * t + 1)
    have e4 : (ManeOrderTwo.A (4 * t + 4)).eval ManeOrderTwo.z =
        (ManeOrderTwo.A (4 * t + 2)).eval ManeOrderTwo.z -
          ManeOrderTwo.z * (ManeOrderTwo.A (4 * t + 3)).eval ManeOrderTwo.z :=
      ManeOrderTwo.eval_rec ManeOrderTwo.z (4 * t + 2)
    have e5 : (ManeOrderTwo.A (4 * t + 5)).eval ManeOrderTwo.z =
        (ManeOrderTwo.A (4 * t + 3)).eval ManeOrderTwo.z -
          ManeOrderTwo.z * (ManeOrderTwo.A (4 * t + 4)).eval ManeOrderTwo.z :=
      ManeOrderTwo.eval_rec ManeOrderTwo.z (4 * t + 3)
    have e6 : (ManeOrderTwo.A (4 * t + 6)).eval ManeOrderTwo.z =
        (ManeOrderTwo.A (4 * t + 4)).eval ManeOrderTwo.z -
          ManeOrderTwo.z * (ManeOrderTwo.A (4 * t + 5)).eval ManeOrderTwo.z :=
      ManeOrderTwo.eval_rec ManeOrderTwo.z (4 * t + 4)
    have h5 : (ManeOrderTwo.A (4 * t + 5)).eval ManeOrderTwo.z = 0 := by
      rw [e5, e4, e3, h1, h2]
      linear_combination (-(-1 : ℂ) ^ t * ManeOrderTwo.z) * ManeOrderTwo.z_sq
    rw [show 4 * (t + 1) + 1 = 4 * t + 5 by ring, show 4 * (t + 1) + 2 = 4 * t + 6 by ring]
    refine ⟨h5, ?_⟩
    rw [e6, h5, e4, e3, h1, h2, pow_succ]
    linear_combination ((-1 : ℂ) ^ t) * ManeOrderTwo.z_sq

/-- At `1` the entries are signed Fibonacci numbers. -/
theorem ManeOrderTwo.eval_one (m : ℕ) :
    (ManeOrderTwo.A (m + 1)).eval 1 = (-1) ^ (m + 1) * (Nat.fib m : ℂ) ∧
      (ManeOrderTwo.A (m + 2)).eval 1 = (-1) ^ (m + 2) * (Nat.fib (m + 1) : ℂ) := by
  induction m with
  | zero =>
    refine ⟨by simp [ManeOrderTwo.A_one], ?_⟩
    rw [ManeOrderTwo.eval_rec]
    simp [ManeOrderTwo.A_zero, ManeOrderTwo.A_one]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have h2' : (ManeOrderTwo.A (m + 1 + 1)).eval 1 =
        (-1) ^ (m + 2) * (Nat.fib (m + 1) : ℂ) := h2
    rw [ManeOrderTwo.eval_rec, h1, h2', show m + 1 + 1 = m + 2 from rfl, Nat.fib_add_two]
    push_cast
    ring

theorem ManeOrderTwo.A_ne_zero (t : ℕ) : ManeOrderTwo.A (4 * t + 5) ≠ 0 := by
  intro h0
  have h := (ManeOrderTwo.eval_one (4 * t + 4)).1
  have h' : (ManeOrderTwo.A (4 * t + 5)).eval 1 =
      (-1) ^ (4 * t + 4 + 1) * (Nat.fib (4 * t + 4) : ℂ) := h
  rw [h0, Polynomial.eval_zero] at h'
  have hf : (Nat.fib (4 * t + 4) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.fib_pos.mpr (by omega)))
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hf h'.symm

theorem ManeOrderTwo.poly_index (t : ℕ) :
    ManeOrderTwo.poly (-(4 * (t : ℤ) + 4)) = ManeOrderTwo.A (4 * t + 5) := by
  have hm : (1 - -(4 * (t : ℤ) + 4)).toNat = 4 * t + 5 := by omega
  simp only [ManeOrderTwo.poly, hm]
  rfl

/-- For order two the index set of the finiteness clause is infinite. -/
theorem ManeOrderTwo.infinite :
    ¬ Set.Finite {n : ℤ | n < 0 ∧ ManeOrderTwo.poly n ≠ 0 ∧
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ 2 + 1 ∧
        ∃ z : ℂ, z ^ 2 = -(j : ℂ) ∧ (ManeOrderTwo.poly n).eval z = 0} := by
  have mem : ∀ t : ℕ, (fun s : ℕ => -(4 * (s : ℤ) + 4)) t ∈
      {n : ℤ | n < 0 ∧ ManeOrderTwo.poly n ≠ 0 ∧
        ∃ j : ℕ, 2 ≤ j ∧ j ≤ 2 + 1 ∧
          ∃ z : ℂ, z ^ 2 = -(j : ℂ) ∧ (ManeOrderTwo.poly n).eval z = 0} := by
    intro t
    simp only [Set.mem_ofPred_eq, ManeOrderTwo.poly_index]
    refine ⟨by omega, ManeOrderTwo.A_ne_zero t, 2, le_rfl, by norm_num, ManeOrderTwo.z,
      ?_, ?_⟩
    · rw [ManeOrderTwo.z_sq]
      norm_num
    · exact (ManeOrderTwo.eval_z (t + 1)).1
  have inj : Function.Injective (fun s : ℕ => -(4 * (s : ℤ) + 4)) := by
    intro a b hab
    simp only at hab
    omega
  exact Set.infinite_of_injective_forall_mem inj mem

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact ManeOrderTwo.infinite (h 2 le_rfl).1
