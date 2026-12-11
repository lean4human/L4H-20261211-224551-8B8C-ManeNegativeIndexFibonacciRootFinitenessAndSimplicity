import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let history : ℕ → ℕ → Polynomial ℂ :=
      Nat.rec (motive := fun _ => ℕ → Polynomial ℂ)
        (fun _ => 0)
        (fun m earlier i =>
          if i = m then
            if m = 0 then 1
            else if m < k then 0
            else
              earlier (m - k) -
                Finset.sum (Finset.range (k - 1)) (fun j =>
                  Polynomial.X ^ (j + 1) * earlier (m - (j + 1)))
          else earlier i)
    let polynomial : ℤ → Polynomial ℂ := fun n =>
      let m := (1 - n).toNat
      history (m + 1) m
    Set.Finite {n : ℤ | n < 0 ∧ polynomial n ≠ 0 ∧
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ k + 1 ∧
        ∃ z : ℂ, z ^ k = -(j : ℂ) ∧ (polynomial n).eval z = 0} ∧
    (∀ (n : ℤ) (j : ℕ) (z : ℂ),
      n < 0 → polynomial n ≠ 0 → 2 ≤ j → j ≤ k + 1 →
      z ^ k = -(j : ℂ) → (polynomial n).eval z = 0 →
      (polynomial n).derivative.eval z ≠ 0)
