import Mathlib

/-- Row-major precedence for the specified colours whenever they occur. -/
def HardinA233261Target.normal {n : ℕ} (A : Fin 6 × Fin n → Fin 6) : Prop :=
  ∀ p,
    ((A p = 2 ∨ A p = 3 ∨ A p = 4) →
      ∃ q, q.1.val * n + q.2.val < p.1.val * n + p.2.val ∧ A q = 1) ∧
    (A p = 3 →
      ∃ q, q.1.val * n + q.2.val < p.1.val * n + p.2.val ∧ A q = 2)

/-- The top-left entry is zero and horizontal and antidiagonal neighbours
    have distinct values with sum different from five. -/
def HardinA233261Target.Legal {n : ℕ} (A : Fin 6 × Fin n → Fin 6) : Prop :=
  (∃ j : Fin n, j.val = 0 ∧ A (0, j) = 0) ∧
    (∀ (j : Fin n) (h : j.val + 1 < n) (r s : Fin 6),
      (r = s ∨ r.val = s.val + 1) →
      A (r, j) ≠ A (s, ⟨j.val + 1, h⟩) ∧
        (A (r, j)).val + (A (s, ⟨j.val + 1, h⟩)).val ≠ 5) ∧ HardinA233261Target.normal A

private instance {n : ℕ} (A : Fin 6 × Fin n → Fin 6) :
    Decidable (HardinA233261Target.normal A) := inferInstanceAs (Decidable (∀ _, _ ∧ _))

private instance {n : ℕ} (A : Fin 6 × Fin n → Fin 6) :
    Decidable (HardinA233261Target.Legal A) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The number of individual arrays satisfying the rules. -/
def HardinA233261Target.a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin 6 × Fin n → Fin 6 => HardinA233261Target.Legal A)).card

/-- The empirical recurrence in OEIS A233261 at every integer width above sixteen. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℤ, 16 < n →
    (HardinA233261Target.a n.toNat : ℤ) =
      1984 * (HardinA233261Target.a (n - 1).toNat : ℤ) -
      1282048 * (HardinA233261Target.a (n - 2).toNat : ℤ) +
      346292224 * (HardinA233261Target.a (n - 3).toNat : ℤ) -
      27028094976 * (HardinA233261Target.a (n - 4).toNat : ℤ) -
      6584184864768 * (HardinA233261Target.a (n - 5).toNat : ℤ) +
      1907721393668096 * (HardinA233261Target.a (n - 6).toNat : ℤ) -
      214149680718675968 * (HardinA233261Target.a (n - 7).toNat : ℤ) +
      12624715655426342912 * (HardinA233261Target.a (n - 8).toNat : ℤ) -
      384499321786383466496 * (HardinA233261Target.a (n - 9).toNat : ℤ) +
      4759259971017064316928 * (HardinA233261Target.a (n - 10).toNat : ℤ)
