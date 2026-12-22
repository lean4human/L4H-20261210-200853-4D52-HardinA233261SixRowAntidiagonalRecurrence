import HardinA233261Split.Steps22
import Batteries.Tactic.OpenPrivate

/-! Hardin's A233261 recurrence with the split transfer certificate.

This restates `result` of the trureturing module `HardinA233261Literal`
(5f1bb01d) for its count `a`. The proof is the trureturing proof from
`next_eq` to `result`, except for its kernel decisions. `row_certificate` is
collected from the 81 decisions of `HardinA233261Split.Rows0` to `Rows2`, the
sums inside `sparse_steps` from the 243 decisions of
`HardinA233261Split.Steps00` to `Steps22`, and the table identity inside
`power_polynomial` from four decisions `poly_0` to `poly_3`, instead of
thirteen large kernel decisions. Definitions, `count_transfer`, `table_zero` and
`counting_bridge` are used from the trureturing module unchanged. -/

open scoped BigOperators
open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal
open private Col compatible allCols successors next T weights W table cls coefficients count_transfer
  table_zero from D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal

namespace HardinA233261Split

theorem row_certificate : ∀ a : Col,
    allCols.filter (fun b => decide (compatible a b)) = successors a := by
  rintro ⟨p, q, r, s, tail⟩
  fin_cases p
  exacts [rows_0 q r s tail, rows_1 q r s tail, rows_2 q r s tail]

private theorem checked : ∀ a : Col, (List.finRange 16).all (fun k =>
    W k.succ a == ((successors a).map (W k.castSucc)).sum) = true := by
  rintro ⟨p, q, r, s, t, tail⟩
  fin_cases p <;> fin_cases q
  exacts [steps_0_0 r s t tail, steps_0_1 r s t tail, steps_0_2 r s t tail,
    steps_1_0 r s t tail, steps_1_1 r s t tail, steps_1_2 r s t tail,
    steps_2_0 r s t tail, steps_2_1 r s t tail, steps_2_2 r s t tail]

private theorem next_eq (a : Col) :
    next a = Finset.univ.filter (compatible a) := by
  have hu : allCols.toFinset = (Finset.univ : Finset Col) := by
    ext b
    rcases b with ⟨b, c, d, e, f, g⟩
    simp [allCols]
  rw [next, ← row_certificate, List.toFinset_filter, hu]
  simp only [decide_eq_true_eq]
private theorem sparse_mulVec (v : Col → ℤ) (a : Col) :
    T.mulVec v a = ∑ b ∈ next a, v b := by
  simp only [T, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [next_eq, Finset.sum_filter]
private theorem sparse_steps : ∀ k : Fin 16, ∀ a : Col,
    W k.succ a = ∑ b ∈ next a, W k.castSucc b := by
  intro k a
  have h := List.nodup_finRange 3
  have hcols : allCols.Nodup := h.product (h.product (h.product (h.product (h.product h))))
  have hs : (successors a).Nodup := row_certificate a ▸ hcols.filter _
  rw [next, List.sum_toFinset _ hs]
  exact beq_iff_eq.mp (List.all_eq_true.mp (checked a) k (List.mem_finRange k))
private theorem table_steps (k : Fin 16) : W k.succ = T.mulVec (W k.castSucc) := by
  funext a
  rw [sparse_mulVec]
  exact sparse_steps k a
private theorem powers_table : ∀ k : Fin 17,
    (T^k.val).mulVec (1 : Col → ℤ) = W k :=
  TransferMatrix.tabulatedPowers T 16 W table_zero table_steps
private theorem poly_0 : ∀ i : Fin 122, i.val < 31 →
    table 16 i = ∑ j : Fin 10, coefficients j * table ⟨6+j.val, by omega⟩ i := by
  decide +kernel
private theorem poly_1 : ∀ i : Fin 122, 31 ≤ i.val → i.val < 61 →
    table 16 i = ∑ j : Fin 10, coefficients j * table ⟨6+j.val, by omega⟩ i := by
  decide +kernel
private theorem poly_2 : ∀ i : Fin 122, 61 ≤ i.val → i.val < 91 →
    table 16 i = ∑ j : Fin 10, coefficients j * table ⟨6+j.val, by omega⟩ i := by
  decide +kernel
private theorem poly_3 : ∀ i : Fin 122, 91 ≤ i.val →
    table 16 i = ∑ j : Fin 10, coefficients j * table ⟨6+j.val, by omega⟩ i := by
  decide +kernel
private theorem power_polynomial : (T^(6+10)).mulVec (1 : Col → ℤ) =
    ∑ j : Fin 10, coefficients j • (T^(6+j.val)).mulVec (1 : Col → ℤ) := by
  rw [show 6+10 = (16 : Fin 17).val from rfl, powers_table]
  have hh (j : Fin 10) : (T^(6+j.val)).mulVec (1 : Col → ℤ) =
      W ⟨6+j.val, by omega⟩ := powers_table ⟨6+j.val, by omega⟩
  simp_rw [hh]
  have h : ∀ i : Fin 122, table 16 i =
      ∑ j : Fin 10, coefficients j * table ⟨6+j.val, by omega⟩ i := by
    intro i
    by_cases h0 : i.val < 31
    · exact poly_0 i h0
    by_cases h1 : i.val < 61
    · exact poly_1 i (by omega) h1
    by_cases h2 : i.val < 91
    · exact poly_2 i (by omega) h2
    exact poly_3 i (by omega)
  funext a
  exact h (cls a)
private theorem weights_dot (v : Col → ℤ) :
    dotProduct weights v = dotProduct (1 : Col → ℤ) (T.mulVec v) := by
  simp only [weights, dotProduct, Matrix.mulVec, T, Finset.sum_mul,
    Pi.one_apply, one_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
private theorem count_transfer_one (n : ℕ) :
    (L (n+2) : ℤ) = dotProduct (1 : Col → ℤ)
      ((T^(n+1)).mulVec (1 : Col → ℤ)) := by
  rw [count_transfer, weights_dot, Matrix.mulVec_mulVec, ← pow_succ']

private theorem pair_tail (n : ℕ) : (L (n+17) : ℤ) + 6 =
    31 * ((L (n+16) : ℤ) + 6) -
      313 * ((L (n+15) : ℤ) + 6) +
      1321 * ((L (n+14) : ℤ) + 6) -
      1611 * ((L (n+13) : ℤ) + 6) -
      6132 * ((L (n+12) : ℤ) + 6) +
      27761 * ((L (n+11) : ℤ) + 6) -
      48692 * ((L (n+10) : ℤ) + 6) +
      44852 * ((L (n+9) : ℤ) + 6) -
      21344 * ((L (n+8) : ℤ) + 6) +
      4128 * ((L (n+7) : ℤ) + 6) := by
  have h := TransferMatrix.scalarRelationShift T (1 : Col → ℤ)
    10 6 coefficients power_polynomial n
  have ht (k : ℕ) : dotProduct (1 : Col → ℤ)
      ((T^(k+1)).mulVec (1 : Col → ℤ)) = (L (k+2) : ℤ) :=
    (count_transfer_one k).symm
  have e0 : n+6+10 = (n+15)+1 := by omega
  have ej (j : Fin 10) : n+6+j.val = (n+5+j.val)+1 := by omega
  rw [e0, ht] at h
  simp_rw [ej, ht] at h
  norm_num [coefficients, Fin.sum_univ_succ, Nat.add_assoc] at h
  linear_combination h

private theorem scale_recurrence (m : ℕ) (hm : 2 ≤ m)
    (h : (L (m + 10) : ℤ) + 6 =
      31 * ((L (m + 9) : ℤ) + 6) -
      313 * ((L (m + 8) : ℤ) + 6) +
      1321 * ((L (m + 7) : ℤ) + 6) -
      1611 * ((L (m + 6) : ℤ) + 6) -
      6132 * ((L (m + 5) : ℤ) + 6) +
      27761 * ((L (m + 4) : ℤ) + 6) -
      48692 * ((L (m + 3) : ℤ) + 6) +
      44852 * ((L (m + 2) : ℤ) + 6) -
      21344 * ((L (m + 1) : ℤ) + 6) +
      4128 * ((L (m + 0) : ℤ) + 6)) :
    (a (m + 10) : ℤ) =
      1984 * (a (m + 9) : ℤ) -
      1282048 * (a (m + 8) : ℤ) +
      346292224 * (a (m + 7) : ℤ) -
      27028094976 * (a (m + 6) : ℤ) -
      6584184864768 * (a (m + 5) : ℤ) +
      1907721393668096 * (a (m + 4) : ℤ) -
      214149680718675968 * (a (m + 3) : ℤ) +
      12624715655426342912 * (a (m + 2) : ℤ) -
      384499321786383466496 * (a (m + 1) : ℤ) +
      4759259971017064316928 * (a (m + 0) : ℤ) := by
  have hb (i : ℕ) : 48 * (a (m+i) : ℤ) =
      (64 : ℤ)^m * 64^i * ((L (m+i) : ℤ) + 6) := by
    rw [← pow_add]
    exact counting_bridge (by omega)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  have h5 := hb 5
  have h6 := hb 6
  have h7 := hb 7
  have h8 := hb 8
  have h9 := hb 9
  have h10 := hb 10
  norm_num only [Nat.add_zero, pow_zero, pow_one, mul_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  apply (mul_left_cancel₀ (show (48 : ℤ) ≠ 0 by norm_num))
  linear_combination h10 - 1984*h9 + 1282048*h8 - 346292224*h7 + 27028094976*h6 + 6584184864768*h5 - 1907721393668096*h4 + 214149680718675968*h3 - 12624715655426342912*h2 + 384499321786383466496*h1 - 4759259971017064316928*h0 + (64 : ℤ)^m*1152921504606846976*h

private theorem shifted (k : ℕ) :
    (a (k+17) : ℤ) =
      1984 * (a (k+16) : ℤ) -
      1282048 * (a (k+15) : ℤ) +
      346292224 * (a (k+14) : ℤ) -
      27028094976 * (a (k+13) : ℤ) -
      6584184864768 * (a (k+12) : ℤ) +
      1907721393668096 * (a (k+11) : ℤ) -
      214149680718675968 * (a (k+10) : ℤ) +
      12624715655426342912 * (a (k+9) : ℤ) -
      384499321786383466496 * (a (k+8) : ℤ) +
      4759259971017064316928 * (a (k+7) : ℤ) := by
  have h := scale_recurrence (k+7) (by omega) (by
    simpa only [Nat.add_assoc] using pair_tail k)
  simpa only [Nat.add_assoc, Nat.add_zero] using h

/-- The complete original recurrence, with literal finite counts and its exact onset. -/
theorem result (n : ℤ) (hn : 16 < n) :
    (a n.toNat : ℤ) =
      1984 * (a (n-1).toNat : ℤ) -
      1282048 * (a (n-2).toNat : ℤ) +
      346292224 * (a (n-3).toNat : ℤ) -
      27028094976 * (a (n-4).toNat : ℤ) -
      6584184864768 * (a (n-5).toNat : ℤ) +
      1907721393668096 * (a (n-6).toNat : ℤ) -
      214149680718675968 * (a (n-7).toNat : ℤ) +
      12624715655426342912 * (a (n-8).toNat : ℤ) -
      384499321786383466496 * (a (n-9).toNat : ℤ) +
      4759259971017064316928 * (a (n-10).toNat : ℤ) := by
  have h := shifted (n.toNat-17)
  have e0 : n.toNat-17+17 = n.toNat := by omega
  have e1 : n.toNat-17+16 = (n-1).toNat := by omega
  have e2 : n.toNat-17+15 = (n-2).toNat := by omega
  have e3 : n.toNat-17+14 = (n-3).toNat := by omega
  have e4 : n.toNat-17+13 = (n-4).toNat := by omega
  have e5 : n.toNat-17+12 = (n-5).toNat := by omega
  have e6 : n.toNat-17+11 = (n-6).toNat := by omega
  have e7 : n.toNat-17+10 = (n-7).toNat := by omega
  have e8 : n.toNat-17+9 = (n-8).toNat := by omega
  have e9 : n.toNat-17+8 = (n-9).toNat := by omega
  have e10 : n.toNat-17+7 = (n-10).toNat := by omega
  simpa only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10] using h

end HardinA233261Split
