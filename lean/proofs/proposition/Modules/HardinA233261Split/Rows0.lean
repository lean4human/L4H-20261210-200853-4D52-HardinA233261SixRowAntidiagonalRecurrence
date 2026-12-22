import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal
import Batteries.Tactic.OpenPrivate

/-! Successor lists of the column transfer for the columns with first colour 0.

The trureturing module `HardinA233261Literal` (5f1bb01d) proves `row_certificate`
with nine kernel decisions of 81 columns each. Here every decision fixes the
first four colours of a column, so it covers 9 columns. -/

open D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal
open private Col compatible allCols successors from D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal

namespace HardinA233261Split

theorem row_0_0_0_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_0_0_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_0_0_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem row_0_0_1_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_0_1_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_0_1_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem row_0_0_2_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_0_2_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_0_2_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (0 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (0 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_0_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_0_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_0_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_1_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_1_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_1_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_2_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_2_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_1_2_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_0_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_0_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_0_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_1_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_1_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_1_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_2_0 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_2_1 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) := by
  decide +kernel

theorem row_0_2_2_2 : ∀ tail : Fin 3 × Fin 3,
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), (2 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) b)) =
      successors ((0 : Fin 3), (2 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) := by
  decide +kernel

theorem rows_0 : ∀ (q r s : Fin 3) (tail : Fin 3 × Fin 3),
    allCols.filter (fun b => decide (compatible ((0 : Fin 3), q, r, s, tail) b)) =
      successors ((0 : Fin 3), q, r, s, tail) := by
  intro q r s tail
  fin_cases q <;> fin_cases r <;> fin_cases s
  exacts [row_0_0_0_0 tail, row_0_0_0_1 tail, row_0_0_0_2 tail,
    row_0_0_1_0 tail, row_0_0_1_1 tail, row_0_0_1_2 tail,
    row_0_0_2_0 tail, row_0_0_2_1 tail, row_0_0_2_2 tail,
    row_0_1_0_0 tail, row_0_1_0_1 tail, row_0_1_0_2 tail,
    row_0_1_1_0 tail, row_0_1_1_1 tail, row_0_1_1_2 tail,
    row_0_1_2_0 tail, row_0_1_2_1 tail, row_0_1_2_2 tail,
    row_0_2_0_0 tail, row_0_2_0_1 tail, row_0_2_0_2 tail,
    row_0_2_1_0 tail, row_0_2_1_1 tail, row_0_2_1_2 tail,
    row_0_2_2_0 tail, row_0_2_2_1 tail, row_0_2_2_2 tail]

end HardinA233261Split
