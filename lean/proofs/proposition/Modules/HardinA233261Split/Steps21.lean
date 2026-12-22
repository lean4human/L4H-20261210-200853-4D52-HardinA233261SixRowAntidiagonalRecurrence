import HardinA233261Split.Steps20
import Batteries.Tactic.OpenPrivate

/-! Table steps for the columns with first colours 2 and 1.

The trureturing module `HardinA233261Literal` (5f1bb01d) checks the sums of
`sparse_steps` with three kernel decisions of 243 columns and 16 steps each.
Here every decision fixes the first five colours of a column, so it covers
3 columns and all 16 steps. -/

open D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal
open private Col W successors from D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal

namespace HardinA233261Split

theorem step_2_1_0_0_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_0_0_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_0_0_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_0_1_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_0_1_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_0_1_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_0_2_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_0_2_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_0_2_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_0_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_0_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_0_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_1_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_1_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_1_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_2_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_2_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_1_2_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_0_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_0_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_0_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_1_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_1_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_1_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_2_0 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), (0 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_2_1 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), (1 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem step_2_1_2_2_2 : ∀ tail : Fin 3,
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), (2 : Fin 3), tail)).map (W k.castSucc)).sum) = true := by
  decide +kernel

theorem steps_2_1 : ∀ (r s t tail : Fin 3),
    (List.finRange 16).all (fun k =>
      W k.succ ((2 : Fin 3), (1 : Fin 3), r, s, t, tail) ==
        ((successors ((2 : Fin 3), (1 : Fin 3), r, s, t, tail)).map (W k.castSucc)).sum) = true := by
  intro r s t tail
  fin_cases r <;> fin_cases s <;> fin_cases t
  exacts [step_2_1_0_0_0 tail, step_2_1_0_0_1 tail, step_2_1_0_0_2 tail,
    step_2_1_0_1_0 tail, step_2_1_0_1_1 tail, step_2_1_0_1_2 tail,
    step_2_1_0_2_0 tail, step_2_1_0_2_1 tail, step_2_1_0_2_2 tail,
    step_2_1_1_0_0 tail, step_2_1_1_0_1 tail, step_2_1_1_0_2 tail,
    step_2_1_1_1_0 tail, step_2_1_1_1_1 tail, step_2_1_1_1_2 tail,
    step_2_1_1_2_0 tail, step_2_1_1_2_1 tail, step_2_1_1_2_2 tail,
    step_2_1_2_0_0 tail, step_2_1_2_0_1 tail, step_2_1_2_0_2 tail,
    step_2_1_2_1_0 tail, step_2_1_2_1_1 tail, step_2_1_2_1_2 tail,
    step_2_1_2_2_0 tail, step_2_1_2_2_1 tail, step_2_1_2_2_2 tail]

end HardinA233261Split
