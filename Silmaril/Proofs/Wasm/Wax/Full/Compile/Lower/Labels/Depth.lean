module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Depth.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Children

@[expose] public section

/-! # Descent through all direct operands and bodies, for any annotation -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Conditions

variable {ι : Type}

private theorem append (xs ys : List (Instr ι)) :
    listDepth (xs ++ ys) = max (listDepth xs) (listDepth ys) := by
  induction xs with
  | nil => simp [listDepth]
  | cons x xs ih => simp only [List.cons_append, listDepth, ih, Nat.max_assoc]

private theorem block (b : Located (List (Instr ι))) : listDepth b.desc = blockDepth b := by
  cases b; simp [blockDepth]

private theorem opt (o : Option (Instr ι)) : listDepth o.toList = optDepth o := by
  cases o <;> simp [optDepth, listDepth]

private theorem optBlock (o : Option (Located (List (Instr ι)))) :
    listDepth ((o.map (·.desc)).getD []) = blockOptDepth o := by
  cases o <;> simp [blockOptDepth, listDepth, block]

private theorem labelled (bs : List (Ident × Located (List (Instr ι)))) :
    listDepth (bs.flatMap (·.2.desc)) = labelledDepth bs := by
  induction bs with
  | nil => simp [listDepth, labelledDepth]
  | cons p bs ih => cases p; simp [labelledDepth, append, block, ih]

private theorem matchArms (bs : List (MatchPattern × Located (List (Instr ι)))) :
    listDepth (bs.flatMap (·.2.desc)) = matchArmsDepth bs := by
  induction bs with
  | nil => simp [listDepth, matchArmsDepth]
  | cons p bs ih => cases p; simp [matchArmsDepth, append, block, ih]

private theorem fields (fs : List (Ident × Option (Instr ι))) :
    listDepth (fs.filterMap (·.2)) ≤ fieldsDepth fs := by
  induction fs with
  | nil => simp [listDepth, fieldsDepth]
  | cons p fs ih =>
    obtain ⟨_, _ | x⟩ := p <;> simp [fieldsDepth, listDepth] <;> omega

private theorem max_mono {a b c : Nat} (h : b ≤ c) : max a b ≤ max a c := by omega

private theorem children (d : InstrDesc ι) : listDepth (instrChildren d) ≤ descDepth d := by
  cases d
  case tryCatch l ft b arms =>
    simp only [instrChildren, descDepth, append, block]
    refine max_mono ?_
    induction arms with
    | nil => simp [listDepth, armsDepth]
    | cons a arms ih =>
      cases a
      simp only [List.flatMap_cons, append, block, armsDepth]
      exact max_mono ih
  case struct _ fs => exact fields fs
  case structDesc v fs =>
    simp only [instrChildren, descDepth, append, listDepth, Nat.max_zero]
    exact max_mono (fields fs)
  all_goals simp [instrChildren, descDepth, append, opt, optBlock, block, labelled, matchArms,
    listDepth]

theorem child_lt {i j : Instr ι} (h : j ∈ instrChildren i.desc) :
    lowerDepth j < lowerDepth i := by
  have bound : ∀ xs : List (Instr ι), j ∈ xs → lowerDepth j ≤ listDepth xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro hj
      rw [listDepth]
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih hj) (Nat.le_max_right ..)
  have le := Nat.le_trans (bound _ h) (children i.desc)
  cases i
  simpa only [lowerDepth, Instr.desc, Nat.lt_succ_iff] using le

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Labels
