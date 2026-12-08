module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Defs

@[expose] public section

/-! # Totality of the lowering dispatcher: the restriction toolkit

Depth facts about `lowerDepth` and the rewriting lemmas that remove `restrict` from a
recursive call on a smaller instruction. The discharger `depth_lt` proves the side
conditions. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

theorem lowerDepth_mk {ι : Type} (d : InstrDesc ι) (info : ι) (h : Hints) :
    lowerDepth (Instr.mk d info h) = descDepth d + 1 := by
  simp [lowerDepth]

theorem lowerDepth_eq {ι : Type} (i : Instr ι) : lowerDepth i = descDepth i.desc + 1 := by
  cases i; simp [lowerDepth, Instr.desc]

theorem blockDepth_eq {ι : Type} (b : Located (List (Instr ι))) : blockDepth b = listDepth b.desc := by
  cases b; simp [blockDepth]

theorem listDepth_toList {ι : Type} (o : Option (Instr ι)) : listDepth o.toList = optDepth o := by
  cases o <;> simp [listDepth, optDepth]

theorem le_listDepth {ι : Type} {l : List (Instr ι)} {x : Instr ι} (h : x ∈ l) :
    lowerDepth x ≤ listDepth l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [listDepth]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem listDepth_le_of_sub {ι : Type} {l l' : List (Instr ι)} (h : ∀ x ∈ l, x ∈ l') :
    listDepth l ≤ listDepth l' := by
  induction l with
  | nil => simp [listDepth]
  | cons a l ih =>
    simp only [listDepth]
    have h1 := le_listDepth (h a List.mem_cons_self)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem listDepth_drop {ι : Type} (l : List (Instr ι)) (k : Nat) :
    listDepth (l.drop k) ≤ listDepth l :=
  listDepth_le_of_sub (fun _ hx => List.mem_of_mem_drop hx)

theorem listDepth_take {ι : Type} (l : List (Instr ι)) (k : Nat) :
    listDepth (l.take k) ≤ listDepth l :=
  listDepth_le_of_sub (fun _ hx => List.mem_of_mem_take hx)

theorem restrict_of_lt {i j : TypedInstr} (r : TypedInstr → LowerM (List TInstr))
    (h : lowerDepth j < lowerDepth i) : restrict i r j = r j := by
  simp [restrict, h]

theorem mapM_restrict {i : TypedInstr} (r : TypedInstr → LowerM (List TInstr))
    (l : List TypedInstr) (h : listDepth l < lowerDepth i) :
    l.mapM (restrict i r) = l.mapM r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listDepth] at h
    simp only [List.mapM_cons, restrict_of_lt r (show lowerDepth a < lowerDepth i by omega),
      ih (by omega)]

theorem lowerHooksOf_lowerInstr (r : TypedInstr → LowerM (List TInstr)) :
    (lowerHooksOf r).lowerInstr = r := rfl

theorem lowerHooksOf_lowerSeq (r : TypedInstr → LowerM (List TInstr)) (is : List TypedInstr) :
    (lowerHooksOf r).lowerSeq is = (do return (← is.mapM r).flatten) := rfl

/-- The depth simp set: unfolds `lowerDepth` of a constructor application and the
aggregate depths, keeping `lowerDepth` of a variable. -/
macro "depth_lt" : tactic => `(tactic| (
  simp only [lowerDepth_mk, descDepth, blockDepth_eq, listDepth_toList, listDepth, optDepth,
    blockOptDepth, fieldsDepth, labelledDepth, matchArmsDepth, armsDepth] at *
  first
  | omega
  | (have := listDepth_drop (ι := Annot); have := listDepth_take (ι := Annot); omega)))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
