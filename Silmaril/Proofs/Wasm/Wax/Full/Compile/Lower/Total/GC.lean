module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Basic

@[expose] public section

/-! # The gc lane recurses below every instruction, including the `{x}` field shorthand -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target
theorem gc_fieldsDepth_some {fs : List (Ident × Option TypedInstr)} {n : Ident} {e : TypedInstr}
    (h : (n, some e) ∈ fs) : lowerDepth e ≤ fieldsDepth fs := by
  induction fs with
  | nil => cases h
  | cons a fs ih =>
    obtain ⟨x, o⟩ := a
    rcases List.mem_cons.mp h with h | h
    · cases h; simp only [fieldsDepth]; omega
    · have := ih h; cases o <;> simp only [fieldsDepth] <;> omega

theorem gc_fieldsDepth_none {fs : List (Ident × Option TypedInstr)} {n : Ident}
    (h : (n, none) ∈ fs) : 1 ≤ fieldsDepth fs := by
  induction fs with
  | nil => cases h
  | cons a fs ih =>
    obtain ⟨x, o⟩ := a
    rcases List.mem_cons.mp h with h | h
    · cases h; simp only [fieldsDepth]; omega
    · have := ih h; cases o <;> simp only [fieldsDepth] <;> omega

theorem gc_fieldArgs {i : TypedInstr} (r : TypedInstr → LowerM (List TInstr)) (name : Ident)
    (fields : List (Ident × Option TypedInstr)) (h : fieldsDepth fields < lowerDepth i) :
    GC.fieldArgs (m := LowerM) (restrict i r) name fields = GC.fieldArgs r name fields := by
  unfold GC.fieldArgs
  congr 1; funext t
  split
  · congr 1
    congr 1; funext f
    split
    · rename_i e hf
      exact restrict_of_lt r (by have := gc_fieldsDepth_some (List.mem_of_find?_eq_some hf); omega)
    · rename_i n hf
      exact restrict_of_lt r (by have := gc_fieldsDepth_none (List.mem_of_find?_eq_some hf); simp [lowerDepth, descDepth]; omega)
    · rfl
  · rfl

theorem gc_lowerCast {i : TypedInstr} (r : TypedInstr → LowerM (List TInstr)) (v : TypedInstr)
    (h : lowerDepth v < lowerDepth i) :
    GC.lowerCast (m := LowerM) (restrict i r) i v = GC.lowerCast r i v := by
  simp only [GC.lowerCast, restrict_of_lt r h]

theorem gc_lower? (L : GC.LEnv) (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    GC.lower? (m := LowerM) L (restrict i r) i = GC.lower? L r i := by
  rcases i with ⟨d, info, hints⟩
  simp only [GC.lower?, GC.claim?]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d
  case cast v typ =>
    rcases typ with t | _ | _ | _
    · cases t <;> simp (disch := depth_lt) only [gc_lowerCast]
    all_goals simp (disch := depth_lt) only [Instr.desc, restrict_of_lt]
  all_goals simp (disch := depth_lt) only [restrict_of_lt, mapM_restrict, gc_fieldArgs]

theorem gc_lowerSignedCast? (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    GC.lowerSignedCast? (m := LowerM) (restrict i r) i = GC.lowerSignedCast? r i := by
  rcases i with ⟨d, info, hints⟩
  simp only [GC.lowerSignedCast?, Instr.desc]
  cases d
  case cast v typ =>
    rcases typ with _ | _ | ⟨t, s, st⟩ | _
    case signedtype =>
      rcases v with ⟨vd, vi, vh⟩
      dsimp only
      congr 1; funext ty
      split <;> simp (disch := depth_lt) only [restrict_of_lt]
    all_goals rfl
  all_goals rfl

theorem gc_lowerBranch? (L : GC.LEnv) (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    GC.lowerBranch? L (restrict i r) i = GC.lowerBranch? L r i := by
  rcases i with ⟨d, info, hints⟩
  simp only [GC.lowerBranch?]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d <;> simp (disch := depth_lt) only [restrict_of_lt]

theorem gc_lowerArrayMethod? (L : GC.LEnv) (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    GC.lowerArrayMethod? (m := LowerM) L (restrict i r) i = GC.lowerArrayMethod? L r i := by
  rcases i with ⟨d, info, hints⟩
  simp only [GC.lowerArrayMethod?, Instr.desc]
  cases d
  case call f args =>
    rcases f with ⟨fd, fi, fh⟩
    cases fd
    case structGet a meth =>
      dsimp only
      congr 1; funext t
      repeat' split
      all_goals first | with_reducible rfl | simp (disch := depth_lt) only [restrict_of_lt]
    all_goals rfl
  all_goals rfl

-- Simp reduces the lane's match on each of the description's constructors; the default
-- heartbeat budget is just short of that.
set_option maxHeartbeats 400000 in
theorem laneBelow_gc (L : GC.LEnv) : LaneBelow (GC.lane L) := by
  intro i r
  rcases i with ⟨d, info, hints⟩
  simp only [GC.lane, lowerHooksOf_lowerInstr, gc_lower?, gc_lowerArrayMethod?,
    gc_lowerSignedCast?, gc_lowerBranch?]
  cases d <;> simp (disch := depth_lt) only [Instr.desc, restrict_of_lt]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
