module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Basic

@[expose] public section

/-! # The handlers lane recurses below every instruction -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

theorem handlers_lowerBody (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr))
    (label : Option Label) (body : List TypedInstr) (h : listDepth body < lowerDepth i) :
    Handlers.lowerBody (lowerHooksOf (restrict i r)) label body =
      Handlers.lowerBody (lowerHooksOf r) label body := by
  simp only [Handlers.lowerBody, lowerHooksOf_lowerInstr, mapM_restrict r body h]

theorem handlers_catches (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr))
    (label : Option Label) (remap : String → String) :
    ∀ cs : List (Ident × Located (List TypedInstr)), labelledDepth cs < lowerDepth i →
      cs.mapM (fun (t, b) => do
          return (index remap t, ← Handlers.lowerBody (lowerHooksOf (restrict i r)) label b.desc)) =
        cs.mapM (fun (t, b) => do
          return (index remap t, ← Handlers.lowerBody (lowerHooksOf r) label b.desc))
  | [], _ => rfl
  | (t, b) :: cs, h => by
    simp only [labelledDepth, blockDepth_eq] at h
    simp only [List.mapM_cons, handlers_lowerBody i r label b.desc (by omega),
      handlers_catches i r label remap cs (by omega)]

theorem handlers_arm_le (a : TryCatchArm Annot) :
    ∀ arms : List (TryCatchArm Annot), a ∈ arms → armsDepth [a] ≤ armsDepth arms
  | [], h => by cases h
  | b :: arms, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rcases a with ⟨_, _, _, _⟩
      simp only [armsDepth]; omega
    · have := handlers_arm_le a arms h
      rcases b with ⟨_, _, _, _⟩
      simp only [armsDepth] at this ⊢; omega

theorem handlers_ladder (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr))
    (core : LowerM (List TInstr)) :
    ∀ ps : List (TryCatchArm Annot × Ident), (∀ p ∈ ps, armsDepth [p.1] < lowerDepth i) →
      Handlers.ladder (lowerHooksOf (restrict i r)) core ps =
        Handlers.ladder (lowerHooksOf r) core ps
  | [], _ => rfl
  | (.mk t rf ty b, l) :: ps, h => by
    have hb := h _ List.mem_cons_self
    simp only [armsDepth, blockDepth_eq] at hb
    simp only [Handlers.ladder, lowerHooksOf_lowerInstr, mapM_restrict (i := i) r b.desc (by omega),
      handlers_ladder i r core ps (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem handlers_ladder_zip (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr))
    (core : LowerM (List TInstr)) (arms : List (TryCatchArm Annot)) (L : List Ident)
    (h : armsDepth arms < lowerDepth i) :
    Handlers.ladder (lowerHooksOf (restrict i r)) core (arms.zip L).reverse =
      Handlers.ladder (lowerHooksOf r) core (arms.zip L).reverse :=
  handlers_ladder i r core _ fun p hp => by
    have := handlers_arm_le p.1 arms (List.of_mem_zip (List.mem_reverse.mp hp)).1
    omega

theorem laneBelow_handlers : LaneBelow Handlers.lane := by
  intro i r
  rcases i with ⟨d, info, hints⟩
  simp only [Handlers.lane, Handlers.lower?]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d
  case try_ l t b cs ca =>
    cases ca <;> simp (disch := depth_lt) only [Option.mapM_some, Option.mapM_none,
      handlers_lowerBody, handlers_catches]
  all_goals simp (disch := depth_lt) only [Handlers.lowerBody, Handlers.lowerOps,
    Handlers.lowerTryCatch, handlers_ladder_zip, lowerHooksOf_lowerInstr, restrict_of_lt,
    mapM_restrict]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
