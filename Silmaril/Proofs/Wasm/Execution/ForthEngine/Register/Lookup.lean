module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Prefix

/-! # Availability probe and type-checked indirect dispatch -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s : Store H} {mi : ModuleInst} {f : Frame} {n i a : Nat} {b : Bool} {ty : TypeIdx}
  {vs : List Val} {rest : List Admin}

private theorem get (h : Rep s mi n b) (hf : f.module = mi) (hi : i < n) (ha : mi.funcs[i]? = some a) :
    Forced P host ⟨s, f, vals vs ++ constI32 (BitVec.ofNat 32 i) :: .plain (.tableGet ⟨0⟩) :: rest⟩
      ⟨s, f, vals vs ++ .ref (if b then .func a else .null) :: rest⟩ := by
  let v := BitVec.ofNat 32 i
  have num : v.toNat = i := Nat.mod_eq_of_lt (hi.trans h.fits)
  have hr := slot (b := b) hi ha
  have run := head (P := P) (host := host) (i := .tableGet ⟨0⟩) (args := [.i32 v]) (vs := vs) (rest := rest)
    (by decide) trivial (.table (.getVal (a := .i32) (i := v) (h.table hf) (num ▸ hr)))
  rw [vals_append, List.append_assoc, List.append_assoc] at run
  exact run

theorem missing_forced (h : Rep s mi n b) (hf : f.module = mi) (hi : i < n) :
    Forced P host ⟨s, f, vals vs ++ expression (missing i) ++ rest⟩
      ⟨s, f, vals vs ++ constI32 (if b then 0 else 1) :: rest⟩ := by
  have hit := List.getElem?_eq_getElem (hi.trans_le h.imports)
  let ref := if b then Ref.func (mi.funcs[i]'(hi.trans_le h.imports)) else .null
  have test : RefStep ⟨s, f, [.ref ref, .plain .refIsNull]⟩
      ⟨s, f, [constI32 (if b then 0 else 1)]⟩ := by
    cases b
    · exact .isNullTrue
    · exact .isNullFalse (by simp [ref])
  have probe := get (P := P) (host := host) (vs := vs) (rest := .plain .refIsNull :: rest) h hf hi hit
  have null := head (P := P) (host := host) (i := .refIsNull) (vs := vs) (rest := rest)
    (args := [.ref ref]) (by decide) trivial (.reference test)
  rw [vals_append, List.append_assoc, List.append_assoc] at null
  rw [List.append_assoc]
  exact probe.trans null

private theorem resolve (h : Rep s mi n b) (hf : f.module = mi) (hi : i < n) (ha : mi.funcs[i]? = some a) :
    Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .ref (if b then .func a else .null) ::
        .plain (.refCast ⟨true, .typeIdx ty⟩) :: .plain (.callRef ty) :: rest⟩ := by
  have ind := indirect (P := P) (host := host) (s := s) (f := f)
    (vs := vs ++ [.i32 (BitVec.ofNat 32 i)]) (rest := rest) ty
  have load := get (P := P) (host := host) (vs := vs)
    (rest := .plain (.refCast ⟨true, .typeIdx ty⟩) :: .plain (.callRef ty) :: rest) h hf hi ha
  simp only [vals_append, List.append_assoc, List.cons_append, List.nil_append] at ind
  rw [List.append_assoc]
  exact ind.trans load

private theorem castStep {r : Ref} {out : Admin}
    (step : RefStep ⟨s, f, [.ref r, .plain (.refCast ⟨true, .typeIdx ty⟩)]⟩ ⟨s, f, [out]⟩) :
    Forced P host ⟨s, f, vals vs ++ .ref r :: .plain (.refCast ⟨true, .typeIdx ty⟩) :: rest⟩
      ⟨s, f, vals vs ++ out :: rest⟩ := by
  have run := head (P := P) (host := host) (i := .refCast ⟨true, .typeIdx ty⟩) (vs := vs)
    (args := [.ref r]) (rest := rest)
    (by simp [SingleThreaded.Det.famOf]) trivial (.reference step)
  rw [vals_append, List.append_assoc, List.append_assoc] at run
  exact run

theorem call_forced (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n) (ha : mi.funcs[i]? = some a)
    (cast : RefOk s (.func a) (mi.instRef ⟨true, .typeIdx ty⟩)) :
    Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .ref (.func a) :: .plain (.callRef ty) :: rest⟩ :=
  (resolve h hf hi ha).trans (castStep (.castSucceed (hf ▸ cast)))

theorem mismatch_forced (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n) (ha : mi.funcs[i]? = some a)
    (cast : ¬ RefOk s (.func a) (mi.instRef ⟨true, .typeIdx ty⟩)) :
    Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .trap :: .plain (.callRef ty) :: rest⟩ :=
  (resolve h hf hi ha).trans (castStep (.castFail (hf ▸ cast)))

private theorem nullCall :
    Forced P host ⟨s, f, vals vs ++ .ref .null :: .plain (.callRef ty) :: rest⟩
      ⟨s, f, vals vs ++ .trap :: rest⟩ := by
  refine .single ⟨?_, ?_⟩
  · simpa using Sim.Step.append_right (Sim.Step.vals_left
      (Step.callRefNull (P := P) (host := host) (s := s) (f := f) (c := .plain (.callRef ty)) trivial) vs) rest
  · intro z step
    have h : Step P host ⟨s, f, vals (vs ++ [.ref .null]) ++ .plain (.callRef ty) :: rest⟩ z := by
      rw [vals_append, List.append_assoc]
      exact step
    rcases Step.callRef_top_inv_seq (r := .plain (.callRef ty)) trivial h with ⟨ws, eq, e⟩ | ⟨ws, a, _, eq, _⟩
    · exact List.append_cancel_right eq ▸ e
    · have := congrArg List.getLast? eq
      simp at this

theorem null_forced (h : Rep s mi n false) (hf : f.module = mi) (hi : i < n) :
    ∃ suffix, Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .trap :: suffix⟩ := by
  have load := resolve (P := P) (host := host) (vs := vs) (rest := rest) (ty := ty)
    h hf hi (List.getElem?_eq_getElem (hi.trans_le h.imports))
  by_cases cast : RefOk s .null (f.module.instRef ⟨true, .typeIdx ty⟩)
  · exact ⟨rest, (load.trans (castStep (.castSucceed cast))).trans nullCall⟩
  · exact ⟨.plain (.callRef ty) :: rest, load.trans (castStep (.castFail cast))⟩

theorem outOfBounds_forced (h : Rep s mi n b) (hf : f.module = mi) (hi : n ≤ i) (fits : i < 2 ^ 32) :
    ∃ suffix, Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .trap :: suffix⟩ := by
  let v := BitVec.ofNat 32 i
  let suffix := Admin.plain (.refCast ⟨true, .typeIdx ty⟩) :: .plain (.callRef ty) :: rest
  have num : v.toNat = i := Nat.mod_eq_of_lt fits
  have oob : (contents mi n b).refs.length ≤ v.toNat := by rw [h.count, num]; exact hi
  have ind := indirect (P := P) (host := host) (s := s) (f := f) (vs := vs ++ [.i32 v]) (rest := rest) ty
  have load := head (P := P) (host := host) (i := .tableGet ⟨0⟩) (args := [.i32 v]) (vs := vs) (rest := suffix)
    (by decide) trivial (.table (.getOob (a := .i32) (i := v) (h.table hf) oob))
  simp only [vals_append, List.append_assoc, List.cons_append, List.nil_append] at ind load
  rw [List.append_assoc]
  exact ⟨suffix, ind.trans load⟩

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
