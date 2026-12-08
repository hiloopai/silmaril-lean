module

public import Silmaril.Wasm.V1.SOS.Termination.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Termination.Proofs
open Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.SingleThreaded.Det
open Silmaril.Wasm.Numerics

 theorem nop_shape {k : Fam} (h : FamShape k [.plain .nop]) : k = .parametric := by
  obtain ⟨args, e, he, hn, hk⟩ := h
  have hf := congrArg fnv he
  rw [fnv_vals_append, fnv_cons_of_none hn] at hf
  rw [fnv_cons_of_none (a := .plain .nop) rfl] at hf
  simp only [List.append_nil] at hf
  have ha : args = [] := (congrArg Prod.fst hf).symm
  subst args
  have he' : e = .plain .nop := (List.cons.inj (congrArg Prod.snd hf)).1.symm
  subst e
  exact hk.symm

 theorem nop_head {H : Type} {P : Profile} {s : Store H} {f : Frame} {d : Config H}
    (h : Head P s f [] (.plain .nop) d) : d = ⟨s, f, []⟩ := by
  cases h with
  | parametric hp =>
    generalize he : vals [] ++ [.plain .nop] = before at hp
    cases hp <;> simp_all [vals, Val.toAdmin]
  | numeric hp => cases nop_shape (NumericStep.shape hp)
  | vector hp => cases nop_shape (VectorStep.shape hp)
  | «variable» hp => cases nop_shape (VariableStep.shape hp)
  | table hp => cases nop_shape (TableStep.shape hp)
  | memory hp => cases nop_shape (MemoryStep.shape hp)
  | reference hp => cases nop_shape (RefStep.shape hp)
  | aggregate hp => cases nop_shape (AggregateStep.shape hp)
  | callRefFunc _ hc => simp_all

 theorem unreachable_shape {k : Fam} (h : FamShape k [.plain .unreachable]) : k = .parametric := by
  obtain ⟨args, e, he, hn, hk⟩ := h
  have hf := congrArg fnv he
  rw [fnv_vals_append, fnv_cons_of_none hn,
    fnv_cons_of_none (a := .plain .unreachable) rfl] at hf
  simp only [List.append_nil] at hf
  have ha : args = [] := (congrArg Prod.fst hf).symm
  subst args
  have he' : e = .plain .unreachable := (List.cons.inj (congrArg Prod.snd hf)).1.symm
  subst e
  exact hk.symm

 theorem unreachable_head {H : Type} {P : Profile} {s : Store H} {f : Frame} {d : Config H}
    (h : Head P s f [] (.plain .unreachable) d) : d = ⟨s, f, [.trap]⟩ := by
  cases h with
  | parametric hp =>
    generalize he : vals [] ++ [.plain .unreachable] = before at hp
    cases hp <;> simp_all [vals, Val.toAdmin]
  | numeric hp => cases unreachable_shape (NumericStep.shape hp)
  | vector hp => cases unreachable_shape (VectorStep.shape hp)
  | «variable» hp => cases unreachable_shape (VariableStep.shape hp)
  | table hp => cases unreachable_shape (TableStep.shape hp)
  | memory hp => cases unreachable_shape (MemoryStep.shape hp)
  | reference hp => cases unreachable_shape (RefStep.shape hp)
  | aggregate hp => cases unreachable_shape (AggregateStep.shape hp)
  | callRefFunc _ hc => simp_all

 theorem unreachable_step {H : Type} {P : Profile} {s : Store H} {f : Frame} {d : Config H}
    (h : Step P Reflection.targetHost ⟨s, f, [.plain .unreachable]⟩ d) : d = ⟨s, f, [.trap]⟩ := by
  rcases Step.decomp h with hd | hb
  · obtain ⟨vs, args, e, rest, c, hf, _, hh, he⟩ := fnv_headDec hd
    change ([], [.plain .unreachable]) = (vs ++ args, e :: rest) at hf
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (congrArg Prod.fst hf).symm
    have hr := congrArg Prod.snd hf
    simp only [List.cons.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [unreachable_head hh] at he
    simpa using he
  · obtain ⟨p, q, u, r, _, hb⟩ := fnv_bubble hb
    rcases hb with ⟨hb, _⟩ | ⟨a, hb, _⟩ <;> simp [fnv, Admin.val?] at hb

 theorem nop_prefix {H : Type} {P : Profile} {s : Store H} {f : Frame} {tail : List Admin} {d : Config H}
    (h : Step P Reflection.targetHost ⟨s, f, .plain .nop :: tail⟩ d) : d = ⟨s, f, tail⟩ := by
  rcases Step.decomp h with hd | hb
  · obtain ⟨vs, args, e, rest, c, hf, _, hh, he⟩ := fnv_headDec hd
    change ([], .plain .nop :: tail) = (vs ++ args, e :: rest) at hf
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (congrArg Prod.fst hf).symm
    have hr := congrArg Prod.snd hf
    simp only [List.cons.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [nop_head hh] at he
    simpa using he
  · obtain ⟨p, q, u, r, _, hb⟩ := fnv_bubble hb
    rcases hb with ⟨hb, _⟩ | ⟨a, hb, _⟩ <;> simp [fnv, Admin.val?] at hb

 theorem invoke_successor {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n .invoke) d) : d = config H n (.body n) := by
  let fi : FuncInst H := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (TrapStart.instanceFor ({} : V1.Execution.Store H)) (TrapStart.function n).toLime)
  have hf : (Reflection.entry H n).store.funcs[0]? = some fi := rfl
  have he := h.callRef_wasm_inv_exact (vs := []) (a := 0) (fi := fi)
    (code := (TrapStart.function n).toLime.toCore) (by trivial) hf rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl
  have hb : (TrapStart.function n).toLime.toCore.body =
      List.replicate n Silmaril.Wasm.Instr.nop ++ [.unreachable] := by
    simp [V1.Func.toLime_toCore, TrapStart.function, V1.Func.toCore,
      V1.Expr.toCore_eq_map, V1.Instr.toCore]
  have hframe : Frame.forCall fi.module [] (TrapStart.function n).toLime.toCore.locals =
      (Reflection.entry H n).frame := rfl
  rw [hb, hframe] at he
  simpa [config, Reflection.entry, Silmaril.Wasm.Execution.Runtime.Config.toCore,
    expression, List.map_append, Validation.Ty.length] using he
end Silmaril.Wasm.V1.SOS.Termination.Proofs
