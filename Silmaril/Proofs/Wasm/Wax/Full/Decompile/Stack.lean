module

public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Fold.Thms

@[expose] public section

/-! # Proofs for typed expression recovery -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Stack

open Silmaril.Wasm Silmaril.Wasm.Validation
open Silmaril.Wasm.Wax.Full.Decompile.Fold Silmaril.Wasm.Wax.Full.Decompile.Stack

theorem flatten_foldFunc {C : Context} {f : Func} {ts : List Term} (h : foldFunc? C f = some ts) :
    flattenList ts = f.body := by
  unfold foldFunc? at h
  cases hs : funcState? C f with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, Option.map_some, Option.some.injEq] at h
    rw [← h, flatten_fold]

theorem flatten_mapM {C : Context} : ∀ {fs : List Func} {tss : List (List Term)},
    fs.mapM (foldFunc? C) = some tss → tss.map flattenList = fs.map Func.body
  | [], tss, h => by simp at h; simp [← h]
  | f :: fs, tss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨ts, hf, tss', hfs, rfl⟩ := h
    simp [flatten_foldFunc hf, flatten_mapM hfs]

theorem flatten_foldModule {m : Module} {tss : List (List Term)} (h : foldModule? m = some tss) :
    tss.map flattenList = m.funcs.map Func.body := by
  unfold foldModule? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨C, -, h⟩ := h
  exact flatten_mapM h

theorem funcState_isSome {C : Context} {f : Func} {d : DefType}
    (h : funcCheck tyOkC exprC C f d = true) : (funcState? C f).isSome := by
  unfold funcCheck at h
  split at h
  · rename_i hd
    unfold funcState?
    simp only [hd, Option.bind_eq_bind, Option.bind_some]
    split at h
    · rename_i ps rs he
      simp only [he]
      split at h
      · rename_i lts hl
        simp [hl]
      · cases h
    · cases h
  · cases h

theorem mapM_isSome {C : Context} : ∀ {fs : List Func} {ds : List DefType},
    allPairs (funcCheck tyOkC exprC C) fs ds = true → (fs.mapM (foldFunc? C)).isSome
  | [], [], _ => by simp
  | f :: fs, d :: ds, h => by
    simp only [allPairs, Bool.and_eq_true] at h
    have h₁ := funcState_isSome h.1
    have h₂ := mapM_isSome h.2
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h₁
    obtain ⟨tss, htss⟩ := Option.isSome_iff_exists.mp h₂
    simp [List.mapM_cons, foldFunc?, hs, htss]
  | [], _ :: _, h => by simp [allPairs] at h
  | _ :: _, [], h => by simp [allPairs] at h

theorem foldModule_isSome {m : Module} (h : (validate? m).isSome) : (foldModule? m).isSome := by
  obtain ⟨mt, hv⟩ := Option.isSome_iff_exists.mp h
  unfold validate? checkModule? at hv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨dts, hdts, xtI, hxtI, fdts, hfdts, jts, hjts, gts, hgts, tts, htts, hv⟩ := hv
  split at hv
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have hC : moduleContext? m = some (moduleCtx m (moduleCtx' m dts xtI fdts) xtI jts gts tts
        (m.elems.map fun e => (moduleCtx' m dts xtI fdts).closeRef e.type)) := by
      simp [moduleContext?, hdts, hxtI, hfdts, hjts, hgts, htts]
    obtain ⟨tss, htss⟩ := Option.isSome_iff_exists.mp (mapM_isSome hc.1.1.1.2)
    simp [foldModule?, hC, htss]
  · cases hv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Stack
