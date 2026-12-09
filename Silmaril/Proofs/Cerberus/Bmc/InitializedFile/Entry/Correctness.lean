module

public import Silmaril.Cerberus.Bmc.InitializedFile.Entry.Defs
import Silmaril.Cerberus.Bmc.InitializedFile.Thms
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms
import Silmaril.Cerberus.Bmc.InitializedPointers.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedFile.Entry

open Silmaril.Cerberus Core Core.Dynamics Bmc
open Bmc.InitializedFile Bmc.InitializedFile.Entry Bmc.InitializedPointers

variable {σ a : Type} {M : MemoryModel} {file : File M BaseType a} {fn : Sym}
  {keys : CoreDirectData.InputKeys} {observe : Observations}

theorem lookup (out : Compiled σ file fn keys observe) (ambient : Env) (s : Sym) :
    (environment out ambient).lookup s =
      if s.key = out.source.binder.key then some (argument out) else ambient.lookup s := by
  change (ambient.insert out.source.binder (argument out)).lookup s = _
  split
  next hk =>
    have he := congrArg (fun k => Finmap.lookup k (ambient.insert out.source.binder (argument out))) hk
    exact he.trans (Map.lookup_insert _ _ _)
  next hk => exact Map.lookup_insert_of_key_ne _ _ hk

theorem declaration_bindings (out : Compiled σ file fn keys observe) (ambient : Env) :
    ∃ (loc : Loc) (marker : Option Nat) (result : BaseType) (params : List (Sym × BaseType)),
      file.funs.lookup fn = some (.procedure loc marker result params out.source.body) ∧
      environment out ambient = extendEnv ((params.map Prod.fst).zip [argument out]) ambient := by
  obtain ⟨loc, marker, result, h⟩ := out.selects.2.2.1
  exact ⟨loc, marker, result, _, h, rfl⟩

theorem procedure_body (out : Compiled σ file fn keys observe) (program : Program) (body : EE)
    (loc : Loc) (marker : Option Nat) (result : BaseType)
    (hs : program.stdlib.lookup fn = none)
    (hd : program.funs.lookup fn = some (.procedure loc marker result
      [(out.source.binder, out.source.parameter.type)] body)) :
    procedureBody program fn [argument out] = .ok (body, [(out.source.binder, argument out)]) := by
  simp [procedureBody, hs, hd, Pure.pure, Except.pure]

theorem parameter_snapshot (out : Compiled σ file fn keys observe) (ambient : Env) :
    InitializedPointerEnv.snapshot (environment out ambient) out.source.binder.key =
      some (.objectPointer (initializerFields out.profile.row)) := by
  apply (InitializedPointerEnv.snapshot_iff _ _ _).mpr
  rw [lookup, ite_eq_left rfl]
  rfl

theorem project_iff (out : Compiled σ file fn keys observe) (ambient : Env) (target : TargetInt) :
    (Entry.project out ambient target).isSome = true ↔
      target.bytes = out.profile.row.input.byteSize ∧
        ∀ i, (atVertex out.profile (InitializedPointerEnv.snapshot (environment out ambient)) i).isSome = true := by
  rw [Entry.project, InitializedPointerEnv.project, InitializedPointers.project_iff]
  simp [parameter_snapshot, Selection.parameter]

theorem prepare_iff (ambient : Env) (target : TargetInt) :
    (prepare σ file fn keys observe ambient target).isSome = true ↔
      ∃ out, compile σ file fn keys observe = some out ∧ (Entry.project out ambient target).isSome = true := by
  constructor
  · intro h
    obtain ⟨entry, _⟩ := Option.isSome_iff_exists.mp h
    exact ⟨entry.compiled, entry.selected, by rw [entry.projected]; rfl⟩
  · rintro ⟨out, hs, hp⟩
    unfold prepare
    split
    · rename_i h
      rw [hs] at h
      contradiction
    · rename_i inner h
      rw [hs] at h
      cases h
      split
      · rename_i h
        rw [h] at hp
        contradiction
      · rfl

end Silmaril.Proofs.Cerberus.Bmc.InitializedFile.Entry
