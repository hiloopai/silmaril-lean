module

public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Resolve

@[expose] public section

/-! # Proofs: full `-D` compilation goes through a kept configuration's module

Proofs of `Silmaril.Wasm.Wax.Full.DashD.Thms`. `frontEnd` under full bindings gives the
module a kept configuration gives through `apply` and specialization
(`Conditions.Bridge.specialize_representative`), and that module has no open condition
(`Conditions.Resolve.specialize_full_resolves`), so `compile` and `compileWat` take their
no-conditional branch on it. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.DashD

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Pipeline Silmaril.Wasm.Wax.Full.Target

/-- The configuration environment `checkConfigurations` specializes under. -/
abbrev cfgEnv : List (String × CondValue) := [("<configuration>", .bool true)]

/-- The stages after the front end read the options' features only, not `-D`. -/
theorem toWat_defines (o : Options) (d : List (String × CondValue)) (mode : Wat.Mode)
    (m : Module Loc) : toWat { o with defines := d } mode m = toWat o mode m := rfl

theorem toOutput_defines (o : Options) (d : List (String × CondValue)) (m : Module Loc) :
    toOutput { o with defines := d } m = toOutput o m := rfl

section
variable {o : Options} {src : ByteArray} {m : Module Loc} {vs : Conditions.Vars} {cap budget : Nat}
  {cs : List Conditions.Config}

/-- The front end, the representative, and the resolution, in one place. -/
theorem frontEnd_full (hparse : parseBytes src = .ok m)
    (hscan : (openConds m).foldlM Conditions.scan [] = .ok vs)
    (hA : Conditions.Assigns vs o.defines) (henv : o.defines ≠ [])
    (hu : Conditions.occUnwalkedModule m = [])
    (hconf : Conditions.configurations vs (openConds m) cap budget = .ok cs) :
    ∃ ρ ∈ cs, frontEnd o src =
        (specialize cfgEnv (Conditions.apply vs ρ m)).mapError FrontEndError.specialize ∧
      ∀ mc, specialize cfgEnv (Conditions.apply vs ρ m) = .ok mc → openConds mc = [] := by
  obtain ⟨ρ, hρ, h⟩ := Conditions.Bridge.specialize_representative hscan hA henv hu hconf
  refine ⟨ρ, hρ, by rw [← h]; simp only [frontEnd, hparse]; rfl, fun mc hmc => ?_⟩
  exact Conditions.Resolve.specialize_full_resolves o.defines hscan hA henv hu (h.trans hmc)

theorem compileWat_full (mode : Wat.Mode) (hparse : parseBytes src = .ok m)
    (hscan : (openConds m).foldlM Conditions.scan [] = .ok vs)
    (hA : Conditions.Assigns vs o.defines) (henv : o.defines ≠ [])
    (hu : Conditions.occUnwalkedModule m = [])
    (hconf : Conditions.configurations vs (openConds m) cap budget = .ok cs) :
    ∃ ρ ∈ cs, compileWat o mode src =
      ((specialize cfgEnv (Conditions.apply vs ρ m)).mapError Error.specialize >>= toWat o mode) := by
  obtain ⟨ρ, hρ, hfe, hres⟩ := frontEnd_full hparse hscan hA henv hu hconf
  refine ⟨ρ, hρ, ?_⟩
  simp only [compileWat, hfe]
  cases hs : specialize cfgEnv (Conditions.apply vs ρ m) with
  | error e => rfl
  | ok mc =>
    have hmc := hres mc hs
    simp [Except.mapError, bind, Except.bind, hmc]

theorem compile_full (hparse : parseBytes src = .ok m)
    (hscan : (openConds m).foldlM Conditions.scan [] = .ok vs)
    (hA : Conditions.Assigns vs o.defines) (henv : o.defines ≠ [])
    (hu : Conditions.occUnwalkedModule m = [])
    (hconf : Conditions.configurations vs (openConds m) cap budget = .ok cs) :
    ∃ ρ ∈ cs, compile o src =
      ((specialize cfgEnv (Conditions.apply vs ρ m)).mapError Error.specialize >>= fun mc =>
        toOutput o mc >>= fun out => (Binary.outputBytes out).mapError Error.encode) := by
  obtain ⟨ρ, hρ, hfe, hres⟩ := frontEnd_full hparse hscan hA henv hu hconf
  refine ⟨ρ, hρ, ?_⟩
  simp only [compile, hfe]
  cases hs : specialize cfgEnv (Conditions.apply vs ρ m) with
  | error e => rfl
  | ok mc =>
    have hmc := hres mc hs
    simp [Except.mapError, bind, Except.bind, hmc]

end

end Silmaril.Proofs.Wasm.Wax.Full.DashD
