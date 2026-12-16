module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Thr.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The model of threads -/

variable (𝔸) in
/-- The model of threads of the standard model. -/
@[reducible] def thr : Ref.ThrModel (model 𝔸).toInterpretation thrDes where
  Fml := Fml 𝔸
  sem := Fml.sem
  sem_smul := fun π φ p hp => Body.sem_smul π φ.body p hp
  lvl := Fml.lv
  lvl_smul := fun _ _ => rfl
  tidN := ⟨fun a => a, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lckN := ⟨fun a => a, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

instance : Nonempty (thr 𝔸).Fml := ⟨⟨.emp, 0⟩⟩

/-- Every formula of the model of threads is precise. -/
theorem thr_precise (φ : (thr 𝔸).Fml) : Precise (thr 𝔸).sem φ := precise φ

/-- No formula of the model of threads has a held cell. -/
theorem thr_noHeld (φ : (thr 𝔸).Fml) : ∀ p ∈ (thr 𝔸).sem φ, NoHeld p := noHeld φ

end SC.Std

end SSA.Designated
