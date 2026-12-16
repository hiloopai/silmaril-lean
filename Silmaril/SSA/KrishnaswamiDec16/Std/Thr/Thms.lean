module

public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Specs.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Thr.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The model of threads -/

variable (𝔸) in
/-- The model of threads of the standard model. -/
@[reducible] def thrD16 : Ref.ThrModelD16 (modelD16 𝔸) where
  Fml := Fml 𝔸
  sem := Fml.sem
  sem_smul := fun π φ p hp => Body.sem_smul π φ.body p hp
  lvl := Fml.lv
  lvl_smul := fun _ _ => rfl
  tid := SBase.tid
  tidN := ⟨fun a => a, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lck := SBase.lck
  lckN := ⟨fun a => a, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

instance : Nonempty (thrD16 𝔸).Fml := ⟨⟨.emp, 0⟩⟩

/-- Every formula of the model of threads is precise. -/
theorem thr_preciseD16 (φ : (thrD16 𝔸).Fml) : Precise (thrD16 𝔸).sem φ := precise φ

/-- No formula of the model of threads has a held cell. -/
theorem thr_noHeldD16 (φ : (thrD16 𝔸).Fml) : ∀ p ∈ (thrD16 𝔸).sem φ, NoHeld p := noHeld φ

end Std

end SSA
