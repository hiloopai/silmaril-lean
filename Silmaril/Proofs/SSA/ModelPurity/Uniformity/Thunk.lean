module

public import Silmaril.SSA.ModelPurity.Uniformity.Defs
public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
import Silmaril.SSA.Krishnaswami.Cat.KForm.Thms

/-!
The last remark of Neel Krishnaswami's *SSA v2* §8.12 in an arbitrary base.
The thunk variable ranges over the enriched hom, including its generic element.
-/

public section

namespace Silmaril.SSA.ModelPurity.Proofs

open _root_.SSA EEC CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {S : Sig} {M : ElgotModel V} (I : EEC.Interp S M) (B : VTy S.Base)

theorem runThunk_toK :
    Model.toK (I.ret (.ret .unit)) (I.ret (.ret B)) (I.interpC (runThunk B)) =
      fst (I.ctx [.U (.F B)]) (𝟙_ V) ≫ snd (𝟙_ V) (I.vt (.U (.F B))) := by
  simp only [runThunk, Cmp.force, EEC.Interp.interpC, EEC.Interp.interpV,
    EEC.Interp.var_s, EEC.Interp.var_z, M.id_comp]
  change Model.toK (Model.Copow.free _ _ _) (Model.Copow.free _ _ _) (M.cocur _) = _
  rw [Model.toK_cocur, Model.toK₀_free]

theorem runThunk_pure_iff :
    (∃ w, Model.toK (I.ret (.ret .unit)) (I.ret (.ret B)) (I.interpC (runThunk B)) = M.Kd.pure w) ↔
      ∃ r : I.vt (.U (.F B)) ⟶ I.vt B, r ≫ M.inn (I.vt B) M.I = 𝟙 _ := by
  let X := I.vt (.U (.F B))
  let π := fst (𝟙_ V ⊗ X) (𝟙_ V) ≫ snd (𝟙_ V) X
  let j := lift (lift (toUnit X) (𝟙 X)) (toUnit X)
  have inv : j ≫ π = 𝟙 X := by simp [π, j]
  rw [runThunk_toK]
  change (∃ w, π = w ≫ M.inn (I.vt B) M.I) ↔ _
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨j ≫ w, by rw [Category.assoc, ← hw, inv]⟩
  · rintro ⟨r, hr⟩
    exact ⟨π ≫ r, by rw [Category.assoc, hr, Category.comp_id]⟩

end Silmaril.SSA.ModelPurity.Proofs
