module

public import Silmaril.SSA.ImplementationReset.Defs

/-! Typing the cache operations and the reset over Krishnaswami's heap. -/

public section

namespace SSA.Ref.ImplementationReset.Proofs

open Nom SepAlg SSA.Std RepresentationHavoc RepresentationHavoc.Cache

noncomputable section

private theorem read_data (hide : Bool) :
    Der (theory hide) effects (.reg .tot middle (load data) start Fx.none) := by
  apply Der.subEffectReg (ε := Fx.both (actFx .read) Fx.none) _ (Fx.le_none _)
  refine Der.op (Sg := theory hide) (𝓔 := effects) (f := SEOp.read) (ε := Fx.none) data zero (F := ptAny slot) ?_
  refine .conseq (.app .stoup (.var .z) (Fx.le_refl Fx.none)) ?_
  rintro ⟨γ, x⟩ w ⟨h, g, ⟨e, hh⟩, hg, j⟩
  refine ⟨h, g, ⟨hh, ?_⟩, hg, j⟩
  change M.val (.var .z : Value (.base .val :: inputs)) (γ, x) = M.val zero γ
  rw [Model.val_var]
  exact e

private theorem refresh_slot (hide : Bool) :
    Der (theory hide) effects (.lab .tot middle (refresh slot) middle) := by
  let a : sig.Ty := .base .val
  let Z : Assn M (a :: inputs) := (pt data zero).wk.and (Assn.eqTop zero)
  let v : Tm sig .pure (a :: inputs) (sig.esrc SEOp.write) := .pair slot.wk (.var .z)
  refine Der.lam (𝓔 := effects) (ε := Fx.none) ?_
  apply Der.subEffectReg (ε := Fx.both (actFx .write) Fx.none) _ (Fx.le_none _)
  refine .conseq (Der.op (Sg := theory hide) (𝓔 := effects) (f := SEOp.write)
    (ε := Fx.none) v .unit (F := Z) ?_) ?_
  · refine .conseq (.app .stoup (.var (.s .z)) (Fx.le_refl Fx.none)) ?_
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨h, g, hh, ⟨hg, e⟩, j⟩
    change h = Heap.single (M.val v (γ, x)).1 (M.val v (γ, x)).2 at hh
    refine ⟨g, h, ⟨hg, ?_⟩, ⟨x, ?_⟩, join_comm j⟩
    · change M.val (.var (.s .z) : Value (.unit :: a :: inputs)) ((γ, x), y) = M.val zero γ
      change x = M.val zero γ at e
      simpa only [Model.val_var, Model.var] using e
    · change h = Heap.single (M.val slot γ) x
      simpa only [v, Model.val, Tm.wk, Model.val_ren, M.renEnv_wk, Model.var] using hh
  · rintro ⟨γ, x⟩ w ⟨h, g, hh, ⟨y, hg⟩, j⟩
    refine ⟨g, h, ⟨y, ?_⟩, hh, join_comm j⟩
    change g = Heap.single (M.val v (γ, x)).1 y
    simpa only [v, Model.val, Tm.wk, Model.val_ren, M.renEnv_wk] using hg

theorem endpoints (hide : Bool) :
    Der (theory hide) effects (.reg .tot middle left start Fx.none) ∧
    Der (theory hide) effects (.reg .tot middle right start Fx.none) := by
  refine ⟨.sletReg (refresh_slot hide) (read_data hide), .conseq (.app .stoup zero (Fx.le_refl Fx.none)) ?_⟩
  rintro γ w ⟨h, g, hh, hg, j⟩
  exact ⟨h, g, ⟨hh, rfl⟩, hg, j⟩

theorem reset_typed (hide : Bool) (P : Assn M (.base .val :: inputs)) :
    let L := represented (.arr _ P Fx.none) (layout slot)
    Der (theory hide) effects (.lab .part L reset L) := by
  let Q : Assn M (.base .val :: inputs) := (ptAny slot).wk
  let out : LTyR M inputs result := .arr _ P Fx.none
  let both : LTyR M inputs result := .arr _ (P.star Q) Fx.none
  have fill : Der (theory hide) effects (.lab .part both (gate true (layout slot) .stoup) out) := by
    refine Der.lam (𝓔 := effects) (ε := Fx.none) ?_
    refine .subEffectReg (Der.inhale (𝓔 := effects) (ε := Fx.none) ?_) (Fx.le_none _)
    refine .conseq (.app .stoup (.var (.s .z)) (Fx.le_refl Fx.none)) ?_
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨h, g, hh, hg, j⟩
    change w ∈ (P.star Q).sat (γ, M.val (.var (.s .z) : Value (.unit :: .base .val :: inputs)) ((γ, x), y))
    rw [Model.val_var]
    exact ⟨g, h, hg, hh, join_comm j⟩
  refine .sletLab fill (Der.lam (𝓔 := effects) (ε := Fx.none) ?_)
  refine .conseq (.subEffectReg (Der.exhale (𝓔 := effects) (ε := Fx.none) (F := P) .unit ?_ ?_) (Fx.le_none _)) ?_
  · exact fun δ => layout_precise slot δ.1 δ.2
  · refine .conseq (.app .stoup (.var (.s .z)) (Fx.le_refl Fx.none)) ?_
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨hw, _⟩
    change w ∈ P.sat (γ, M.val (.var (.s .z) : Value (.unit :: .base .val :: inputs)) ((γ, x), y))
    rw [Model.val_var]
    exact hw
  · exact fun _ _ ⟨h, g, hh, hg, j⟩ => ⟨g, h, hg, hh, join_comm j⟩

end
end SSA.Ref.ImplementationReset.Proofs
