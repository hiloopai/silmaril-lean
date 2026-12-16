module

public import Silmaril.SSA.MixedDesignations.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.RulesStep.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Ref.RulesStep.Thms

/-! The isolated instruction contract carries its ghost parameter type,
both predicates and their equivariance proofs unchanged. -/

@[expose] public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B W} {T : ThrModel I N}

abbrev packSpec {k : S.EOp} (s : Spec I k) : Guarded.Ref.Spec (pack I) k :=
  ⟨s.G, s.pre, s.post, s.pre_smul, s.post_smul⟩

abbrev indexSpec {k : S.EOp} (s : Guarded.Ref.Spec (pack I) k) : Spec I k :=
  ⟨s.G, s.pre, s.post, s.pre_smul, s.post_smul⟩

theorem pack_indexSpec {k : S.EOp} (s : Guarded.Ref.Spec (pack I) k) :
    packSpec (indexSpec (I := I) s) = s := rfl

theorem index_packSpec {k : S.EOp} (s : Spec I k) : indexSpec (I := I) (packSpec s) = s := rfl

variable {Γ : Ctx S}

theorem pack_pre {k : S.EOp} (s : Spec I k) (v : Tm S .pure Γ (S.esrc k)) (e : Tm S .pure Γ s.G)
    (γ : I.env Γ) : ((packSpec s).preAt v e).sat γ = (s.preAt v e).sat γ := by
  simp only [Guarded.Ref.Spec.preAt, Spec.preAt, pack_val]

theorem pack_post {k : S.EOp} (s : Spec I k) (v : Tm S .pure Γ (S.esrc k)) (e : Tm S .pure Γ s.G)
    (γ : I.env (S.etrg k :: Γ)) : ((packSpec s).postAt v e).sat γ = (s.postAt v e).sat γ := by
  simp only [Guarded.Ref.Spec.postAt, Spec.postAt, pack_val]

theorem pack_handle (v : Tm S .pure Γ (.base N.tid)) (P : FmlIn T Γ) (γ : I.env Γ) :
    (Guarded.Ref.handle v (packFormula P)).sat γ = (handle v P).sat γ := by
  simp only [Guarded.Ref.handle, handle, pack_val]

theorem pack_cell (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1) (b : Bool)
    (v : Tm S .pure Γ (.base N.lck)) (P : FmlIn T Γ) (γ : I.env Γ) :
    (Guarded.Ref.cellA x hx hx' b v (packFormula P)).sat γ = (cellA x hx hx' b v P).sat γ := by
  simp only [Guarded.Ref.cellA, Guarded.Ref.cellAt, cellA, cellAt, pack_val]

end Silmaril.SSA.MixedDesignations
