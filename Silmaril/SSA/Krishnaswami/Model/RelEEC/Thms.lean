module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms
public import Silmaril.SSA.Krishnaswami.Cat.Elgot.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.RelEEC

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelEEC.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# An Elgot model of EEC†: types and relations

The value category is the category of types.  The computation category has types as objects,
and a map from `P` to `Q` is a relation between them, so `hom P Q` is the type `P → Q → Prop`.
This is the category of relations, which is self-dual:

* products and coproducts are both disjoint unions;
* powers and copowers are both products, `A ⋔ Q = A × Q` and `A · P = A × P`;
* `I` and `R` are both the one-point type.

Both indexed Freyd categories `K_d` and `K_l` of this model are isomorphic to the relational
indexed Freyd category of `SSA/Model/Rel.lean`, and iteration is transported along the
isomorphisms.

The model shows that the axioms of an Elgot model are consistent.
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

theorem hom_ext' {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
  ext x; exact h x

theorem congr_app {X Y : Type u} {f g : X ⟶ Y} (h : f = g) (x : X) : f x = g x := by rw [h]

/-- The model of relations. -/
def relModel : Model (Type u) where
  Obj := Type u
  hom P Q := P → Q → Prop
  id P := ↾fun _ p q => p = q
  comp f g := ↾fun γ p r => ∃ q, f γ p q ∧ g γ q r
  reidx_comp _ _ _ := rfl
  id_comp f := by
    apply hom_ext'; intro γ; funext p q
    exact propext ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩
  comp_id f := by
    apply hom_ext'; intro γ; funext p q
    exact propext ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩
  assoc f g h := by
    apply hom_ext'; intro γ; funext p q
    exact propext ⟨fun ⟨r, ⟨r', h₁, h₂⟩, h₃⟩ => ⟨r', h₁, r, h₂, h₃⟩,
      fun ⟨r', h₁, r, h₂, h₃⟩ => ⟨r, ⟨r', h₁, h₂⟩, h₃⟩⟩
  I := PUnit
  R := PUnit
  prod P Q := P ⊕ Q
  pfst _ _ := ↾fun _ z p => z = Sum.inl p
  psnd _ _ := ↾fun _ z q => z = Sum.inr q
  pair f g := ↾fun γ p z => Sum.elim (f γ p) (g γ p) z
  pair_fst f₁ f₂ := by
    apply hom_ext'; intro γ; funext p q
    exact propext ⟨fun ⟨_, h, e⟩ => by subst e; exact h, fun h => ⟨Sum.inl q, h, rfl⟩⟩
  pair_snd f₁ f₂ := by
    apply hom_ext'; intro γ; funext p q
    exact propext ⟨fun ⟨_, h, e⟩ => by subst e; exact h, fun h => ⟨Sum.inr q, h, rfl⟩⟩
  pair_ext {Γ P Q₁ Q₂ f f'} h₁ h₂ := by
    exact hom_ext' fun γ => funext fun p => proof_rel_pair_ext (f γ p) (f' γ p)
      (congrFun (congrFun (congr_app h₁ γ) p)) (congrFun (congrFun (congr_app h₂ γ) p))
  top := PEmpty
  bang _ := ↾fun _ _ e => e.elim
  top_ext f f' := by
    apply hom_ext'; intro γ; funext p e; exact e.elim
  coprod P Q := P ⊕ Q
  cinl _ _ := ↾fun _ p z => z = Sum.inl p
  cinr _ _ := ↾fun _ q z => z = Sum.inr q
  copair g₁ g₂ := ↾fun γ z q => Sum.elim (fun p => g₁ γ p q) (fun p => g₂ γ p q) z
  inl_copair g₁ g₂ := by
    apply hom_ext'; intro γ; funext p q
    exact propext ⟨fun ⟨_, e, h⟩ => by subst e; exact h, fun h => ⟨_, rfl, h⟩⟩
  inr_copair g₁ g₂ := by
    apply hom_ext'; intro γ; funext p q
    exact propext ⟨fun ⟨_, e, h⟩ => by subst e; exact h, fun h => ⟨_, rfl, h⟩⟩
  copair_ext {Γ P₁ P₂ Q g g'} h₁ h₂ := by
    exact hom_ext' fun γ => proof_rel_copair_ext (g γ) (g' γ)
      (fun p => congrFun (congrFun (congr_app h₁ γ) p)) (fun p => congrFun (congrFun (congr_app h₂ γ) p))
  empty := PEmpty
  init _ := ↾fun _ e _ => e.elim
  empty_ext g g' := by
    apply hom_ext'; intro γ; funext e; exact e.elim
  pow A Q := A × Q
  ev _ _ := ↾fun a z q => z = (a, q)
  cur g := ↾fun γ p z => g (γ, z.1) p z.2
  cur_ev g := by
    apply hom_ext'; rintro ⟨γ, a⟩; funext p q
    exact propext ⟨fun ⟨_, h, e⟩ => by subst e; exact h, fun h => ⟨(a, q), h, rfl⟩⟩
  pow_ext {Γ A P Q f f'} h := by
    apply hom_ext'; intro γ; funext p ⟨a, q⟩
    exact proof_rel_projection (f γ p) (f' γ p) (a, q) (congrFun (congrFun (congr_app h (γ, a)) p) q)
  cop A P := A × P
  inn _ _ := ↾fun a p z => z = (a, p)
  cocur g := ↾fun γ z q => g (γ, z.1) z.2 q
  inn_cocur g := by
    apply hom_ext'; rintro ⟨γ, a⟩; funext p q
    exact propext ⟨fun ⟨_, e, h⟩ => by subst e; exact h, fun h => ⟨_, rfl, h⟩⟩
  cop_ext {Γ A P Q g g'} h := by
    apply hom_ext'; intro γ; funext ⟨a, p⟩ q
    exact proof_rel_injection (fun y => g γ y q) (fun y => g' γ y q) (a, p)
      (congrFun (congrFun (congr_app h (γ, a)) p) q)

/-- `K_d` of the model of relations is the relational indexed Freyd category. -/
def relEquivD : (relModel.{u}).Kd.Equiv (rel.{u}).toIndexedFreyd where
  fwd f := fun δ => {a | f δ PUnit.unit (a, PUnit.unit)}
  inv k := ↾fun δ _ z => z.1 ∈ k δ
  inv_fwd f := by
    apply hom_ext'; intro δ; funext ⟨⟩ ⟨a, ⟨⟩⟩; rfl
  fwd_inv _ := rfl
  fwd_reidx _ _ := rfl
  fwd_pure v := by
    funext δ; ext a
    exact ⟨fun h => congrArg Prod.fst h, fun h => congrArg (fun x => (x, PUnit.unit)) h⟩
  fwd_bind f g := by
    funext δ; ext b
    exact ⟨fun ⟨⟨a, ⟨⟩⟩, h₁, h₂⟩ => ⟨a, h₁, h₂⟩, fun ⟨a, h₁, h₂⟩ => ⟨(a, PUnit.unit), h₁, h₂⟩⟩
  fwd_case g₁ g₂ := by
    funext ⟨δ, z⟩; cases z <;> rfl

/-- `K_l` of the model of relations is the relational indexed Freyd category too. -/
def relEquivL : (relModel.{u}).Kl.Equiv (rel.{u}).toIndexedFreyd where
  fwd f := fun δ => {a | f δ (a, PUnit.unit) PUnit.unit}
  inv k := ↾fun δ z _ => z.1 ∈ k δ
  inv_fwd f := by
    apply hom_ext'; intro δ; funext ⟨a, ⟨⟩⟩ ⟨⟩; rfl
  fwd_inv _ := rfl
  fwd_reidx _ _ := rfl
  fwd_pure v := by
    funext δ; ext a
    exact ⟨fun h => congrArg Prod.fst h, fun h => congrArg (fun x => (x, PUnit.unit)) h⟩
  fwd_bind f g := by
    funext δ; ext b
    exact ⟨fun ⟨⟨a, ⟨⟩⟩, h₁, h₂⟩ => ⟨a, h₂, h₁⟩, fun ⟨a, h₁, h₂⟩ => ⟨(a, PUnit.unit), h₂, h₁⟩⟩
  fwd_case g₁ g₂ := by
    funext ⟨δ, z⟩; cases z <;> rfl

/-- The Elgot model of relations: iteration on both sides is reachability. -/
def relElgot : ElgotModel (Type u) where
  toModel := relModel
  itD := IterOn.ofEquiv rel relEquivD
  itL := IterOn.ofEquiv rel relEquivL

end TypeModel

end SSA
