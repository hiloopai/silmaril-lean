module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Defs

/-! # Restriction and inclusion of primitive relations on finite CFG paths -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Relational

open Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
open Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational
open CategoryTheory Silmaril.Isotope Semantics
open Isotope.Institution (InstrSig)
open Isotope.Institution.Relational (Model)

universe v

variable {τ ε : Type} [TypeFormers τ] {D : τ → Type v}
  [ProductModel D] [UnitModel D] [CoproductModel D] {P Q : InstrSig τ ε}
  {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A : τ}

private theorem operand_reduct (g : P ⟶ Q) (M : Model D Q) (x : Argument P β A) :
    operand M (x.map g) = operand (M.reduct g) x := by
  unfold operand Argument.map
  rw [Equiv.apply_symm_apply]
  funext ρ y
  exact propext (Isotope.Institution.Relational.LetCase.denoteRelation_translate g M _ _ ρ y)

theorem returns_reduct (g : P ⟶ Q) (M : Model D Q) (a : Binary P β L) :
    returns M (a.map g) = returns (M.reduct g) a := by
  rcases a with ⟨r, d⟩
  induction d with
  | br i h d => exact congrArg (jump i) (operand_reduct g M ⟨⟨_, h⟩, d⟩)
  | let₁ h d b ih => exact congrArg₂ bind (operand_reduct g M ⟨⟨_, h⟩, d⟩) ih
  | let₂ h d b ih => exact congrArg₂ unpack (operand_reduct g M ⟨⟨_, h⟩, d⟩) ih
  | case h d l r il ir => exact congr (congrArg₂ branch (operand_reduct g M ⟨⟨_, h⟩, d⟩) il) ir
  | cfg R e b ie ib => exact congrArg₂ (loop R) ie (funext ib)

variable {M N : Model D P}

open LetCase.LocallyNameless

private theorem eval_mono (f : M ⟶ N) {Γ : Ctx Empty τ} {a : Tm Empty P.Instr n}
    (d : Derivation P.Instr Γ β a A) :
    ∀ γ ρ y, d.denoteRelation D M γ ρ y → d.denoteRelation D N γ ρ y := by
  induction d with
  | fv | bv | unit | abort => exact fun _ _ _ h => h
  | op _ ih =>
    rintro γ ρ y ⟨a, ha, hy⟩
    exact ⟨a, ih γ ρ a ha, f.down _ _ _ hy⟩
  | let₁ _ _ ia ib | let₂ _ _ ia ib =>
    rintro γ ρ y ⟨a, ha, hy⟩
    exact ⟨a, ia γ ρ a ha, ib γ _ y hy⟩
  | pair _ _ ia ib =>
    rintro γ ρ y ⟨a, ha, b, hb, hy⟩
    exact ⟨a, ia γ ρ a ha, b, ib γ ρ b hb, hy⟩
  | inl _ ih | inr _ ih =>
    rintro γ ρ y ⟨a, ha, hy⟩
    exact ⟨a, ih γ ρ a ha, hy⟩
  | case _ _ _ ie il ir =>
    rintro γ ρ y ⟨e, he, hy⟩
    refine ⟨e, ie γ ρ e he, ?_⟩
    split at hy
    · exact il γ _ y hy
    · exact ir γ _ y hy

private theorem operand_mono (f : M ⟶ N) (x : Argument P β A) :
    ∀ ρ y, operand M x ρ y → operand N x ρ y :=
  eval_mono f (Argument.positional P β A x).2 _

theorem returns_mono (f : M ⟶ N) (a : Binary P β L) :
    ∀ ρ z, returns M a ρ z → returns N a ρ z := by
  rcases a with ⟨r, d⟩
  induction d with
  | br i h x =>
    rintro ρ z ⟨v, hv, hz⟩
    exact ⟨v, operand_mono f ⟨⟨_, h⟩, x⟩ ρ v hv, hz⟩
  | let₁ h x _ ib | let₂ h x _ ib =>
    rintro ρ z ⟨v, hv, hz⟩
    exact ⟨v, operand_mono f ⟨⟨_, h⟩, x⟩ ρ v hv, ib _ z hz⟩
  | case h x _ _ il ir =>
    rintro ρ z ⟨v, hv, hz⟩
    refine ⟨v, operand_mono f ⟨⟨_, h⟩, x⟩ ρ v hv, ?_⟩
    split at hz
    · exact il _ z hz
    · exact ir _ z hz
  | cfg R _ _ ie ib =>
    rintro ρ z (h | ⟨s, hs, tail⟩)
    · exact .inl (ie _ _ h)
    · exact .inr ⟨s, ie _ _ hs, Relation.Iterates.mono (fun (i : Output D R) _ => ib i.1 _ _) tail⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Relational
