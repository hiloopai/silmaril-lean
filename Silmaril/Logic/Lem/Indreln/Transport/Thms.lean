module

public import Silmaril.Logic.Lem.Core.Institution.Defs
public import Silmaril.Logic.Lem.Indreln.Transport.Defs
public import Silmaril.Logic.Lem.Indreln.Compile.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Transport

/-! # Satisfaction under a change of imports

The symbol map preserves schemes. Both blocks use the same relation
signature and carriers. No injectivity or rule simulation is required.
-/

public section

namespace Silmaril.Logic.Lem.Indreln

open Core

variable {F G H : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  (f : Hom F G)

@[simp] theorem Block.map_id (B : Block F σ) : B.map (Hom.id F) = B :=
  Proofs.map_id B

theorem Block.map_comp (g : Hom G H) (B : Block F σ) : B.map (f.comp g) = (B.map f).map g :=
  Proofs.map_comp f g B

variable {T : TypeModel} (M : Model G) (δ : TyEnv n)

theorem Atom.fact_map (a : Atom F σ Γ) (ρ : Env δ Γ) :
    (a.map f).fact M δ ρ = a.fact (M.reduct f) δ ρ :=
  Proofs.fact_map f M δ a ρ

variable (B : Block F σ)

theorem Block.closed_map (X : Relations T σ δ) :
    (B.map f).Closed M δ X ↔ B.Closed (M.reduct f) δ X :=
  Proofs.closed_map f M δ B X

theorem Block.denotes_map : (B.map f).denotes M δ = B.denotes (M.reduct f) δ :=
  Proofs.denotes_map f M δ B

theorem Compile.reduct_map :
    (Compile.extend (B.map f) M).reduct (liftHom σ f) = Compile.extend B (M.reduct f) :=
  Proofs.reduct_map f M B

/-- All Core assertions over the extended fragment, including higher-order
uses of the new symbols, satisfy the reduct law in the generated models. -/
theorem Compile.holds_map (p : Sentence (F.sum (declarations σ))) :
    (p.map (liftHom σ f)).holds ⟨T, Compile.extend (B.map f) M⟩ ↔
      p.holds ⟨T, Compile.extend B (M.reduct f)⟩ := by
  rw [Sentence.holds_map, Interpretation.reduct, reduct_map]

end Silmaril.Logic.Lem.Indreln
