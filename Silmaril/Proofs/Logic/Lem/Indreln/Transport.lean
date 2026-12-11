module

public import Silmaril.Logic.Lem.Indreln.Transport.Defs
public import Silmaril.Logic.Lem.Indreln.Compile.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Proofs

open Core

variable {F G : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  (f : Hom F G)

private theorem atom_id (a : Atom F σ Γ) : a.map (Hom.id F) = a := by
  cases a
  simp only [Atom.map, Term.map_id]

private theorem premise_id (p : Premise F σ Γ) : p.map (Hom.id F) = p := by
  induction p <;> simp only [Premise.map, Term.map_id, atom_id, *]

theorem map_id (B : Block F σ) : B.map (Hom.id F) = B := by
  have h : Rule.map (σ := σ) (Hom.id F) = id := by
    funext r
    cases r
    simp only [Rule.map, premise_id, atom_id, id_eq]
  cases B
  simp only [Block.map, h, List.map_id]

variable {H : Fragment} (g : Hom G H)

private theorem atom_comp (a : Atom F σ Γ) : a.map (f.comp g) = (a.map f).map g := by
  simp only [Atom.map, Term.map_comp]

private theorem premise_comp (p : Premise F σ Γ) : p.map (f.comp g) = (p.map f).map g := by
  induction p <;> simp only [Premise.map, Term.map_comp, atom_comp, *]

theorem map_comp (B : Block F σ) : B.map (f.comp g) = (B.map f).map g := by
  have h : Rule.map (σ := σ) (f.comp g) = Rule.map g ∘ Rule.map f := by
    funext r
    simp only [Function.comp_apply, Rule.map, premise_comp, atom_comp]
  simp only [Block.map, h, List.map_map]

variable {T : TypeModel} (M : Model G) (δ : TyEnv n)

theorem fact_map (a : Atom F σ Γ) (ρ : Env δ Γ) :
    (a.map f).fact M δ ρ = a.fact (M.reduct f) δ ρ := by
  simp only [Atom.map, Atom.fact, Term.eval_map]

private theorem holds_map (p : Premise F σ Γ) (X : Relations T σ δ) (ρ : Env δ Γ) :
    (p.map f).holds M δ X ρ ↔ p.holds (M.reduct f) δ X ρ := by
  induction p <;> simp only [Premise.map, Premise.holds, Term.eval_map, fact_map, *]

theorem closed_map (B : Block F σ) (X : Relations T σ δ) :
    (B.map f).Closed M δ X ↔ B.Closed (M.reduct f) δ X := by
  simp only [Block.Closed, Block.map, List.forall_mem_map, Rule.closed, Rule.map,
    holds_map, fact_map]

theorem denotes_map (B : Block F σ) :
    (B.map f).denotes M δ = B.denotes (M.reduct f) δ :=
  le_antisymm
    ((B.map f).induction M δ ((closed_map f M δ B _).mpr (B.closed_denotes _ _)))
    (B.induction _ _ ((closed_map f M δ B _).mp ((B.map f).closed_denotes M δ)))

theorem reduct_map (B : Block F σ) :
    (Compile.extend (B.map f) M).reduct (liftHom σ f) = Compile.extend B (M.reduct f) := by
  funext s c δ
  cases c with
  | inl c => rfl
  | inr c =>
      cases c with
      | rel i =>
          change Compile.extend (B.map f) M _ (Sum.inr (Symbol.rel i)) δ = _
          rw [Compile.extend_rel, Compile.extend_rel, denotes_map]

end Silmaril.Logic.Lem.Indreln.Proofs
