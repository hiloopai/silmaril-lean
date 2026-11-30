module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Erasure

open Silmaril.Elgot (Iterate iter)
open Silmaril.Elgot.ITree (diverge iterate)

universe u v w
variable {E : Type w → Type w} {Φ : Type v} {α : Type u}

theorem term_tree_proof (raw : Interaction.Primitive E Φ α) (env : Env α) (t : Tm Φ) :
    term diverge raw env t = Interaction.term raw env t := by
  induction t generalizing env with
  | var | unit => rfl
  | op _ _ ih | inl _ ih | inr _ ih | abort _ ih => simp only [term, Interaction.term, ih]
  | pair _ _ ihl ihr | let₁ _ _ ihl ihr => simp only [term, Interaction.term, ihl, ihr]
  | let₂ _ _ ihl ihr =>
    simp only [term, Interaction.term, ihl]
    exact bind_congr fun v => by cases v <;> first | rfl | exact ihr _
  | case _ _ _ ihe ihl ihr =>
    simp only [term, Interaction.term, ihe]
    exact bind_congr fun v => by cases v <;> first | rfl | exact ihl _ | exact ihr _

theorem region_tree_proof (raw : Interaction.Primitive E Φ α) (env : Env α) (r : Region Φ) :
    region diverge diverge raw env r = Interaction.region raw env r := by
  induction r generalizing env with
  | br => simp only [region, Interaction.region, term_tree_proof]
  | let₁ a b ih => simp only [region, Interaction.region, term_tree_proof, ih]
  | let₂ a b ih =>
    simp only [region, Interaction.region, term_tree_proof]
    exact bind_congr fun v => by cases v <;> first | rfl | exact ih _
  | case a l r ihl ihr =>
    simp only [region, Interaction.region, term_tree_proof]
    exact bind_congr fun v => by cases v <;> first | rfl | exact ihl _ | exact ihr _
  | cfg e n blocks ihe ihb =>
    simp only [region, Interaction.region, ihe, ihb]
    rfl

end Silmaril.Isotope.LambdaSSA.Semantics.Erasure
