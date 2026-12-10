module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype

@[expose] public section

/-! # Existence and structural laws of named datatype interpretations -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype

open Lem
open Lem.Datatype (Group Header Sizes Field)

variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {O : TypeOps}
  {p : Mapping.Plan} {B : Library O} {S : Signature O} (b : Bindings G ν p B S)

theorem Bindings.injective : Function.Injective b.link.name :=
  Proofs.Logic.HOL4.FromLem.Datatype.injective b

/-- An interpretation of the qualified declarations exists simultaneously
at all ground instances. This places no laws on other imported symbols. -/
theorem realized (ok : G.Checked) (I : Core.TypeModel) (sep : B.Separated) :
    ∃ N : Model S, @Standard _ (ok.install I) B N.families ∧
      Agrees b.link (@Core.Model.reduct (ok.install I) _ _ (includeCtors G ν) (ok.realizes I).model) N := by
  obtain ⟨H, std⟩ := realize_types sep (ok.install I)
  obtain ⟨N, e, a⟩ := realize std b.injective (@Core.Model.reduct (ok.install I) _ _ (includeCtors G ν) (ok.realizes I).model)
  exact ⟨N, e.symm ▸ std, a⟩

variable {T : Core.TypeModel} (h : G.Realizes T) (N : Model S)
  (std : Standard B N.families) (σ : Fin H.params → Ty O 0)

/-- At this instance every named value must implement the corresponding
curried constructor. This condition is independent of later program terms. -/
def Implements : Prop :=
  ∀ i c, HEq (N.value (b i c).route.target _ (b i c).declared σ)
    (h.model _ (.op ν i c .ctor) (params N.families σ))

theorem implements_of_agrees (a : Agrees b.link (h.model.reduct (includeCtors G ν)) N) :
    Implements b h N σ :=
  fun i c => a _ (.mk i c) σ

section Linked

variable {w : Elaboration.World} {M : Core.Model w.frag}
  (inc : Pattern.Includes M h.model) (i : H.Index) (c : G.Tag i)
  (decl : w.lookup (b i c).route.source = some ⟨_, inc.hom _ (.op ν i c .ctor)⟩)

/-- Recover the ordinary named-translation annotation when this constructor
has been installed in a larger linked world under the same canonical key. -/
def visible : Mapping.Visible p w B S (ctorScheme G ν i c) :=
  ⟨inc.hom _ (.op ν i c .ctor), (b i c).route, (b i c).listed, decl,
    (b i c).covers, (b i c).declared⟩

/-- Discharge the obligation at a constructor leaf of the named translation.
The type substitution is the one actually used at that occurrence. -/
theorem visible_agrees {n} (τ : Fin n → Ty O 0) (args : Fin H.params → Core.Ty n)
    (ok : Implements b h N (fun j => (ty B (args j)).subst τ)) :
    AgreesAt (Mapping.link p w B S) (M.reduct (Mapping.forget p w B S)) N τ
      ⟨_, visible b h inc i c decl, args⟩ := by
  apply (ok i c).trans
  exact heq_of_eq (congrFun (congrFun (congrFun inc.agrees.symm _) (.op ν i c .ctor)) _)

end Linked

variable (ok : Implements b h N σ)
include ok

theorem make_eq (i : H.Index) (c : G.Tag i) (xs) :
    make b N std σ i c xs = h.make ν (params N.families σ) i c xs := by
  unfold make
  erw [eq_of_heq ((cast_heq (value_ty std σ (G.ctorTy ν i c)) _).trans (ok i c))]
  exact h.ctor_eq _ _ _ _ _

theorem constructor_injective (i : H.Index) (c : G.Tag i) : Function.Injective (make b N std σ i c) :=
  fun _ _ e => h.make_injective ν _ i c (by simpa only [make_eq b h N std σ ok] using e)

theorem constructor_disjoint (i : H.Index) (c d : G.Tag i) (ne : c ≠ d) (xs ys) :
    make b N std σ i c xs ≠ make b N std σ i d ys := by
  rw [make_eq b h N std σ ok, make_eq b h N std σ ok]
  exact h.make_disjoint ν _ i c xs d ne ys

theorem exhaustive (i : H.Index) (x : Core.Val (params N.families σ) (H.self ν i)) :
    ∃ c xs, x = make b N std σ i c xs := by
  simp only [make_eq b h N std σ ok]
  exact h.exhaustive ν _ i x

theorem inductionOn (P : (i : H.Index) → Core.Val (params N.families σ) (H.self ν i) → Prop)
    (step : ∀ i c xs, (∀ j, Field.All ν _ P (G.field i c j) (xs j)) →
      P i (make b N std σ i c xs)) (i : H.Index) (x) : P i x := by
  simp only [make_eq b h N std σ ok] at step
  exact h.inductionOn ν _ P step i x

variable {R : H.Index → Type} (algebra : G.Algebra (H.values T ν (params N.families σ)) R)

theorem fold_equations : Equations b N std σ algebra (h.fold ν _ algebra) :=
  fun i c xs => by rw [make_eq b h N std σ ok]; exact h.fold_make ν _ algebra i c xs

/-- Proving the clauses for a candidate recursor suffices to identify
its entire function, including on nested recursive fields. -/
theorem fold_unique (f) (eqs : Equations b N std σ algebra f) :
    f = h.fold ν _ algebra := by
  apply h.fold_unique
  simpa only [Equations, make_eq b h N std σ ok] using eqs

theorem existsUnique_fold : ∃! f, Equations b N std σ algebra f :=
  ⟨_, fold_equations b h N std σ ok algebra, fold_unique b h N std σ ok algebra⟩

end Silmaril.Logic.HOL4.FromLem.Datatype
