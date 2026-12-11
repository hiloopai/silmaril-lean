module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Model
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Mutual.Coherence
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Mutual.Induction

/-! # Simultaneous induction over all nested applications -/

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual
open Core
open Positive.Branching (Labels)
variable {H : Header} {G : Group H} {L : Labels G nested} {D : TypeModel}
  (h : L.Realizes D) (ν : Sizes H.lengths) (δ : TyEnv H.params) (σ : Shape.Sub H)

theorem denote_sub (e : Shape H) :
    (e.type ν).denote (arguments D ν δ σ) = ((Shape.sub σ e).type ν).denote δ :=
  Proofs.denote_sub σ D ν δ e

/-- The induction hypothesis refers to the actual argument. Changing
assignment transports its type but cannot permute its values. -/
theorem rebase_eq (e : Shape H) (x : Val (arguments D ν δ σ) (e.type ν)) :
    rebase h ν δ σ e x = cast (congrArg HOL.Pointed.carrier (denote_sub ν δ σ e)) x :=
  (expand h ν δ (Shape.sub σ e)).symm_apply_eq.mpr
    (Proofs.child_expand σ ν δ h e x _ (cast_heq _ _).symm)

theorem expand_make (i : H.Index) (c : G.Tag i) (xs : Curried.Args (arguments D ν δ σ) (L.args ν i c)) :
    expand h ν δ (.app i σ) (h.make ν (arguments D ν δ σ) i c xs) =
      .node i σ c (fun j => child h ν δ σ (slot L i c j) (xs j)) :=
  Proofs.expand_make h ν δ i σ c xs

theorem make_iff (i : H.Index) (c : G.Tag i) (xs : Curried.Args (arguments D ν δ σ) (L.args ν i c))
    (x : Val δ ((Shape.app i σ).type ν)) :
    x = h.make ν (arguments D ν δ σ) i c xs ↔
      expand h ν δ (.app i σ) x = .node i σ c (fun j => child h ν δ σ (slot L i c j) (xs j)) := by
  rw [← expand_make h ν δ σ i c xs]
  exact (expand h ν δ (.app i σ)).injective.eq_iff.symm

/-- Constructor closure both suffices and is necessary at every
shape. Children may have larger type expressions than the parent. -/
theorem induction_iff (P : Predicate D ν δ) :
    Closed h ν δ P ↔ ∀ e x, P e x :=
  ⟨Proofs.inductionOn h ν δ P, fun all => ⟨fun k => all (.var k), fun i ts _ _ _ => all (.app i ts) _⟩⟩

include h in
/-- Later models need only preserve the meanings of these heads. -/
theorem realizes_of {J : TypeModel} (kept : ∀ i, J.interpret (H.head i) = D.interpret (H.head i)) :
    L.Realizes J := fun i ν δ => (congrArg (fun f => (f ν δ).carrier) (kept i)).trans (h i ν δ)

end Silmaril.Logic.Lem.Datatype.Nested.Mutual
