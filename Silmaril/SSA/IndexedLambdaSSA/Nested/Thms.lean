module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Scopes
public import Silmaril.SSA.IndexedLambdaSSA.Nested.Boundary
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Boundary

/-!
# Nested indexed λSSA and its binary presentation

New Silmaril results for **Neel Krishnaswami**'s *λ_SSA, ordinary
SSA, and the label calculus* and the semantics of **Jad Ghalayini and
Neel Krishnaswami**. See `docs/projects/compilers/indexed-lambda-ssa-nested.md`.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)

universe u v w
variable {α : Type v} {σ : Type w} {E : Type u → Type u}

/-- Exact inverse on the image of canonical quotation. For arbitrary
spellings use `(Region.presentation p).equiv` on classes instead. -/
def canonical (p : Profile) (Φ : Type u) :
    {r : Region p Φ // Region.quote p r.expand = r} ≃ LambdaSSA.Region Φ where
  toFun r := r.val.expand
  invFun c := ⟨Region.quote p c, by rw [Region.expand_quote]⟩
  left_inv r := Subtype.ext r.property
  right_inv := Region.expand_quote p

/-- Nominal trace equations imply outcome equations in the same model. -/
theorem Linked.outcomes {τ ε : Type} {P : Isotope.Institution.InstrSig τ ε} {p : Profile}
    (M : Typed.Model α σ P) {a b : Region p P.Instr}
    (h : Linked.written M a = Linked.written M b) (env : Env α) :
    (Typed.machine M).region env a = (Typed.machine M).region env b := by
  rw [Typed.machine_eq, Typed.machine_eq]
  rw [Linked.written_eq, Linked.written_eq] at h
  exact Trace.native_of_traces (congrFun h env)

namespace Boundary

/-- Even the exact typed source interfaces agree. Observing a pending
request distinguishes these programs under *every* primitive model. -/
theorem separated (M : Typed.Model Unit Unit sig) :
    Linked.written M (call true).val ≠ Linked.written M (call false).val :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Boundary.separated M

theorem same_outcomes (env : Env Unit) :
    (Typed.machine off).region env (call true).val = (Typed.machine off).region env (call false).val := rfl

/-- Literal relabelling destroys the distinction. No choice of source
model on these carriers can reflect nominal trace equality here. -/
theorem no_nominal_reduct (N : Typed.Model Unit Unit sig) :
    ¬ ∃ M : Typed.Model Unit Unit sig, ∀ a b : Institution.RegionSide .mixed sig idx,
      (Linked.written N (a.map collapse).val = Linked.written N (b.map collapse).val ↔
        Linked.written M a.val = Linked.written M b.val) := by
  rintro ⟨M, h⟩
  exact separated M ((h (call true) (call false)).mp rfl)

theorem same_tree (h : LambdaSSA.Semantics.Interaction.Primitive E Bool α) (env : Env α) :
    (trees h).region env bad = (trees h).region env spin :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Boundary.same_tree h env

theorem different_divergence (I : Bool → Value α → σ → Value α → σ → Prop)
    (F : Bool → Value α → σ → σ → Prop) (D : Bool → Value α → σ → Prop) (env : Env α) (s : σ) :
    ¬((runs I F D).region env bad).diverges s ∧ ((runs I F D).region env spin).diverges s :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Boundary.different_divergence I F D env s

theorem raw_noninjective : ¬ Function.Injective (Region.expand (p := .unaryBinary) (Φ := Bool)) :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Boundary.raw_noninjective

end Boundary
end Silmaril.SSA.IndexedLambdaSSA.Nested
