module

public import Silmaril.Logic.Lem.Classes.Grouping.Spine
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Typed
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Spine

/-! # From typed source operands to the existing ordered dictionary search -/

public section
namespace Silmaril.Logic.Lem
open Core
open Elaboration (World Namespace)
open Elaboration.Shape (Locals)
open Reconstruction.Shape (Scoped)
variable {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {δ : Locals Γ} {a : Ty ps.length} {k j : TupleShape.Key a} {F : Fragment}

namespace Reconstruction.Shape
/-- The shared spine reader preserves operand order and wrappers.
For a plain named call, the grouped constraints are necessary and sufficient. -/
theorem typed_iff_call {e p xs known keys} (spine : Classes.Adapter.Spine e p xs)
    (free : ls.finIdxOf? p.root.val = none) :
    Typed known keys ns ps ordinary ls Γ δ e k ↔ Call known keys ns ps ls Γ δ p xs k :=
  Classes.Grouping.Proofs.call spine free

/-- Any two successful choices from refinements of the same rigid
operand agree on the entire restored factory tree. -/
theorem Tracks.choice_unique {G : Fragment} {get : Expression.Lookup G} {X : Expression.Forms ps}
    {e} {t : Expression.Tree get ns ps X ls Γ e a} {keys R} {cls} {rs : List (Classes.Entry F)}
    {p q : Classes.Evidence F ⟨cls, a⟩} (h : Tracks keys R t δ k) (other : Tracks keys R t δ j)
    (rigid : Rigid t) (hp : Classes.Grouping.Choice rs k.val p) (hq : Classes.Grouping.Choice rs j.val q) :
    p = q := hp.unique ((h.unique other rigid).symm ▸ hq)

end Reconstruction.Shape

/-- Use the exact constraints obtained from the source to compare
against the solver. This fixes both the arguments and the residual. -/
theorem Elaboration.Shape.Specialization.agreed {n} {s : Core.Scheme} {f : Elaboration.Shape.Scheme s}
    {σ : Fin s.arity → Ty n} {ds b expected τ t} (inst : Elaboration.Shape.Specialization f σ ds b expected)
    (fit : Elaboration.Shape.Fits f.val ds (expected.map Subtype.val) τ t) :
    τ = (fun i => (inst.args i).val) ∧ t = inst.result.val := Classes.Grouping.Proofs.agreed inst fit

namespace Classes
variable {n : Nat} {g : Goal n} {rs : List (Entry F)} {p : Evidence F g} {r : Entry F}

/-- Even after restoration, a chosen root must occur in the real
table and match the source key using its indexed head. -/
theorem Grouping.Choice.root_matches {shape} (h : Grouping.Choice rs shape p) (used : p.root = some r) :
    r ∈ rs ∧ ∃ σ : r.Args n, (Grouping.indexHead r.profile.spec.plain.body).subst σ = shape :=
  Grouping.Proofs.root_matches h used

/-- A tuple factory of the wrong width is impossible regardless of
priority, search depth and the arities of nested components. -/
theorem Grouping.Choice.tuple_width {xs ys}
    (h : Grouping.Choice rs (TupleShape.tuple ys) p) (used : p.root = some r)
    (head : Grouping.indexHead r.profile.spec.plain.body = TupleShape.tuple xs) :
    xs.length = ys.length := by
  obtain ⟨_, σ, eq⟩ := h.root_matches used
  exact Grouping.matching_arity (head ▸ eq)

theorem Grouping.Choice.source_width {cls} {q : Evidence F ⟨cls, a⟩} {es xs known keys}
    (src : Reconstruction.Shape.Typed known keys ns ps Reconstruction.Shape.ordinary ls Γ δ (.tuple es) k)
    (h : Grouping.Choice rs k.val q) (used : q.root = some r)
    (head : Grouping.indexHead r.profile.spec.plain.body = TupleShape.tuple xs) :
    xs.length = es.length := by
  obtain ⟨ys, len, _, eq⟩ := src.tuple_shape
  exact ((eq ▸ h).tuple_width used head).trans len

namespace Adapter
variable {w : World} {ctx : Context}

theorem Domains.grouping {b xs ds}
    (h : Domains (Scoped w ns ps ls Γ) δ b xs ds a) :
    Domains (Elaboration.Shape.Of w ns ps ls Γ) δ b xs ds a := Grouping.Proofs.domains h

/-- Discharge the adapter's input obligations in the same public
view, keeping the specialization, evidence, output and premises. -/
theorem KeyedApplication.grouping {e t cs}
    (h : KeyedApplication w ctx ns ps ls Γ (Scoped (Link.view w (ctx.names w)) ns ps ls Γ) δ e k t cs) :
    KeyedApplication w ctx ns ps ls Γ (Inputs w ctx ns ps ls Γ) δ e k t cs :=
  Grouping.Proofs.application h

end Adapter
end Classes
end Silmaril.Logic.Lem
