module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Preservation
public import Silmaril.Logic.Lem.Numeric.Shallow.Targets

/-! # Compilation of an independently interpreted numeric source family -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Core (TypeModel)
open Elaboration (Frame World Namespace)
open HOL4.FromLem.Family (Vocabulary)
open Reconstruction.Expression

variable {T : TypeModel} {w : Frame} {ns : Namespace} {s : Signature} {ls : Locals s}
  {X : Forms s.params.types} {μ : Meanings (Vector.types T) X}
  {ν : Assignment s.params.sizes.length} {ok : Satisfies s.scheme.ranges ν}
  {e : Surface.ExprNode} {a : s.params.Ty} {u : Expr w.frag s.scheme.ranges (ctx ls) a}
  {M : @Core.Model (Vector.types T) w.frag}

/-- Use with `read_plain` or `read_qualified`. The same open syntax
tree works at every ordinary type and lexical value assignment. -/
theorem Reads.lower (h : Reads w.lookup ns M ok μ ls e u)
    (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T)) :
    letI := Vector.types T
    ∃ t : Tree w.lookup ns s.params.types (profile ns s ν X) (names ls) (context ν ls) e (a.erase ν),
      ∀ δ ρ, (u.lower D.hom V.hom ν ok).eval M δ ρ = t.denote M δ (direct ok μ δ) (env ν δ ls ρ) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun δ ρ => (u.eval_lower D V ν ok δ ρ).trans (ht δ ρ).symm⟩

variable {rhs : Surface.Expr} {spec : Option (Namespace × Surface.Scheme)}

/-- The induced HOL4 layouts and Isabelle table agree with one original
RHS, including all witnesses of otherwise invisible size parameters. -/
theorem plain_targets (b : Adapter.Body w ns rhs spec) (hd : w.types = Vector.types T)
    (D : @Pattern.Includes (Vector.types T) _ _ (w.runtimeAt hd) (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ (w.runtimeAt hd) (Vector.model T)) :
    letI := Vector.types T
    let sc := b.sig.scheme
    let batch := sc.definitions D.hom V.hom b.term
    ∃ t : Plain w ns b.sig, t.source = rhs ∧
      (∀ v stem, sc.hol4Values v stem batch (w.runtimeAt hd) = plainValue hd t) ∧
      sc.isabelleValues batch (w.runtimeAt hd) = plainValue hd t := by
  obtain ⟨t, src, eq⟩ := plain b hd
  exact ⟨t, src, fun v k => (Scheme.hol4_compile _ D V _ v k).trans eq.symm,
    (Scheme.isabelle_compile _ D V _).trans eq.symm⟩

variable {z : World} {i : Adapter.Constrained.Site z} {scope : Elaboration.Scope} {x : String}

theorem qualified_targets (b : Adapter.Constrained.Body i scope x rhs) (hd : z.types = Vector.types T)
    (V : @Pattern.Includes (Vector.types T) _ _ (z.runtimeAt hd) (Vector.model T)) :
    letI := Vector.types T
    let sc := b.sig.lower.scheme
    let batch := sc.definitions (z.dataIncludes i.enabled hd).hom V.hom b.term
    ∃ t : Qualified b.scope b.sig, t.source = rhs ∧
      (∀ v stem, b.sig.uncurry (sc.hol4Values v stem batch (z.runtimeAt hd)) =
        qualifiedValue hd (qualifiedData i hd) t) ∧
      b.sig.uncurry (sc.isabelleValues batch (z.runtimeAt hd)) = qualifiedValue hd (qualifiedData i hd) t := by
  obtain ⟨t, src, eq⟩ := qualified b hd
  exact ⟨t, src, fun v k => (congrArg b.sig.uncurry (Scheme.hol4_compile _ _ V _ v k)).trans eq.symm,
    (congrArg b.sig.uncurry (Scheme.isabelle_compile _ _ V _)).trans eq.symm⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning
