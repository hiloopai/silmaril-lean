module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Trees
public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Signature.Thms
public import Silmaril.Semantics.ITree.Trace.Silence.Thms
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trees

/-! # Ordered observations before and after lowering a nested region -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive)
open Silmaril.Elgot.ITree CategoryTheory

universe u v w z
variable {Φ : Type u} {α : Type v} {F : Type w → Type w} {p : Profile}
  (h : Primitive F Φ α) (env : Env α)

theorem expr_tree (a : Expr p Φ) :
    (trees h).expr env a = LambdaSSA.Semantics.Interaction.term h env a.expand :=
  Proofs.SSA.IndexedLambdaSSA.Nested.expr_tree h env a

/-- Equality includes every reply continuation, at any graph depth. -/
theorem region_tree (r : Region p Φ) :
    (trees h).region env r = LambdaSSA.Semantics.Interaction.region h env r.expand :=
  Proofs.SSA.IndexedLambdaSSA.Nested.region_tree h env r

theorem quote_tree (p : Profile) (r : LambdaSSA.Region Φ) :
    (trees h).region env (Region.quote p r) = LambdaSSA.Semantics.Interaction.region h env r := by
  rw [region_tree, Region.expand_quote]

theorem trace_iff (r : Region p Φ) (t : Trace F (Jump α)) :
    HasTrace ((trees h).region env r) t ↔
      HasTrace (LambdaSSA.Semantics.Interaction.region h env r.expand) t := by
  rw [region_tree]

/-- This endpoint means no visible root. On malformed inputs it need
not represent an infinite execution. -/
theorem silence_iff (r : Region p Φ) (t : ExchangePath F) :
    SilentAfter ((trees h).region env r) t ↔
      SilentAfter (LambdaSSA.Semantics.Interaction.region h env r.expand) t := by
  rw [region_tree]

/-- Compare a separately supplied binary candidate by mutual inclusion
of finite reply-indexed traces. -/
theorem tree_candidate_iff (r : Region p Φ) (c : LambdaSSA.Region Φ) :
    (trees h).region env r = LambdaSSA.Semantics.Interaction.region h env c ↔
      TraceLE (LambdaSSA.Semantics.Interaction.region h env r.expand) (LambdaSSA.Semantics.Interaction.region h env c) ∧
      TraceLE (LambdaSSA.Semantics.Interaction.region h env c) (LambdaSSA.Semantics.Interaction.region h env r.expand) := by
  rw [region_tree, eq_iff_traceLE]

theorem tree_reduct {Ψ : Type z} (f : Ψ → Φ) (r : Region p Ψ) :
    (trees h).region env (r.mapInstr f) = (trees (fun op => h (f op))).region env r := by
  rw [region_tree, Region.expand_mapInstr, region_tree, LambdaSSA.Semantics.Interaction.region_mapInstr]

theorem tree_reindex {S T : Silmaril.Elgot.ITree.Signature.{w}} (f : S ⟶ T) (g : Primitive S.Event Φ α) (r : Region p Φ) :
    f.tree id ((trees g).region env r) =
      (trees (fun op arg => f.tree id (g op arg))).region env r := by
  rw [region_tree, region_tree, LambdaSSA.Semantics.Interaction.region_reindex]

end Silmaril.SSA.IndexedLambdaSSA.Nested
