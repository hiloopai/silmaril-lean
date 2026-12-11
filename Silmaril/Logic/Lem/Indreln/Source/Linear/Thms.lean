module

public import Silmaril.Logic.Lem.Indreln.Source.Linear.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Linear

/-! # Exact path semantics for linear groups of Lem predicates -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source
open Core

variable {E : Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule} {ps : List String}
  {m : Nat} {σ : Signature ps.length m} {c : Context w ps σ}

/-- The source count is exact for every admissible linking. -/
theorem RuleLinks.callCount {types r v} (h : RuleLinks c types r v) :
    (Generation.calls v.premise).length = Source.callCount (List.ofFn c.names) r.premise.val :=
  Proofs.count_rule h

/-- No finiteness, decidable equality or search assumptions. -/
theorem Linked.linear_iff (b : Linked E w s rs rules) {T : TypeModel} (M : Model w.frag)
    (δ : TyEnv b.ps.length) (hl : Linear rs rules) (i : Fin rs.length) (xs : Args T b.sig δ i) :
    xs ∈ b.block.denotes M δ i ↔ b.Reachable M δ ⟨i, xs⟩ :=
  Proofs.linear_iff b M δ hl i xs

namespace Adapter
variable {b : Linked (environment s) w s rs rules}

/-- Read the same path semantics in the installed primitive table. -/
theorem Interprets.linear_iff {Y : @Model w.types (fragment b)} (h : Interprets b Y)
    (hl : Linear rs rules) (δ : TyEnv b.ps.length) (i : Fin rs.length) (xs : Args w.types b.sig δ i) :
    letI := w.types
    Binders.applyPred (b.sig i).types (Y _ (.rel i) δ) xs = true ↔ b.Reachable w.runtime δ ⟨i, xs⟩ := by
  let _ := w.types
  rw [h.1 i δ, ← Compile.value_eq, Compile.eval_declaration]
  exact b.linear_iff w.runtime δ hl i xs

end Adapter
end Silmaril.Logic.Lem.Indreln.Source
