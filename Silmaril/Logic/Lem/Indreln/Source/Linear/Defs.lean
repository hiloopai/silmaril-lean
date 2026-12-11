module

public import Silmaril.Logic.Lem.Indreln.Source.Defs

/-! # Linear inductive relation groups

Linearity counts same-group calls in each premise. Predicates from
earlier declarations, including inductively defined ones, are tests.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source
open Core

/-- Count whole conjuncts headed by a member. This is only a
measure on positive premises. It does not check positivity. -/
def callCount (names : List String) : Surface.ExprNode → Nat
  | .ident p => if p.root.val ∈ names then 1 else 0
  | .app ⟨_, f⟩ _ | .paren ⟨_, f⟩ | .block ⟨_, f⟩ => callCount names f
  | .binop ⟨_, l⟩ op ⟨_, r⟩ => if op.val = "&&" then callCount names l + callCount names r else 0
  | _ => 0

def Linear (rs : List Surface.Relation) (rules : List Surface.Rule) : Prop :=
  ∀ k : Fin rules.length, callCount (List.ofFn (memberNames rs)) (rules.get k).premise.val ≤ 1

instance (rs rules) : Decidable (Linear rs rules) := by unfold Linear; infer_instance

namespace Linked
variable {E : Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked E w s rs rules) {T : TypeModel} (M : Model w.frag) (δ : TyEnv b.ps.length)

/-- An instance of a source clause with all its tests enabled. Record
the exact required child facts and the resulting head, including the
member index and the entire typed tuple at each position. -/
def Produces (children : List (Fact T b.sig δ)) (head : Fact T b.sig δ) : Prop :=
  ∃ k ρ, Generation.guards M δ ρ (b.clauses k).premise = true ∧
    (Generation.calls (b.clauses k).premise).map (fun a => a.fact M δ ρ) = children ∧
    (b.clauses k).head.fact M δ ρ = head

/-- A path starts with an enabled zero-child clause. Each extension
supplies precisely the preceding fact to an enabled one-child clause. -/
def Reachable (head : Fact T b.sig δ) : Prop :=
  ∃ seed, b.Produces M δ [] seed ∧ Relation.ReflTransGen (fun x y => b.Produces M δ [x] y) seed head

end Linked
end Silmaril.Logic.Lem.Indreln.Source
