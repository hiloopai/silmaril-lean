module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Thms
public import Silmaril.Logic.Lem.Recursion.Structural.Thms

/-! # Solving ordered recursive clauses by a checked demand group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
open Core Reconstruction.Expression

variable {D : TypeModel} {F : Fragment} {ps : List String} {k : Nat}
  {M : Model F}

/-- Each call decreases the structural rank. Its successor bounds
evaluation depth even when a key returns a function of more arguments. -/
def structuralInstance {n : Nat} {S : Signature n k} {u : Bodies F S} {δ : TyEnv n}
    (g : Group F S) (checked : g.structural = true) (same : step u M δ = g.step (m := Id) M) :
    Solution u M δ :=
  Solution.ofBound same (fun x => rank x + 1) fun x =>
    g.eval_isSome M δ (g.structural_decreases checked M δ) _ x (Nat.lt_succ_self _)

/-- When all names export the whole rigid scope, the executable tables
give one public model. Other schemes require an instance coherence proof. -/
def ofStructural {S : Signature ps.length k} {u : Bodies F S} (g : Group F S)
    (checked : g.structural = true) (same : ∀ δ, step u M δ = g.step (m := Id) M) :
    Family.Solution (Exports.shared ps S).instances u M :=
  let e := Exports.shared ps S
  let v : Model e.fragment := fun _ z => z.property ▸ (fun δ => env (g.evalStructural checked M δ) z.val)
  Family.ofInstances e (fun δ => structuralInstance g checked (same δ)) v fun δ =>
    funext fun z => congrFun (eq_of_heq (e.at_instance v z.1 δ)) z.2

namespace Matrix
variable {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Source.Binding} {xs : List String}
  {S : Signature ps.length xs.length} {e : Exports ps S} {h : Header w s bs ps xs S e}
  {O : @Pattern.Observations D} {M : Model w.frag} {R : Pattern.Resolver M ps.length}
  {X : Forms ps} (m : Matrix h R X) (g : Group w.frag S) (δ : TyEnv ps.length)

/-- Agreement can be proved by identifying the first matching original
row and interpreting its RHS for each input and arbitrary peers. -/
theorem agreement_iff :
    (∀ f, m.Unfolds δ f (g.step M f)) ↔ step m.bodies M δ = g.step (m := Id) M :=
  (forall_congr' fun f => m.unfolds_iff δ f _).trans funext_iff.symm

/-- The ordered equations have a unique solution at this assignment. -/
theorem equations_structural (checked : g.structural = true)
    (rows : ∀ f, m.Unfolds δ f (g.step M f)) (f : Table S δ Id) :
    m.Equations δ f ↔ f = g.evalStructural checked M δ :=
  (m.equations_iff δ f).trans ((structuralInstance g checked ((m.agreement_iff g δ).mp rows)).solves_iff f)

/-- Characterize all three target equations at any transported signature.
For smaller public scopes this does not assert that the tables are realizable. -/
theorem portable_structural (checked : g.structural = true)
    (rows : ∀ δ f, m.Unfolds δ f (g.step M f)) (ι : Hom (w.frag.sum e.fragment) F)
    (N : Model F) (old : (N.reduct ι).reduct Hom.left = M) :
    ClosedTargets (m.sides ι) N ↔ Family.table e.instances ((N.reduct ι).reduct Hom.right) =
      g.evalStructural checked M :=
  (m.portable ι N old).trans
    ((forall_congr' fun η => m.equations_structural g η checked (rows η) _).trans funext_iff.symm)

end Matrix
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
