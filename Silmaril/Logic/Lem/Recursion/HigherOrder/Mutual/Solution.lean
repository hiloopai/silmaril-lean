module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Defs
public import Silmaril.Logic.Lem.Development.Recursive.Thms

/-! # Unique solutions of the simultaneous equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core

variable {D : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}

/-- An implementation and an extensional specification at one assignment.
This carries no assertion about the domain of a partial evaluator. -/
structure Solution (u : Bodies F S) (M : Model F) (δ : TyEnv n) where
  eval : Table S δ Id
  solves_iff : ∀ f, step u M δ f = f ↔ f = eval

variable {u : Bodies F S} {M : Model F} {δ : TyEnv n}

/-- On the least partial graph every higher-order solution agrees,
irrespective of the behavior on inputs outside the domain. -/
theorem completes {g : Group F S} (same : step u M δ = g.step (m := Id) M)
    {f} (e : step u M δ f = f) : g.Completes M δ f :=
  Group.Solves.completes (show g.step M f = f from same ▸ e)

namespace Solution
variable (v : Solution u M δ)

theorem solves : step u M δ v.eval = v.eval := (v.solves_iff _).mpr rfl

theorem independent (v' : Solution u M δ) : v.eval = v'.eval :=
  (v'.solves_iff _).mp v.solves

variable {g : Group F S} (same : step u M δ = g.step (m := Id) M)

include same in
/-- All previously defined results are preserved, even for a partial group. -/
theorem completes : g.Completes M δ v.eval := Mutual.completes same v.solves

include same in
/-- Restricting the unique table to the original domain recovers exactly
the least graph. The domain condition cannot be dropped. -/
theorem graph_iff (x : Key S δ) (y : Result x) :
    y ∈ g.denote M δ x ↔ (g.denote M δ x).Dom ∧ v.eval x = y := by
  refine ⟨fun h => ⟨h.1, v.completes same x y h⟩, fun ⟨dom, eq⟩ => ?_⟩
  have mem := Part.get_mem dom
  exact eq ▸ (v.completes same x _ mem).symm ▸ mem

include same in
theorem solution_eq (total : g.Total M δ) : v.eval = g.solution M δ total :=
  total.solves_iff.mp (show g.step M v.eval = v.eval from same ▸ v.solves)

/-- Totality and agreement on the least graph suffice. The supplied
table can be executable even when the abstract graph is not. -/
def ofTotal (total : g.Total M δ) (f : Table S δ Id) (ok : g.Completes M δ f) : Solution u M δ :=
  have e : g.Solves M f := funext fun x => ok.guarded x (total x)
  ⟨f, fun _ => by rw [same, total.solves_iff.mp e]; exact total.solves_iff⟩

/-- Run the existing evaluator at a proved sufficient depth for each input. -/
def ofBound (depth : Key S δ → Nat) (ok : ∀ x, (g.eval M δ (depth x) x).isSome) : Solution u M δ :=
  let f := fun x => (g.eval M δ (depth x) x).get (ok x)
  have mem (x) : f x ∈ g.denote M δ x := (g.mem_denote_iff M δ x _).mpr ⟨depth x, (Option.some_get _).symm⟩
  ofTotal same (fun x => (mem x).1) f (fun x _ h => Part.mem_unique (mem x) h)

variable (all : ∀ η, Solution u M η)

def model : Model S.fragment := S.model fun η => (all η).eval

theorem model_iff (N : Model S.fragment) : solutions u ⟨D, M⟩ N ↔ N = model all := by
  refine ⟨fun e => ?_, fun eq => eq.symm ▸ fun η => (all η).solves⟩
  funext s c; cases c with
  | fn i => exact funext fun η => funext fun x => congrFun (((all η).solves_iff _).mp (e η)) ⟨i,x⟩

theorem unique_expansion (C : Development.Contract F) (old : Interpretation F) (ok : old ∈ C.admitted)
    (v : letI := old.types; ∀ η, Solution u old.terms η) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (solutions u))).admitted, N.reduct Hom.left = old :=
  letI := old.types
  Development.primitives_unique C _ old ok ⟨model v, (model_iff v _).mpr rfl, fun N e => (model_iff v N).mp e⟩

end Solution
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
