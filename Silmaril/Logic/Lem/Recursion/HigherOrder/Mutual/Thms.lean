module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Defs
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Thms
public import Silmaril.Logic.Lem.Development.Recursive.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Equations

/-! # Simultaneous equations at one or all type assignments -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core

variable {D : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
  {u : Bodies F S} {M : Model F} {δ : TyEnv n} (h : Descent u M δ)

theorem Descent.solves : step u M δ h.eval = h.eval :=
  letI := h.test
  (h.depends.equation h.order.wf _).symm

theorem Descent.solves_iff (f : Table S δ Id) : step u M δ f = f ↔ f = h.eval :=
  ⟨fun e => h.depends.unique h.order.wf e.symm h.solves.symm, fun e => e.symm ▸ h.solves⟩

theorem restored_eval (u : Bodies F S) (N : Model (F.sum S.fragment)) (δ : TyEnv n)
    {d} {Γ : Ctx n d} (i : Fin k) (ρ : Env δ Γ) :
    (restored u i).eval N δ ρ = (u i).eval (N.reduct Hom.left) δ (env (S.table (N.reduct Hom.right) δ)) :=
  Proofs.restored_eval u N δ i ρ

theorem targets_iff (u : Bodies F S) (N : Model (F.sum S.fragment)) :
    ClosedTargets (sides u) N ↔ solutions u ⟨D, N.reduct Hom.left⟩ (N.reduct Hom.right) :=
  Proofs.targets_iff u N

theorem solutions_iff (all : ∀ η, Descent u M η) (v : Model S.fragment) :
    solutions u ⟨D, M⟩ v ↔ v = model u M all := by
  refine ⟨fun e => ?_, fun eq => eq.symm ▸ fun η => (all η).solves⟩
  funext s c; cases c with
  | fn i => exact funext fun η => funext fun x => congrFun (((all η).solves_iff _).mp (e η)) ⟨i,x⟩

theorem unique_expansion (C : Development.Contract F) (old : Interpretation F) (ok : old ∈ C.admitted)
    (all : letI := old.types; ∀ η, Descent u old.terms η) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (solutions u))).admitted, N.reduct Hom.left = old :=
  letI := old.types
  Development.primitives_unique C _ old ok
    ⟨model u old.terms all, (solutions_iff all _).mpr rfl, fun v e => (solutions_iff all v).mp e⟩

variable {g : Group F S} (same : step u M δ = g.step (m := Id) M)

include same in
/-- On the least partial graph every higher-order solution agrees,
irrespective of the behavior on inputs outside the domain. -/
theorem completes {f} (e : step u M δ f = f) : g.Completes M δ f :=
  Group.Solves.completes (show g.step M f = f from same ▸ e)

include same in
theorem solution_eq (total : g.Total M δ) : h.eval = g.solution M δ total :=
  total.solves_iff.mp (show g.step M h.eval = h.eval from same ▸ h.solves)

/-- A syntactically decreasing group supplies the locality proof. -/
@[expose] def ofGroup (order : WellFoundedRelation (Key S δ)) [test : DecidableRel order.rel]
    (less : g.Decreases M order.rel) : Descent u M δ :=
  ⟨order, test, same.symm ▸ group_local g less⟩

theorem solutions_group (agree : ∀ η, step u M η = g.step (m := Id) M) (v : Model S.fragment) :
    solutions u ⟨D, M⟩ v ↔ Development.solutions g ⟨D, M⟩ v := by
  unfold Development.solutions; rw [Group.valid_iff]
  exact forall_congr' fun η => by rw [agree]; rfl

/-- Reification of the restored bodies at a bound argument suffices
for agreement on arbitrary total candidate tables. -/
theorem saturated (u : Bodies F S) (M : Model F) (δ : TyEnv n)
    (data : Hom Data.fragment F) (hd : M.reduct data = Data.model)
    (r : ∀ i, Recursion.Body F S (one (S.dom i)) (S.cod i))
    (typed : ∀ i, Demand data S (Directives.Inline.apply (restored u i) (.var 0)) (r i)) :
    step u M δ = (Group.mk fun i => .plain (r i)).step (m := Id) M :=
  Proofs.saturated u M δ data hd r typed

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
