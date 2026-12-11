module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Construction
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Qualified.Realization

/-! # Realizing source class laws by abstraction, projection and packing -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Elaboration
open Pattern (Locals)
variable {g out : Store} {ns : Namespace} {s : Scope} {ps : List String} {ws : Widths}
    {b : Binding} {l : Locals ps.length} {x : String} {a : Ty ps.length}
    {D : TypeModel} {δ : TyEnv ps.length} {F : Fragment}

theorem Body.holds_denote (body : Body g ns ps ws l b x a) (obs : @Patterns.Ops D _ δ)
    (ρ : Env δ l.ctx) (rhs : body.demand.Value (D := D)) :
    body.Holds obs ρ rhs (body.denote obs ρ rhs) := Proofs.holds_denote body obs ρ rhs

theorem selectors {c : Classes.Class} (f : Hom (fragment g) F) (M : @Model D F)
    (data : Hom Data.fragment F) (hd : M.reduct data = Data.model)
    (h : ∀ i : c.Field, ∃ seen, M _ (f _ (.method c i seen)) = (c.selector i data).value M) :
    Selectors c (M.reduct f) := Proofs.selectors M data hd f h

/-- Exact dictionary construction reduces to independent equations on
the live operands, with no implementation premise on inactive rows. -/
theorem Rows.holds_pack_iff {d : Surface.Decl} {all live : Fields ps.length}
    (xs : Rows g ns d ps l all live) (obs : @Patterns.Ops D _ δ) (ρ : Env δ l.ctx)
    (ops : xs.plan.Value (D := D)) {k} {Γ : Ctx ps.length k} (η : Env δ Γ)
    (M : Model F) (data : Hom Data.fragment F) (hd : M.reduct data = Data.model)
    (ts : ∀ i, Term F Γ (live.type i)) :
    xs.Holds obs ρ ops ((Classes.Dictionary.pack data ts).eval M δ η) ↔
      ∀ i, (xs.body (xs.slot i)).Holds obs ρ (ops (xs.slot i) ()) (xs.typed i ▸ (ts i).eval M δ η) := by
  simp only [Holds, Proofs.tail_pack M data hd, true_and, Classes.Dictionary.get_pack M δ η data hd]

/-- Remove the ordered hidden Core abstractions at an implemented
definition. The remaining law is at its open lexical scope. -/
theorem Spec.equation_iff (u : Spec) (body : u.Body g s b x) (obs : Observe D)
    (rhs : body.demand.Value (D := D)) (M : Model (fragment out)) (c : Slot out u.qualified.lower)
    (N : Model F) (term : Term F u.qualified.ctx u.sig.result)
    (eq : M _ c = (Classes.abstractArgs (u.qualified.domains Ty.param) term).value N) :
    u.Equation body obs rhs M c ↔
      ∀ δ ds, body.Holds (obs δ) (push [] (fun i => i.elim0) (names u.qualified) (u.qualified.domains Ty.param) ds)
        rhs (term.eval N δ (Indreln.Binders.extend (fun j => j.elim0) ds)) := by
  unfold Equation; rw [eq]; refine forall_congr' fun δ => forall_congr' fun ds => ?_
  erw [Term.value, Classes.eval_abstractArgs]; rfl

/-- Projection, currying and dictionary construction suffice for every
equation required by the declaration. -/
theorem Rule.means_of_realized {t d pub plan} (r : Rule t g s d pub out plan)
    (obs : Observe D) (before : Model (fragment g)) (after : Model (fragment out))
    (ops : plan.Value (D := D)) (h : r.Realized obs before after ops) :
    r.Means obs before after ops := Proofs.implication r obs before after ops h

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified
