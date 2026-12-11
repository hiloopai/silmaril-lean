module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Branches

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic.Proofs
open Core
variable {t ss} {d : Standard.Linked t ss}

private theorem if_eq {v} (b : If d v) : run d v = run d b.pick := by
  let w := d.development.world
  let _ := w.types
  have hw : w.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  have h := Term.eval_map w.data w.runtime Fin.elim0 (Data.cond (Γ := Fin.elim0) .bool) (fun i => i.elim0)
  rw [w.dataLaw hw] at h
  have e := congrArg (run d) b.form
  change run d v = (cond d).value w.runtime Fin.elim0 (run d b.test) (run d b.yes) (run d b.no) at e
  change (cond d).value w.runtime Fin.elim0 = _ at h
  rw [h] at e
  change run d v = (if run d b.test then run d b.yes else run d b.no) at e
  rw [If.pick, apply_ite (run d), e]

private theorem cases_eq (isa : Bool) (n : Closed F .nat) (z : Closed F .bool) (s : Closed F stepTy) :
    eval (casesAt isa n z s) = Nat.casesOn (motive := fun _ => Bool) (eval n) (eval z) (eval s) := by
  cases isa <;> rfl

private theorem case_eq {u} (c : Case u) : eval u = eval c.pick := by
  let _ := Native.D
  have e := (congrArg (@eval .bool) c.form).trans (cases_eq c.isa c.seed c.zero c.succ)
  unfold Case.pick
  rw [e]
  let x : Nat := eval c.seed
  change Nat.casesOn (motive := fun _ => Bool) x (eval c.zero) (eval c.succ) =
    eval (match x with | 0 => c.zero | n + 1 => Directives.Linker.beta (.app c.succ (predecessor n)))
  cases x with
  | zero => rfl
  | succ n => exact (Directives.Linker.eval_beta model Fin.elim0 (fun i => i.elim0) (.app c.succ (predecessor n))).symm

public theorem values {v u s n} (p : Steps d v u s n) : run d v = run d s ∧ eval u = eval n := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | next b c _ h => exact ⟨(if_eq b).trans h.1, (case_eq c).trans h.2⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic.Proofs
