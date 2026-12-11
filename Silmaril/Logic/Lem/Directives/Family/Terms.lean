module

public import Silmaril.Logic.Lem.Directives.Family.Defs
public import Silmaril.Logic.Lem.Directives.Inline.Defs
public import Silmaril.Logic.Lem.Indreln.Binders.Thms

/-! # Specializing the original symbols and applying a Lem case function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family
open Core
open Reconstruction.Expression (Lookup)

variable {n m k d : Nat} {F : Fragment} {get : Lookup F} {ns : Elaboration.Namespace}
    {p : Surface.Path} {Γ : Ctx m d} {a : Ty n} (l : Layout n k)

theorem Layout.subst_genericCase (σ : Fin n → Ty m) (r : Ty m) :
    l.genericCase.subst (Fin.cases r σ) = (l.specialize σ).caseType r := by
  cases l with | mk a ex count fields =>
    cases ex <;> simp [genericCase, specialize, caseType, branch, finish, Ty.subst, Ty.subst_arrows, Ty.subst_comp] <;> rfl

theorem Operation.inst_type (o : Operation get ns p n) (σ : Fin n → Ty m) :
    (Inline.instRef σ o.ref).type = o.ref.type.subst σ :=
  (Ty.subst_comp ..).symm

def Constructor.term (c : Constructor get ns p a) (σ : Fin n → Ty m) :
    Term F Γ (Ty.arrows (fun j => (c.fields.get j).subst σ) (a.subst σ)) :=
  (Inline.instRef σ c.ref).term ((c.toOperation.inst_type σ).trans
    ((congrArg (Ty.subst σ) c.typed).trans (Ty.subst_arrows ..)))

variable {l} in
def Eliminator.term (e : Eliminator get ns p l) (σ : Fin n → Ty m) (r : Ty m) :
    Term F Γ ((l.specialize σ).caseType r) :=
  (Inline.instRef (Fin.cases r σ) e.ref).term ((e.toOperation.inst_type _).trans
    ((congrArg (Ty.subst _) e.typed).trans (l.subst_genericCase σ r)))

namespace Layout

abbrev Default (ex : Bool) (α : Type) := ex = false → α

def finishTerm {r : Ty m} : (ex : Bool) → Term F Γ (finish ex r) → Default ex (Term F Γ r) → Term F Γ r
  | true, t, _ => t
  | false, t, alt => .app t (alt rfl)

/-- Branches are in declaration order. Only an inexhaustive declaration
passes the extra result argument, even for a function-valued result. -/
def openCall (l : Layout m k) {r : Ty m} (op : Term F Γ (l.caseType r))
    (x : Term F Γ l.carrier) (bs : ∀ i, Term F Γ (l.branch r i))
    (alt : Default l.exhaustive (Term F Γ r)) : Term F Γ r :=
  finishTerm l.exhaustive (Term.apps (.app op x) bs) alt

def call (l : Layout m k) {r : Ty m} (op : Pattern.Closed F (l.caseType r))
    (x : Term F Γ l.carrier) (bs : ∀ i, Term F Γ (l.branch r i))
    (alt : Default l.exhaustive (Term F Γ r)) : Term F Γ r :=
  l.openCall (Indreln.Binders.rename (fun i => i.elim0) op) x bs alt

end Layout

variable {t : Surface.Target} {src : Surface.DeclNode} (q : Checked t get ns src)
  (σ : Fin q.params.length → Ty m)

abbrev Checked.atTypes := q.layout.specialize σ

def Checked.ctor (i : Fin q.paths.length) :
    Pattern.Closed F (Ty.arrows ((q.atTypes σ).fields i) (q.atTypes σ).carrier) :=
  (q.members i).term σ

def Checked.elim (has : q.casePath = some p) (r : Ty m) :
    Pattern.Closed F ((q.atTypes σ).caseType r) :=
  (q.caseFn p has).term σ r

end Silmaril.Logic.Lem.Directives.Family
