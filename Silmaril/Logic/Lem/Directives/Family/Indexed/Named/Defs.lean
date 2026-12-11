module

public import Silmaril.Logic.Lem.Directives.Family.Indexed.Use
import Silmaril.Proofs.Logic.Lem.Directives.Family.Indexed.Named.Specialization

/-! # The winning case symbol applied to the dictionaries at the match -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Indexed
open Core Elaboration

namespace Eliminator
variable {w i ns paths p ex n b m} {a : Numeric.Ty n b} {ms : Members (w := w) i ns paths a}
  (e : Eliminator ex ms p) (ν : Numeric.Assignment b) (σ : Fin n → Ty m) (r : Ty m)

def ref : Ref (Classes.source w.frag) m :=
  ⟨_, e.origin.symbol (fun j => (e.fit.sizes j).eval ν) (e.fit.admitted ν (by simp [Numeric.Satisfies])),
    fun j => ((e.fit.types j).erase ν).subst (Fin.cases r σ)⟩

/-- The fresh result can now be specialized, including to a function type. -/
theorem typed : (e.ref ν σ r).type = (layoutAt ex ms ν σ).caseType r :=
  (Ty.subst_comp ..).symm.trans ((congrArg (Ty.subst (Fin.cases r σ))
    ((Numeric.Ty.erase_subst ..).symm.trans (e.agrees ν))).trans (Case.Proofs.expected_at ν σ r ex ms))

end Eliminator

namespace Winner
variable {m ns ty pats t z i hist} {l : Pattern.Locals m} {c : Priority.Column ns (l.map Prod.fst) ty pats}
  (a : Winner (z := z) c t i hist)
  (ν : Numeric.Assignment a.registered.params.sizes.length)
  (σ : Fin a.registered.params.types.length → Ty m) (r : Ty m) {p}

/-- Transport the operation from the directive, without re-resolving
its spelling in the caller's namespace or locals. -/
def caseRef (has : a.registered.casePath = some p) : Ref (Classes.source z.frag) m :=
  ((a.registered.caseFn p has).ref ν σ r).map (Classes.Symbol.map a.site.through.hom)

theorem case_typed (has : a.registered.casePath = some p) :
    (a.caseRef ν σ r has).type = (a.layout ν σ).caseType r :=
  (a.registered.caseFn p has).typed ν σ r

namespace Use
variable {a ν σ} (u : Use a ν σ)

/-- Evidence may depend on the result as well as the carrier.
It must use exactly the constructors' factory table and lexical locals. -/
structure Named (r : Ty m) where
  path : Surface.Path
  has : a.registered.casePath = some path
  clear : TupleShape.clear (a.caseRef ν σ r has).type && Classes.Adapter.clearCall
    (a.caseRef ν σ r has).sym (a.caseRef ν σ r has).args
  dicts : Classes.Reconstruction.Arguments (bindings l) (a.caseRef ν σ r has).sym (a.caseRef ν σ r has).args
  selected : ∀ j, Classes.Selected u.entries (dicts.tree j)

def named? (r : Ty m) (depth := 128) : Option (Named u r) :=
  match h : a.registered.casePath with
  | none => none
  | some p => do
    let op := a.caseRef ν σ r h
    if ok : TupleShape.clear op.type && Classes.Adapter.clearCall op.sym op.args then
      let ds ← Classes.Reconstruction.arguments? (bindings l) u.entries depth op.sym op.args
      return ⟨p, h, ok, ds.val, ds.property⟩
    else none

namespace Named
variable {u r} (e : Named u r) {D : TypeModel} (M : Model z.frag) (δ : TyEnv m) (ρ : Env δ l.ctx)

def term : Term z.frag l.ctx ((a.layout ν σ).caseType r) :=
  a.case_typed ν σ r e.has ▸ e.dicts.code z.data

def meaning : Val δ ((a.layout ν σ).caseType r) :=
  cast (congrArg (Val δ) (a.case_typed ν σ r e.has)) (e.dicts.meaning M δ ρ)

def call (x : Term z.frag l.ctx (a.layout ν σ).carrier)
    (bs : ∀ j, Term z.frag l.ctx ((a.layout ν σ).branch r j))
    (alt : Layout.Default a.registered.exhaustive (Term z.frag l.ctx r)) : Term z.frag l.ctx r :=
  (a.layout ν σ).openCall e.term x bs alt

/-- Per-instance equations on semantic values. No emitted term occurs in these obligations. -/
def Realizes : Prop :=
  (a.layout ν σ).Separates δ (u.make M δ ρ) ∧
  (a.layout ν σ).Computes δ (u.make M δ ρ) (e.meaning M δ ρ)

end Named
end Use
end Winner
end Silmaril.Logic.Lem.Directives.Family.Indexed
