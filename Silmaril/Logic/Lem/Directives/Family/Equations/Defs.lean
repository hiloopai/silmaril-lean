module

public import Silmaril.Logic.Lem.Directives.Family.Terms

/-! # Open beta equations of the declared constructor and case symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family
open Core Indreln.Binders
open Reconstruction.Expression (Lookup)
variable {n k : Nat} {F G : Fragment}

namespace Layout
variable (l : Layout n k) (r : Ty n) (i : Fin k)

/-- Bind the branch functions, a default and every field of this constructor.
The default variable is unused when the declaration is exhaustive. -/
abbrev hitCtx := under (Ctx.push (l.branch r) r) (l.fields i)

def fieldArg (j : Fin (l.count i)) : Term G (l.hitCtx r i) (l.fields i j) :=
  rename (inner _ _) (.var j)

def callback (j : Fin k) : Term G (l.hitCtx r i) (l.branch r j) :=
  rename (outer (Ctx.push (l.branch r) r) _) (.var j.succ)

def defaultArg : Term G (l.hitCtx r i) r :=
  rename (outer (Ctx.push (l.branch r) r) _) (.var 0)

def hitLeft (ctor : Pattern.Closed G (Ty.arrows (l.fields i) l.carrier))
    (elim : Pattern.Closed G (l.caseType r)) : Term G (l.hitCtx r i) r :=
  l.call elim (Term.apps (rename (fun j => j.elim0) ctor) (l.fieldArg r i))
    (l.callback r i) (fun _ => l.defaultArg r i)

def hitRight : Term G (l.hitCtx r i) r := Term.apps (l.callback r i i) (l.fieldArg r i)

end Layout

/-- One equation per constructor in the original order. The signature
morphism acts on both the constructor and the case operation. -/
def Checked.hits {t ns src p} {get : Lookup F} {α : Type}
    (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (has : q.casePath = some p)
    (f : Hom F G) (r : Ty n) (emit : ∀ {d} {Γ : Ctx n d}, Term G Γ r → Term G Γ r → α) :
    List (Elaboration.Key × α) :=
  let l := q.atTypes σ
  List.ofFn fun i => ((q.members i).key, emit
    (l.hitLeft r i ((q.ctor σ i).map f) ((q.elim σ has r).map f)) (l.hitRight r i))

end Silmaril.Logic.Lem.Directives.Family
