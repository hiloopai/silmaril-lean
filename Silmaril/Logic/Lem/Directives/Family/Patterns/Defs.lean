module

public import Silmaril.Logic.Lem.Directives.Family.Model
public import Silmaril.Logic.Lem.Classes.Passing.Thms
public import Silmaril.Logic.Lem.Pattern.Primitives.Defs

/-! # Pattern tests and guarded projections from a declared case function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Checked
open Core Indreln.Binders
open Reconstruction.Expression (Lookup)

variable {n d : Nat} {F G : Fragment} {get : Lookup F} {ns : Elaboration.Namespace}
    {p : Surface.Path} {src : Surface.DeclNode} {t : Surface.Target} {Γ : Ctx n d}
    (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (has : q.casePath = some p)
    (f : Hom F G) (i : Fin q.paths.length) {r : Ty n}

def tag (x : Term G Γ (q.atTypes σ).carrier) : Term G Γ .bool :=
  (q.atTypes σ).call ((q.elim σ has .bool).map f) x
    (fun j => Classes.abstractArgs _ (.bool (decide (j = i)))) (fun _ => .bool false)

/-- The chosen branch packs its fields. The other branches and the
inexhaustive default return an explicit term, unconstrained on a miss. -/
def select (pack : Pattern.Closed G ((q.atTypes σ).branch r i))
    (x : Term G Γ (q.atTypes σ).carrier) (miss : Term G Γ r) : Term G Γ r :=
  (q.atTypes σ).call ((q.elim σ has r).map f) x
    (fun j => if e : i = j then e ▸ rename (fun u => u.elim0) pack else
      Classes.abstractArgs _ (rename (outer Γ _) miss)) (fun _ => miss)

/-- A nullary constructor has no extra Boolean payload. -/
def literal (empty : (q.atTypes σ).count i = 0) : Pattern.Closed G (q.atTypes σ).carrier :=
  Term.apps ((q.ctor σ i).map f) (fun j => (j.cast empty).elim0)

end Silmaril.Logic.Lem.Directives.Family.Checked
