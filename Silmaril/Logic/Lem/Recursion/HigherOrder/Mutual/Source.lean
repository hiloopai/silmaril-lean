module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Defs
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Source

/-! # Original bodies in a rigid, simultaneous local scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core Reconstruction.Expression
open Elaboration (Scope World)

variable (w : World) (s : Scope) (ps xs : List String) (S : Signature ps.length xs.length)

/-- Each member has one complete RHS. Every function in xs is
available at its own arrow type, including under local binders. -/
structure Row (i : Fin xs.length) (src : Source.Binding) where
  name : Surface.Name
  rhs : Surface.Expr
  original : Elaboration.bindingRhs src = some (name, rhs)
  named : name.val = xs.get i
  tree : Tree w.lookup s.visible ps (ordinary ps) xs (ctx S) rhs.val (ctx S i)

def read? (i : Fin xs.length) (src : Source.Binding) (go : Elaboration.Recur w s.visible ps) :
    Option (Row w s ps xs S i src) := do
  match orig : Elaboration.bindingRhs src with
  | none => none
  | some (name, rhs) =>
    if ok : name.val = xs.get i then
      let .ok u := go xs (ctx S) rhs (some (ctx S i)) | none
      let .ok v := Elaboration.requireType rhs.span (ctx S i) u | none
      let root ← Read.ordinary? w s.visible (ps := ps) xs (ctx S) rhs.val v.term
      return ⟨name, rhs, orig, ok, root.val⟩
    else none

/-- The slot test excludes repeated canonical names. Pending
signatures, when present, bind each public parameter list and arrow.
By default all members export the entire local parameter list. -/
structure Origin (w : World) (s : Scope) (ps xs : List String) (S : Signature ps.length xs.length)
    (e : Exports ps S := .shared ps S) where
  nonempty : xs ≠ []
  params : ps.Nodup
  spec : ∀ i, Spine.Specification s (xs.get i) (e.sig i)
  slot : ∀ i, Source.index s xs (s.key (xs.get i)) = some i
  fresh : ∀ i, w.lookup (s.key (xs.get i)) = none ∧ w.familyAt (s.key (xs.get i)) = none
  binding : Fin xs.length → Source.Binding
  row : ∀ i, Row w s ps xs S i (binding i)

namespace Origin
variable {w s ps xs S} {e : Exports ps S} (o : Origin w s ps xs S e)

def bodies : Bodies w.frag S := fun i => (o.row i).tree.emit noForms

theorem lowers (i) :
    Elaboration.Lowers w s.visible ps xs (ctx S) (o.row i).rhs.val (ctx S i) (o.bodies i).erase :=
  (o.row i).tree.ordinary_lowers

def written (i) : Binding.Focus (o.row i).tree (o.binding i).body.val :=
  Binding.focus Binding.ordinary_exposes _ (o.row i).original (o.row i).tree

variable {D : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length)

def denote (f : Table S δ Id) : Table S δ Id :=
  fun x => (o.row x.1).tree.denote M δ noForms (env f) x.2

variable (hd : M.reduct w.data = Data.model) (hl : M.reduct w.lists = Lists.model)

include hd hl in
theorem step_eq : step o.bodies M δ = o.denote M δ :=
  funext fun f => funext fun x =>
    congrFun (congrFun ((o.row x.1).tree.ordinary_eval δ hd hl) (env f)) x.2

def descent (r : WellFoundedRelation (Key S δ)) [test : DecidableRel r.rel]
    (h : Local (o.denote M δ) r.rel) : Descent o.bodies M δ :=
  ⟨r, test, (o.step_eq M δ hd hl).symm ▸ h⟩

include hd hl in
theorem implementation_iff (v : Solution o.bodies M δ) (f : Table S δ Id) :
    o.denote M δ f = f ↔ f = v.eval := by
  rw [← o.step_eq M δ hd hl]; exact v.solves_iff f

include hd hl in
theorem solution_iff (h : Descent o.bodies M δ) (f : Table S δ Id) :
    o.denote M δ f = f ↔ f = h.eval :=
  o.implementation_iff M δ hd hl h.solution f

theorem targets_source_iff (o : Origin w s ps xs S) (N : Model (w.frag.sum S.fragment))
    (data : (N.reduct Hom.left).reduct w.data = Data.model)
    (lists : (N.reduct Hom.left).reduct w.lists = Lists.model) :
    ClosedTargets (sides o.bodies) N ↔ ∀ η, let f := S.table (N.reduct Hom.right) η
      o.denote (N.reduct Hom.left) η f = f := by
  rw [targets_iff]; unfold solutions
  exact forall_congr' fun η => by rw [o.step_eq _ η data lists]

end Origin
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
