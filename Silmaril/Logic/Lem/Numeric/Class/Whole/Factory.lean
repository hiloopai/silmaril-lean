module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Expressions
import Silmaril.Proofs.Logic.Lem.Numeric.Class.Whole.Sites

/-! # Recovering the written methods of a concrete length instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole.Factory
open Elaboration (World Scope Publication Extension bindingRhs)
open Reconstruction.Whole (operands Contract Installation)

open Classes.Reconstruction.Declarations (Index Binding definitions Language key unpack? Added)
open Reconstruction.Expression (Tree)
open Expressions
variable {t : Surface.Target} {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication}

theorem original {a notes} (h : InstanceIn s notes d.val a) (i : Index d) {b : Binding} {x e}
    (atIndex : (definitions d.val)[i.val]? = some (.plain .all b)) (rhs : bindingRhs b = some (x, e))
    (j : a.cls.Index) (named : x.val = (a.cls.method j).name.val) :
    (operands d.val).get i = b.body ∧ e = a.bodies j :=
  Proofs.original h i atIndex rhs j named

variable (a : Standard.Prepared t) (hr : w.rules = some (policy a)) (hd : w.types = a.types)

abbrev language := Local.language a w hr hd

/-- Check raw references recursively through both sets of tags.
Require ordinary class eligibility as well as absence of a numeric
dictionary marker. A reference tag supplies its own selection. -/
def plain {ns : Elaboration.Namespace} {ps ls Γ e ty} :
    Tree w.lookup ns ps (Local.forms a w ns ps hr hd) ls Γ e ty → Bool
  | .global (k := k) .. => !marked ns k && Language.plainKey (Local.inventory a w ns hr) k
  | .form (n := n) tag cs =>
    let allowed := match tag with
      | .inl _ => true
      | .inr u => (language a hr hd).permitted (ctx := Local.inventory a w ns hr) u
    allowed && (List.finRange n).all fun j => plain (cs j)
  | .var .. | .bool | .nil => true
  | .paren u | .block u | .typed _ u | .binop u | .cons u | .lam _ _ u => plain u
  | .app x y | .letIn _ x y | .pair x y | .tuple x y | .list x y => plain x && plain y
  | .ite x y z => plain x && plain y && plain z

/-- The method reader checks the actual term at the position named by
the original binding. Equal method types do not make names interchangeable. -/
structure Row (s : Scope) (d : Surface.Decl) (c : Instance) (xs : c.Terms w) (i : Index d) where
  bind : Binding
  slot : c.cls.Index
  atIndex : (definitions d.val)[i.val]? = some (.plain .all bind)
  same : (operands d.val).get i = bind.body
  name : Surface.Name
  named : name.val = (c.cls.method slot).name.val
  rhs : bindingRhs bind = some (name, c.bodies slot)
  result : Reconstruction.Expression.Read.Result w s.visible
    (Local.code a w s.visible [] hr hd) (Local.ready a w s.visible [] hr hd)
    [] Fin.elim0 (c.bodies slot).val (xs slot)
  eligible : plain a hr hd result.tree

namespace Row
variable {a hr hd} {c : Instance} {xs : c.Terms w} {i : Index d} (r : Row a hr hd s d c xs i)

def method : Classes.Reconstruction.Declarations.Method w s.visible [] []
    (Local.code a w s.visible [] hr hd) (Local.ready a w s.visible [] hr hd) r.bind (xs r.slot) :=
  .mk r.rhs (Local.exposes a w s.visible [] hr hd) r.result

noncomputable def value (M : Core.Interpretation w.frag) (h : (language a hr hd).Basis s.visible M) (δ : Core.TyEnv 0) :=
  letI := M.types
  r.result.tree.denote (ps := []) M.terms δ (Local.value a w s.visible [] hr hd M h δ) (fun i => i.elim0)

theorem agrees (M : Core.Interpretation w.frag) (h : (language a hr hd).Basis s.visible M)
    (ops : Classes.Reconstruction.Declarations.Builtins w M) (δ : Core.TyEnv 0) :
    letI := M.types
    (xs r.slot).value M.terms δ = r.value M h δ :=
  letI := M.types
  congrFun (r.result.eval ops.1 ops.2 (Local.realizes a w s.visible [] hr hd M h ops.1 δ)) _

end Row

def row? (c : Instance) (src : InstanceIn s ((part a).readNotes hr) d.val c)
    (xs : c.Terms w) (fuel : Nat) (i : Index d) : Option (Row a hr hd s d c xs i) :=
  match hb : (definitions d.val)[i.val]? with
  | some (.plain .all b) =>
    match rhs : bindingRhs b with
    | some (x, _) => do
      let some j := c.cls.fields.findFinIdx? (fun m => x.val == m.1.name.val) | none
      if named : x.val = (c.cls.method j).name.val then
        have eq := original src i hb rhs j named
        let next := Local.proposer a w s.visible [] hr hd fuel
        let u ← Reconstruction.Expression.Read.read _ _ _ _ next.step fuel [] Fin.elim0 (c.bodies j).val (xs j)
        if eligible : plain a hr hd u.tree then
          return ⟨b, j, hb, eq.1, x, named, eq.2 ▸ rhs, u, eligible⟩
        else none
      else none
    | none => none
  | _ => none

structure Table (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) where
  original : Instance
  source : InstanceIn s ((part a).readNotes hr) d.val original
  published : pub = Classes.Adapter.instanceNames d.span
  recorded : factories ((part a).readNotes (f.rules_eq.trans hr)) =
    ((original.cls.path, original.width), key s d) :: factories ((part a).readNotes hr)
  fields : original.Terms w
  added : Added w (key s d) _ (original.body w fields) f
  rows : ∀ i, Row a hr hd s d original fields i
  covers : ∀ j, ∃ i, (rows i).slot = j
  unique : ∀ i k, (rows i).slot = (rows k).slot → i = k

/-- No re-elaboration of a candidate factory. Unpack the exact
saved addition and check every operand against its corresponding term. -/
def table? (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel : Nat)
    (f : Extension w v) : Option (Table a hr hd f s d pub) :=
  match v, f with
  | _, .comp (.add _ k q b fresh none) (.note _ note) => do
    let .ok ⟨c, src⟩ := readInstance s ((part a).readNotes hr) d | none
    let post := (w.extend k q b).prepend note
    if ok : pub = Classes.Adapter.instanceNames d.span ∧ k = key s d ∧
        factories ((part a).readNotes (w := post) hr) =
          ((c.cls.path, c.width), key s d) :: factories ((part a).readNotes hr) then
      if ty : q = c.cls.factory c.width then
        let some ⟨xs, eq⟩ := unpack? w (c.cls.atWidth c.width) (ty ▸ b : Elaboration.Body _ (c.cls.factory c.width)) | none
        let rows ← Reconstruction.Expression.Read.children? (row? a hr hd c src xs fuel)
        if all : (∀ j, ∃ i, (rows i).slot = j) ∧ (∀ i k, (rows i).slot = (rows k).slot → i = k) then
          have added : Added w (key s d) _ (c.body w xs)
              ((Extension.add w k q b fresh).comp (.note (w.extend k q b) note)) := by
            have e : c.body w xs = ty ▸ b := eq
            rw [e, ← ok.2.1]; cases ty; exact .mk fresh note
          return ⟨c, src, ok.1, ok.2.2, xs, added, rows, all.1, all.2⟩
        else none
      else none
    else none
  | _, _ => none

variable {a hr hd} {f : Extension w v} (g : Table a hr hd f s d pub)

theorem Table.selected :
    (factories ((part a).readNotes (f.rules_eq.trans hr))).lookup
      (g.original.cls.path, g.original.width) = some (key s d) := by rw [g.recorded]; simp

def Table.operand (i : Index d) :
    Σ c : Reconstruction.Whole.Context, c.Tree w s.visible ((operands d.val).get i).val :=
  let row := g.rows i
  let u := row.method.operand
  ⟨Classes.Reconstruction.Declarations.Operand.context u, row.same.symm ▸ u.tree⟩

def Table.plan : Reconstruction.Whole.Plan d := fun i => .single (g.operand i).1

def contract (a : Standard.Prepared t) : Contract :=
  fun f s d p plan => ∃ hr hd, ∃ z : Table a hr hd f s d p, plan = z.plan

def Table.installation : Installation (contract a) f s d pub :=
  ⟨g.plan, ⟨hr, hd, g, rfl⟩, fun i _ => (g.operand i).2⟩

/-- Observe every field of the installed symbol at its source method.
Only the designated preceding interpretation enters the RHS. -/
def Table.Agrees : Prop :=
  letI := w.types
  let c := g.original
  ∃ sym : v.frag.Const (c.cls.factory c.width), v.lookup (key s d) = some ⟨_, sym⟩ ∧
    ∀ (δ : Core.TyEnv 0) (i : Index d), Classes.Dictionary.get δ (v.runtimeAt f.types_eq _ sym δ) (g.rows i).slot =
      (g.rows i).value (Development.runtime w) (language a hr hd).runtime δ

/-- The whole saved dictionary (including the empty tail) in any
admitted model, after an arbitrary suffix. -/
def Table.Equation {z : World} (tail : Extension v z) (M : Core.Interpretation z.frag) : Prop :=
  letI := M.types
  let c := g.original
  ∃ sym : z.frag.Const (c.cls.factory c.width), z.lookup (key s d) = some ⟨_, sym⟩ ∧
    M.terms _ sym = (c.body w g.fields).value (M.terms.reduct (f.comp tail).hom)

def Table.Denotes {z : World} (tail : Extension v z) (M : Core.Interpretation z.frag)
    (basis : (language a hr hd).Basis s.visible (M.reduct (f.comp tail).hom)) : Prop :=
  letI := M.types
  let c := g.original
  ∃ sym : z.frag.Const (c.cls.factory c.width), z.lookup (key s d) = some ⟨_, sym⟩ ∧
    ∀ (δ : Core.TyEnv 0) (i : Index d), Classes.Dictionary.get δ (M.terms _ sym δ) (g.rows i).slot =
      (g.rows i).value (M.reduct (f.comp tail).hom) basis δ

def law (a : Standard.Prepared t) : Contract.Law (contract a) :=
  fun {w v f s d p} x =>
    @Core.Model.reduct w.types _ _ f.hom (v.runtimeAt f.types_eq) = w.runtime ∧
      ∃ hr hd, ∃ z : Table a hr hd f s d p, x = z.installation ∧ z.Agrees

end Silmaril.Logic.Lem.Numeric.Class.Whole.Factory
