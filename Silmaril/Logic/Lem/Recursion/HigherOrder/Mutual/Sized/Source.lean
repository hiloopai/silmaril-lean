module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Defs
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Batch

/-! # Frozen mixed specifications and the exact recursive clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
open Elaboration (World Scope Check Publication)
open Numeric.Class (Note)
open Numeric.Class.Qualified (resolution)

variable {k : Nat} {qualified : Bool} (h : Header k qualified) (w : World) (notes : List Note) (s : Scope)

def Header.publication : Publication := {families := List.ofFn h.name}

/-- Use the preceding scope and inventory. The only new bindings are
the plain recursive functions and this member's own hidden inputs. -/
structure Row (i : Fin k) (src : Surface.Binding Surface.Expr) where
  name : Surface.Name
  rhs : Surface.Expr
  original : Elaboration.bindingRhs src = some (name, rhs)
  named : name.val = h.name i
  signed : (s.familySpecs.lookup name.val).isSome
  frozen : Numeric.Class.Qualified.Origin w notes s name.val rhs (h.spec i)
  checked : Numeric.Source.CheckedIn (resolution w notes s.visible (h.spec i).needs)
    (h.initial i) rhs.val (h.plain i).scheme.body

/-- A sample guides inference only. All conversions in the returned
symbolic term must hold on the complete range. -/
def readRow (atSite : Option (Numeric.Adapter.Constrained.Site w)) (v : h.Index)
    (i : Fin k) (src : Surface.Binding Surface.Expr) (fuel : Nat)
    (nums : Numeric.Adapter.Numerals w.frame s.visible := .absent) : Check (Row h w notes s i src) :=
  match eq : Elaboration.bindingRhs src with
  | none => Elaboration.reject src.body.span "expected a named recursive function"
  | some (x, rhs) => do
    let ⟨q, orig⟩ ← Numeric.Class.Qualified.origin w atSite notes s x.val rhs fuel
    if ok : x.val = h.name i ∧ (s.familySpecs.lookup x.val).isSome ∧ q = h.spec i then
      let ds := (h.spec i).needs
      let hints : Numeric.Source.Hints (resolution w notes s.visible ds) := {numeral := nums.lift v.val}
      let t ← Numeric.Source.synthUsing hints (Numeric.Class.Qualified.identifierAt w atSite notes s.visible ds v.val)
        fuel (h.initial i) rhs {result := some (h.plain i).scheme.body}
      let u ← Numeric.Source.requireType rhs.span (h.plain i).scheme.body t
      return ⟨x, rhs, eq, ok.1, ok.2.1, ok.2.2 ▸ orig, u⟩
    else Elaboration.reject rhs.span "recursive member does not match the frozen mixed signature"

/-- Input to the common closing and solution theorems. Only the specific
source judgments in `Declaration` authorize an installation. -/
structure Format where
  Input : Type
  Checked : Input → Type
  source : Input → List Source.Binding
  emit : {bs : Input} → Checked bs → Core.Hom Numeric.Vector.fragment w.frag →
    (v : h.Index) → (i : Fin k) →
      Core.Term w.frag (Numeric.Source.ctx (h.initial i) v.val) ((h.plain i).scheme.body.erase v.val)

abbrev single : Format h w where
  Input := Fin k → Source.Binding
  Checked bs := ∀ i, Row h w notes s i (bs i)
  source := List.ofFn
  emit rs V v i := (rs i).checked.term.lower w.data V v.val v.property

structure Origin (form : Format h w := single h w notes s) where
  nonempty : 0 < k
  populated : Nonempty h.Index
  valid : h.publication.valid s
  active : ∀ i, h.name i ∉ s.inactiveNames ∧ s.visible.constructorAt [h.name i] = none
  slot : ∀ i, (List.finRange k).find? (fun j => s.key (h.name j) == s.key (h.name i)) = some i
  fresh : ∀ i, w.lookup (s.key (h.name i)) = none ∧ w.familyAt (s.key (h.name i)) = none
  route : ∀ i j, h.Route i j
  binding : form.Input
  row : form.Checked binding

namespace Header
open Core Indreln.Binders
variable {F : Fragment} {D : TypeModel} (i : Fin k) (v : h.Index)
  (r : ∀ j, h.Route i j)

abbrev scope := under (ctx (h.sig v)) (h.domains i v)

def input : (x : h.Local i) → Term F (h.scope i v) ((h.entry i x).2.erase v.val)
  | .inr d => (inner _ _).var d
  | .inl j => Term.apps ((h.arrows j v) ▸ (outer (ctx (h.sig v)) (h.domains i v)).var j)
      (fun a => rename (inner _ _) (((r j).ren v).var a))

def sub : Directives.Inline.Sub F (Numeric.Source.ctx (h.initial i) v.val) (h.scope i v) :=
  fun j => (h.at_position i v j).symm ▸ h.input i v r (h.position i j)

def close (t : Term F (Numeric.Source.ctx (h.initial i) v.val) ((h.plain i).scheme.body.erase v.val)) :
    Term F (ctx (h.sig v)) (ctx (h.sig v) i) :=
  (h.arrows i v).symm ▸ Classes.abstractArgs (h.domains i v) (Directives.Inline.subst (h.sub i v r) t)

variable {δ : TyEnv h.params.types.length} (f : @Table D _ _ (h.sig v) δ Id) (ds : Env δ (h.domains i v))

def observe := Curried.uncurry δ (h.domains i v) _ ((h.arrows i v) ▸ env f i) ds

/-- A higher-order occurrence denotes the whole plain function at
the caller's dictionaries, permuted by predicate identity. -/
def argument : (x : h.Local i) → Val δ ((h.entry i x).2.erase v.val)
  | .inr d => ds d
  | .inl j => h.observe j v f (((r j).ren v).pull ds)

def locals : Env δ (Numeric.Source.ctx (h.initial i) v.val) :=
  fun j => (h.at_position i v j).symm ▸ h.argument i v r f ds (h.position i j)

end Header

variable {h w notes s} {a : Format h w} (o : Origin h w notes s a)

def Origin.bodies (V : Core.Hom Numeric.Vector.fragment w.frag) (v : h.Index) : Bodies w.frag (h.sig v) :=
  fun i => h.close i v (o.route i) (a.emit o.row V v i)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
