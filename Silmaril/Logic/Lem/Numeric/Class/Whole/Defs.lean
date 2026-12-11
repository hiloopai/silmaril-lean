module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Thms
public import Silmaril.Logic.Lem.Numeric.Class.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Defs

/-! # Original operands and whole-family equations for length classes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole
open Elaboration (Frame World Extension Scope Publication Key bindingRhs selected)
open Reconstruction.Whole (Plan Contract Installation)
open Source.Whole (Operand Trees Populated Export Equation WrittenDomain)
variable {w : World} {s : Scope} {q : Qualified} {T : Core.TypeModel} {notes : List Note}
  {raw rhs : Surface.ExprNode} {inh : Populated q.plain}

/-- The plan begins inside the written formals, with the ordered
dictionary binders outside those formals. -/
abbrev Inside (s : Scope) (q : Qualified) (raw rhs : Surface.ExprNode) :=
  Operand s.visible q.plain (Qualified.locals [] q.needs) raw rhs

def family (w : World) (notes : List Note) (inh : Populated q.plain) (a : Inside s q raw rhs) :=
  a.family w.frame inh (Qualified.Form w notes s.visible q.needs)

noncomputable def value (hd : w.types = Vector.types T) (a : Inside s q raw rhs)
    (ys : Trees w.frame s.visible raw (family w notes inh a)) (M : @Core.Model w.types w.frag) :
    q.lower.scheme.Values (Vector.types T) :=
  letI := Vector.types T
  let μ := fun ν ok => Qualified.Form.value (ds := q.needs) (ns := s.visible) (notes := notes)
    (ν := ν) (ok := ok) (hd ▸ M)
  fun ν ok δ => cast (congrArg HOL.Pointed.carrier (q.lower.scheme.body.denote_erase ν δ))
    (Qualified.curry (s := q.plain) ν δ [] _ q.needs (a.value hd M μ ys ν ok δ) (fun j => j.elim0))

def Projects (t : Surface.Target) (c : Class.Header) (v : Frame) (N : @Core.Model v.types v.frag) : Prop :=
  letI := v.types
  ∀ i ∈ c.active t, ∃ f : Core.Hom (c.selector i).fragment v.frag,
    v.familyAt (c.key i) = some ⟨0, 1, c.selector i, f⟩ ∧ N.reduct f = c.meaning i

/-- Each clause determines its operand contexts and the equation for
the chosen trees. No lowered expression is part of the contract. -/
inductive Clause (t : Surface.Target) (s : Scope) :
    (w v : Frame) → (d : Surface.Decl) → Publication → (plan : Plan d) → Equation w v s plan → Prop where
  | header {r} (w : World) (hr : w.rules = some r) (m : Elaboration.NoteMap Note r.Note)
      {v : World} {l flag x n ms pub c} :
      ClassIn t s (.classDef flag x (.length n) ms) pub c → (headers (history hr m)).lookup c.path = none →
      Selectors c m w (c.active t) v →
      Clause t s w.frame v.frame ⟨l, .classDef flag x (.length n) ms⟩ pub Fin.elim0 (fun _ _ N => Projects t c v.frame N)
  | spec {r} (w : World) (hr : w.rules = some r) (m : Elaboration.NoteMap Note r.Note) {l x ascii ty q}
      {atSite : Option (Adapter.Constrained.Site w)} :
      q.Specifies s.visible (Qualified.lookup s.visible (history hr m) atSite) ty →
      Clause t s w.frame (w.prepend (w.noteOf hr (m.put (.pending (s.key x.val) q)))).frame
        ⟨l, .spec x ascii ty⟩ (q.pending x.val ascii) Fin.elim0 (fun _ _ _ => WrittenDomain ty q.lower)
  | binding {r T} (w : World) (hr : w.rules = some r) (m : Elaboration.NoteMap Note r.Note)
      {v l ts b x rhs q} (inh : Populated q.plain) (hd : w.types = Vector.types T)
      (out : Export T v (s.key x.val) q.lower) (a : Inside s q b.body.val rhs.val) :
      selected t ts → bindingRhs b = some (x, rhs) → Qualified.Origin w (history hr m) s x.val rhs q →
      s.visible.constructorAt [x.val] = none → w.lookup (s.key x.val) = none → w.familyAt (s.key x.val) = none →
      Clause t s w.frame v ⟨l, .value (.plain ts b)⟩ (Qualified.names s x.val)
        (fun _ => family w (history hr m) inh a) (fun ys M N => out.value N = value hd a (ys (0 : Fin 1)) M)

def contract (t : Surface.Target) : Contract :=
  fun {w v} _ s d p plan => ∃ law, Clause t s w.frame v.frame d p plan law

def Matches (t : Surface.Target) {C : Contract} : Contract.Law C :=
  fun {w v f s d p} a =>
    @Core.Model.reduct w.types _ _ f.hom (v.runtimeAt f.types_eq) = w.runtime ∧
      ∃ law, Clause t s w.frame v.frame d p a.plan law ∧ law a.trees w.runtime v.runtime

def Ready (t : Surface.Target) {w v : World} (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) :=
  ∃ a : Installation (contract t) f s d p, Matches t a

def site (d : Surface.Decl) (pub : Publication) : Bool :=
  match d.val with
  | .classDef _ _ (.length _) _ => true
  | _ => Source.Whole.site d pub

end Silmaril.Logic.Lem.Numeric.Class.Whole
