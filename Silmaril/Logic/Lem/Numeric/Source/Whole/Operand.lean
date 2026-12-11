module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Header
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Forward
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching

/-! # The written operand of a numeric family at every admissible size -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Reconstruction.Expression
open Elaboration (Frame Namespace)
open Meaning (DomainForms Meanings profile references direct valuesAt)
variable {w : Frame} {s : Signature} {ns : Namespace} {raw e : Surface.ExprNode}
  {initial : Locals s} {T : Core.TypeModel}

/-- A single description of the scope just after the equal sign. -/
structure Operand (ns : Namespace) (s : Signature) (initial : Locals s) (raw e : Surface.ExprNode) where
  locals : Locals s
  result : s.params.Ty
  header : Header ns raw locals result initial e s.scheme.body

abbrev Populated (s : Signature) := ∃ ν, Satisfies s.scheme.ranges ν

/-- Use the common tree with the preceding frame's lookup. Frame
equality suffices, even if a class rule originates in another policy. -/
abbrev Trees (w : Frame) (ns : Namespace) (raw : Surface.ExprNode) (c : Reconstruction.Whole.Family) :=
  (i : c.Index) → let a := c.context i
    Tree w.lookup ns a.params a.forms a.locals a.ctx raw a.type

def Operand.family (u : Operand ns s initial raw e) (w : Frame) (h : Populated s)
    (X : DomainForms s) : Reconstruction.Whole.Family :=
  .sized (Satisfies s.scheme.ranges) h fun ν ok =>
    ⟨s.params.types, Meaning.names u.locals, Meaning.context ν u.locals, u.result.erase ν,
      profile ns s ν (references w ns s ν (X ν ok))⟩

variable {X : DomainForms s} {h : Populated s}

/-- Interpret the actual operand tree and close its source header. -/
noncomputable def Operand.value (u : Operand ns s initial raw e) (hd : w.types = Vector.types T)
    (M : @Core.Model w.types w.frag)
    (μ : ∀ ν ok, Meanings (Vector.types T) (X ν ok)) (trees : Trees w ns raw (u.family w h X))
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)
    (δ : Core.TyEnv s.params.types.length) (ρ : Capture.Values T ν δ initial) :
    Capture.Value T ν δ s.scheme.body :=
  letI := Vector.types T
  u.header.close ν ok δ (fun τ => (trees ⟨ν, ok⟩).denote (hd ▸ M) δ
    (direct ok (valuesAt hd M ok (μ ν ok)) δ) (Meaning.env ν δ _ τ)) ρ

abbrev bare (s : Signature) : DomainForms s := fun _ _ => ordinary s.params.types

noncomputable def Operand.plain (u : Operand ns s [] raw e) (hd : w.types = Vector.types T)
    (M : @Core.Model w.types w.frag)
    (trees : Trees w ns raw (u.family w h (bare s))) : s.scheme.Values (Vector.types T) :=
  letI := Vector.types T
  fun ν ok δ => cast (congrArg HOL.Pointed.carrier (s.scheme.body.denote_erase ν δ))
    (u.value hd M (fun _ _ _ => noForms) trees ν ok δ (fun j => j.elim0))

open Adapter.Constrained (locals supply)
variable {v : Elaboration.World} {c : Adapter.Constrained.Scope v} {q : Adapter.Constrained.Signature}

noncomputable def Operand.qualified (u : Operand c.visible q.plain (Adapter.Constrained.locals [] q.needs) raw e)
    (hd : v.types = Vector.types T)
    (M : @Core.Model v.types v.frag) {pop : Populated q.plain}
    (trees : Trees v.frame c.visible raw (u.family v.frame pop (Meaning.Methods c q.needs))) :
    q.Values (Vector.types T) :=
  letI := Vector.types T
  fun ν ok δ ds => cast (congrArg HOL.Pointed.carrier (q.plain.scheme.body.denote_erase ν δ))
    (u.value (w := v.frame) hd M (fun _ _ => Meaning.Methods.value (hd ▸ M)) trees ν ok δ
      (supply ν δ [] (fun j => j.elim0) q.needs ds))

variable {qs : List Surface.Pattern} {f : Adapter.Forward w ns e s}

def Prefix.family (u : Prefix f qs raw) (h : Populated s) : Reconstruction.Whole.Family :=
  .sized (Satisfies s.scheme.ranges) h fun ν _ =>
    ⟨s.params.types, u.names, u.context ν, u.result.erase ν, u.Form ν⟩

/-- Full native function of a forwarded operand, including header
parameters and any inner unapplied suffix. -/
def Prefix.value (u : Prefix f qs raw) (hd : w.types = Vector.types T)
    (M : @Core.Model w.types w.frag)
    (trees : Trees w ns raw (u.family h)) : s.scheme.Values (Vector.types T) :=
  letI := Vector.types T
  let N : @Core.Model (Vector.types T) w.frag := hd ▸ M
  fun ν ok δ => cast (congrArg HOL.Pointed.carrier (s.scheme.body.denote_erase ν δ))
    (Eq.ndrec (motive := Core.Val δ)
      (Core.Curried.curry δ _ _ ((trees ⟨ν, ok⟩).denote N δ
        (u.meaning ν N ok δ))) (u.arrow_at ν).symm)

end Silmaril.Logic.Lem.Numeric.Source.Whole
