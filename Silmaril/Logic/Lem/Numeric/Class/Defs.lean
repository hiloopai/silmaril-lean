module

public import Silmaril.Logic.Lem.Classes.Adapter.Publication
public import Silmaril.Logic.Lem.Numeric.Adapter.Forward
public import Silmaril.Logic.Lem.Numeric.Source.Thms

/-! # Classes whose parameter is a Lem length -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Elaboration (Namespace Scope Key Publication Check reject)
open Classes

abbrev Slot := Surface.Method × Ty 0 1

/-- The original method order is also the dictionary layout. All methods
are checked, including methods whose selector is hidden on this target. -/
structure Header where
  path : Key
  inlineFlag : Bool
  parameter : String
  fields : List Slot

abbrev Header.Index (c : Header) := Fin c.fields.length
def Header.method (c : Header) (i : c.Index) := (c.fields.get i).1
def Header.type (c : Header) (i : c.Index) := (c.fields.get i).2
def Header.key (c : Header) (i : c.Index) := c.path.dropLast ++ [(c.method i).name.val]

def Header.active (c : Header) (t : Surface.Target) : List c.Index :=
  (List.finRange c.fields.length).filter fun i => Elaboration.selected t (c.method i).targets

def FieldsIn (ns : Namespace) (x : String) (ms : List Surface.Method) (fs : List Slot) : Prop :=
  fs.map Prod.fst = ms ∧ ∀ f ∈ fs, Source.TypeIn ns ⟨[], [x]⟩ f.1.ty.val f.2

/-- Preserve vector inputs and outputs in the same reducible form
used for sized pattern domains. -/
def normalize {n k} : Ty n k → Ty n k
  | .arr a b => .arr (normalize a) (normalize b)
  | a => Source.captureDomain a

theorem normalize_eq {n k} (a : Ty n k) : normalize a = a := by
  induction a <;> simp [normalize, Source.captureDomain_eq, *]

def fieldsIn (ns : Namespace) (x : String) (fuel : Nat) :
    (ms : List Surface.Method) → Check {fs // FieldsIn ns x ms fs}
  | [] => .ok ⟨[], rfl, by simp⟩
  | m :: ms => do
    let ⟨a, h⟩ ← Source.lowerTypeIn ns ⟨[], [x]⟩ fuel m.ty
    let ⟨fs, hs, all⟩ ← fieldsIn ns x fuel ms
    have ha : Source.TypeIn ns ⟨[], [x]⟩ m.ty.val (normalize a) := (normalize_eq a).symm ▸ h
    return ⟨(m, normalize a) :: fs, congrArg (m :: ·) hs, List.forall_mem_cons.mpr ⟨ha, all⟩⟩

def lengthTag (x : String) := "#length-qualified:" ++ x

def tags (x : String) := [Adapter.Constrained.tag x, lengthTag x]

def marked (ns : Namespace) (k : Key) :=
  Classes.Adapter.hasMetadata (k.dropLast ++ [lengthTag (k.getLastD "")]) ns

def publication (t : Surface.Target) (s : Scope) (x : String) (ms : List Surface.Method) : Publication :=
  let p := Classes.Adapter.classNames s x (Classes.Adapter.activeMethods t ms)
  { p with values := [], families := p.values, metadata := p.values.flatMap tags }

inductive ClassIn (t : Surface.Target) (s : Scope) : Surface.DeclNode → Publication → Header → Prop where
  | mk {flag x n ms fs} : FieldsIn s.visible n.val ms fs → (ms.map (·.name.val)).Nodup →
      Classes.Adapter.clearMethods s (Classes.Adapter.activeMethods t ms) →
      ClassIn t s (.classDef flag x (.length n) ms) (publication t s x.val ms) ⟨s.key x.val, flag, n.val, fs⟩

def readClass (t : Surface.Target) (s : Scope) (fuel : Nat) (d : Surface.Decl) :
    Check {z : Publication × Header // ClassIn t s d.val z.1 z.2} :=
  match d with
  | ⟨sp, .classDef flag x (.length n) ms⟩ => do
    let ⟨fs, hf⟩ ← fieldsIn s.visible n.val fuel ms
    if h : (ms.map (·.name.val)).Nodup ∧ Classes.Adapter.clearMethods s (Classes.Adapter.activeMethods t ms) then
      return ⟨(_, ⟨s.key x.val, flag, n.val, fs⟩), .mk hf h.1 h.2⟩
    else reject sp "duplicate or invalid numeric class method"
  | other => reject other.span "expected a numeric class"

def dictionary {n k} : {d : Nat} → (Fin d → Ty n k) → Ty n k
  | 0, _ => .bool
  | _+1, ts => .prod (ts 0) (dictionary (fun j => ts j.succ))

theorem erase_dictionary {n k d} (ts : Fin d → Ty n k) (ν : Assignment k) :
    (dictionary ts).erase ν = Dictionary.type (fun j => (ts j).erase ν) := by
  induction d <;> simp only [dictionary, Ty.erase, Dictionary.type, *]

namespace Header
variable (c : Header) (i : c.Index)
def plain : Scheme 0 1 := ⟨[], c.type i⟩
def selector : Scheme 0 1 := ⟨[], .arr (dictionary c.type) (c.type i)⟩
def inputs : Elaboration.FamilyInputs := ⟨⟨0, 1, c.plain i⟩, [dictionary c.type]⟩

theorem inputs_lower : (c.inputs i).lower = ⟨0, 1, c.selector i⟩ := rfl

def atWidth (width : Nat) (j : c.Index) := (c.type j).erase (fun _ => width)
def factory (width : Nat) : Core.Scheme := ⟨0, Dictionary.type (c.atWidth width)⟩

theorem selector_at (width : Nat) :
    (c.selector i).body.erase (fun _ => width) = .arr (c.factory width).body (c.atWidth width i) :=
  congrArg (fun a => Core.Ty.arr a _) (erase_dictionary c.type _)

end Header
end Silmaril.Logic.Lem.Numeric.Class
