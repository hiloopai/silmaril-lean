module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Meaning

/-! # Sending located source premises to the installed datatype component -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression
open Core Elaboration Adapter Reconstruction.Expression

variable {P : Prepared} {w : World} (C : Runtime P w) {n : Nat} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {ns : Namespace}
    {fs : Fields} {qs : Fin n → Site ps}

include C in
theorem carriers : Carriers P.families w.types := fun g h => C.types.symm ▸ P.realizes g h

def Row.installed (r : Row P.families n) : Adapter.Record P w.types n :=
  ⟨(r.layout.branch (carriers C)).focus, ⟨r.layout.family, r.layout.family.property, rfl⟩,
    r.label, r.single, r.labels⟩

def Layout.hom (b : Layout P.families n) : Hom b.group.fragment w.frag :=
  letI := w.types
  (C.use (b.branch (carriers C)).focus).hom

/-- Look up the published symbol. The default totalizes the handler on
unlicensed inputs. A licensed constructor must pass the actual lookup. -/
def Layout.symbol (b : Layout P.families n) (x : String) : w.frag.Const b.sig :=
  let fallback := b.hom C _ (.op anchor b.index b.tag .ctor)
  match w.lookup (b.key x) with
  | some ⟨s, z⟩ => if h : s = b.sig then h ▸ z else fallback
  | none => fallback

def Layout.ref (b : Layout P.families n) (x : String) : Ref w.frag n :=
  ⟨b.sig, b.symbol C x, b.args⟩

variable {r : Row P.families ps.length} {base : Option (Operand qs ls Γ r.layout.self)}
    {j : r.layout.Slot} (cs : ∀ i, (qs i).Code w.frag)

def Operand.child (x : Operand qs ls Γ a) : Child w.frag Γ a :=
  (x.source, x.read (A := Site.Code w.frag) cs)

def Slot.input : Slot r ns fs base j →
    Input (r.installed C) ns fs (base.map (Operand.child cs)) j
  | .write k ok rhs .. => .supplied k ok (rhs.child cs).2
  | .keep old h absent => .omitted (old.child cs) (congrArg (Option.map (Operand.child cs)) h) absent

@[simp] theorem Slot.input_position (x : Slot r ns fs base j) :
    (x.input C cs).position = x.position := by cases x <;> rfl

def Assignments.inputs (xs : Assignments r ns fs base) :
    Inputs (r.installed C) ns fs (base.map (Operand.child cs)) :=
  ⟨fun j => (xs.slots j).input C cs, by
    have eq := funext (fun j => (xs.slots j).input_position C cs)
    exact eq.symm ▸ xs.complete, xs.nonempty⟩

def code : Handler (Form P.families ns ps) (Site.Code w.frag)
  | _, _, _, .ctor b x .., _ => .global (b.ref C x)
  | _, _, _, .split .., c => c 0
  | _, _, _, .get r j .., c => (r.installed C).branch.get (C.use _) (c 0) j
  | _, _, _, .record _ _ xs, c => (xs.inputs C c).emit (C.use _)

/-- The runtime certificate at an ordinary constructor is the interface
of a checked declaration. Record operations come from the component. -/
def published : Condition (Form P.families ns ps) w.frag
  | _, _, _, .ctor b x .., _ => Exposes w.frame (b.branch (carriers C)).law b.index b.tag x
  | _, _, _, .split .., _ | _, _, _, .get .., _ | _, _, _, .record .., _ => True

/-- Primitive model laws at the signatures, independent of child terms,
their lowering, and the surrounding source expression. -/
def aligned {D : TypeModel} (L : Carriers P.families D) (M : @Model D w.frag) :
    Condition (Form P.families ns ps) w.frag
  | _, _, _, .ctor b x .., _ => M _ (b.symbol C x) = (b.branch L).law.model _ (.op anchor b.index b.tag .ctor)
  | _, _, _, .split .., _ => True
  | _, _, _, .get r .., _ | _, _, _, .record r .., _ =>
    M.reduct (r.layout.hom C) = (r.layout.branch L).law.model

end Silmaril.Logic.Lem.Datatype.Source.Expression
