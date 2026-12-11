module

public import Silmaril.Logic.Lem.Library.Word.Compatibility.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
public import Silmaril.Logic.Lem.Library.Word.Laws
public import Silmaril.Logic.Lem.Shallow.Targets
import Silmaril.Proofs.Logic.Lem.Library.Word.Compatibility

/-! # Recover a named client from its installed operator and checked body -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Compatibility
open Core Elaboration

variable {k : Key} {t : Surface.Target} (p : Standard.Prepared t)
  {r : Rules} {fs : List Surface.File} (b : DevelopmentWith r p.types fs)

theorem equation {o : Shift} (f : Shallow.Value b k ⟨0, ty⟩)
    (g : Binding b.world (shift o).key) (policy : Delegates p r)
    (supplied : b.files.jobs.any (Agreement.declares t (shift o)))
    (saved : @Term.value _ b.world.types _ _ b.world.runtime (flipped g) = b.world.runtime _ f.symbol) :
    ∀ count x, read p b f count x = o.run x count.toNat :=
  Proofs.equation p b f g policy supplied saved

/-- Demand both a specification job and a matching saved client body.
The check compares typed symbols and never evaluates a runtime function. -/
def client? (policy : Delegates p r) (o : Shift) (k : Key) : Option (Client p b o k) := do
  if supplied : b.files.jobs.any (Agreement.declares t (shift o)) then
    let g ← Library.Lists.Inline.Check.resolve b.world (shift o).key ty
    let f ← Shallow.value? b k ⟨0, ty⟩
    match h : b.world.bodyAt f.key with
    | none => none
    | some old =>
      let ⟨saved⟩ ← Library.Lists.Inline.Check.matchBody b.world.symbolEq f.found (flipped g) old
      return ⟨f, by rw [h]; rfl, equation p b f g policy supplied saved⟩
  else none

theorem agree_iff {s u : Key} (a : Client p b .arithmetic s) (l : Client p b .right u)
    (count x : BitVec 32) :
    read p b a.binding count x = read p b l.binding count x ↔ count.toNat = 0 ∨ x.msb = false := by
  rw [a.equation, l.equation]
  exact Shift.right_eq_iff x count.toNat

variable {p b}

private theorem across {w : World} {D E : TypeModel} (h : w.types = D) (g : w.types = E)
    (f : w.frag.Const ⟨0, ty⟩) :
    HEq (w.runtimeAt h _ f Fin.elim0) (w.runtimeAt g _ f Fin.elim0) := by cases h; cases g; rfl

theorem Client.native {o : Shift} (a : Client p b o k) :
    HEq (a.binding.apply Fin.elim0) (fun count x : BitVec 32 => o.run x count.toNat) :=
  (across b.files.extension.types_eq (b.files.extension.types_eq.trans p.machine.eq_types.symm)
    a.binding.symbol).trans (heq_of_eq (funext fun count => funext (a.equation count)))

/-- Translate this same saved body in both induced models. -/
theorem Client.targets {o : Shift} (a : Client p b o k)
    (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) :
    let f := fun count x : BitVec 32 => o.run x count.toNat
    HEq (a.binding.readHOL4 a.saved V stem Fin.elim0) f ∧
      HEq (a.binding.readIsabelle a.saved Fin.elim0) f := by
  rw [Shallow.Value.readHOL4_eq, Shallow.Value.readIsabelle_eq]
  exact ⟨a.native, a.native⟩

end Silmaril.Logic.Lem.Library.Word.Compatibility
