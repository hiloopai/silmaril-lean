module

public import Silmaril.Logic.Lem.Recursion.Spine.Import
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Reconstruct
public import Silmaril.Logic.Lem.Library.Numbers.Installation.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs

/-! # The original List.(::) specification and the issued definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Installation
open Core Elaboration Recursion.Spine
variable {w v : World}

/-- Retain the existing source import rule and require the single
definition at the actual incoming world's list symbol. -/
def Binding (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) : Prop :=
  Cons.Imports w.frame s d pub v.frame ∧ Numbers.Installation.Defines Cons.key (Cons.body w) f

def check? (f : Extension w v) (s : Scope) (pub : Publication) :
    (d : Surface.Decl) → Option (PLift (Binding f s d pub))
  | ⟨l, .spec x none ty⟩ => do
    if site : s.key x.val = Cons.key ∧ s.available x.val = true ∧ pub = {values := [x.val]} then
      let ⟨sig, typed⟩ ← (signatureIn s.visible (1 + (l.stop.offset - l.start.offset)) ty).toOption
      if eq : sig.scheme = Cons.scheme then
        let ⟨step⟩ ← Numbers.Installation.defines? Cons.key (Cons.body w) f
        have src : Cons.Imports w.frame s ⟨l, .spec x none ty⟩ pub v.frame := by
          cases step with | add fresh =>
            exact ⟨w, x, ty, sig, rfl, rfl, site.1, site.2.1, typed, eq, fresh, site.2.2, rfl⟩
        return ⟨src, step⟩
      else none
    else none
  | _ => none

def contract : Reconstruction.Whole.Contract := fun f s d pub _ => Binding f s d pub

variable {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

theorem Binding.noOperands (h : Binding f s d pub) : Reconstruction.Whole.operands d.val = [] := by
  obtain ⟨_, _, _, _, _, eq, _⟩ := h.1
  rw [eq]; rfl

def Binding.installation (h : Binding f s d pub) : Reconstruction.Whole.Installation contract f s d pub :=
  let empty := congrArg List.length h.noOperands
  ⟨fun i => (Fin.cast empty i).elim0, h, fun i => (Fin.cast empty i).elim0⟩

/-- Equality of polymorphic operations in the candidate's carriers.
Only the incoming cons slot matters, even if nil and foldr vary. -/
def Agrees (f : Extension w v) (N : Interpretation v.frag) : Prop :=
  ∃ c, v.lookup Cons.key = some ⟨Cons.scheme, c⟩ ∧
    N.terms _ c = (N.reduct f.hom).terms Cons.scheme (w.lists _ .cons)

def meaning : Standard.Denotation.Whole.Meaning contract := fun {_ _ f _ _ _} _ N => Agrees f N

def law : Reconstruction.Whole.Contract.Law contract :=
  fun x => ∀ I, Standard.Denotation.Whole.inputLaw I meaning x

end Silmaril.Logic.Lem.Library.Lists.Installation
