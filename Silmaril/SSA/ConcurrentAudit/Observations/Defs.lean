module

public import Silmaril.SSA.Krishnaswami.Seg.Names.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms

/-! Negative tests for Neel Krishnaswami's *ssa-v2*, concurrent model §5.8.
See `NOTICES/KrishnaswamiSSA`. The variants here are for comparison only. -/

@[expose] public section

namespace SSA.ConcurrentAudit.Observations

open Nom Seg

/-- One feedback state and one end. Its position alone conveys neither bit. -/
def feedback (m : Mark) (_ : Unit) : Obs Unit (Unit ⊕ Unit) :=
  ⟨{(m, .inr ())}, ∅, False⟩

/-- One position, named results and literal dead labels. -/
abbrev Raw (L X : Type) [Nominal ℕ X] := Obs L (Res ℕ X)

/-- A proposed variant of `Seg.ext`. Take all minimal representatives avoiding
the declared support of the continuation. Bind the successes, leave dead labels
literal, and impose no uniform bound on free output names. -/
def rawExt {L X Y : Type} [Nominal ℕ X] [Nominal ℕ Y] (D : Finset ℕ)
    (f : X → Raw L Y) (o : Res ℕ X) : Raw L Y where
  ex := {e | ∃ B x, B ⊆ supp x ∧ Disjoint B D ∧ o = Res.mk B x ∧
    ∃ y, (e.1, y) ∈ (f x).ex ∧ Res.nu B y = e.2}
  dead := {d | ∃ B x, B ⊆ supp x ∧ Disjoint B D ∧ o = Res.mk B x ∧ d ∈ (f x).dead}
  inf := ∃ B x, B ⊆ supp x ∧ Disjoint B D ∧ o = Res.mk B x ∧ (f x).inf

/-- Compose using the original observation bind. -/
def rawBind {L X Y : Type} [Nominal ℕ X] [Nominal ℕ Y] (D : Finset ℕ)
    (s : Raw L X) (f : X → Raw L Y) : Raw L Y := s.bind (rawExt D f)

/-- Return one private name. -/
def hidden {L : Type} (a : ℕ) : Raw L ℕ := Obs.ret (Res.mk {a} a)

/-- Forget the private name. -/
def forget (_ : ℕ) : Raw Empty Unit := Obs.ret (Res.mk ∅ ())

/-- Equivariant choice of a public name, even when none was supplied. -/
def guess (_ : Unit) : Raw Empty ℕ :=
  ⟨{e | ∃ b : ℕ, e = (1, Res.mk ∅ b)}, ∅, False⟩

/-- Cover the input name as a literal dead label and also return unit. -/
def report (b : ℕ) : Raw ℕ Unit := ⟨{(1, Res.mk ∅ ())}, {b}, False⟩

/-- The last continuation uses a public parameter. -/
def give (a : ℕ) (_ : Unit) : Raw ℕ ℕ := Obs.ret (Res.mk ∅ a)

end SSA.ConcurrentAudit.Observations
