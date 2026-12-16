module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Execution
public import Silmaril.SSA.LexEquations.Reflection.Thms

/-!
# Three native presentations of provable region equality

Neel Krishnaswami's lexical and dominance-checked SSA use the inherited
λ_lab equality. We use the existing splits for both and the existing
λ_lab readback at a list of exits.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational

universe i w v u

open CategoryTheory
open Silmaril.SSA.IndexedProducts (Split TermPresentation)
open Silmaril.SSA.CalculusInstitution (World)

variable {X : Sig} {Γ L : Ctx X} {d : Dialect}

def control (u : Control d X Γ (lty L) .reg) : Provable.Meaning X Γ L :=
  Quotient.mk _ (LexEquations.readback u.expand)

theorem control_eq_iff (u v : Control d X Γ (lty L) .reg) :
    control (L := L) u = control (L := L) v ↔ LEqv u.expand v.expand :=
  Quotient.eq.trans LexEquations.readback_iff

theorem control_tree (r : Region d X Γ L) : control (L := L) r.control = Provable.tree r := by
  unfold control
  rw [Region.expand_control]
  exact Quotient.sound r.expand.back_tr

noncomputable def controlSplit (d : Dialect) :
    Split (Control d X Γ (lty L) .reg) (Provable.Meaning X Γ L) where
  expand := control
  quote x := ((Provable.treeSplit d).quote x).control
  expand_quote x := (control_tree _).trans ((Provable.treeSplit d).expand_quote x)

/-- Interpret a class in the caller's indexed Elgot Freyd background. -/
theorem eval_control (W : World) (I : Interp X W.K) (t : Control d X Γ (lty L) .reg) :
    Provable.fragment.eval W I (j := (Γ, L)) (control (L := L) t) = I.interpL t.expand :=
  I.sound_lab (LexEquations.tr_readback t.expand)

/-- Only computation regions with a list of exits, not arbitrary label
terms. These are normalized by provable equality after expansion. -/
noncomputable def labelRegions (d : Dialect) : TermPresentation Provable.language where
  Raw {S} j := Control d S j.1 (lty j.2) .reg
  split _ := controlSplit d

/-- This comparison is independent of MLIR. It includes all list exits,
all signature maps and interpretations in the chosen Freyd backgrounds. -/
noncomputable def labelTreeIso (d : Dialect) {H : Type i} (world : H → World.{w,v,u}) :
    Indexed.institution d (labelRegions d) (Provable.fragment.inFamily world) ≅
      Indexed.institution d (Provable.trees d) (Provable.fragment.inFamily world) :=
  expansionIso d _ _ ≪≫ (expansionIso d _ _).symm

inductive Form
  | label (d : Dialect)
  | lexical (d : Dialect)
  | ordinary (d : Dialect)

namespace Form

def Raw (b : Form) (X : Sig) (Γ L : Ctx X) : Type :=
  match b with
  | .label d => Control d X Γ (lty L) .reg
  | .lexical d => Region d X Γ L
  | .ordinary d => Flat d X Γ L

noncomputable def split (b : Form) (X : Sig) (Γ L : Ctx X) :
    Split (b.Raw X Γ L) (Provable.Meaning X Γ L) :=
  match b with
  | .label d => controlSplit d
  | .lexical d => Provable.treeSplit d
  | .ordinary d => Provable.graphSplit d

end Form

end SSA.Indexed.MLIR.Regions.Relational
