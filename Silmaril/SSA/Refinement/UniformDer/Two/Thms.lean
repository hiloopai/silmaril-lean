module

public import Silmaril.SSA.Refinement.UniformDer.Two.Defs
import Silmaril.Proofs.SSA.Refinement.UniformDer.Two

/-!
# A name-losing loop with a decreasing variant

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.TwoRounds

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open ForgetLocation (K M exit loc void Label)
open Nom SepAlg
open scoped ProdAlg Pointwise

/-- The premise uses standard axioms, product beta and congruence. -/
theorem squareDer : Fixed (.eqLab true (.prod K dst) left right src) :=
  Proofs.squareDer

/-- Constructed with `derive_feedback`, with no unrestricted outer `fixUnif`
in the derivation. The two-element variant decreases at the backedge. -/
theorem loopDer : Fixed (.eqLab true K loopL loopR src) :=
  Proofs.loopDer

/-- Apply standard-heap soundness to the derived equation. -/
theorem poolLoop : CEqLab (poolEq ℕ) K loopL loopR src :=
  sound_rules (j := .lab K loopL loopR src) loopDer

theorem losesName : ¬ erase.KeepsNames src :=
  Proofs.losesName

/-- The source changes labels once and then takes the exit. -/
theorem backedge (x : ℕ) :
    source.den () (.inl x) = Tree.ret (.inr (.inr ())) ∧ source.den () (.inr ()) = Tree.ret (.inl ()) :=
  ⟨rfl, rfl⟩

theorem returns (x : ℕ) : loopL.den () (.inl x) = Tree.ret () ∧ loopR.den () (.inl x) = Tree.ret () :=
  Proofs.returns x

end SSA.Designated.SC.Std.TwoRounds
