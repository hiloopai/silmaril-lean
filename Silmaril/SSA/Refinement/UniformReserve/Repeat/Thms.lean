module

public import Silmaril.SSA.Refinement.UniformReserve.Repeat.Defs
import Silmaril.Proofs.SSA.Refinement.UniformReserve.Repeat

/-!
# A name-losing square that cannot be proved at the inner flag

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve.Repeat

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void loc erase exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

/-- Remember the location by equality with the ghost, with no token assumptions. -/
theorem indexed : Indexed M erase V := Proofs.indexed

/-- Every backedge still satisfies the fiber at the original ghost. -/
theorem stable : Fixed ℕ (.lab .part (.prod K.wk V) source.wkG V) := Proofs.stable

/-- The outer square uses the released fork/join law. -/
theorem square : Fixed ℕ (.eqLab true (.prod K K) left right M) := Proofs.square

/-- Derivable without unrestricted outer uniformity. -/
theorem loop : Fixed ℕ (.eqLab true K loopL loopR M) := Proofs.loop

/-- The original invariant does not qualify for direct named uniformity. -/
theorem losesName : ¬ erase.KeepsNames M := ForgetLocation.losesName

/-- The first segment ends at a fork on the left and at a return on the right. -/
theorem notTyped : ¬ CEqLab (teqEq ℕ) (.prod K K) left right M := Proofs.notTyped

/-- No inner derivation, even using unrestricted inner uniformity. -/
theorem notInner : ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqLab false (.prod K K) left right M) :=
  fun d => notTyped (CEq.sound_std_teq (j := .lab _ _ _ _) d.toOn)

/-- Any derivation of this square needs an outer law step. -/
theorem needsLaw {R : Bool → CRuleD16 → Prop} (no : ¬ R true .law) :
    ¬ CDerOn (specs ℕ) (eff ℕ) (ax ℕ) R (.eqLab true (.prod K K) left right M) :=
  fun d => notTyped (sound_without_outer_law (j := .lab _ _ _ _) no d)

end SSA.Designated.SC.Std.UniformReserve.Repeat
