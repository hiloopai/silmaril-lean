module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostStage.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostLift.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

/-! ## The map -/

variable (Fam) in
/-- The arguments along `liftHom`: the family of a ghost operation is lifted. -/
def liftArg : (k : (gsig 𝔸).Kind) → (gsig 𝔸).Arg k → (gsigW 𝔸 Fam).Arg k
  | .inl _ => fun a => a
  | .inr (.inhale _) => fun 𝓟 => liftW Fam 𝓟
  | .inr (.exhale _) => fun 𝓟 => liftW Fam 𝓟
  | .inr (.observe _) => fun 𝓟 => liftW Fam 𝓟
  | .inr .new => fun u => u

variable (Fam) in
/-- **The map that lifts the families of the ghost operations** from heaps to the states of the
stage.  It is the identity on the kinds, on the arguments of the actions and on the results. -/
def liftHom : ActSig.Hom 𝔸 (gsig 𝔸) (gsigW 𝔸 Fam) where
  kind := id
  arg := liftArg Fam
  ret := fun _ b => b
  arg_smul := fun π k a => by
    rcases k with k | (s | s | s | _)
    · rfl
    · exact (smul_liftW π a).symm
    · exact (smul_liftW π a).symm
    · exact (smul_liftW π a).symm
    · rfl
  ret_smul := fun π k b => by
    rcases k with k | (s | s | s | _) <;> rfl

theorem liftHom_retBij : (liftHom (𝔸 := 𝔸) Fam).RetBij := fun _ => Function.bijective_id

end Atomic

end RAV

end SSA
