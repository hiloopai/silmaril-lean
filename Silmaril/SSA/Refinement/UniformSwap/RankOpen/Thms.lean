module

public import Silmaril.SSA.Refinement.UniformSwap.RankOpen.Defs
public import Silmaril.SSA.Refinement.UniformSwap.RankReverse.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankModel

/-!
# A model of the structural SC equation rules

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

/-- Equality of well-founded mark tests, with the original safety
posts. This auxiliary equality does not compare terminal outcomes. -/
def EqSem.marks : EqSem T where
  Rel Q Sp D a b p := MarkEq I.Mt T.sem Q Sp D a b p
  safe h := h.safe
  refl _ _ _ h := by exact Pool.UniformSwap.Proofs.mark_refl h
  symm h := by exact Pool.UniformSwap.Proofs.mark_symm h
  trans h h' := by exact Pool.UniformSwap.Proofs.mark_trans h h'
  bind m n k f g sub hp c d := by
    exact MarkProofs.bind T he hi hw hl m n k f g sub hp c d
  dagger _ m c c' sq _ _ _ base sx _ mem := by
    exact Pool.UniformSwap.Proofs.mark_dagger hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul m c c' sq base sx mem
  fork _ _ _ a b f g := by exact MarkProofs.fork T he hi hw hl a b f g
  frame m hp c j := by exact MarkProofs.frame T he hw m hp c j
  forget post x y part cmp := by exact MarkProofs.forget T he hw post x y part cmp

/-- The unrestricted uniformity principle holds for this equality.
The body need not terminate or retain private names. -/
theorem EqSem.marks_unif : (EqSem.marks T he hi hw hl).Unif :=
  fun _ _ _ cs bs ts ok _ hs hb sq _ _ _ sub sx m =>
    Pool.UniformSwap.Proofs.mark_feedback hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul (monotone_namesPost _) (monotone_namesPost _) cs bs ts
      (fun _ z p h => ⟨ok z p h.1, h.2⟩) hs hb sq sub sx m

end SSA.Designated.SC
