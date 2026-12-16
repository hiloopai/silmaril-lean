module

public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Inst.Thms
public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Msg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/InstMsg.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

/-!
# Message passing at the instance (notes/concurrent/ra/cas.md 7.4, 7.5)

The triple of `RA/Atomic/Msg.lean` is for every meaning of formulas with `MsgSem`.  The instance of
`RA/Atomic/Inst.lean` has one: the family is `msg x`, and the two formulas of the `fork` are
`pts x 0 ∗ tok ½ y (msg x)` and `tok ½ y (msg x)`.  The closed statements follow.

* `msgSem`: every hypothesis of `MsgSem` is met.
* `msgPass_not_faults`: from any memory and at any view, no run of the RA pool on the machine of
  the stage faults.  `msgPass_exits`: a run that exits returns `37`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The instance has what `msg_pass` uses.** -/
def msgSem : MsgSem (CASUse.isem (𝔸 := 𝔸)) CASUse.iapp where
  fam := CASUse.IFam.msg
  pre x y := CASUse.IFml.star (CASUse.IFml.pts x (Val.num 0)) (CASUse.IFml.tok (1 / 2) y (CASUse.IFam.msg x))
  tok x y := CASUse.IFml.tok (1 / 2) y (CASUse.IFam.msg x)
  pre_smul _ _ _ := rfl
  tok_smul _ _ _ := rfl
  mono := CASUse.isem_mono
  full x V := by rw [CASUse.iapp_msg_one]; rfl
  other x v h V := by rw [CASUse.iapp_msg_other x h]; rfl
  pre_sem _ _ _ := rfl
  tok_sem _ _ _ := rfl

/-- **`msg_pass` does not fault**: from any memory and at any view, no run of the RA pool on the
machine of the stage faults.  The read of `x` by the parent is not a race with the write of the
child. -/
theorem msgPass_not_faults (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (mach 𝔸)
      (St.init (Tree.forget (msgPass (CASUse.IFml 𝔸) (msgSem (𝔸 := 𝔸)).pre (msgSem (𝔸 := 𝔸)).tok)),
        Views.init V) m :=
  CASUse.closed_not_faults (msgSem (𝔸 := 𝔸)).msgPass_triple m V

/-- **`msg_pass` returns `37`**: a run that exits returns the value that the child wrote. -/
theorem msgPass_exits {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.forget (msgPass (CASUse.IFml 𝔸) (msgSem (𝔸 := 𝔸)).pre (msgSem (𝔸 := 𝔸)).tok)),
        Views.init V) m N x V' m') : x = Val.num 37 := by
  obtain ⟨N₁, x₁, V₁, m₁, p₁, heq, hb, -⟩ :=
    CASUse.closed_exits (msgSem (𝔸 := 𝔸)).msgPass_triple hx
  exact CASUse.num_of_res heq hb

end Atomic

end RAV

end SSA
