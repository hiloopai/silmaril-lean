module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqThrF.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqAt.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws that are not laws of threads, for equality at a type: the trees
(notes/concurrent/theorems.md (L1), (L3) (c), (G5), (G6); (D12))

What each law that is not a law of threads says of the denotations of its two sides, as `≈_T`
(`Machine.TEq`) at each part of the precondition.  Nothing here mentions the judgement of
equations or the laws `CLaw`: the premises of a law by an effect are those of validity.

* `TEqAt L r r' P`: at each part of `P`, knowing the names of the environment and of the part, or
  more, the trees of `r` and `r'` are equal at the type, for the postcondition of `L` with the
  names of the part known.  It is what an equation says of the instance `EqSem.ofTEq`
  (`ceqReg_ofTEq_iff`).
* `TEqAt.symm`, `TEqAt.valid_left`, `TEqAt.valid_right`: it is symmetric, and both sides are valid.
* `AgreeAt.teqAt`: two valid regions that are two trees of the model that agree along frames,
  before one continuation, are equal at the type.  This is `Machine.TEq.thrF_bind`: the bridge of
  the fifteen laws of the ghost operations and of the heap equations, in the place of (P9) (a)
  for pools.
* `teqAt_discard`, `teqAt_duplicate`, `teqAt_commuteRo`: the three laws by an effect, from
  `Machine.TEq.discard_ro`, `TEq.duplicate_ro`, `TEq.commute_ro`.  The premises are those of
  validity, as for pools (`Conc/EqPoolRoCut.lean`): the region is read-only at each part of the
  precondition (`CRoReg`), which is its effect clause at `ro`; for `discard` it is valid in the
  total mode, so its first segment has no run that diverges from the part alone.

Beside the hypotheses on the machine, the laws take that the locks of every part have precise
formulas (`hLP`), which the instance `EqSem.ofTEq` takes too: the common continuation is equal to
itself by `Machine.TEq.refl`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the trees
of the two regions are equal at the type, for the postcondition of `L` with the names of the part
known at the exit, and for the empty postcondition of `stop`. -/
def TEqAt (L : LTyR T.parts Γ l) (r r' : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.TEq T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1

/-- Equality at a type, at each part of a precondition, is symmetric. -/
theorem TEqAt.symm {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : TEqAt L r r' P) : TEqAt L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

/-- The left side of an equality at a type is valid. -/
theorem TEqAt.valid_left {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : TEqAt L r r' P) : CValidReg L r P := fun γ q hq D hD hqD =>
  (h γ q hq D hD hqD).unfold.safe.conseq (fun _ _ hy => hy.1) fun _ => subset_rfl

/-- The right side of an equality at a type is valid. -/
theorem TEqAt.valid_right {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : TEqAt L r r' P) : CValidReg L r' P := h.symm.valid_left

end Ref

end SSA
