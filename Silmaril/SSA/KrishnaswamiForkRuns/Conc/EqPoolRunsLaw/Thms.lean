module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}
variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- **A tree of the model before a continuation that is valid on runs, at a part with a start, does
not fault at once from the state of the part alone.** -/
theorem not_faultsNow_of_validRuns {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {Post : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {a : I.T X} {k : X → T.Tr Y} (hs : Pool.HasStart I.sig Y T.sem D p)
    (hv : Pool.ValidRuns I.Mt T.sem Post (fun _ => ∅) D (Tree.bind (Tree.thrF a) k) p) :
    ¬ I.Mt.FaultsNow a p.1 :=
  proof_not_faultsNow_of_validRuns hs hv

/-- **Two trees of the model that agree along frames at the state of a part, before one
continuation, and are valid on runs with the part, are equal on runs**, where no action of the
model blocks.  The first segments of the two trees agree along frames, by the congruence of the
agreement for `;` (`AgreeNom.bind`), and that gives the order on runs of two trees valid on runs
(`Pool.EquivR.of_cut`).  Nothing is asked of the two trees of the model alone: validity on runs of
a prefix of a tree is not used. -/
theorem equivRet_thrF_bind (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {a a' : I.T X} {k : X → T.Tr Y} (hp : supp p ⊆ D) (ha : Supports (↑D : Set 𝔸) a)
    (ha' : Supports (↑D : Set 𝔸) a') (hk : FunSupports (↑D : Set 𝔸) k)
    (hag : I.Mt.AgreeNom D a a' p.1)
    (v1 : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.thrF a) k) p)
    (v2 : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.thrF a') k) p) :
    Pool.EquivRet I.Mt T.sem D (Tree.bind (Tree.thrF a) k) (Tree.bind (Tree.thrF a') k) p :=
  proof_equivRet_thrF_bind hE hI hW1 hnb hp ha ha' hk hag v1 v2

/-- **The bridge at a region, with its premises on runs.**  Two regions that are valid on runs and
are two trees of the model before one continuation, which agree along frames if neither faults at
once from the state of the part alone, are equal on runs at each part of the precondition, where
no action of the model blocks.  At a part with a start, validity on runs gives that neither tree
faults at once (`not_faultsNow_of_validRuns`), and the two trees are equal on runs by
`equivRet_thrF_bind`; at a part with no start every tree is below every tree
(`Pool.LeR.of_not_hasStart`). -/
theorem _root_.SSA.SC.AgreeAtRuns.poolEqAtRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : SSA.SC.AgreeAtRuns s s' P)
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P) :
    PoolEqAtRuns s s' P :=
  proof_AgreeAtRuns_poolEqAtRuns hE hI hW1 hnb h hv hv'

/-- The agreement asked with no premise is the agreement asked where neither tree faults at
once. -/
theorem _root_.SSA.SC.AgreeAtAll.agreeAtRuns {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : AgreeAtAll s s' P) : SSA.SC.AgreeAtRuns s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, i, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  exact ⟨X, i, a, a', k, e, e', ha, ha', hk, fun _ _ => hag⟩

/-- **The bridge at a region, with its premises on runs.**  Two regions that are valid on runs and
are two trees of the model that agree along frames, before one continuation, are equal on runs at
each part of the precondition, where no action of the model blocks.  The first segments of the two
trees agree along frames, by the congruence of the agreement for `;` (`AgreeNom.bind`), and that
gives the order on runs of two trees valid on runs (`Pool.EquivR.of_cut`).  Nothing is asked of the
two trees of the model alone: validity on runs of a prefix of a tree is not used. -/
theorem _root_.SSA.Ve04d168e.SC.AgreeAtAll.poolEqAtRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : AgreeAtAll s s' P)
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P) :
    PoolEqAtRuns s s' P :=
  h.agreeAtRuns.poolEqAtRuns hE hI hW1 hnb hv hv'

/-- **`observe`, with its premises on runs.** -/
theorem _root_.SSA.Ve04d168e.Ref.poolEqAtRuns_observe (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top))
    (hv : (scRuns T).ValidReg L (.observe A P r) R)
    (hv' : (scRuns T).ValidReg L (r.gsubst₁ e) R) :
    PoolEqAtRuns (.observe A P r) (r.gsubst₁ e) R :=
  (agreeAtRuns_observe hW1 e r hf hR).poolEqAtRuns hE hI hW1 hnb hv hv'

/-- **`observe-discard`, with its premises on runs**: an `observe` whose witness is not used can be
dropped, between two regions that are valid on runs, where no action of the model blocks.  The
`observe` that is dropped does not fault from the part alone, at a part with a start, so the family
is functional and the part has a member of it. -/
theorem poolEqAtRuns_observeDiscard (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {L : LTyR T.parts Γ l} {A : S.Ty} (P : Assn I.toInterpretation (A :: Γ)) {R : CAssn T Γ}
    (r : CTm T Γ ξ l .reg) (hv : (scRuns T).ValidReg L (.observe A P r.wkG) R)
    (hv' : (scRuns T).ValidReg L r R) : PoolEqAtRuns (.observe A P r.wkG) r R :=
  (agreeAtRuns_observeDiscard hW1 P r).poolEqAtRuns hE hI hW1 hnb hv hv'

/-- **The goals for the laws that are not laws of threads and are not by `ro`**: `observe` and
`observe-discard` are theorems, where no action of the model blocks; the axioms of the model are
the hypothesis.  An axiom whose two sides are two trees of the model before one continuation that
agree along frames where neither faults at once (`AgreeAtRuns`) is had by
`AgreeAtRuns.poolEqAtRuns`. -/
theorem poolInnerLawsRuns_ofAx (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → SSA.SC.AgreeAtRuns s s' P) : PoolInnerLawsRuns T Ax :=
  poolInnerLawsRuns hE hI hW1 hnb
    (fun h hv hv' => (hAx h).poolEqAtRuns hE hI hW1 hnb hv hv')
    (poolEqAtRuns_observeDiscard hE hI hW1 hnb)

end SSA.V4b3f8f5b.Ref

namespace SSA.Ref
export _root_.SSA.V4b3f8f5b.Ref (not_faultsNow_of_validRuns equivRet_thrF_bind
  poolEqAtRuns_observeDiscard poolInnerLawsRuns_ofAx)
end SSA.Ref
