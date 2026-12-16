module

public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkPast.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.JudgSem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoals.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- A part of `obs(m, O) ∗ lock₁(v, R) ∗ F` has the whole cell of the lock, not held. -/
theorem lock_full {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) {γ : I.env Γ} {q : LPart 𝔸 W T.Fml}
    (hq : q ∈ (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F).sat γ) :
    ∃ p₀ : Part 𝔸 W T.Fml,
      Join p₀ (cell W (T.lckN.nm (I.val v.lg γ)) (LCell.full false (R.at γ))) q.1 :=
  proof_lock_full R v hq

/-- `let a = fork[P, Q] c; join a; r`, as the node of the law at trees. -/
theorem forkT_join {X Z : Type} (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) :
    forkT T P Q c (fun a => joinT T a r) =
      Tree.node (⟨.inr .fork, (P, Q)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Pool.fjK (fun e : PEmpty => e.elim) c r) :=
  congrArg (Tree.node _) (congrArg (Sum.elim _) (funext fun _ =>
    congrArg (Tree.bind c) (funext fun _ => Tree.thrOp_bind _ _ _)))

/-- The tree of `let a = fork[P, Q] c; d; x. join a; r`. -/
theorem den_forkFirst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg)
    (γ : I.env Γ) :
    (CTm.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)).den γ =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Pool.ffK (fun e : PEmpty => e.elim) (c.den γ) (d.den γ) fun x => r.den (γ, x)) :=
  proof_den_forkFirst P Q c d r γ

/-- The tree of `c; d; x. r`. -/
theorem den_firstFork {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty}
    (c : CTm T Γ ξ (.arr .unit) .reg) (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg)
    (γ : I.env Γ) :
    (CTm.slet (.lam (CTm.wk (.slet (.lam r) d))) c).den γ =
      Tree.bind (c.den γ) fun _ => Tree.bind (d.den γ) fun x => r.den (γ, x) := by
  rw [den_seq]
  refine congrArg (Tree.bind (c.den γ)) (funext fun u => ?_)
  rw [CTm.den_wk, den_seq]

/-- The side condition of `fork-first` at trees: the child, valid in the total mode at
`(obs(n, ∅) ∗ P) ∧ Φ`, is safe in the total mode with each part of `P` below a part of a precondition
that entails `Φ`. -/
theorem forkFirst_tot (hW1 : NomSepAlg.W1 𝔸 W) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ} (P Q : FmlIn T Γ)
    {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ} (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O :=
  proof_forkFirst_tot hW1 P Q hΦ hent hct hq hD hqD

/-- The tree of `let a = fork[P, Q] c; d; x. r`. -/
theorem den_forkPast {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (d : CTm T Γ ξ (.arr A) .reg)
    (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.fork P Q c (.slet (.lam r) d.wk)).den γ =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Pool.fpK (Tree.bind (c.den γ) fun _ => Tree.stopT) (d.den γ)
          fun a x => r.den ((γ, T.tidN.of a), x)) := by
  rw [CTm.den_fork]
  refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_)) rfl)
  rw [den_seq, CTm.den_wk]

/-- The tree of `d; x. let a = fork[P, Q] c; r`. -/
theorem den_pastFork {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (d : CTm T Γ ξ (.arr A) .reg)
    (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d).den γ =
      Tree.bind (d.den γ) fun x =>
        Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.fpR (Tree.bind (c.den γ) fun _ => Tree.stopT)
            (fun a x => r.den ((γ, T.tidN.of a), x)) x) :=
  proof_den_pastFork P Q c d r γ

/-- The side condition of `fork-past` at trees: `d`, valid in the total mode at `F`, is safe in the
total mode with what the parent keeps of a part of `P ∗ F`, for a `P` precise at that part. -/
theorem forkPast_tot (hW1 : NomSepAlg.W1 𝔸 W) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ} {A : S.Ty} (P : FmlIn T Γ)
    {d : CTm T Γ ξ (.arr A) .reg} {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
    (hdt : (CJudg.reg .tot Ld d F εd).Valid Es)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D)
    (hPr : ∀ (p pc pc' : Part 𝔸 W T.Fml), pc ∈ T.sem (P.at γ) → pc' ∈ T.sem (P.at γ) →
      (∃ f, Join f pc p) → (∃ f, Join f pc' p) → pc = pc') :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
        (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O :=
  proof_forkPast_tot hW1 P hdt hq hD hqD hPr

end Ref

end SSA.Designated
