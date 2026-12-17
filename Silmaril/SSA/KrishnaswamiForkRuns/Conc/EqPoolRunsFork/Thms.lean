module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsFork.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The field `forkJoin` of `PoolForkLawsRuns`. -/
theorem poolLawRuns_forkJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqTRuns T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  proof_poolLawRuns_forkJoin hE hW1 P Q c r hc

/-- The side condition of `fork-first` at trees, from the total triple of the child: the child,
with the total triple at `(obs(n, ∅) ∗ P) ∧ Φ`, is safe in the total mode with each part of `P` below
a part of a precondition that entails `Φ`. -/
theorem forkFirst_totT (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} (hΦ : Φ.IsPure)
    (hent : P₀.Entails Φ)
    (hct : CValidRegT (.arr .unit ((SSA.Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((SSA.Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O :=
  proof_forkFirst_totT hW1 P Q hΦ hent hct hq hD hqD

/-- The field `forkFirst` of `PoolForkLawsRuns`, with the total triple of the child for its
typing. -/
theorem poolLawRuns_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : CValidRegT (.arr .unit ((SSA.Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((SSA.Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (hv : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  proof_poolLawRuns_forkFirst hE hI hW1 hL hnb P Q d r hc hΦ hent hct hv hv'

/-- **A `fork[P, Q]` that is valid on runs at a part with a start has `P` precise**: the pool of the
start has no fault, and a `fork` with a `P` that is not precise is one. -/
theorem precise_of_validRuns_fork (hW1 : NomSepAlg.W1 𝔸 W) {X : Type} [Nominal 𝔸 X]
    {P Q : T.Fml} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {κ : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Q)⟩ → T.Tr X}
    (hst : Pool.HasStart I.sig X T.sem D p)
    (hv : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) p) : Precise T.sem P :=
  proof_precise_of_validRuns_fork hW1 hst hv

/-- The side condition of `fork-past` at trees, from the total triple of `d`: `d`, with the total
triple at `F`, is safe in the total mode with what the parent keeps of a part of `P ∗ F`, for a `P`
that is precise. -/
theorem forkPast_totT (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ}
    {A : S.Ty} (P : FmlIn T Γ) {d : CTm T Γ ξ (.arr A) .reg} {Ld : LTyR T.parts Γ (.arr A)}
    (hdt : CValidRegT Ld d F)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) (hPr : Precise T.sem (P.at γ)) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
        (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O :=
  proof_forkPast_totT hW1 P hdt hq hD hqD hPr

/-- The field `forkPast` of `PoolForkLawsRuns`, with the total triple of `d` for its typing.  At
a part with a start `P` is precise; at a part with none there is nothing to show. -/
theorem poolLawRuns_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : CValidRegT Ld d F)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  proof_poolLawRuns_forkPast hE hI hW1 hL hnb P Q c r hd hdt hv hv'

/-- **The three laws of `fork` with their premises on runs hold**: `PoolForkLawsRuns T 𝓔`, at a
model whose machine is equivariant, invents no name, has only actions that do not consult the
frame and none that is blocked, with (W1).  `fork-join` asks the first and the last only. -/
theorem poolForkLawsRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (𝓔 : CEffAlg T) : PoolForkLawsRuns T 𝓔 :=
  proof_poolForkLawsRuns hE hI hW1 hL hnb 𝓔

end SSA.V4b3f8f5b.Ref

namespace SSA.Ref
export _root_.SSA.V4b3f8f5b.Ref (poolLawRuns_forkJoin forkFirst_totT poolLawRuns_forkFirst
  precise_of_validRuns_fork forkPast_totT poolLawRuns_forkPast poolForkLawsRuns)
end SSA.Ref
