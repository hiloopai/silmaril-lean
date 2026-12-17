module

public import Silmaril.SSA.KrishnaswamiLocalEnds.Conc.EqPoolRunsFork.Defs
public import Silmaril.SSA.KrishnaswamiLocalEnds.Thread.PoolStartPart.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsFork.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLocalEnds.Conc.EqPoolRunsFork

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/EqPoolRunsFork.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

namespace SSA.Vf103e7f4

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open SSA.Vaa55df56.Ref (CTotEnds)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The all-parts premise implies the fitting-start premise. -/
theorem cTotEndsS_of_ends {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CTotEnds r P) : CTotEndsS r P :=
  fun γ q hq D hD hqD _ => h γ q hq D hD hqD

-- Keep the source instance for the child’s unit result.
attribute [local instance high] SSA.Ref.instNominalPUnit in
/-- Transfer a start of the whole to the child. Purity and entailment supply
the child assertion at its observation. -/
theorem forkFirst_endsS (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} (hΦ : Φ.IsPure)
    (hent : P₀.Entails Φ)
    (hct : CTotEndsS c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {X : Type} [Nominal 𝔸 X] (hst : Pool.HasStart I.sig X T.sem D q.1) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O :=
  Proofs.Ref.forkFirst_endsS hW1 P Q hΦ hent hct hq hD hqD hst

/-- Fork-first requires a local child with a triple at parts admitting a start. -/
theorem poolLawRuns_forkFirst_endsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : CTotEndsS c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (hv : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  Proofs.Ref.poolLawRuns_forkFirst_endsS hE hI hW1 hL hnb P Q d r hc hΦ hent hct hv hv'

/-- Specialize fork-first to the earlier all-parts premise. -/
theorem poolLawRuns_forkFirst_ends (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : CTotEnds c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (hv : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  poolLawRuns_forkFirst_endsS hE hI hW1 hL hnb P Q d r hc hΦ hent (cTotEndsS_of_ends hct) hv hv'

/-- Precision identifies the retained parent part. Transfer the start to that part. -/
theorem forkPast_endsS (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ}
    {A : S.Ty} (P : FmlIn T Γ) {d : CTm T Γ ξ (.arr A) .reg}
    (hdt : CTotEndsS d F)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) (hPr : Precise T.sem (P.at γ))
    {X : Type} [Nominal 𝔸 X] (hst : Pool.HasStart I.sig X T.sem D q.1) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
        (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O :=
  Proofs.Ref.forkPast_endsS hW1 P hdt hq hD hqD hPr hst

/-- Fork-past requires a local computation with a triple at parts admitting a start. -/
theorem poolLawRuns_forkPast_endsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : CTotEndsS d F)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  Proofs.Ref.poolLawRuns_forkPast_endsS hE hI hW1 hL hnb P Q c r hd hdt hv hv'

/-- Specialize fork-past to the earlier all-parts premise. -/
theorem poolLawRuns_forkPast_ends (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : CTotEnds d F)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  poolLawRuns_forkPast_endsS hE hI hW1 hL hnb P Q c r hd (cTotEndsS_of_ends hdt) hv hv'

end Ref
end SSA.Vf103e7f4
