module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Conc.ClosedBelow.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Thread.PoolTotBelowLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalRoutine.Conc.TotBelowLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/TotBelowLaws.lean
   Revision 1d6c8bd434038c55485d537832a945dc6a7d673c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {l k : S.LTy}

/-- R5. A larger reservation still covers the same part. -/
theorem _root_.SSA.Ref.scTotBelow_knMono : (scTotBelow T).KnMono := fun h hK => hK.trans h

/-- R5. The returning tree witnesses its own total safety. -/
theorem _root_.SSA.Ref.scTotBelow_ret : (scTotBelow T).Ret :=
  TotalRoutineProofs.scTotBelow_ret

/-- R5. Weaken the postcondition on both the runs and the witness. -/
theorem _root_.SSA.Ref.scTotBelow_cons : (scTotBelow T).Cons := fun hP h => by
  obtain ⟨hv, D₁, w, hD, hle, ht⟩ := h
  exact ⟨scRuns_cons (T := T) hP hv, D₁, w, hD, hle, scTot_cons (T := T) hP ht⟩

/-- R5. Under W1 the same witness works beside a compatible frame. -/
theorem _root_.SSA.Ref.scTotBelow_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scTotBelow T).Frame :=
  TotalRoutineProofs.scTotBelow_frame hW1

/-- R5. Forget names in the lower reservation while retaining the witness. -/
theorem _root_.SSA.Ref.scTotBelow_forget (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotBelow T).Forget := fun {_ Post D D' c q} hP hc hDD hK h => by
  obtain ⟨hv, D₁, w, hD, hle, ht⟩ := h
  exact ⟨scRuns_forget (T := T) hE hW1 hP hc hDD hK hv, D₁, w, hDD.trans hD, hle, ht⟩

variable {Γ : Ctx S} {ξ : Comp Γ} {L : LTyR T.parts Γ l}

/-- Threadwise total region validity implies pointwise validity below a total witness. -/
theorem _root_.SSA.Ref.scTot_validReg_below {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : (scTot T).ValidReg L r P) : (scTotBelow T).ValidReg L r P :=
  fun γ => scTot_validAt_below (s := supp γ) (h γ)

/-- The same inclusion for labels, with the argument support reserved as well. -/
theorem _root_.SSA.Ref.scTot_validLab_below {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (scTot T).ValidLab L t M) : (scTotBelow T).ValidLab L t M :=
  fun γ e => scTot_validAt_below (s := supp γ ∪ supp e) (h γ e)

/-- R7. Transport validity from right to left along a typed pool equation on
runs. The validity stoup `L'` can differ from the equation stoup `L`. -/
theorem _root_.SSA.SC.CEqRegRuns.totBelow (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L L' : LTyR T.parts Γ l}
    {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg}
    (h : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P)
    (hv : (scTotBelow T).ValidReg L' r' P) : (scTotBelow T).ValidReg L' r P :=
  SafeRel.ValidReg.sub_le (scTotBelow_sub_leRet hW1)
    (fun γ q hq D hD hK => (((ceqRegRuns_pool_iff hE hI hW1 hL).1 h).2.2 γ q hq D hD hK).1) hv

/-- R8. At the closed top-level entry, validity below a total witness yields
the total scheduler triple with the exit assertion projected onto worlds. -/
theorem _root_.SSA.Ref.scTotBelow_run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hv : (scTotBelow T).ValidReg (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  TotalRoutineProofs.scTotBelow_run_tripleTotal hE hI hW1 hnb hv hPre

end SSA.Designated.Ref
