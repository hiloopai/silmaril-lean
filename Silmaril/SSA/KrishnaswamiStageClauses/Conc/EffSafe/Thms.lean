module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageClauses.Conc.EffSafe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffSafe.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

/-- **`π`-safety gives safety.**  The predicate on segments holds only of a tree that does not
fault from its part alone, and the actions of the machine keep the frame: so a step of the first
segment in a frame is a step from the part.  The invariant: the first segment does not fault from
the part alone, its ends that are exits are in the postcondition, and its ends that are thread
nodes have their clause of safety.  Uses (W1). -/
theorem PiSafeRev.safeD (hΨ : M.SegLaws Ψ) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) : M.SafeDRev sem Q Sp D c p :=
  PiSafeRev.proof_safeD hΨ hW hP hs

end SSA.Machine

namespace SSA.Designated

open Nom SepAlg
open scoped Pointwise

open _root_.SSA.Designated.SC
open scoped ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSem I}
  {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hW1 hL

/-- The effect clause at a tree gives safety at it: the exits of the effect clause are exits of
the stoup. -/
theorem _root_.SSA.Designated.SC.EffAt.safeAt {π : Pred} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (h : EffAt Es π L γ D c q) : SafeAt L γ D c q :=
  Machine.SafeDRev.conseq (Machine.PiSafeRev.safeD (Es.laws π) hW1 (Model.mt_persAct hL hW1) h)
    (fun _ _ hy => ⟨hy.1.choose, hy.1.choose_spec.1⟩) fun _ => subset_rfl

/-- **The effect clause of a region, at an effect with one predicate, gives its safety clause**
for SC safety. -/
theorem _root_.SSA.Designated.SC.CEffReg.validReg {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {δ : Fx} {π : Pred}
    (h : CEffReg Es L r P δ) (hπ : δ.has π) : (scPart T).ValidReg L r P :=
  fun γ (q : LPart 𝔸 W T.Fml) hq D hD hqD => (h π hπ γ q hq D hD hqD).safeAt hW1 hL

/-- **`ro-inv`, the safety clause for validity on runs**, for the effect clause of today.  The
safety clause of the premise is not used: the effect clause at `ro` gives SC safety, the clause of
SC gives SC safety of the conclusion, and safety gives validity on runs.  No hypothesis on `F'`. -/
theorem scRuns_roInv : (scRuns T).RoInv Es :=
  fun _ he hro φ γ =>
    scPart_validAt_runs (scPart_roInv hW1 (he.validReg hW1 hL (π := .ro) hro) he hro φ γ)

/-- The same at a mode, as soundness asks it (`SafeRel.RoInvAt`). -/
theorem scRuns_roInvAt (μ : Mode) : (scRuns T).RoInvAt Es μ :=
  SafeRel.RoInv.toAt (scRuns_roInv hW1 hL) μ

end Ref

end SSA.Designated
