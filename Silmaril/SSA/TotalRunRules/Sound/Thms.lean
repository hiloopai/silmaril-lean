module

public import Silmaril.SSA.TotalRunRules.Sound.Defs
import Silmaril.Proofs.SSA.TotalRunRules.Sound

/-!
Neel Krishnaswami, ssa-v2, lean/SSA/SC/Conc/SoundRunsOrder.lean,
4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA.
Silmaril factors his simultaneous induction into closure under individual
steps and restricts the safety case of roInv as proposed in total-runs.md §6 (P4).
-/

public section

namespace SSA.TotalRunRules

open Designated Designated.Ref Designated.SC Nom SepAlg
open SSA.Ref (CRuleD16)
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → CRuleD16 → Prop} {E : Bool → SSA.SC.EqSemRuns T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 A W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (laws : EquationLaws 𝓔 Ax R E)
  {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {c : CRuleD16} {j : CJudg T 𝓔}

include hE hI hW1 hL hSg h𝓔 hnb laws

/-- Soundness of one enabled step on arbitrary semantic premises, in any
moded safety relation mapping to runs. Only partial invariance is needed. -/
theorem stepInOrder (h𝒮 : 𝒮.ToRuns 𝓔)
    (hRo : R false .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (𝒮.rel .part).toSafeRel .part)
    (hc : R j.flag c) (mode : PartialInv c j)
    (hs : RunOrder.Ref.CStep Sg.lift 𝓔 Ax (V4b3f8f5b.Ref.CJudg.SemInOrder 𝒮 E) c j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder 𝒮 E j :=
  Proofs.stepInOrder hE hI hW1 hL hSg h𝓔 hnb laws h𝒮 hRo hc mode hs

/-- Simultaneous soundness in a supplied safety relation. -/
theorem DerOn.soundInOrder (h𝒮 : 𝒮.ToRuns 𝓔)
    (hRo : R false .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (𝒮.rel .part).toSafeRel .part)
    (d : DerOn Sg.lift 𝓔 Ax R j) : V4b3f8f5b.Ref.CJudg.SemInOrder 𝒮 E j :=
  DerOn.induction_step (fun _ _ => stepInOrder hE hI hW1 hL hSg h𝓔 hnb laws h𝒮 hRo) d

/-- SC step soundness needs neither a restoration premise nor an invariance axiom. -/
theorem stepOrder (hc : R j.flag c) (mode : PartialInv c j)
    (st : RunOrder.Ref.CStep Sg.lift 𝓔 Ax (V4b3f8f5b.Ref.CJudg.SemOrder E) c j) :
    V4b3f8f5b.Ref.CJudg.SemOrder E j :=
  let bridge := fun (i : CJudg T 𝓔) => V4b3f8f5b.Ref.CJudg.semInOrder_scRuns hE hI hW1 hL hSg (E := E) (j := i)
  (bridge j).1 (stepInOrder hE hI hW1 hL hSg h𝓔 hnb laws (Specified.Ref.scRunsSafety_toRuns hE hI hW1 hL hSg)
    (fun _ => V4b3f8f5b.Ref.scRuns_roInvAtR hW1) hc mode (st.mono fun i => (bridge i).2))

/-- All four judgments retain the author's interpretation, including the
threadwise total triple and the inductive deterministic effect. -/
theorem DerOn.soundOrder (d : DerOn Sg.lift 𝓔 Ax R j) : V4b3f8f5b.Ref.CJudg.SemOrder E j :=
  DerOn.induction_step (fun _ _ => stepOrder hE hI hW1 hL hSg h𝓔 hnb laws) d

end SSA.TotalRunRules
