module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.Compatibility.Thms

/-!
# Comparing judgments across Neel Krishnaswami's change of determinacy

These are Silmaril consequences of the thread-level comparison for ssa-v2
`4b3f8f5b`. The syntax, equality and safety interpretation are shared.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-det-runs.md`.
-/

public section

namespace SSA.V4b3f8f5b

open Nom SepAlg Designated Designated.Ref Designated.SC
open scoped ProdAlg

variable {N W : Type} [DecidableEq N] [Infinite N] {S : Sig} {B : S.BaseDes} {H : S.ThrDes}
  [NomSepAlg N W] {I : Model N B W} {T : ThrModel I.toInterpretation H}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

namespace SC

variable {π : Pred} {D : Finset N} {c : T.Tr (I.lab l)} {q : LPart N W T.Fml}
  {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ : Fx}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

/-- A historical effect suffices in every model. Only the deterministic tag needs an inclusion. -/
theorem EffAtR.of_single (h : Designated.SC.EffAtR π L D c q) : EffAtR π L D c q := by
  cases π <;> first | exact h | exact ⟨h.1, Pool.DetR.of_single h.2⟩

theorem CEffRegR.of_single (h : Designated.SC.CEffRegR L r P δ) : CEffRegR L r P δ :=
  fun π hp γ q hq D hg hr => EffAtR.of_single (h π hp γ q hq D hg hr)

theorem CEffLabR.of_single (h : Designated.SC.CEffLabR L t M) : CEffLabR L t M :=
  fun π γ e hp q hq D hg hr => EffAtR.of_single (h π γ e hp q hq D hg hr)

variable (seq : SSA.SC.DetSeq T) (loop : SSA.SC.DetLoop T)
include seq loop

/-- The historical sequencing and loop laws suffice for the reverse direction. -/
theorem EffAtR.iff_single : EffAtR π L D c q ↔ Designated.SC.EffAtR π L D c q := by
  cases π <;> first | rfl | exact and_congr_right fun _ => Pool.DetR.iff_single seq loop

theorem CEffRegR.iff_single : CEffRegR L r P δ ↔ Designated.SC.CEffRegR L r P δ :=
  ⟨fun h π hp γ q hq D hg hr => (EffAtR.iff_single seq loop).1 (h π hp γ q hq D hg hr),
    CEffRegR.of_single⟩

theorem CEffLabR.iff_single : CEffLabR L t M ↔ Designated.SC.CEffLabR L t M :=
  ⟨fun h π γ e hp q hq D hg hr => (EffAtR.iff_single seq loop).1 (h π γ e hp q hq D hg hr),
    CEffLabR.of_single⟩

end SC

namespace Ref

variable {𝓔 : CEffAlg T} {j : CJudg T 𝓔} {E : Bool → EqSemRuns T}
  {Sg : Specs I.toInterpretation} {𝒮 : Specified.Ref.Safety.Moded T Sg.lift}

/-- The change preserves previously validated effects, including in total mode. -/
theorem CJudg.EffR.of_single (h : j.EffR) : CJudg.EffR j := by
  cases j <;> first | exact h | exact SC.CEffRegR.of_single h | exact SC.CEffLabR.of_single h

theorem CJudg.ValidOrder.of_single (h : j.ValidOrder) : CJudg.ValidOrder j :=
  ⟨h.1, CJudg.EffR.of_single h.2⟩

theorem CJudg.SemOrder.of_single (h : j.SemOrder E) : CJudg.SemOrder E j := by
  cases j <;> first | exact h | exact CJudg.ValidOrder.of_single h

theorem CJudg.SemInOrder.of_single (h : j.SemInOrder 𝒮 E) : CJudg.SemInOrder 𝒮 E j := by
  cases j <;> first | exact h | exact ⟨h.1, CJudg.EffR.of_single h.2⟩

variable (seq : SSA.SC.DetSeq T) (loop : SSA.SC.DetLoop T)
include seq loop

theorem CJudg.EffR.iff_single : CJudg.EffR j ↔ j.EffR := by
  cases j <;> first | rfl | exact SC.CEffRegR.iff_single seq loop | exact SC.CEffLabR.iff_single seq loop

theorem CJudg.ValidOrder.iff_single : CJudg.ValidOrder j ↔ j.ValidOrder :=
  and_congr_right fun _ => CJudg.EffR.iff_single seq loop

theorem CJudg.SemOrder.iff_single : CJudg.SemOrder E j ↔ j.SemOrder E := by
  cases j <;> first | rfl | exact CJudg.ValidOrder.iff_single seq loop

/-- Both interpretations must use the same safety and equality. -/
theorem CJudg.SemInOrder.iff_single : CJudg.SemInOrder 𝒮 E j ↔ j.SemInOrder 𝒮 E := by
  cases j <;> first | rfl | exact and_congr_right fun _ => CJudg.EffR.iff_single seq loop

end Ref

namespace SC.Std

open Designated.SC.Std

variable {𝓔 : CEffAlg (thr N)} {j : CJudg (thr N) 𝓔} {E : Bool → EqSemRuns (thr N)}

/-- The standard heap discharges both historical composition laws. -/
theorem validOrder_iff_single : Ref.CJudg.ValidOrder j ↔ j.ValidOrder :=
  Ref.CJudg.ValidOrder.iff_single RunEffects.DetSeq.standard RunEffects.DetLoop.standard

theorem semOrder_iff_single : Ref.CJudg.SemOrder E j ↔ j.SemOrder E :=
  Ref.CJudg.SemOrder.iff_single RunEffects.DetSeq.standard RunEffects.DetLoop.standard

end SC.Std

end SSA.V4b3f8f5b
