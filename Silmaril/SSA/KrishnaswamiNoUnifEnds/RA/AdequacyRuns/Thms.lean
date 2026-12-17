module

public import Silmaril.SSA.KrishnaswamiEqEffect.RA.AdequacyRuns.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/AdequacyRuns.lean`
at `48b69ab84aa82be441c36f6c24e1a5456d05460a`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V48b69ab8

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Exclude full uniformity at both flags. Read-only and effect transfer remain available. -/
theorem run_triple_std_noUnif {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ Rl b .fixUnif)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Va743ddf4.RAV.run_triple_std (fun b h => absurd h (hU b)) h hPre

end RAV
end SSA.V48b69ab8
