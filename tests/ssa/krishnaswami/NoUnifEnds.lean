module

import Silmaril.SSA.KrishnaswamiNoUnifEnds.Thms

/-! Closed clients of Neel Krishnaswami’s two endpoints at 48b69ab8. -/

namespace SSA.V48b69ab8.Client

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem partialRA {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ Rl b .fixUnif)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (h : Va743ddf4.Ref.CDerOn (Designated.SC.Std.specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  V48b69ab8.RAV.run_triple_std_noUnif hU h hPre

end SSA.V48b69ab8.Client

namespace SSA.V48b69ab8.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem totalSC {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ R b .fixUnif)
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (heq : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  V48b69ab8.SC.Std.CDerOn.run_tripleTotal_below_std_noUnif hU heq ht hPre

end SSA.V48b69ab8.Client
