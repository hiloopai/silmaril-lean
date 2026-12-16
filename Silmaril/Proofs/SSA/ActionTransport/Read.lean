module

public import Silmaril.SSA.ActionTransport.Read.Defs
import Silmaril.SSA.KrishnaswamiStageOps.Conc.OpLift.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaStar.Thms

/-!
# A derivation invariant for the unchanged rule set

Neel Krishnaswami, *ssa-v2*, concurrent model §5.14 and theorems §6.6 (X1).
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.ActionTransport.Read

open Designated Designated.Ref Designated.SC Designated.SC.Std
open _root_.SSA.Std (sigD16 SEOpD16 SBase actFxD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

namespace Proofs

variable {Ax : CAx (thr A)}

private def coherent : CJudg (thr A) (eff A) → Prop
  | .reg _ _ _ _ ε => (show Fx from ε).ro → (show Fx from ε).det
  | _ => True

private theorem action (f : SEOpD16) : (actFxD16 f).ro → (actFxD16 f).det := by
  cases f <;> simp [actFxD16, Fx.one, Fx.detNb]

private theorem invariant {j : CJudg (thr A) (eff A)}
    (h : Lockset.Ref.CDerOn (specs A).lift (eff A) Ax rules j) : coherent j := by
  induction h with
  | bot => exact fun _ => trivial
  | op _ _ _ _ _ _ _ _ ih => exact fun ⟨hr, hs⟩ => ⟨action _ hr, ih hs⟩
  | _ => exfalso; assumption

private theorem empty_frame {Δ : Ctx sigD16} (P : CAssn (thr A) Δ) :
    P.star .bot = .bot :=
  (star_comm _ _).trans Assn.bot_star_eq

theorem source : Lockset.Ref.CDerOn (specs A).lift (actions A).source Ax rules (judgement A) := by
  let sp := (specs A).sp SEOpD16.read
  let v : Tm sigD16 .pure (Comp.all9BA Γ).ctx (.base .loc) := .var .z
  let e : Tm sigD16 .pure Γ sp.G := .var (.s .z)
  let P := liftA (thr A) (sp.preAt v.lg e)
  unfold judgement
  rw [← empty_frame P]
  apply Lockset.Ref.CDerOn.opL (Sg := specs A) (R := rules) (ε := (actions A).source.one) trivial .tot v e
  rw [show (Assn.bot : CAssn (thr A) Γ).wk = .bot from Assn.ext fun _ => rfl, empty_frame]
  exact Lockset.Ref.CDerOn.bot trivial .tot

theorem no_target :
    ¬ Lockset.Ref.CDerOn (specs A).lift (eff A) Ax rules ((actions A).map (judgement A)) :=
  fun h => (invariant h ⟨trivial, trivial⟩).1

end Proofs

end SSA.ActionTransport.Read
