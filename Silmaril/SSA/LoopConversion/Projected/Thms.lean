module

public import Silmaril.SSA.LoopConversion.Standard.Thms
public import Silmaril.SSA.LoopConversion.Backup.Thms
public import Silmaril.SSA.LoopConversion.Flush.Thms

import Silmaril.Proofs.SSA.LoopConversion.Projected.Projection
import Silmaril.Proofs.SSA.LoopConversion.Projected.Store

/-!
# A store can also change the loop parameter type

Independent results for **Neel Krishnaswami**, *ssa-v2*, case (c) in
`notes/concurrent/ghost.md` at `40205948d21147ae5b2b42aff969102051e0c930`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/loop-projection.md`.
-/

public section

namespace SSA.LoopConversion
open Nom Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {m n p z : S.LTy}
  {J : LTyR T.parts Γ m} {U : LTyR T.parts Γ n} {V : LTyR T.parts Γ p} {Z : LTyR T.parts Γ z}
  {b : CTm T Γ ξ n (.lab m)} {f : CTm T Γ ξ p (.lab n)} {h : CTm T Γ ξ p (.lab m)}
  {r : CTm T Γ ξ m (.lab z)} {π : CTm T Γ ξ n (.lab z)}

/-- Name retention composes through a partially valid pure first map. -/
theorem Projected.names (pure : π.Pure) (vp : CValidLab U π Z)
    (np : π.KeepsNames Z) (nf : f.KeepsNames U) : (CTm.slet f π).KeepsNames Z :=
  Projected.Proofs.names pure vp np nf

/-- Extend the restore equation through a valid postprocessing label. -/
theorem Projected.project {E : EqSem T} (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
    (vr : CValidLab J r Z) (vf : CValidLab V f U) (post : CEqLab E V h (.slet f b) J)
    (proj : CEqLab E U (r.ssubst b) π Z) : CEqLab E V (r.ssubst h) (.slet f π) Z :=
  Projected.Proofs.project he hw vr vf post proj

variable {he : I.mach.Equivariant} {hi : I.mach.NoInvent}
  {hw : NomSepAlg.W1 A W} {hl : ∀ a, I.mach.LocalAct a}

/-- Postprocessing the results of a conversion by a pure map preserves its forward backup.
The original conversion can have several outcomes. Neither map needs to retain names. -/
theorem Labels.ForwardBackup.project (aux : Labels.ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J U b)
    (pure : f.Pure) (vf : CValidLab V f U)
    (post : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) V h (.slet f b) J) :
    Labels.ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J V h :=
  Projected.Proofs.backup aux pure vf post

end SSA.LoopConversion

namespace SSA.Designated.SC.Std.Flush
open _root_.SSA.Std _root_.SSA.Designated.Ref LoopConversion
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {U : sigD16.Ty} {k p z : sigD16.LTy}
  {l : Tm sigD16 .pure (U :: ξ.ctx) (.base .loc)} {v : Tm sigD16 .pure (U :: ξ.ctx) (.base .val)}
  {M N : LTyR (thr A).parts Γ (.arr U)} {V : LTyR (thr A).parts Γ p}
  {K : LTyR (thr A).parts Γ k} {L : LTyR (thr A).parts Γ z}
  {e : CTm (thr A) Γ ξ z (.lab k)} {t : CTm (thr A) Γ ξ (.prod k (.arr U)) (.lab (.arr U))}
  {u : CTm (thr A) Γ ξ (.prod k p) (.lab p)} {f h : CTm (thr A) Γ ξ p (.lab (.arr U))}

/-- A store may also change the parameter type. The stored value and address
may depend on the environment and input. Check the two name guards in order. -/
theorem projected (upd : Updates l v M N) (old : Retains l v M)
    (pure : f.Pure) (vf : CValidLab V f N) (param : f.KeepsNames N)
    (post : CEqLab (PoolOrders.SC.Std.poolEq A) V h (.slet f (flush l v)) M)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K V) u V)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K M V t u h) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) M :=
  ProjectedProofs.simulation upd old pure vf param post ve vt vu sq

end SSA.Designated.SC.Std.Flush

namespace SSA.Designated.SC.Std.PrivateStore
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {M : LTyR (thr A).parts [] loc}

/-- The location in the precondition of the original child holds zero. -/
theorem input_zero (γ : (model A).env []) (x : A) (q : LPart A (Heap A) (thr A).Fml)
    (hq : q ∈ input.at γ x) : q.1.1.val x = some (.num 0) :=
  SaveProofs.input_zero γ x q hq

/-- The precondition supplies the ownership required by a backup. -/
theorem input_owned : HasCell (input (A := A)) :=
  SaveProofs.input_owned

/-- No name of the old value can disappear on overwriting a zero cell. -/
theorem input_retained (j : ℕ) : Retained (input (A := A)) j :=
  SaveProofs.input_retained j

/-- Ownership suffices for total validity of the very same child, even on stored pointers. -/
theorem save_owned (hm : HasCell M) : CValidLabT output save M :=
  SaveProofs.save_owned hm

/-- The child as a base tree writes one and returns unit. -/
theorem save_base (γ : (model A).env []) (l : A) :
    Labels.base save γ l = Store.write l (.num 1) () :=
  SaveProofs.save_base γ l

/-- On an owned cell the result and the final heap are jointly unique. -/
theorem save_single (hm : HasCell M) : Labels.Single M save := by
  rintro γ l w ⟨τ, o, h⟩
  rw [save_base]
  exact Store.write_one (hm γ l ((w, τ), o) h)

/-- A forward backup exists even if the overwritten cell held the only copy of a name. -/
theorem save_backup (hm : HasCell M) :
    Labels.ForwardBackup (PoolOrders.SC.Std.poolEq A) M output save :=
  SaveProofs.save_backup hm

variable {l k : sigD16.LTy} {L : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
  {e : Label (A := A) l k} {t : Label (A := A) (.prod k loc) loc} {u : Label (A := A) (.prod k done) done}

/-- With retention the original-to-converted round order lifts to whole loops. -/
theorem save_backward (hm : HasCell M) (keep : Retained M 1)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K output) u output)
    (cmp : Labels.Ordered M (t.ssubst (Labels.edge save)) (save.ssubst u)) :
    Labels.Ordered M (.fix e t) (save.ssubst (.fix e u)) :=
  SaveProofs.save_backward hm keep ve vt vu cmp

/-- An owned store may forget the address when the old names survive in the part. -/
theorem save_equation (hm : HasCell M) (keep : Retained M 1)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K output) u output)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K M output t u save) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (save.ssubst (.fix e u)) M :=
  SaveProofs.save_equation hm keep ve vt vu sq

/-- The semantic round equation for Krishnaswami's child suffices for arbitrary
partially valid threaded bodies and a common exit. No additional guard is needed. -/
theorem save_simulation
    (ve : CValidLab L e K) (vt : CValidLab (.prod K input) t input) (vu : CValidLab (.prod K output) u output)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K input output t u save) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (save.ssubst (.fix e u)) input :=
  save_equation input_owned (input_retained 1) ve vt vu sq

end
end SSA.Designated.SC.Std.PrivateStore
