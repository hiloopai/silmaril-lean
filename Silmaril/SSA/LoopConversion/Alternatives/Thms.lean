module

public import Silmaril.SSA.LoopConversion.Alternatives.Defs
import Silmaril.Proofs.SSA.LoopConversion.Backup
import Silmaril.Proofs.SSA.LoopConversion.Alternatives

/-! Directional simulation with nondeterministic conversion in Krishnaswami's SC order. -/

public section
namespace SSA.LoopConversion.Labels
open Nom Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' z : S.LTy}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'} {Z : LTyR T.parts Γ z}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {a : CTm T Γ ξ z (.lab m)} {r : CTm T Γ ξ m (.lab z)} {π : CTm T Γ ξ m' (.lab z)}

variable {he : I.mach.Equivariant} {hi : I.mach.NoInvent}
  {hw : NomSepAlg.W1 A W} {hl : ∀ b, I.mach.LocalAct b}

/-- An exact backup supplies the forward condition. No names check is needed. -/
theorem ForwardBackup.of_equations (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
    (undo : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) J (a.ssubst r) .stoup J)
    (proj : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) J' (r.ssubst h) π Z) (pure : π.Pure) :
    ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J J' h :=
  Proofs.forward_backup_of_eq he hw vh va vr hi hl undo proj pure

/-- The converted loop adds no observations. Neither the conversion nor
the bodies need to be single-result. Check the forward order on whole rounds. -/
theorem ForwardBackup.forward (aux : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J J' h)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (cmp : Ordered J (h.ssubst u) (t.ssubst (edge h))) :
    Ordered J (h.ssubst (.fix e u)) (.fix e t) :=
  Proofs.forward_backup he hw ve vt vu hi hl aux cmp

variable {U : S.Ty} {M : LTyR T.parts Γ (.arr U)} {b c : CTm T Γ ξ k (.lab (.arr U))}

/-- The two branches run at the same entry and part. -/
theorem choose_den (b c : CTm T Γ ξ k (.lab (.arr U))) (γ : I.env Γ) (x : I.ty U) :
    (choose b c).den γ x =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) (I.flipS.pick (b.den γ x) (c.den γ x)) :=
  Proofs.choose_den b c γ x

/-- The designated flip terminates without changing the part. -/
theorem choose_total (vb : CValidLabT K b M) (vc : CValidLabT K c M) : CValidLabT K (choose b c) M :=
  Proofs.choose_total vb vc

theorem choose_private (pb : Private b) (pc : Private c) : Private (choose b c) :=
  Proofs.choose_private pb pc

/-- Exact union of base outcomes, including binders and owned states. -/
theorem choose_exits (γ : I.env Γ) (x : I.ty U) (w : W) (D : Finset A) (y : I.lab k) (v : W) :
    I.Mt.Exits (base (choose b c) γ x) w D y v ↔
      I.Mt.Exits (base b γ x) w D y v ∨ I.Mt.Exits (base c γ x) w D y v :=
  Proofs.choose_exits γ x w D y v

/-- Binary choice preserves the forward condition, even when the two
backups need different auxiliary types or forget different names. -/
theorem ForwardBackup.choose (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (left : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) M K b)
    (right : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) M K c) :
    ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) M K (Labels.choose b c) :=
  Proofs.choice_backup he hi hw hl h0 left right

end SSA.LoopConversion.Labels
