module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {V : Type} (fresh : BitVec 8 → V) (policy : Bulk.Policy)
variable {h f w : Resource V} {c : Bulk.Call}

theorem support_heap (w : Resource V) : supp (𝔸 := Nat) w = ∅ :=
  Proofs.support_heap w

theorem support_reply (r : Bulk.Outcome) : supp (𝔸 := Nat) r = ∅ :=
  Proofs.support_reply r

theorem support_result (o : Res Nat (Bulk.Outcome × Resource V)) :
    supp (𝔸 := Nat) o = ∅ :=
  Proofs.support_result o

theorem w1 : NomSepAlg.W1 Nat (Resource V) :=
  Proofs.w1

theorem noInvent : (machine fresh policy).NoInvent :=
  Proofs.noInvent fresh policy

theorem equivariant : (machine fresh policy).Equivariant :=
  Proofs.equivariant fresh policy

theorem success (ok : Bulk.Allowed policy c) (owns : OwnsCall w c) :
    (machine fresh policy).step ⟨Action.bulk, c⟩ w =
      some {Res.mk ∅ (Bulk.Outcome.ok c.dst, after fresh c w)} :=
  Proofs.success fresh policy ok owns

theorem domain (c : Bulk.Call) (w : Resource V) :
    (machine fresh policy).step ⟨Action.bulk, c⟩ w ≠ none ↔
      Bulk.Allowed policy c ∧ OwnsCall w c :=
  Proofs.domain fresh policy c w

theorem localAct : ∀ a, (machine fresh policy).LocalAct a :=
  Proofs.localAct fresh policy

theorem spec_valid : (spec fresh policy).Valid False :=
  Proofs.spec_valid fresh policy

theorem op {T : ThrModel (model fresh policy)} {Γ : Ctx sig} {l : sig.LTy}
    {L : LTyR T.parts Γ l} (v : Tm sig .pure Γ (.base Base.call))
    (e : Tm sig .pure Γ (.base Base.resource)) {F : CAssn T Γ}
    {r : CTm T (.base Base.reply :: Γ) l .reg}
    (hr : CValidReg L.wk r ((liftA T ((spec fresh policy).postAt v e)).star F.wk)) :
    CValidReg L (.op Action.bulk v r) ((liftA T ((spec fresh policy).preAt v e)).star F) :=
  Proofs.op fresh policy v e hr

theorem op_total {T : ThrModel (model fresh policy)} {Γ : Ctx sig} {l : sig.LTy}
    {L : LTyR T.parts Γ l} (v : Tm sig .pure Γ (.base Base.call))
    (e : Tm sig .pure Γ (.base Base.resource)) {F : CAssn T Γ}
    {r : CTm T (.base Base.reply :: Γ) l .reg}
    (hr : CValidRegT L.wk r ((liftA T ((spec fresh policy).postAt v e)).star F.wk)) :
    CValidRegT L (.op Action.bulk v r) ((liftA T ((spec fresh policy).preAt v e)).star F) :=
  Proofs.op_total fresh policy v e hr

theorem loop_domain {T S : Type} (p : Bulk.Port T S V) (t : T) (s : S)
    (o : OwnsCall w c) :
    (machine p.fresh (p.policy t s)).step ⟨Action.bulk, c⟩ w ≠ none ↔
      ∃ u, p.loop t c s = some (.ok c.dst, u) :=
  Proofs.loop_domain p t s o

theorem realizes {T S : Type} (p : Bulk.Port T S V) (t : T) (s : S)
    (pre : h ∈ (spec p.fresh (p.policy t s)).pre c h)
    (j : Join h f w) (hv : Silmaril.SSA.RangeCSL.Agrees w (p.view s)) :
    let r := Bulk.Outcome.ok c.dst
    let h' := after p.fresh c h
    let w' := after p.fresh c w
    let u := endpoint p c s
    (machine p.fresh (p.policy t s)).step ⟨Action.bulk, c⟩ w = some {Res.mk ∅ (r,w')} ∧
    p.spec t c s = some (r,u) ∧ p.loop t c s = some (r,u) ∧
    h' ∈ (spec p.fresh (p.policy t s)).post c h r ∧
    Join h' f w' ∧ Silmaril.SSA.RangeCSL.Agrees w' (p.view u) :=
  Proofs.realizes p t s pre j hv

theorem framed_ssa {I : Interface.{0,0}} {Tid E Φ : Type} {m : Bulk.Mask}
    (M : Extension.Model I Tid E) (p : Bulk.Port Tid M.State V) (t : Tid)
    (baseInstr : Bulk.SSA.Instr Φ M.State) (k : Bulk.SSA.Prim m) (d x n : Nat)
    (env : Silmaril.Isotope.LambdaSSA.Semantics.Env Silmaril.Sail.BitVec.Atom)
    (s : M.State) (cmd : (Bulk.api m).Cmd)
    (decode : Bulk.SSA.decode k (.pair (env d) (.pair (env x) (env n))) = some cmd)
    {T : ThrModel (model p.fresh policy)} {Γ : Ctx sig}
    (v : Tm sig .pure Γ (.base Base.call)) (e : Tm sig .pure Γ (.base Base.resource))
    (F : CAssn T Γ) (γ : (model p.fresh policy).env Γ) (q : LPart Nat (Resource V) T.Fml)
    (matchCall : (model p.fresh policy).val v γ = cmd.val)
    (guard : Bulk.Allowed policy cmd.val → Bulk.Allowed (p.policy t s) cmd.val)
    (pre : q ∈ ((liftA T ((spec p.fresh policy).preAt v e)).star F).sat γ)
    (hv : Silmaril.SSA.RangeCSL.Agrees q.1.1 (p.view s)) :
    let q' := ((after p.fresh cmd.val q.1.1, q.1.2), q.2)
    let u := endpoint p cmd.val s
    (∀ val z, Silmaril.Isotope.LambdaSSA.Semantics.Tm.Eval
      (Bulk.SSA.instr (Bulk.attach m M p) t baseInstr) env (Bulk.SSA.lower k d x n) s val z ↔
      val = Bulk.SSA.result cmd.val.dst ∧ z = u) ∧
    q' ∈ ((liftA T ((spec p.fresh policy).postAt v e)).star F.wk).sat
      (γ, Bulk.Outcome.ok cmd.val.dst) ∧ Silmaril.SSA.RangeCSL.Agrees q'.1.1 (p.view u) :=
  Proofs.framed_ssa policy M p t baseInstr k d x n env s cmd decode v e F γ q matchCall guard pre hv

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent
