module

public import Silmaril.SSA.SchedulerRecords.Exchange.Defs
public import Silmaril.SSA.BasePreservation.Escape.Defs
import Silmaril.SSA.TypedCompleteness.Existing.Thms
import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.Types

/-! Independent results for Neel Krishnaswami's *ssa-v2* base equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Exchange.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom SepAlg
open Silmaril.SSA.AssertionCompleteness (realize)
open TypedCompleteness.Existing BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
local notation "I" => model N
variable {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r s : Reg sig (Bit :: Bit :: Γ) l}

private noncomputable abbrev ask (u : RTm I (Bit :: Γ) l .reg) : RTm I Γ l .reg :=
  .op .ch .unit u

private theorem node (u : RTm I (Bit :: Γ) l .reg) (γ : (model N).env Γ) :
    (ask u).den γ = Tree.node (model N).sch.ch (fun b => u.den (γ, b)) :=
  (Tree.node_eq_bind (model N).sch.ch (fun b => u.den (γ, b))).symm

private theorem take (u : RTm I (Bit :: Γ) l .reg) (γ : (model N).env Γ) (w : Heap N) (b : Reply) :
    (model N).M.Step ((ask u).den γ) w ∅ (u.den (γ, b)) w := by
  refine ⟨(model N).sch.ch, _, _, b, node u γ, (model N).sch.step_eq w, ?_,
    Finset.empty_subset _, ⟨_, (ask u).supports_den γ, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩
  cases b with
  | inl => exact .inl rfl
  | inr => exact .inr rfl

private theorem invert {u : RTm I (Bit :: Γ) l .reg} (h : TypReg L (ask u) P) :
    TypReg L.wk u P.wk := by
  rintro ⟨γ, b⟩ w hw f v j
  obtain ⟨safe, ends⟩ := h γ w hw f v j
  have st := take u γ v b
  refine ⟨fun ⟨_, _, _, _, hs, e, bad⟩ => safe ⟨_, _, _, _, .step st hs, e, bad⟩, ?_⟩
  rw [LTyR.post_wk]
  intro B x g ex
  have a := Machine.Exits.step st ex
  rw [Finset.empty_union] at a
  exact ends B x g a

theorem tail_typ (h : TypReg L (queries r) P) : TypReg L.wk.wk (realize I r) P.wk.wk :=
  invert (invert h)

private theorem intro_type {u : RTm I (Bit :: Γ) l .reg} {m : Mode}
    (h : Proven (.reg m L.wk u P.wk Fx.none)) : Proven (.reg m L (ask u) P Fx.none) := by
  have d := Der.op (Sg := specs N) (𝓔 := HeapTypicality.effects N) (f := .ch)
    (F := P) (L := L) (ε := Fx.none) .unit .unit (h.conseq (fun _ _ ⟨_, f, e, hf, j⟩ =>
      join_func (e ▸ j) (join_comm (join_emp f)) ▸ hf))
  exact (d.conseq (P' := P) (fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩)).subEffectReg (Fx.le_none _)

theorem total (hr : existing r) (d : TypReg L.wk.wk (realize I r) P.wk.wk) :
    Proven (.reg .tot L (queries r) P Fx.none) :=
  intro_type (intro_type ((typing_iff hr).mp d))

private theorem exits (u : RTm I (Bit :: Γ) l .reg) (γ : (model N).env Γ) (w : Heap N)
    (o : Res N ((model N).lab l × Heap N)) :
    (model N).M.ExitsTo ((ask u).den γ) w o ↔ ∃ b : Reply, (model N).M.ExitsTo (u.den (γ, b)) w o := by
  constructor
  · rintro ⟨B, a, w', e, rfl⟩
    rcases e.inv with ⟨h, _⟩ | ⟨_, _, _, _, hs, rest, rfl⟩
    · exact (Tree.ret_ne_node _ _ _ (h.symm.trans (node u γ))).elim
    · obtain ⟨a, κ, O, b, he, hO, hb, sub, _, _, rfl⟩ := hs
      rw [node] at he
      have ha := Tree.node_act_inj he
      subst a
      have hk := Tree.node_inj he
      subst κ
      obtain ⟨rfl, rfl, _⟩ := (model N).sch.mem_inv hO hb sub
      rw [Finset.empty_union]
      exact ⟨b, _, _, _, rest, rfl⟩
  · rintro ⟨b, B, x, w', h, rfl⟩
    exact ⟨_, _, _, .step (take u γ w b) h, by rw [Finset.empty_union]⟩

theorem results (r : Reg sig (Bit :: Bit :: Γ) l) (γ : (model N).env Γ) (w : Heap N)
    (o : Res N ((model N).lab l × Heap N)) :
    (model N).M.ExitsTo ((queries r).den γ) w o ↔
      ∃ a b : Reply, (model N).M.ExitsTo ((realize I r).den ((γ, a), b)) w o :=
  (exits _ γ w o).trans (exists_congr fun a => exits (realize I r) (γ, a) w o)

/-- At each reply the tail has exactly one return and no divergence. -/
theorem single {u : Reg sig Γ l} (hu : existing u) (d : TypReg L (realize I u) P)
    {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ) :
    ∃ o, (model N).M.ExitsTo ((realize I u).den γ) w o ∧
      (model N).M.OutIs ((realize I u).den γ) w {o} := by
  have valid := SchedulerRecords.Proofs.sound (total_of_typ hu d)
  obtain ⟨safe, div | ⟨o, ex, nd, uniq⟩⟩ := ((valid γ).2 .det trivial).1 w hw _ w (join_emp w)
  · obtain ⟨_, _, _, _, rep⟩ := footprint hu γ w safe
    obtain ⟨_, hx, _⟩ := rep w emp (join_emp w) (Finset.disjoint_empty_right _)
    exact (div.2 _ ⟨_, _, _, hx, rfl⟩).elim
  · exact ⟨o, ex, safe, nd, fun y => ⟨uniq y, fun h => Set.mem_singleton_iff.mp h ▸ ex⟩⟩

end SSA.SchedulerRecords.Exchange.Proofs
