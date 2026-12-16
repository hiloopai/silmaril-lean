module

public import Silmaril.Proofs.SSA.RecordSaturation.Dispatch
import Silmaril.SSA.RecordObstruction.Thms

public section

namespace SSA.RecordSaturation.Proofs

open Ref SSA.Std HeapTypicality BaseRuleRepair RecordObstruction

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A C : sig.Ty} {L : LTyR (model N) Γ l} {B : LTyR (model N) (A :: Γ) k}
  {t u : RTm (model N) Γ l (.lab k)}

local notation "D" => Der (specs N) (effects N)
local notation "X" => exits (model N) Γ (LTy.arr C)

theorem ex_single_iff (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk B) :
    D (.eqLab L t u B.ex) ↔
      D (.eqLab (exits (model N) Γ (.arr l.erase)) (single t) (single u) (close B).ex) :=
  (single_iff (ex_typed d.left) (ex_typed d.right)).trans (on_same (close_ex B))

theorem premise (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk B) :
    D (.eqLab (exits (model N) Γ (.arr l.erase)).wk (single t).wk (single u).wk (close B)) := by
  rw [exits_wk, single_wk, single_wk]
  exact (single_iff d.left d.right).mp d.equation

private theorem leaves {v w : RTm (model N) Γ (.arr C) (.lab k)}
    (h : ¬ SingleFailure N Γ A) (up : Upward B) (d : D (.eqLab (X).wk v.wk w.wk B)) :
    D (.eqLab X v w B.ex) := by
  induction B with
  | top =>
    have p := presuppose d
    exact (Der.topEta (ex_typed p.left) .top).transLab (Der.topEta (ex_typed p.right) .top).symmLab
  | arr T P φ =>
    by_contra hn
    apply h
    refine ⟨C, T, v, w, P, up, d.effEqLab rfl rfl, ?_⟩
    exact fun f => hn (f.effEqLab rfl rfl)
  | prod M Y a b =>
    have p := presuppose d
    apply BaseRecordEquality.record_ext (ex_typed p.left) (ex_typed p.right)
    · exact a (v := .fst v) (w := .fst w) (fun γ x => up γ (.inl x)) d.congFst
    · exact b (v := .snd v) (w := .snd w) (fun γ x => up γ (.inr x)) d.congSnd

theorem ex_failure_iff : ExFailure N Γ A ↔ SingleFailure N Γ A := by
  constructor
  · rintro ⟨l, k, L, t, u, B, d, f⟩
    by_contra hn
    exact f.fails ((ex_single_iff d).mpr (leaves hn (upward B) (premise d)))
  · rintro ⟨C, T, v, w, P, _, d, f⟩
    have p := presuppose d
    exact ⟨_, _, _, _, _, _, p, ex_typed p.left, ex_typed p.right, f⟩

theorem meet_bit_iff : MeetFailure N Γ ↔ ExFailure N Γ Bit := by
  constructor
  · rintro ⟨l, k, L, t, u, M, U, d, e, f⟩
    exact ⟨l, k, L, t, u, tagged M U, tag_failure (BaseStructure.heapSubst N) d e f⟩
  · rintro ⟨l, k, L, t, u, B, d, f⟩
    obtain ⟨M, U, a, b, c⟩ := (failure_iff (BaseStructure.heapSubst N)).mpr ⟨B, d, f⟩
    exact ⟨l, k, L, t, u, M, U, a, b, c⟩

end SSA.RecordSaturation.Proofs
