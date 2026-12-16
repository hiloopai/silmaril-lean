module

public import Silmaril.SSA.WitnessPackets.Defs
public import Silmaril.SSA.RecordSaturation.Names.Thms
import Silmaril.Proofs.SSA.WitnessPackets.Retraction
import Silmaril.SSA.BaseRecordEquality.Meet.Thms

/-! Conjugate the entire witness equation, then cancel at the bare stoup. -/

public section

namespace SSA.WitnessPackets.Proofs

open Ref Nom SSA.Std HeapTypicality SepAlg BaseRuleRepair RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A Y Z : sig.Ty} {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
  {φ : Fx} {t u : RTm (model N) Γ l (.lab (.arr A))}

local notation "D" => Der (specs N) (effects N)
local notation "TE" => TypedEquation (specs N) (effects N)

private theorem key_visible {q : Packet N Γ A Z} (c : q.Covers P) :
    let T := entry (insert q.store Y) P
    (hidden T).Entails ((hidden (visible T)).star .top) := by
  rintro _ ⟨γ, z⟩ w ⟨y, x, p, v, hp, hv, j⟩
  obtain ⟨y', hs, s, f, h, _, g⟩ := c γ x v ⟨y, hv⟩ z p w hp j
  obtain ⟨m, b, e⟩ := join_assoc' j g
  exact ⟨m, f, ⟨y', ⟨x, p, s, hp, h, b⟩, hs⟩, trivial, e⟩

/-- Only the reader is rebuilt in the witness context. -/
theorem ex_arrow {q : Packet N Γ A Z} (c : q.Covers P) (d : TE L.wk t.wk u.wk (.arr A P φ)) :
    TE L t u (.arr A (hidden P) φ) := by
  let r := receive q.store
  let T := entry (insert q.store Y) P
  have rd : D (.lab .part (.arr A P .none) r.wk (.arr Z T .none)) := by
    rw [show r.wk = receive (insert q.store Y) from receive_wk _]
    exact receive_type (Q := insert q.store Y) (fun δ => q.determinate (δ.1.1, δ.2)) P
  have wrapped : TE L.wk (RTm.slet t r).wk (RTm.slet u r).wk (.arr Z T .none) :=
    ⟨.sletLab d.left rd, .sletLab d.right rd,
      .congSletLab (M := .arr A P .none) (.effEqLab d.equation rfl rfl) rd.reflLab⟩
  have e := ex_of_visible wrapped (key_visible c)
  let H := hidden P
  have includeKey : (entry q.store H).Entails (hidden T) := by
    rintro ⟨γ, z⟩ w ⟨x, p, s, hp, ⟨y, hy⟩, j⟩
    exact ⟨y, x, p, s, hp, hy, j⟩
  have ek := e.equation.subEq (.arr includeKey (Fx.le_refl _))
  have ht : D (.lab .part L t (.arr A H .none)) := .exLab d.left
  have hu : D (.lab .part L u (.arr A H .none)) := .exLab d.right
  have a := receive_type q.determinate H
  obtain ⟨b, idEq⟩ := restore q H
  have orig := BaseRecordEquality.cancel_encoding ht hu (.sletLab .stoup a) b idEq
    (.sletLab ht a) (.sletLab hu a) ek
  exact ⟨ht, hu, .effEqLab orig rfl rfl⟩

private theorem hide_grade (B : LTyR (model N) (Y :: Γ) k) :
    (B.set .none).ex = B.ex.set .none := by
  induction B <;> simp_all [LTyR.ex, LTyR.set]

theorem ex {v w : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (Y :: Γ) k}
    (c : Covered B) (d : TE L.wk v.wk w.wk B) : TE L v w B.ex := by
  have ht := Der.exLab d.left
  have hu := Der.exLab d.right
  rw [hide_grade] at ht hu
  refine ⟨ht, hu, ?_⟩
  induction B with
  | top => exact (Der.topEta ht .top).transLab (Der.topEta hu .top).symmLab
  | prod a b ih ik =>
    apply BaseRecordEquality.record_ext ht hu
    · exact ih c.1 ⟨d.left.fst, d.right.fst, d.equation.congFst⟩ ht.fst hu.fst
    · exact ik c.2 ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩ ht.snd hu.snd
  | arr A P φ =>
    obtain ⟨_, _, h⟩ := c
    exact (ex_arrow h d).equation

end SSA.WitnessPackets.Proofs
