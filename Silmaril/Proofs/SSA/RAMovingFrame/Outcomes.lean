module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Rename
import Silmaril.Proofs.SSA.RAMovingFrame.Along
import Silmaril.Proofs.SSA.RAMovingFrame.Order

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {shift : Bool} {z : X} {o p q : Res A (X × WStore A V)}

theorem logs_refl (shift : Bool) (h : WStore A V) : Logs shift h h :=
  ⟨_, fun _ _ _ => rfl, tracks_refl (fun _ => False) _⟩

theorem logs_trans (a : Logs shift h k) (b : Logs shift k l) : Logs shift h l := by
  obtain ⟨C, pc, e⟩ := a
  obtain ⟨D, pd, f⟩ := b
  exact ⟨_, fun h y t => (pd h y (C.time y t)).trans (pc h y t), tracks_trans e f⟩

theorem logs_smul (π : FinPerm A) (a : Logs shift h k) : Logs shift (π • h) (π • k) := by
  obtain ⟨C, pc, e⟩ := a
  exact ⟨rename π C, fun h y t => pc h (π⁻¹ y) t, tracks_rename π e⟩

/-- Use any requested representative of the implementation outcome. -/
theorem logOrder_rep (m : LogOrder shift (Res.mk B (z, h)) p) :
    ∃ k, p = Res.mk B (z, k) ∧ Logs shift h k := by
  obtain ⟨B', z', h', k', eq, rfl, e⟩ := m
  obtain ⟨π, pair, fixed⟩ := Res.mk_eq_mk.mp eq.symm
  have ze : π • z' = z := congrArg Prod.fst pair
  have he : π • h' = h := congrArg Prod.snd pair
  refine ⟨π • k', Res.mk_eq_mk.mpr ⟨π, Prod.ext ze rfl, ?_⟩, he ▸ logs_smul π e⟩
  obtain ⟨_, _, tr⟩ := e
  have sub : supp (𝔸 := A) (z', k') ⊆ supp (z', h') := by
    rw [supp_prod, supp_prod]
    exact Finset.union_subset_union subset_rfl (names tr)
  exact fun a ha => fixed a (sub ha)

/-- Every nominal outcome is related to itself. -/
theorem logOrder_refl (shift : Bool) (o : Res A (X × WStore A V)) : LogOrder shift o o := by
  induction o using Res.ind with
  | _ B a => exact ⟨B, a.1, a.2, a.2, rfl, rfl, logs_refl shift _⟩

/-- Changing the middle representative does not affect transitivity. -/
theorem logOrder_trans (a : LogOrder shift o p) (b : LogOrder shift p q) :
    LogOrder shift o q := by
  obtain ⟨B, z, h, k, rfl, rfl, e⟩ := a
  obtain ⟨l, rfl, t⟩ := logOrder_rep b
  exact ⟨B, z, h, l, rfl, rfl, logs_trans e t⟩

/-- The exact fault-top order embeds in both modes of log refinement. -/
theorem refAt_log (shift : Bool) (r : (raW A V).RefAt c d h) : LogRefAt shift c d h := by
  rcases r with f | ⟨safe, exit, div⟩
  · exact .inl f
  exact .inr ⟨safe, fun o e => ⟨o, exit o e, logOrder_refl shift o⟩, div⟩

/-- One-way refinement at a state is transitive, including the fault-top case. -/
theorem logRefAt_trans {f : Tree (raSig A V).R X} (a : LogRefAt shift c d h)
    (b : LogRefAt shift d f h) : LogRefAt shift c f h := by
  rcases b with err | ⟨sd, ed, dd⟩
  · exact .inl err
  obtain ⟨sc, ec, dc⟩ := a.resolve_left sd
  refine .inr ⟨sc, ?_, dd ∘ dc⟩
  intro o ho
  obtain ⟨p, hp, e⟩ := ec o ho
  obtain ⟨q, hq, t⟩ := ed p hp
  exact ⟨q, hq, logOrder_trans e t⟩

/-- Concrete run replay implies refinement on nominal outcomes. -/
theorem replay_log (r : Replay c h d h) : LogRefAt true c d h := by
  by_cases fault : (raW A V).Faults d h
  · exact .inl fault
  refine .inr ⟨fun f => fault (r.faults f), ?_, r.diverges⟩
  rintro _ ⟨B, z, l, run, rfl⟩
  obtain ⟨C, k, run', e⟩ := r.exits run
  exact ⟨_, ⟨B, z, k, run', rfl⟩, B, z, l, k, rfl, rfl, C, by simp, e⟩

/-- Postcondition closure introduces no new support names. -/
theorem supports_upLogs {Q : Set (X × WStore A V)} {s : Finset A}
    (hq : Supports (↑s : Set A) Q) : Supports (↑s : Set A) (upLogs shift Q) := by
  have act (π : FinPerm A) (fix : ∀ a ∈ (↑s : Set A), π a = a) (p : X × WStore A V)
      (hp : p ∈ upLogs shift Q) : π • p ∈ upLogs shift Q := by
    obtain ⟨k, e, v⟩ := hp
    refine ⟨π • k, logs_smul π e, ?_⟩
    rw [← hq π fix]
    exact Set.smul_mem_smul_set v
  intro π fix
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun v => by simpa using act π fix _ v, act π⁻¹ (fixes_inv fix) p⟩

end Silmaril.Proofs.SSA.RAMovingFrame
