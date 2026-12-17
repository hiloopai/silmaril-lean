module

public import Silmaril.Proofs.SSA.CASMany.Roster
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

public section
namespace SSA.CASMany.Proofs

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {s : Finset (Thr A)} {b c : Tally (Thr A)}
    {l : A} {i : Thr A} {σ τ : Pool A} (h : Heap A) {g : Heap A}
    {B : Finset A} {r : Val A ⊕ PUnit.{1}}

theorem sc_compare (tr : Turn true b i c) :
    (strong A).ActStep ⟨.inr .cas, (l, .num (b.value i), .num (b.value i + 1))⟩
      (h.set l (.num b.writes)) B r g ↔
    B = ∅ ∧ r = c.reply i ∧ g = h.set l (.num c.writes) := by
  rw [cas_iff]
  cases tr with
  | win _ eq => simp [compareSwap, Heap.set_val, Std.set_set, Tally.win, Tally.reply, eq, eq_comm]
  | miss j hi lt _ latest =>
    cases latest rfl
    have ne := Nat.ne_of_gt lt
    simp [compareSwap, Heap.set_val, Tally.miss, Tally.reply, hi, ne, eq_comm]

omit [Infinite A] in
theorem pick {sc : Bool} (v : Valid s b) (hi : i ∈ b.pending) : ∃ c, Turn sc b i c := by
  obtain lt | eq := Nat.lt_or_eq_of_le (v.expect i hi)
  · exact ⟨_, .miss b.writes hi lt le_rfl (fun _ => rfl)⟩
  · exact ⟨_, .win hi eq⟩

theorem sc_step (hs : Roster l s b σ) (v : Valid s b) :
    (strong A).PoolStep σ (h.set l (.num b.writes)) B τ g ↔ B = ∅ ∧ ∃ i c, Turn true b i c ∧
      τ = σ.setTree i (c.code l i) ∧ g = h.set l (.num c.writes) := by
  constructor
  · intro move
    cases move
    all_goals
      obtain ⟨hi, eq⟩ := focus hs ‹_›
      rw [round] at eq
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    obtain ⟨c, tr⟩ := pick (sc := true) v hi
    obtain ⟨empty, rfl, mem⟩ := (sc_compare h tr).1 ‹_›
    exact ⟨empty, _, c, tr, congrArg _ (continue_eq tr), mem⟩
  · rintro ⟨rfl, i, c, tr, rfl, rfl⟩
    rw [← continue_eq tr]
    exact .base (offer hs v (actor tr)) ((sc_compare h tr).2 ⟨rfl, rfl, rfl⟩) (by simp)

end SSA.CASMany.Proofs
