module

public import Silmaril.Calculi.SSABridge.Dataflow.Model

/-! # Recovering independent and shared operands from tagged outcomes -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open SSABridge.Dataflow Elgot.Nondet

variable {P E : Type} {a b c d : Plan P E} {f g : P} {e e' : E}
variable {x y v : Value P E}

@[local simp] private theorem input_mem {i : Bool} :
    v ∈ₘ (Plan.input (P := P) (E := E) i).outcomes ↔ v = .input i := mem_pure_iff

@[local simp] private theorem node_mem :
    v ∈ₘ (Plan.node f a b).outcomes ↔
      ∃ x y, x ∈ₘ a.outcomes ∧ y ∈ₘ b.outcomes ∧ v = .node f x y := by
  simp only [Plan.outcomes, mem_bind_iff, mem_pure_iff]
  aesop

@[local simp] private theorem share_mem :
    v ∈ₘ (Plan.share f a).outcomes ↔ ∃ x, x ∈ₘ a.outcomes ∧ v = .node f x x := by
  simp only [Plan.outcomes, mem_bind_iff, mem_pure_iff]

@[local simp] private theorem request_mem :
    v ∈ₘ (Plan.request e a).outcomes ↔ ∃ x, x ∈ₘ a.outcomes ∧ ∃ i, v = .reply e i x := by
  simp only [Plan.outcomes, mem_bind_iff]
  rfl

theorem sample_mem (a : Plan P E) (i : Bool) : a.sample i ∈ₘ a.outcomes := by
  induction a with
  | input => exact mem_pure _
  | node _ _ _ ia ib | fork _ _ _ ia ib => exact node_mem.mpr ⟨_, _, ia, ib, rfl⟩
  | share _ _ ia => exact share_mem.mpr ⟨_, ia, rfl⟩
  | request _ _ ia => exact request_mem.mpr ⟨_, ia, i, rfl⟩

theorem sample_eq_iff (a : Plan P E) : a.sample false = a.sample true ↔ a.pure := by
  induction a <;> simp_all [Plan.sample, Plan.pure]

private theorem unzip_node (h : (Plan.node f a b).outcomes = (Plan.node g c d).outcomes)
    (hx : x ∈ₘ a.outcomes) (hy : y ∈ₘ b.outcomes) :
    f = g ∧ x ∈ₘ c.outcomes ∧ y ∈ₘ d.outcomes := by
  have m : Value.node f x y ∈ₘ (Plan.node g c d).outcomes :=
    h ▸ node_mem.mpr ⟨x, y, hx, hy, rfl⟩
  obtain ⟨_, _, hc, hd, eq⟩ := node_mem.mp m
  cases eq
  exact ⟨rfl, hc, hd⟩

private theorem unzip_share (h : (Plan.share f a).outcomes = (Plan.share g b).outcomes)
    (hx : x ∈ₘ a.outcomes) : f = g ∧ x ∈ₘ b.outcomes := by
  have m : Value.node f x x ∈ₘ (Plan.share g b).outcomes := h ▸ share_mem.mpr ⟨x, hx, rfl⟩
  obtain ⟨_, hb, eq⟩ := share_mem.mp m
  cases eq
  exact ⟨rfl, hb⟩

private theorem unzip_reply (h : (Plan.request e a).outcomes = (Plan.request e' b).outcomes)
    (hx : x ∈ₘ a.outcomes) : e = e' ∧ x ∈ₘ b.outcomes := by
  have m : Value.reply e false x ∈ₘ (Plan.request e' b).outcomes :=
    h ▸ request_mem.mpr ⟨x, hx, false, rfl⟩
  obtain ⟨_, hb, _, eq⟩ := request_mem.mp m
  cases eq
  exact ⟨rfl, hb⟩

/-- A diagonal with two distinct entries is never a Cartesian product. -/
private theorem share_ne_node (imp : a.pure = false) :
    (Plan.share f a).outcomes ≠ (Plan.node g b c).outcomes := by
  intro h
  have both (i : Bool) : a.sample i ∈ₘ b.outcomes ∧ a.sample i ∈ₘ c.outcomes := by
    have m := h ▸ sample_mem (Plan.share f a) i
    obtain ⟨_, _, hx, hy, eq⟩ := node_mem.mp m
    cases eq
    exact ⟨hx, hy⟩
  have mixed : Value.node g (a.sample false) (a.sample true) ∈ₘ (Plan.share f a).outcomes :=
    h.symm ▸ node_mem.mpr ⟨_, _, (both false).1, (both true).2, rfl⟩
  obtain ⟨_, _, eq⟩ := share_mem.mp mixed
  have hh := Value.node.inj eq
  have := (sample_eq_iff a).mp (hh.2.1.trans hh.2.2.symm)
  simp [imp] at this

private theorem sample_mem_of_eq (h : a.outcomes = b.outcomes) :
    a.sample false ∈ₘ b.outcomes := h ▸ sample_mem a false

theorem reduced_injective (ha : a.Reduced) (hb : b.Reduced) (h : a.outcomes = b.outcomes) : a = b := by
  induction ha generalizing b <;> cases hb
  all_goals try {have m := sample_mem_of_eq h; simp [Plan.sample] at m}
  case input.input => simpa [Plan.sample] using sample_mem_of_eq h
  case node.node a b f _ _ ia ib c d g hc hd =>
    have hf := (unzip_node h (sample_mem a false) (sample_mem b false)).1
    have left := ext fun _ => ⟨fun hx => (unzip_node h hx (sample_mem b false)).2.1,
      fun hx => (unzip_node h.symm hx (sample_mem d false)).2.1⟩
    have right := ext fun _ => ⟨fun hy => (unzip_node h (sample_mem a false) hy).2.2,
      fun hy => (unzip_node h.symm (sample_mem c false) hy).2.2⟩
    rw [hf, ia hc left, ib hd right]
  case request.request a e _ ia b g hb =>
    have he := (unzip_reply h (sample_mem a false)).1
    have eq := ext fun _ => ⟨fun hx => (unzip_reply h hx).2, fun hx => (unzip_reply h.symm hx).2⟩
    rw [he, ia hb eq]
  case share.share a f _ _ ia b g hb _ =>
    have hf := (unzip_share h (sample_mem a false)).1
    have eq := ext fun _ => ⟨fun hx => (unzip_share h hx).2, fun hx => (unzip_share h.symm hx).2⟩
    rw [hf, ia hb eq]
  case node.share => exact (share_ne_node ‹_› h.symm).elim
  case share.node => exact (share_ne_node ‹_› h).elim

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
