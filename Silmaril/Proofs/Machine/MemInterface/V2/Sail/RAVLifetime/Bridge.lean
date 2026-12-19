module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Observations
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Laws
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Checked
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Clocks
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Control
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Return

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs

open _root_.SSA (Val)
open _root_.SSA.RAGhostFree (target)
open _root_.SSA.RAV (Views)
open LifetimeOwnership
open Silmaril.X86.MemoryModel.Tso (Byte Execution)
open SchedulerRA (value)

variable {V : View} {g u : History} {a b i j n : Nat} {h k : Alloc.Heap}
  {z : Data} {τ : Pool (Val Nat)} {v : Byte} {x : Val Nat}

theorem runs_iff (names : Names (initial V g) a b i j) :
    (∃ σ, Runs (target program) (initial V g) (word a b n i j v) σ z ∧ σ.Done (value v)) ↔
      v = 1 ∧ ∃ p r w : Time, r.val < w.val ∧ z = initial ((V.set a p).set b w) g := by
  rw [← replies_iff (n := n) names v]
  obtain ⟨σ, node, done⟩ := script (n := n) names v
  exact ⟨fun ⟨_, run, _⟩ => run.2, fun ans => ⟨σ, ⟨node.map id (fun cmd => cmd.1), ans⟩, done⟩⟩

theorem recover (names : Names (initial V g) a b i j)
    (raw : Execution Step ((target program, Views.init V), g)
      (binders (word a b n i j 1)) ((τ, z.views), z.mem)) :
    Runs (target program) (initial V g) (word a b n i j 1) τ z ∧ τ.Done (.num 1) := by
  obtain ⟨σ, node, done⟩ := script (n := n) names 1
  have nz : j ≠ 0 := fun eq => names.root (by simp [eq])
  obtain ⟨d, ans, out⟩ := reflect_word (s := initial V g) nz node raw
  have eq : τ = σ := congrArg (fun p => p.1.1) out
  have endData : z = d := congrArg (fun p => Data.mk p.1.2 p.2) out
  subst τ
  subst z
  exact ⟨⟨node.map id (fun cmd => cmd.1), ans⟩, done⟩

theorem observed_iff (names : Names (initial V g) a b i j) :
    Observed V g (binders (word a b n i j 1)) x u ↔ x = .num 1 ∧ u = g := by
  constructor
  · rintro ⟨τ, U, raw, done⟩
    have ret := returns (RAVLifetime.exits raw done)
    obtain ⟨run, _⟩ := recover (z := ⟨U, u⟩) names raw
    obtain ⟨_, _, _, _, _, eq⟩ := (replies_iff names 1).1 run.2
    exact ⟨ret, congrArg Data.mem eq⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨σ, run, done⟩ := (runs_iff (v := 1) (n := n) names).2
      ⟨rfl, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, rfl⟩
    exact ⟨σ, _, RAVLifetime.project run, done⟩

theorem correspondence (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j) :
    (Checked g h (word a b h.table.next i j v) k ∧ u = g) ↔
      (Observed V g (binders (word a b h.table.next i j v)) (value v) u ∧
        k = Handoff.result (Handoff.result h)) := by
  rw [checked_iff ha hb names v, word_binders, ← word_binders a b h.table.next i j 1, observed_iff names]
  constructor
  · rintro ⟨⟨rfl, eq⟩, mem⟩
    exact ⟨⟨rfl, mem⟩, eq⟩
  · rintro ⟨⟨ret, mem⟩, eq⟩
    exact ⟨⟨BitVec.eq_of_toNat_eq (Val.num.inj ret), eq⟩, mem⟩

/-- A raw prefix need not come with a completed execution. Choosing the Sail
cut determines which finish acknowledgements to insert at that RAV endpoint. -/
theorem prefix_iff_coupled {es : List Event}
    (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j)
    (pre : es <+: Workers.word a b h.table.next i j) :
    Execution Step ((target program, Views.init V), g) (binders es) ((τ, z.views), z.mem) ↔
      ∃ q k, Coupled (Workers.entry (SSA.RAV.erase g) h) h (target program) (initial V g) es q k τ z := by
  constructor
  · intro raw
    obtain ⟨ys, hy⟩ := pre
    obtain ⟨_, full, _⟩ := script (n := h.table.next) names 1
    rw [word_one, ← hy] at full
    obtain ⟨_, steps, _⟩ := split_word full
    have nz : j ≠ 0 := fun e => names.root (by simp [e])
    have run := reflect_prefix (s := initial V g) (n := h.table.next) nz (show es ++ ys = word _ _ _ _ _ 1 from hy) steps raw
    obtain ⟨_, whole, _⟩ := (checked_iff ha hb names 1).2 ⟨rfl, rfl⟩
    rw [word_one, ← hy] at whole
    obtain ⟨q, offers, _⟩ := split_word whole
    have mask := initial_heap (g := g) h
    obtain ⟨m, path⟩ := RAVLifetime.couple (m := h.bytes) (by rw [mask]; exact ha.bytes) offers run
    rw [mask] at path
    exact ⟨q, _, path⟩
  · rintro ⟨_, _, path⟩
    exact RAVLifetime.project path.forget.2.2.1

/-- Every raw execution on these binders couples at every cut to checked Sail calls.
The RAV pool, views and memory are the given endpoint in both directions. -/
theorem raw_iff_coupled (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j) :
    Execution Step ((target program, Views.init V), g)
      (binders (Workers.word a b h.table.next i j)) ((τ, z.views), z.mem) ↔
    ∃ q, Coupled (Workers.entry (SSA.RAV.erase g) h) h (target program) (initial V g)
      (Workers.word a b h.table.next i j) q (Handoff.result (Handoff.result h)) τ z := by
  constructor
  · intro raw
    obtain ⟨q, k, path⟩ := (prefix_iff_coupled ha hb names (List.prefix_refl _)).1 raw
    have out := ((checked_iff ha hb names 1).1 ⟨q, path.forget.1, path.forget.2.1⟩).2
    exact ⟨q, out ▸ path⟩
  · rintro ⟨_, path⟩
    exact RAVLifetime.project path.forget.2.2.1

/-- Lift a successful checked word at its exact reply and allocator endpoint,
or reflect a paired run back to checked Sail. -/
theorem checked_iff_coupled (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j) :
    Checked g h (word a b h.table.next i j v) k ↔
      ∃ q σ d, Coupled (Workers.entry (SSA.RAV.erase g) h) h (target program) (initial V g)
        (word a b h.table.next i j v) q k σ d ∧ σ.Done (value v) := by
  constructor
  · intro checked
    obtain ⟨rfl, rfl⟩ := (checked_iff ha hb names v).1 checked
    obtain ⟨σ, U, raw, done⟩ := (observed_iff (n := h.table.next) names).2 ⟨rfl, rfl⟩
    obtain ⟨q, path⟩ := (raw_iff_coupled (z := ⟨U, g⟩) ha hb names).1 raw
    exact ⟨q, σ, _, path, done⟩
  · rintro ⟨q, _, _, path, _⟩
    exact ⟨q, path.forget.1, path.forget.2.1⟩

/-- Neither generation can pass a subsequent live-ticket check. -/
theorem spent (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j)
    (go : Checked g h (word a b h.table.next i j v) k) :
    k.table.Dead h.table.next ∧ k.table.Dead (h.table.next + 1) := by
  rw [((checked_iff ha hb names v).1 go).2]
  have dead (n : Nat) (lo : h.table.next ≤ n) (hi : n < h.table.next + 2) :
      (Handoff.result (Handoff.result h)).table.Dead n :=
    ⟨hi, fun c hc => Nat.ne_of_lt ((ha.valid.1 c hc).2.trans_le lo)⟩
  exact ⟨dead _ (by omega) (by omega), dead _ (by omega) (by omega)⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
