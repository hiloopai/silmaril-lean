module

public import Silmaril.Calculi.ForspMeta.Program
public import Silmaril.Calculi.Forsp.Thms
import Silmaril.Proofs.Calculi.ForspMeta.Dispatch

/-! # From a single dispatch to a complete host execution -/

public section
namespace Silmaril.Calculi.ForspMeta.Proofs
open Forsp

variable {S D P W : Type} [DecidableEq S] (g : Rules S W) (h : ListHandler S D P W)

private def self : Val S D P W := .closure Program.loop.object bindings

private theorem loopFinishes (n : Nat) (c : ListConfig S D P W) :
    Finishes g h Program.loop.object (input n c self) (answer (run g h n c))
      ((n + 1) * Program.loop.cost) := by
  induction n generalizing c with
  | zero =>
    have hw : walk g h Program.loop (input 0 c self) = some (.ret (answer (.more c))) := rfl
    exact (executes (m := 0) hw rfl).mono (by simp)
  | succ n ih =>
    have hw := dispatches (step_iff.mpr (rfl : step g h c = _)) n self
    have hf : Follows g h (expect n self (step g h c)) (answer (run g h (n + 1) c))
        ((n + 1) * Program.loop.cost) := by
      rw [run]
      cases step g h c with
      | done | error => rfl
      | more d => exact ⟨_, _, rfl, ih d⟩
    exact (executes hw hf).mono (by simp only [Nat.succ_mul]; omega)

theorem simulation (n : Nat) (c : ListConfig S D P W) :
    ∃ i st, i ≤ budget n ∧ Runs rules (graph (handler g h)) i (start n c) (.done st) ∧
      st.stack = [.data (.result (run g h n c))] := by
  let xs := [self, .data (.num n), .data (.result (.more c))]
  have pre : Runs rules (graph (handler g h)) 3 (start n c)
      (.more (.start Program.entry.object bindings xs ())) := run_more_iff.mpr rfl
  have hw : walk g h Program.entry xs = some (.call (self :: input n c self)) := rfl
  obtain ⟨i, st, hi, hr, hs⟩ := executes hw ⟨_, _, rfl, loopFinishes g h n c⟩
  exact ⟨3 + i, st, by unfold budget; omega, pre.append hr, hs⟩

theorem observation (n : Nat) (c : ListConfig S D P W) {m : Nat} (hm : budget n ≤ m) :
    decode (run rules (handler g h) m (start n c)) = some (run g h n c) := by
  obtain ⟨i, ⟨e, xs, u⟩, hi, hr, hs⟩ := simulation g h n c
  rw [(run_terminal_iff (r := .done _) trivial).mp ⟨i, Nat.le_trans hi hm, hr⟩]
  cases hs
  rfl

theorem realizes : Realizes (Within g (graph h)) rules (graph (handler g h))
    start (fun st => decode (.done st)) budget := by
  intro n m c r hm
  constructor
  · intro hr
    obtain ⟨i, ⟨e, xs, u⟩, hi, he, hs⟩ := simulation g h n c
    rw [run_iff.mp hr] at hs
    cases hs
    exact ⟨_, ⟨i, Nat.le_trans hi hm, he, .inr trivial⟩, rfl⟩
  · rintro ⟨st, hr, hd⟩
    have ho := observation g h n c hm
    rw [run_iff.mp hr] at ho
    exact run_iff.mpr (Option.some.inj (ho.symm.trans hd))

theorem finiteIff {c : ListConfig S D P W} {r : ListResult S D P W} (hr : r.terminal) :
    (∃ i, Runs g (graph h) i c r) ↔ ∃ n, interpret g h n c = some r := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [interpret, observation g h i c (Nat.le_refl _),
      (run_terminal_iff hr).mp ⟨i, Nat.le_refl _, hi⟩]
  · rintro ⟨n, hn⟩
    rw [interpret, observation g h n c (Nat.le_refl _)] at hn
    obtain ⟨i, _, hi⟩ := (run_terminal_iff hr).mpr (Option.some.inj hn)
    exact ⟨i, hi⟩

theorem dataOnly (p : Op) (st : State S D P W) :
    (handler g h p st).1 = .next ∨ ∃ e, (handler g h p st).1 = .fail e := by
  cases p with
  | pop => simp only [handler, popName]; split <;> simp
  | select => simp only [handler]; split <;> simp
  | word w => simp only [handler]; split <;> simp

variable {X Y S' D' P' W' : Type} [DecidableEq S']
variable {guest : Nat → X → Y → Prop} {a : Rules S W} {p : PrimSpec S D P W}
variable {b : Rules S' W'} {q : PrimSpec S' D' P' W'}
variable {load : Nat → X → ListConfig S D P W} {obs : ListStore S D P W → Option Y}
variable {load' : Nat → ListConfig S D P W → ListConfig S' D' P' W'}
variable {obs' : ListStore S' D' P' W' → Option (ListResult S D P W)} {f k : Nat → Nat}

/-- Put one correct interpreter inside another. The fuels compose in the
opposite order to the readouts. Neither primitive relation need be functional. -/
theorem compose (inner : Realizes guest a p load obs f)
    (outer : Realizes (Within a p) b q load' obs' k) :
    Realizes guest b q (fun n x => load' (f n) (load n x))
      (fun st => (obs' st).bind (onDone obs)) (k ∘ f) := by
  intro n m x y hm
  rw [inner n (f n) x y (Nat.le_refl _)]
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨t, ht, ho⟩ := (outer _ m _ _ hm).mp hs
    exact ⟨t, ht, by simp [ho, onDone, hy]⟩
  · rintro ⟨t, ht, ho⟩
    obtain ⟨r, hr, hy⟩ := Option.bind_eq_some_iff.mp ho
    cases r with
    | more | error => contradiction
    | done s => exact ⟨s, (outer _ m _ _ hm).mpr ⟨t, ht, hr⟩, hy⟩

end Silmaril.Calculi.ForspMeta.Proofs
