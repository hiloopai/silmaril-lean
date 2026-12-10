module

public import Silmaril.Calculi.ForspMeta.Spec
public import Silmaril.Calculi.Forsp.Thms
import Silmaril.Proofs.Calculi.ForspMeta.Dispatch

/-! # From a single dispatch to a complete host execution -/

public section
namespace Silmaril.Calculi.ForspMeta.Proofs
open Forsp

variable {S D P W : Type} [DecidableEq S] (g : Rules S W) (h : ListHandler S D P W)

variable (rel : PrimSpec S D P W)

private theorem loopMatches (n : Nat) (c : ListConfig S D P W) (out : HResult S D P W) :
    Matches g rel Program.loop.object (input n c self) ((n + 1) * Program.loop.cost) out
      (∃ r, Within g rel n c r ∧ returned r = out) := by
  induction n generalizing c with
  | zero =>
    have hf : Follows g rel 0 out (walk g Program.loop (input 0 c self))
        (∃ r, Within g rel 0 c r ∧ returned r = out) := by
      simp only [within_zero, exists_eq_left']
      exact Iff.rfl
    simpa using executes hf
  | succ n ih =>
    have follow (t : ListResult S D P W) :
        Follows g rel ((n + 1) * Program.loop.cost) out (expect n self t)
          (∃ r, continues g rel n t r ∧ returned r = out) := by
      cases t with
      | done | error =>
        simp only [continues, exists_eq_left']
        exact Iff.rfl
      | more d => exact ⟨_, _, rfl, ih d⟩
    have hf : Follows g rel ((n + 1) * Program.loop.cost) out
        (walk g Program.loop (input (n + 1) c self))
        (∃ r, Within g rel (n + 1) c r ∧ returned r = out) := by
      rw [dispatches]
      simp only [unfoldWithin]
      cases dispatch g c with
      | inl r => exact follow r
      | inr req =>
        obtain ⟨p, rest⟩ := req
        refine ⟨_, fun a _ => follow (resume rest c.kont a), ?_⟩
        constructor
        · rintro ⟨a, ha, r, hr, he⟩
          exact ⟨r, ⟨a, ha, hr⟩, he⟩
        · rintro ⟨r, ⟨a, ha, hr⟩, he⟩
          exact ⟨a, ha, r, hr, he⟩
    rw [Nat.succ_mul, Nat.add_comm _ Program.loop.cost]
    exact executes hf

theorem hostIff (n : Nat) (c : ListConfig S D P W)
    (out : ListResult Name (Cell S D P W) Op Unit) {m : Nat} (hm : budget n ≤ m) :
    Within rules (liftPrim g rel) m (start n c) out ↔
      ∃ r, Within g rel n c r ∧ returned r = out := by
  have pre : quiet g 12 (start n c) = some (atBlock Program.loop.object (input n c self) []) :=
    rfl
  change 13 + (n + 1) * Program.loop.cost ≤ m at hm
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 12 := ⟨m - 12, by omega⟩
  rw [afterQuiet pre]
  exact loopMatches g rel n c out [] i (by simp only [List.length_nil]; omega)

theorem realizesRel : Realizes (Within g rel) rules (liftPrim g rel)
    start (fun st => decode (.done st)) budget := by
  intro n m c r hm
  constructor
  · intro hr
    exact ⟨_, (hostIff g rel n c (returned r) hm).mpr ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨st, hs, he⟩
    obtain ⟨t, ht, hu⟩ := (hostIff g rel n c (.done st) hm).mp hs
    have eq : some t = some r := (congrArg decode hu).trans he
    cases Option.some.inj eq
    exact ht

theorem simulation (n : Nat) (c : ListConfig S D P W) :
    ∃ i st, i ≤ budget n ∧ Runs rules (graph (handler g h)) i (start n c) (.done st) ∧
      st.stack = [.data (.result (run g h n c))] := by
  have hr := (hostIff g (graph h) n c (returned (run g h n c)) (Nat.le_refl _)).mpr
    ⟨_, run_iff.mpr rfl, rfl⟩
  rw [liftGraph] at hr
  obtain ⟨i, hi, he, _⟩ := hr
  exact ⟨i, _, hi, he, rfl⟩

theorem observation (n : Nat) (c : ListConfig S D P W) {m : Nat} (hm : budget n ≤ m) :
    decode (run rules (handler g h) m (start n c)) = some (run g h n c) := by
  obtain ⟨i, ⟨e, xs, u⟩, hi, hr, hs⟩ := simulation g h n c
  rw [(run_terminal_iff (r := .done _) trivial).mp ⟨i, Nat.le_trans hi hm, hr⟩]
  cases hs
  rfl

theorem realizes : Realizes (Within g (graph h)) rules (graph (handler g h))
    start (fun st => decode (.done st)) budget := by
  rw [← liftGraph]
  exact realizesRel g (graph h)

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

theorem liftDataOnly {op : Op} {st : State S D P W} {a}
    (ha : liftPrim g rel op st a) : a.1 = .next ∨ ∃ e, a.1 = .fail e := by
  unfold liftPrim at ha
  split at ha
  · obtain ⟨_, _, rfl⟩ := ha
    exact .inl rfl
  · rw [← ha]
    exact dataOnly _ _ _ _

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
