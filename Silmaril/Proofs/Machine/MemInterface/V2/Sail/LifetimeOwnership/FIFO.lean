module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.FIFO
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Route

/-! Reuse MixedScheduler's FIFO replay between consecutive drained cuts. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB RangeOwnership
open MixedScheduler (Rights Transfer Ready overlay buffered)
variable {X : Type} [SSA.Nom.Nominal Nat X] {q z : Cut X} {root : Nat}
  {es : List Event} {m n : Mem} {s d : XState Nat} {r o : Rights} {e : Event}

theorem drained (o : Rights) (m : Mem) : overlay o (xembed m) = m := by
  funext x
  unfold overlay
  split <;> rfl

private theorem immediate {a : Action Nat} (go : Protocol.step m a n) : buffered (xembed m) a (xembed n) := by
  have h := MixedScheduler.tso_embed (.cons go (.nil n))
  cases h with | cons st rest => cases rest; exact st

theorem fifo_embed (go : Execution Protocol.step m (es.map Event.action) n) :
    Execution Buffered (xembed m) es (xembed n) := by
  induction es generalizing m with
  | nil => cases go; exact .nil _
  | cons e es ih =>
    cases go with
    | cons st tail =>
      refine .cons ?_ (ih tail)
      cases e with
      | alloc | free => cases st; exact ⟨rfl, rfl⟩
      | _ => exact immediate st

theorem fifo_projects (go : Execution Buffered s es d) :
    Execution buffered s (es.map Event.action) d := by
  induction go with
  | nil => exact .nil _
  | @cons s d _ e _ st tail ih =>
    refine .cons ?_ ih
    cases e with
    | alloc | free =>
      obtain ⟨hs, hd⟩ := st
      rw [hd, hs]
      exact immediate (SCStep.store ..)
    | _ => exact st

/-- The actual buffered suffix since the most recent lifetime turn. -/
private def Window (root : Nat) (q : Cut X) (o : Rights) (s : XState Nat) : Prop :=
  ∃ m u w r es, Execution buffered (xembed m) es s ∧
    Execution (MixedScheduler.Issue root) u es q.site ∧ Execution Ready w es q.world ∧
    Execution Transfer r es o ∧ Touched q.site.known es

private theorem restart : Window root q o (xembed m) :=
  ⟨_, _, _, _, [], .nil _, .nil _, .nil _, .nil _, by simp [Touched]⟩

private theorem prefix_sc {xs : List (Action Nat)} {u : MixedScheduler.Site X} {w : Protocol.World Nat}
    (mem : Execution buffered (xembed m) xs s) (ctrl : Execution (MixedScheduler.Issue root) u xs q.site)
    (ready : Execution Ready w xs q.world) (tr : Execution Transfer r xs o) :
    Execution Protocol.step m xs (overlay o s) := by
  have sched : MixedScheduler.Scheduled root ((u, r), w) xs ((q.site, o), q.world) := by
    rw [← List.append_nil xs]
    exact MixedScheduler.realize ctrl tr ready ⟨[], .refl, rfl⟩
  exact MixedScheduler.tso_prefix sched mem

private theorem last {v : Mem} {xs : List (Action Nat)} {a : Action Nat}
    (short : Execution Protocol.step m xs n) (long : Execution Protocol.step m (xs ++ [a]) v) :
    Protocol.step n a v := by
  induction short with
  | nil => cases long with | cons go rest => cases rest; exact go
  | @cons _ _ _ e _ st _ ih =>
    cases long with
    | cons st' more =>
      cases e with
      | mem => cases st <;> cases st' <;> exact ih more
      | sync => rw [← st.trans st'.symm] at more; exact ih more

private theorem extend_fifo (before : Window root q o s) (inv : At root q.site (q.ledger.heap (overlay o s)).bytes o)
    (offer : Offer root q e z) (go : Buffered s e d) :
    ∃ r, Protocol.step (overlay o s) e.action (overlay r d) ∧
      At root z.site (z.ledger.heap (overlay r d)).bytes r ∧ Window root z r d := by
  obtain ⟨m, u, w, r, es, steps, nodes, ready, tr, seen⟩ := before
  obtain ⟨v, n, rights, used, next⟩ := extend inv tr seen offer.issue offer.admits
  rw [← offer.next] at next
  suffices Protocol.step (overlay o s) e.action (overlay n d) ∧ Window root z n d from
    ⟨n, this.1, next _ this.1, this.2⟩
  have ordinary (node : MixedScheduler.Issue root q.site e.action z.site) (move : buffered s e.action d) :
      Protocol.step (overlay o s) e.action (overlay n d) ∧ Window root z n d := by
    have pre := prefix_sc steps nodes ready tr
    have all := Silmaril.Memory.Execution.append steps (.cons move (.nil _))
    have ctrl := Silmaril.Memory.Execution.append nodes (.cons node (.nil _))
    have prot := Silmaril.Memory.Execution.append ready (.cons offer.ready (.nil _))
    exact ⟨last pre (prefix_sc all ctrl prot rights), m, u, w, v, _, all, ctrl, prot, rights, used⟩
  cases e with
  | alloc | free =>
    obtain ⟨hs, hd⟩ := go
    rw [hd, hs, drained, drained]
    exact ⟨SCStep.store .., restart⟩
  | read | write | sync =>
    apply ordinary _ go
    cases offer.issue
    assumption

private theorem carry_fifo (path : Execution (Offer root) q es z)
    (mem : Execution Buffered s es d) (pre : Window root q o s)
    (inv : At root q.site (q.ledger.heap (overlay o s)).bytes o) :
    ∃ r, Execution Protocol.step (overlay o s) (es.map Event.action) (overlay r d) ∧
      At root z.site (z.ledger.heap (overlay r d)).bytes r := by
  induction path generalizing s o with
  | nil => cases mem; exact ⟨_, .nil _, inv⟩
  | cons offer _ ih =>
    cases mem with
    | cons st tail =>
      obtain ⟨_, go, next, win⟩ := extend_fifo pre inv offer st
      obtain ⟨r, rest, out⟩ := ih tail win next
      exact ⟨r, .cons go rest, out⟩

theorem tso_prefix (inv : At root q.site (q.ledger.heap m).bytes o)
    (path : Execution (Offer root) q es z) (mem : Execution Buffered (xembed m) es d) :
    ∃ r, Execution Protocol.step m (es.map Event.action) (overlay r d) ∧
      At root z.site (z.ledger.heap (overlay r d)).bytes r := by
  rw [← drained o m] at inv ⊢
  exact carry_fifo path mem restart inv

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
