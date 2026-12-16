module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Nodes

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open _root_.SSA Nom
open Silmaril.X86.MemoryModel.Tso RaceUB RangeOwnership
open MixedScheduler (Site Transfer Rights)
open SchedulerRA (value)

variable {X : Type} [Nominal Nat X] {q z : Site X} {root t : Nat} {c : Cell} {b : Byte}
  {l : Ledger} {o r : Rights} {m n : Mem} {e : Action Nat} {es : List (Action Nat)}

/-- All ordinary footprints in the prefix are already reserved. -/
@[expose] def Touched (D : Finset Nat) (es : List (Action Nat)) : Prop :=
  ∀ e, .mem e ∈ es → ∀ x, Covers e x → x ∈ D

/-- A virgin byte has no earlier permission obligations. Keep its new
issuer at this coordinate throughout the *entire* previous path. -/
private theorem reroute {D : Finset Nat} {x : Nat} (fresh : x ∉ D) (t : Nat)
    (path : Execution Transfer r es o) (seen : Touched D es) :
    Execution Transfer (Function.update r x (.thread t)) es (Function.update o x (.thread t)) := by
  induction path with
  | nil => exact .nil _
  | @cons u v _ a _ st _ ih =>
    refine .cons ?_ (ih fun _ h => seen _ (List.mem_cons_of_mem _ h))
    cases a with
    | mem e =>
      obtain ⟨rfl, h⟩ := st
      refine ⟨rfl, fun y hy => ?_⟩
      have ne : y ≠ x := fun eq => fresh (eq ▸ seen _ (by simp) y hy)
      rw [Function.update_of_ne ne]
      exact h _ hy
    | sync =>
      intro y
      by_cases he : y = x
      · subst y; simp
      · rw [Function.update_of_ne he, Function.update_of_ne he]; exact st y

private theorem mixed_names (st : MixedScheduler.Issue root q e z) : q.known ⊆ z.known := by
  cases st <;> simp

private theorem next_known {a : Event} (st : Issue root q a z) : q.known ⊆ z.known := by
  cases st with
  | alloc => exact Finset.subset_union_left
  | free => rfl
  | read h | write h | sync h => exact mixed_names h

private theorem one_turn (inv : At root q m o) (st : MixedScheduler.Issue root q e z)
    (sc : Protocol.step m e n) : ∃ r, Transfer o e r ∧ At root z n r := by
  obtain ⟨_, tr, out⟩ := block_permissions inv (.cons st (.nil _)) (.cons sc (.nil _))
  cases tr with | cons h k => cases k; exact ⟨_, h, out⟩

theorem data_owns {u : XEvent Nat} (inv : At root q m o)
    (st : MixedScheduler.Issue root q (.mem u) z) :
    ∀ x, Covers u x → x ∈ q.known ∧ o x = .thread u.thread ∧ m x ≠ none := by
  obtain ⟨w, g, D, s, eq, inv, acc⟩ := inv
  have result (t x : Nat) (ok : x ∈ w.dom ∧ o x = .thread t) :
      x ∈ q.known ∧ o x = .thread t ∧ m x ≠ none := by
    refine ⟨inv.heap (Heap.dom_subset_supp _ ok.1), ok.2, ?_⟩
    intro hn
    exact (w.hdom x).mp ok.1 (by simp [eq x, hn])
  cases st with
  | mem node =>
    cases node with
    | @read i a b f h =>
      intro x hx
      have : x = a := by simp [Covers, span] at hx; omega
      subst x
      refine result _ _ (owns inv acc h a ?_)
      intro w safe
      obtain ⟨_, live⟩ := Std.read_ne_none (fun bad => safe ((Std.mt_step .read a _).trans bad))
      exact Heap.mem_dom_of_eq_some live
    | @write i a b f h =>
      intro x hx
      have : x = a := by simp [Covers, span] at hx; omega
      subst x
      exact result _ _ (owns inv acc h a fun w safe =>
        Std.write_ne_none (fun bad => safe ((Std.mt_step .write _ _).trans bad)))

theorem project_read (ok : c.addr ∉ l.retired) (st : SCStep m (.load t c.addr [b]) n) :
    SCStep (l.heap m).bytes (.load t c.addr [b]) (l.heap n).bytes := by
  obtain ⟨h, rfl⟩ := load st
  exact .load _ _ _ _ (by simp [readMem, Ledger.heap, ok, h])

theorem project_write (ok : c.addr ∉ l.retired) (st : SCStep m (.store t c.addr [b]) n) :
    SCStep (l.heap m).bytes (.store t c.addr [b]) (l.heap n).bytes := by
  cases st
  rw [store ok]
  exact .store ..

/-- Extend permissions before checking the reply. Shrinking the live domain
does not remove earlier footprints from the known set. -/
theorem extend {a : Event} (inv : At root q (l.heap m).bytes o)
    (path : Execution Transfer r es o) (seen : Touched q.known es)
    (st : Issue root q a z) (ok : l.admits a) :
    ∃ u v, Execution Transfer u (es ++ [a.action]) v ∧ Touched z.known (es ++ [a.action]) ∧
      ∀ n, Protocol.step m a.action n → At root z ((l.next a).heap n).bytes v := by
  have more := next_known st
  suffices ∃ u v w, Execution Transfer u es v ∧ Transfer v a.action w ∧ Touched z.known [a.action] ∧
      ∀ n, Protocol.step m a.action n → At root z ((l.next a).heap n).bytes w by
    obtain ⟨_, _, _, run, tr, hx, next⟩ := this
    refine ⟨_, _, Silmaril.Memory.Execution.append run (.cons tr (.nil _)), ?_, next⟩
    intro e he x cover
    exact (List.mem_append.mp he).elim (fun h => more (seen _ h _ cover)) (fun h => hx _ h _ cover)
  cases st with
  | sync issue =>
    obtain ⟨w, tr, next⟩ := one_turn inv issue rfl
    refine ⟨_, _, w, path, tr, ?_, ?_⟩
    · intro e he; cases List.mem_singleton.mp he
    · rintro _ rfl; exact next
  | read issue | write issue =>
    have h := data_owns inv issue
    refine ⟨_, _, _, path, ⟨rfl, fun x hx => (h x hx).2.1⟩, ?_, ?_⟩
    · intro e he x hx
      cases List.mem_singleton.mp he
      exact more (h x hx).1
    · intro n go
      first
      | obtain ⟨_, ⟨rfl, _⟩, out⟩ := one_turn inv issue (project_read ok.1 go)
        exact out
      | obtain ⟨_, ⟨rfl, _⟩, out⟩ := one_turn inv issue (project_write ok.1 go)
        exact out
  | @alloc i c b κ node fresh _ =>
    let t := Pool.tid root i
    let w := Function.update o c.addr (.thread t)
    have hw : w c.addr = .thread t := Function.update_self ..
    have own : At root q (l.heap m).bytes w := adjust inv fun x hx =>
      Function.update_of_ne (fun (eq : x = c.addr) => fresh (eq ▸ hx)) _ _
    refine ⟨_, w, w, reroute fresh t path seen, ⟨rfl, ?_⟩, ?_, ?_⟩
    · intro x hx
      have he : x = c.addr := by simp [Covers, span] at hx; omega
      exact he ▸ hw
    · intro e he x hx
      cases List.mem_singleton.mp he
      have : x = c.addr := by simp [Covers, span] at hx; omega
      simp [this]
    · intro n go
      cases go
      exact alloc_at own node ok.1 fresh hw
  | @free i c κ node =>
    obtain ⟨known, own, _⟩ := free_owns inv node
    refine ⟨_, _, _, path, ⟨rfl, ?_⟩, ?_, ?_⟩
    · intro x hx
      have he : x = c.addr := by simp [Covers, span] at hx; omega
      exact he ▸ own
    · intro e he x hx
      cases List.mem_singleton.mp he
      have he' : x = c.addr := by simp [Covers, span] at hx; omega
      exact he' ▸ known
    · intro n go
      cases go
      exact free_at inv node

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
