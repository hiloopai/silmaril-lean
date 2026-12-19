module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Effects

/-! Read the payloads from the actual Sail requests. Each join retains
the current part already collected from a different worker. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

section
variable {I : Type} {f : Workers I} {u u' : SailState X} {v v' : RAVState X}
    {ds ys : Streams I} {p : I × Byte} {w : Store}

private theorem select_issue {σ τ : SSA.RAModelBridge.Scheduler Nat X} (nz : w.worker ≠ 0)
    (go : SchedulerRA.Issue 0 σ (.store w.worker w.cell.addr [w.byte]) τ) :
    ∃ r, σ.tree (.inl w.worker) = some (legacyStore w.cell.addr w.byte r) := by
  rcases w with ⟨i, ⟨a, g⟩, b⟩
  cases go with
  | @write j _ _ κ hit =>
    cases j with
    | inr _ => exact (nz rfl).elim
    | inl j =>
      exact ⟨κ .unit, hit⟩

private theorem select {q o : Cut X} (nz : w.worker ≠ 0) (go : Offer 0 q w.event o) :
    ∃ r, q.site.pool.tree (.inl w.worker) = some (legacyStore w.cell.addr w.byte r) := by
  obtain ⟨site, world, ledger⟩ := o
  cases go.issue with
  | write h => cases h with | mem h => exact select_issue nz h

variable [DecidableEq I]

theorem checked_head (ends : Ends f ds u) (go : CheckedStep f u p u') : ∃ ys, Consume ds p ys := by
  obtain ⟨r, node, stop⟩ := ends p.1
  obtain ⟨y, pending⟩ := select (w := f.put p) (f.pos p.1) go.1
  have eq := Option.some.inj (node.symm.trans pending)
  cases e : ds p.1 with
  | nil =>
    rw [e, List.foldr_nil] at eq
    exact (stop _ _ eq).elim
  | cons d ds' =>
    rw [e, List.foldr_cons] at eq
    have val := congrArg Prod.snd (SSA.Tree.node_mk_inj eq).1
    have same : d = p.2 := BitVec.eq_of_toNat_eq (Val.num.inj val)
    exact ⟨_, ds', same ▸ e, rfl⟩

theorem checked_recover {ps : List (I × Byte)} {us : List (SailState X)}
    (ok : Ready f ds u v) (ends : Ends f ds u) :
    Trace (CheckedStep f) u ps us u' ↔
      ∃ ys v' tr, Execution Consume ds ps ys ∧ Trace (Paired f) (u, v) ps tr (u', v') ∧
        tr.map Prod.fst = us ∧ Ready f ys u' v' := by
  constructor
  · intro old
    induction old generalizing ds v with
    | nil => exact ⟨_, v, [], .nil _, .nil _, rfl, ok⟩
    | @cons u s u' p ps tail step _ ih =>
      obtain ⟨ys, take⟩ := checked_head ends step
      have one : Execution Consume ds [p] ys := .cons take (.nil _)
      obtain ⟨z, tr, h, _, inv⟩ := (checked_iff ok one).1 (.cons step (.nil _))
      have eq := (frame ok one h).2.2.1
      have closing : Ends f ys s := by
        intro i
        obtain ⟨r, here, done⟩ := ends i
        exact ⟨r, eq.residual i r here, done⟩
      obtain ⟨_, _, _, go, tr', rfl, ready⟩ := ih inv closing
      cases h with
      | cons a b =>
        cases b
        exact ⟨_, _, _, .cons take go, .cons a tr', rfl, ready⟩
  · rintro ⟨_, _, _, _, tr, rfl, _⟩
    exact (project_trace tr).1

end

open _root_.SSA (FMap)
variable {a b i j : Nat} {x y : Byte} {s : Data}

theorem join_two (nz : i ≠ 0) (pos : j ≠ 0) (ne : i ≠ j)
    (left : Owns s i a x) (right : Owns s j b y) :
    Owns ((s.join 0 i).join 0 j) 0 a x ∧ Owns ((s.join 0 i).join 0 j) 0 b y := by
  obtain ⟨g, left⟩ := left
  obtain ⟨f, right⟩ := right
  have left' := holds_join left nz nz.symm
  have unchanged : (s.join 0 i).view j = s.view j := by
    dsimp only [Data.view, Data.join]
    rw [Views.view_dropThr_of_ne _ (show slot j ≠ .inl i by
      rw [show slot j = .inl j from ite_eq_right pos]; exact Sum.inl_injective.ne ne.symm),
      Views.view_setView_of_ne _ (different pos)]
  have right' : Holds f (s.join 0 i) j b y := by
    obtain ⟨d, k, V, eq, bound⟩ := right
    exact ⟨d, k, V, eq, by rwa [unchanged]⟩
  obtain ⟨d, k, V, eq, bound⟩ := left'
  refine ⟨⟨g, d, k, V, eq, ?_⟩, f, holds_join right' pos pos.symm⟩
  rw [view_join _ _ _ pos pos.symm]
  exact bound.trans (SSA.RA.View.le_sup_left _ _)

theorem other_live (h : Owns s i a x) (ne : a ≠ b) : Owns (remove s b) i a x := by
  obtain ⟨g, d, k, V, eq, bound⟩ := h
  refine ⟨g.erase b, by simp [d], k, V, ?_, bound⟩
  unfold remove
  rw [eq]
  apply FMap.ext_val
  funext z
  change (if z = b then none else if z = a then _ else _) =
    (if z = a then _ else if z = b then none else _)
  by_cases c : z = a
  · subst z
    rw [ite_eq_right ne, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right c, ite_eq_right c]

theorem delete {c : Cell} (h : Owns s 0 c.addr x) : Reply s (.free 0 c) (remove s c.addr) := by
  obtain ⟨g, d, h⟩ := h
  apply (free_iff ⟨d, h⟩).2
  obtain ⟨k, V, eq, _⟩ := h
  unfold remove
  rw [eq, SSA.RAV.remove_wr, SSA.RAV.remove_of_not_mem d]
  rfl

theorem outside {I : Type} {f : Workers I} {ps : List (I × Byte)}
    {u u' : SailState X × RAVState X} {tr : List (SailState X × RAVState X)}
    (path : Trace (Paired f) u ps tr u') (apart : ∀ i, a ≠ (f.cell i).addr) :
    u'.2.2.mem.val a = u.2.2.mem.val a := by
  induction path with
  | nil => rfl
  | @cons a₀ a₁ a₂ p ps ts hop _ ih =>
    rw [ih]
    have turn := (show Coupled .. from hop).forget.2.2.1.2
    cases turn with
    | cons ans endp =>
      cases endp
      obtain ⟨_, ⟨_, phase, hit, sub, _⟩, _⟩ := ans
      obtain ⟨_, entry, _⟩ := SSA.RAV.write_ne_none (phase.trans_ne (Option.some_ne_none _))
      obtain ⟨_, _, _, _, _, _, _, out⟩ := SSA.RAV.write_mem entry phase hit sub
      rw [out]
      exact SSA.RAV.wr_val_of_ne _ (apart p.1) ..

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs
