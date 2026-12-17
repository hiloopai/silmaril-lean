module

public import Silmaril.Proofs.SSA.CASMany.Compare
public import Silmaril.Proofs.SSA.CASMany.Roster
import Silmaril.SSA.CASDiscard.Thms

public section
namespace SSA.CASMany.Proofs

open Nom RAV CASOutcomes
variable {A : Type} [DecidableEq A] [Infinite A] {s : Finset (Thr A)} {b c : Tally (Thr A)}
    {l : A} {i : Thr A} {t : ℕ} {d e : Pool A × Views A} {frame m n : Mem A}
    {U : RA.View A} {B : Finset A} {r : Val A ⊕ PUnit.{1}}

private theorem change_worker (inv : RState l s t frame b d m) (v : Valid s b)
    (tr : Turn false b i c) (time : U.ts l = t + c.offset i)
    (mem : ∃ h, n = frame.insert l ⟨h⟩ ∧ Numbered l t c.writes h) :
    RState l s t frame c (d.1.setTree i (c.code l i), d.2.setView i U) n := by
  refine ⟨update inv.roster v tr, ?_, mem⟩
  intro j hj
  by_cases eq : j = i
  · subst j; rwa [Views.view_setView_self]
  · rw [Views.view_setView_of_ne _ eq, inv.clock _ hj, (fixed (l := l) tr eq).2]

theorem ra_compare (inv : RState l s t frame b d m) (v : Valid s b) (hi : i ∈ b.pending)
    (cmp : Step l (.num (b.value i)) (.num (b.value i + 1)) (d.2.view i) m r U n) :
    ∃ c, Turn false b i c ∧ r = c.reply i ∧
      RState l s t frame c (d.1.setTree i (c.code l i), d.2.setView i U) n := by
  obtain ⟨h, atMem, log⟩ := inv.memory
  have loc : m.val l = some ⟨h⟩ := atMem ▸ FMap.val_insert_self ..
  have time : (d.2.view i).ts l = t + b.value i := by simp [inv.clock i (v.sub hi), Tally.offset, hi]
  cases r with
  | inl x =>
    obtain ⟨rfl, j, _, lt, le, rfl, _, _, seen⟩ := (mismatch loc log time (v.expect i hi)).1 cmp
    have tr := Turn.miss (sc := false) j hi lt le (by simp)
    exact ⟨_, tr, by simp [Tally.miss, Tally.reply, hi],
      change_worker inv v tr (by simpa [Tally.miss, Tally.offset, hi] using seen) inv.memory⟩
  | inr u =>
    obtain ⟨eq, ev, en⟩ := (success loc log time).1 cmp
    have seen : U.ts l = t + (b.writes + 1) := by
      rw [ev]
      exact write_time log (by rwa [eq] at time)
    rw [eq, atMem, FMap.insert_insert] at en
    have tr := Turn.win (sc := false) hi eq
    exact ⟨_, tr, by simp [Tally.win, Tally.reply], change_worker inv v tr
      (by simpa [Tally.win, Tally.offset, eq] using seen) ⟨_, en, append log seen⟩⟩

theorem ra_possible (inv : RState l s t frame b d m) (v : Valid s b) (tr : Turn false b i c) :
    ∃ U n, Step l (.num (b.value i)) (.num (b.value i + 1)) (d.2.view i) m (c.reply i) U n := by
  obtain ⟨h, atMem, log⟩ := inv.memory
  have loc : m.val l = some ⟨h⟩ := atMem ▸ FMap.val_insert_self ..
  have hi := actor tr
  have time : (d.2.view i).ts l = t + b.value i := by simp [inv.clock i (v.sub hi), Tally.offset, hi]
  cases tr with
  | win _ eq =>
    simp only [Tally.reply, Tally.win, Finset.notMem_erase, ↓reduceIte]
    exact ⟨_, _, (success loc log time).2 ⟨eq, rfl, rfl⟩⟩
  | miss j _ lt le _ =>
    simp only [Tally.reply, Tally.miss, hi, ↓reduceIte, Function.update_self]
    obtain ⟨P, msg, clock⟩ := log.entry j le
    refine ⟨_, m, (mismatch loc log time (v.expect i hi)).2 ⟨rfl, j, P, lt, le, rfl, msg, rfl, ?_⟩⟩
    simp only [RA.View.sup_ts, time, clock]
    omega

omit [Infinite A] in
private theorem same {c' : Tally (Thr A)} (u : Turn false b i c) (w : Turn false b i c')
    (eq : c.reply i = c'.reply i) : c = c' := by
  cases u <;> cases w <;> simp [Tally.reply, Tally.win, Tally.miss, *] at eq ⊢
  rw [eq]

theorem ra_step (inv : RState l s t frame b d m) (v : Valid s b) :
    RPoolStep (Atomic.mach A) d m B e n ↔ B = ∅ ∧ ∃ i c U, Turn false b i c ∧
      Step l (.num (b.value i)) (.num (b.value i + 1)) (d.2.view i) m (c.reply i) U n ∧
      e = (d.1.setTree i (c.code l i), d.2.setView i U) ∧ RState l s t frame c e n := by
  constructor
  · intro move
    cases move
    all_goals
      obtain ⟨hi, eq⟩ := focus inv.roster ‹_›
      rw [round] at eq
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    obtain ⟨empty, cmp⟩ := CASDiscard.binder_empty ‹(Atomic.mach A).ActStep ..›
    obtain ⟨c, tr, rfl, valid⟩ := ra_compare inv v hi cmp
    rw [continue_eq tr]
    exact ⟨empty, _, c, _, tr, cmp, rfl, valid⟩
  · rintro ⟨rfl, i, c, U, tr, cmp, rfl, _⟩
    rw [← continue_eq tr]
    exact .base (offer inv.roster v (actor tr)) cmp (by simp) (by simp)

theorem ra_realize (inv : RState l s t frame b d m) (v : Valid s b) (tr : Turn false b i c) :
    ∃ U n, let e := (d.1.setTree i (c.code l i), d.2.setView i U)
      Step l (.num (b.value i)) (.num (b.value i + 1)) (d.2.view i) m (c.reply i) U n ∧
      RPoolStep (Atomic.mach A) d m ∅ e n ∧ RState l s t frame c e n := by
  obtain ⟨U, n, cmp⟩ := ra_possible inv v tr
  obtain ⟨_, tr', eq, next⟩ := ra_compare inv v (actor tr) cmp
  cases same tr tr' eq
  exact ⟨U, n, cmp, (ra_step inv v).2 ⟨rfl, i, c, U, tr, cmp, rfl, next⟩, next⟩

end SSA.CASMany.Proofs
