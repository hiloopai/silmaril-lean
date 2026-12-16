module

public import Silmaril.SSA.CASWinners.Flip.Defs
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Thms

/-! Count the remaining pool steps independently of which contender wins.
A fork budgets two steps, one of which moves to the new child. Stop is
an ended tree, so it costs no step. -/

@[expose] public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A]

inductive Plan : Option A → Finset A → ℕ → Program A X → Prop
  | alloc {κ n} (next : ∀ l, Plan (some l) ∅ n (κ l)) :
    Plan none ∅ (n + 1) (Tree.node ⟨.inl (.inr .allocAt), Val.num 0⟩ κ)
  | fork {l D κ n} (next : ∀ a ∉ D, Plan (some l) (insert a D) n (κ (.inl a)))
    (kid : ∃ d, κ (.inr .unit) = child l d) :
    Plan (some l) D (n + 2) (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ)
  | join {l D a κ n} (live : a ∈ D) (next : Plan (some l) (D.erase a) n (κ .unit)) :
    Plan (some l) D (n + 1) (Tree.node ⟨.inr .join, a⟩ κ)
  | unshare {l κ n} (next : ∀ w, Plan (some l) ∅ n (κ w)) :
    Plan (some l) ∅ (n + 1) (Tree.node ⟨.inl (.inr .unshare), l⟩ κ)
  | free {l κ n} (next : Plan none ∅ n (κ .unit)) :
    Plan (some l) ∅ (n + 1) (Tree.node ⟨.inl (.inl Std.SEOpD16.free), l⟩ κ)
  | ret {x} : Plan none ∅ 0 (Tree.ret x)

theorem Plan.program (out : Val A → X) : Plan none ∅ 9 (Flip.program out) := by
  refine .alloc fun l => .fork (fun a _ => .fork (fun b fresh => ?_) ⟨_, rfl⟩) ⟨_, rfl⟩
  have ne : b ≠ a := by simpa using fresh
  refine .join (by simp) (.join (by simp [ne]) ?_)
  have empty : (((insert b (insert a ∅) : Finset A).erase a).erase b) = ∅ := by
    ext k
    simp; tauto
  rw [empty]
  exact .unshare fun _ => .free .ret

variable [Nominal A X]
    {σ : St A (Atomic.asig A) X} {vs : Views A} {m : Mem A} {l : A} {o : Option A}
    {D B : Finset A} {n : ℕ} {u : Program A X}

noncomputable def endedChild : Program A X :=
  Tree.node ⟨.inr .stop, PUnit.unit⟩ PEmpty.elim

-- D names precisely the live children, and B those which have yet to act.
structure Roster (o : Option A) (σ : St A (Atomic.asig A) X) (D B : Finset A) : Prop where
  dom : σ.thr.dom = D
  sub : B ⊆ D
  mode : ∀ a ∈ D, σ.mode a = some .joinable
  busy : ∀ a ∈ B, ∃ l d, o = some l ∧ σ.tree (.inl a) = some (child l d)
  ended : ∀ a ∈ D, a ∉ B → σ.tree (.inl a) = some endedChild

def Visible (o : Option A) (vs : Views A) (m : Mem A) (B : Finset A) : Prop :=
  ∀ l, o = some l → ∃ h, m.val l = some ⟨h⟩ ∧ h.Chain ∧
    h.firstTs ≤ (vs.view Thr.main).ts l ∧ ∀ a ∈ B, h.firstTs ≤ (vs.view (.inl a)).ts l

inductive Budget : St A (Atomic.asig A) X × Views A → Mem A → ℕ → Prop where
  | mk {σ vs m o D B n u : _} (main : σ.tree Thr.main = some u) (plan : Plan o D n u)
    (kids : Roster o σ D B) (seen : Visible o vs m B) : Budget (σ, vs) m (n + B.card)

theorem Roster.empty (dom : σ.thr.dom = ∅) : Roster o σ ∅ ∅ :=
  ⟨dom, by simp, by simp, by simp, by simp⟩

theorem Budget.initial {V : RA.View A} {out : Val A → X} (hs : HasSupp (program out)) :
    Budget (St.init (program out), Views.init V) m 9 :=
  Budget.mk (St.tree_init_main hs) (Plan.program out) (Roster.empty rfl) (by simp [Visible])

-- Identify the acting tree without an assumption on the scheduler's choice.
theorem Roster.actor (kids : Roster o σ D B) (main : σ.tree Thr.main = some u)
    {i : Thr A} {t : Program A X} (here : σ.tree i = some t) :
    (i = Thr.main ∧ t = u) ∨ (∃ a l d, i = .inl a ∧ a ∈ B ∧ o = some l ∧ t = child l d) ∨
      t = endedChild := by
  cases i with
  | inr _ => exact .inl ⟨rfl, Option.some.inj (here.symm.trans main)⟩
  | inl a =>
    have mem := kids.dom ▸ St.inl_mem_threads.1 (St.mem_threads.2 ⟨_, here⟩)
    by_cases hb : a ∈ B
    · obtain ⟨l, d, eq, tree⟩ := kids.busy a hb
      exact .inr (.inl ⟨a, l, d, rfl, hb, eq, Option.some.inj (here.symm.trans tree)⟩)
    · exact .inr (.inr (Option.some.inj (here.symm.trans (kids.ended a mem hb))))

end SSA.CASWinners.Flip.Proofs
