module

public import Silmaril.Proofs.SSA.RAPrograms.Body

public section

namespace SSA.RAF.Program.Proofs

open Nom SSA.Std Initialization
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]
local notation "C" => Code Language.region A (Val A)
local notation "StR" => Control Language.region A (Val A)
local notation "S" => thrSig A (Language.region.sig A)

variable {x j : A} {a : ℕ} {D B : Finset A} {i : Thr A} {J : Archive A}
  {c c' : Control Language.region A (Val A) × RAV.Views A}

private def writeNode (x : A) (n : ℕ) (k : PUnit → C) : C :=
  Tree.node ⟨.inl (.inl SEOpD16.write), (x, Val.num n)⟩ k

private def forked (x j : A) (κ : A ⊕ PUnit → C) : StR :=
  ((St.init (exposed x)).setTree Thr.main (κ (.inl j))).addThr j (κ (.inr .unit))

private theorem branch_support {κ : A ⊕ PUnit → C}
    (hk : exposed x = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) (r : A ⊕ PUnit) :
    HasSupp (𝔸 := A) (κ r) := by
  obtain ⟨s, hs⟩ := exposed_support x
  rw [hk] at hs
  exact ⟨_, Tree.supports_node_sub hs r⟩

private theorem forked_nodes {κ : A ⊕ PUnit → C}
    (hk : exposed x = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) (j : A) :
    ∃ f g, (forked x j κ).tree Thr.main = some (writeNode x 0 f) ∧
      (forked x j κ).tree (.inl j) = some (writeNode x 1 g) := by
  obtain ⟨κ', hk', hp, g, hg⟩ := exposed_shape x
  have eq : κ' = κ := Tree.node_inj (hk'.symm.trans hk)
  subst κ'
  obtain ⟨f, hf⟩ := hp j
  refine ⟨f, g, ?_, ?_⟩
  · rw [forked, St.tree_addThr_of_ne (by intro he; cases he),
      St.tree_setTree_self (by simp [St.threads_init]) (branch_support hk _), hf]
    rfl
  · rw [forked, St.tree_addThr_self _ _ (branch_support hk _), hg]
    rfl

private def Waiting (σ : StR) (x : A) : Prop :=
  ∀ i t, σ.tree i = some t → ∃ n k, t = writeNode x n k

private theorem forked_waiting {κ : A ⊕ PUnit → C}
    (hk : exposed x = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) (j : A) :
    Waiting (forked x j κ) x := by
  intro i t ht
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  simp only [forked, St.threads_addThr, St.threads_setTree, St.threads_init,
    Finset.mem_insert, Finset.mem_singleton] at hi
  obtain ⟨f, g, hp, hc⟩ := forked_nodes hk j
  rcases hi with rfl | rfl
  · exact ⟨_, _, Option.some.inj (ht.symm.trans hc)⟩
  · exact ⟨_, _, Option.some.inj (ht.symm.trans hp)⟩

private theorem initial_node {q : (S).Act} {k : (S).R q → C}
    (node : (St.init (exposed x)).tree i = some (Tree.node q k)) :
    i = Thr.main ∧ q.kind = .inr .fork ∧ exposed x = Tree.node q k := by
  have hi : i = Thr.main := by simpa [St.threads_init] using St.mem_threads.mpr ⟨_, node⟩
  rw [hi, St.tree_init_main (exposed_support x)] at node
  obtain ⟨_, hk, _⟩ := exposed_shape x
  have he := Option.some.inj node
  exact ⟨hi, Tree.node_kind_eq (he.symm.trans hk), he⟩

private theorem first_step (st : Step D (entry exposed x a) (marked x a) B c J) :
    Waiting c.1 x ∧ J = marked x a := by
  unfold entry at st
  cases st with
  | base node _ _ _ _ => cases (initial_node node).2.1
  | control act _ =>
    cases act with
    | base node _ _ _ => cases (initial_node node).2.1
    | fork node _ _ _ =>
      obtain ⟨rfl, _, hk⟩ := initial_node node
      exact ⟨forked_waiting hk _, rfl⟩
    | join node _ | detach node _ | acquire node _ | release node _ | destroy node _ =>
      cases (initial_node node).2.1
    | newlock node _ _ _ => cases (initial_node node).2.1

private theorem waiting_kind {σ : StR} (w : Waiting σ x) {q : (S).Act} {k : (S).R q → C}
    (node : σ.tree i = some (Tree.node q k)) : q.kind = .inl (.inl SEOpD16.write) := by
  obtain ⟨_, _, eq⟩ := w _ _ node
  exact Tree.node_kind_eq eq

private theorem pending_no_step (w : Waiting c.1 x) (st : Step (X := Val A) D c (marked x a) B c' J) :
    False := by
  cases st with
  | base node act _ _ _ =>
    obtain ⟨n, f, eq⟩ := w _ _ node
    have e := Sum.inl.inj (Tree.node_kind_eq eq)
    cases e
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    cases act.2 with
    | write hl _ =>
      obtain ⟨_, _, tip⟩ := hl
      simp [marked, push, Log.tip] at tip
  | control act _ =>
    cases act with
    | base _ act _ _ => obtain ⟨_, ho, hb, _⟩ := act; cases ho; exact hb.elim
    | fork node _ _ _ | newlock node _ _ _ => cases waiting_kind w node
    | join node _ | detach node _ | acquire node _ | release node _ | destroy node _ =>
      cases waiting_kind w node

theorem delayed_no_early_read : NoEarlyRead (exposed (A := A)) := by
  intro x a _ c J run i k node
  cases run with
  | refl => cases (initial_node node).2.1
  | step st tail =>
    obtain ⟨w, rfl⟩ := first_step st
    cases tail with
    | refl => cases waiting_kind w node
    | step next _ => exact pending_no_step w next

/-- Choose the parent as first writer. The child retains the marker clock
and is at its ordinary write, before any join. -/
theorem delayed_race (x : A) {a : ℕ} (ha : 0 < a) :
    AfterInit x (fun _ c K => StaleChild x c K ∧ Fault c K) {x} (entry exposed x a) (marked x a) := by
  obtain ⟨κ, hk, _⟩ := exposed_shape x
  let T := St.init (exposed x)
  let V := RA.View.zero.set x a
  let U := RAV.Views.init V
  obtain ⟨j, hj⟩ := Finset.exists_notMem (insert x (supp (𝔸 := A) T ∪ supp U))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hj
  let U' := U.setView (.inl j) V
  let σ := forked x j κ
  have step : Step {x} (entry exposed x a) (marked x a) {j} (σ, U') (marked x a) := by
    refine .control (.fork (i := Thr.main) (κ := κ) ?_ hj.2.1 hj.2.2 (by simp [FMap.supp_empty])) ?_
    · exact (St.tree_init_main (exposed_support x)).trans (congrArg some hk)
    · simpa using hj.1
  obtain ⟨f, g, hp, hc⟩ := forked_nodes hk j
  have hw : (marked x a x).writes ((U'.view Thr.main).ts x) (a + 1) :=
    ((alloc_times (J := fun _ => .empty) (U := .zero) (x := x) rfl).mpr ⟨ha, Nat.lt_succ_self a⟩).2
  let K := push (marked x a) V x (a + 1) (.data (.num 0))
  let Z := U'.setView Thr.main (V.set x (a + 1))
  have first : FirstWrite x (σ, U') (marked x a) (σ.setTree Thr.main (f .unit), Z) K :=
    .write (W := V) hp (by simp [marked, push, Log.tip, V]) hw
  have stale : (Z.view (.inl j)).ts x < (K x).na := by
    unfold Z
    rw [RAV.Views.view_setView_of_ne _ (by intro e; cases e)]
    simp [U', RAV.Views.view_setView_self, V, K, push]
  have node : (σ.setTree Thr.main (f .unit)).tree (.inl j) = some (writeNode x 1 g) :=
    (St.tree_setTree_of_ne (by intro e; cases e) _).trans hc
  refine .step step (.write first ⟨⟨j, V.set x (a + 1), g, by simp [K, Log.tip, push], node, stale⟩, ?_⟩)
  exact .base (l := Language.region) (k := Sum.inl SEOpD16.write) (i := .inl j) node (.inr stale)

theorem delayed_fault : SplitMay (delayed (A := A)) Faults := by
  let x := Classical.arbitrary A
  refine ⟨x, 1, Nat.zero_lt_one, ?_⟩
  have go {D : Finset A} {c : StR × RAV.Views A} {J : Archive A}
      (h : AfterInit x (fun _ f K => StaleChild x f K ∧ Fault f K) D c J) : AfterInit x Faults D c J := by
    induction h with
    | step st _ ih => exact .step st ih
    | write hw fault => exact .write hw ⟨_, _, .refl, fault.2⟩
  exact go (delayed_race x Nat.zero_lt_one)

end
end SSA.RAF.Program.Proofs
