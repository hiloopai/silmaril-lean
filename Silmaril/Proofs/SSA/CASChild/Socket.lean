module

public import Silmaril.Proofs.SSA.CASChild.Interference

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! Place the isolated main thread at an arbitrary live slot. Its own
children keep their fresh identifiers. Only the focus can return. -/

variable {i j : Thr A} {H : Finset A} {s : Cfg A Y} {c d : Cfg A X}
  {a : A} {K : Y → Flip.Program A X} {t : Flip.Program A Y} {V : RA.View A}

abbrev slot (i : Thr A) : Thr A → Thr A := Sum.elim Sum.inl (fun _ => i)

def Local (H : Finset A) : Thr A → Prop := Sum.elim (· ∈ H) (fun _ => True)

omit [DecidableEq A] [Infinite A] in
theorem slot_in (i : Thr A) (p : Local H j) : Inside i H (slot i j) := by
  cases j
  · exact .inr ⟨_, p, rfl⟩
  · exact .inl rfl

omit [DecidableEq A] [Infinite A] in
theorem slot_inv (p : Inside i H j) : ∃ k, Local H k ∧ slot i k = j := by
  rcases p with rfl | ⟨a, ha, rfl⟩
  · exact ⟨Thr.main, trivial, rfl⟩
  · exact ⟨.inl a, ha, rfl⟩

def Binds (K : Y → Flip.Program A X) : Prop :=
  ∀ t : Flip.Program A Y, HasSupp t → HasSupp (Tree.bind t K)

omit [Infinite A] in
theorem binds (eqv : ∀ (π : FinPerm A) y, π • K y = K (π • y)) : Binds K := by
  rintro t ⟨D, sup⟩
  refine ⟨D, fun π fix => ?_⟩
  rw [Tree.smul_bind, sup π fix]
  simp only [eqv, smul_inv_smul]

/-- The protected slice of an interleaving. The rest of the pool
is unconstrained. There is no counter or common clock. -/
structure Socket (i : Thr A) (H : Finset A) (K : Y → Flip.Program A X)
    (s : Cfg A Y) (c : Cfg A X) : Prop where
  sep : ∀ a ∈ H, Sum.inl a ≠ i
  covered : ∀ j ∈ s.1.threads, Local H j
  tree : ∀ j, Local H j → c.1.tree (slot i j) = (s.1.tree j).map (Tree.bind · K)
  view : ∀ j, Local H j → c.2.view (slot i j) = s.2.view j
  mode : ∀ a ∈ H, c.1.mode a = s.1.mode a

namespace Socket

omit [Infinite A]
variable (h : Socket i H K s c)
include h

theorem still (e : Still i H d c) : Socket i H K s d :=
  ⟨h.sep, h.covered, fun j p => (e.tree _ (slot_in i p)).trans (h.tree j p),
    fun j p => (e.view _ (slot_in i p)).trans (h.view j p), fun a p => (e.mode a p).trans (h.mode a p)⟩

theorem loc (tr : s.1.tree j = some t) : Local H j := h.covered _ (St.mem_threads.mpr ⟨_, tr⟩)

theorem get (tr : s.1.tree j = some t) : c.1.tree (slot i j) = some (Tree.bind t K) := by
  rw [h.tree j (h.loc tr), tr, Option.map_some]

theorem back {u : Flip.Program A X} (p : Local H j) (tr : c.1.tree (slot i j) = some u) :
    ∃ t, s.1.tree j = some t ∧ Tree.bind t K = u :=
  Option.map_eq_some_iff.mp ((h.tree _ p).symm.trans tr)

theorem inj {k : Thr A} (p : Local H k) (q : Local H j) (e : slot i k = slot i j) : k = j := by
  cases k <;> cases j
  · exact e
  · exact (h.sep _ p e).elim
  · exact (h.sep _ q e.symm).elim
  · rfl

theorem put (hk : Binds K) (hj : j ∈ s.1.threads) (ht : HasSupp t) :
    Socket i H K (s.1.setTree j t, s.2) (c.1.setTree (slot i j) (Tree.bind t K), c.2) where
  sep := h.sep
  covered := by rw [St.threads_setTree]; exact h.covered
  tree k p := by
    by_cases e : k = j
    · subst k
      obtain ⟨_, tr⟩ := St.mem_threads.mp hj
      rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, h.get tr⟩) (hk _ ht),
        St.tree_setTree_self hj ht, Option.map_some]
    · rw [St.tree_setTree_of_ne (mt (h.inj p (h.covered _ hj)) e), St.tree_setTree_of_ne e, h.tree k p]
  view := h.view
  mode a p := by rw [St.mode_setTree, St.mode_setTree, h.mode a p]

theorem see (p : Local H j) (V : RA.View A) :
    Socket i H K (s.1, s.2.setView j V) (c.1, c.2.setView (slot i j) V) where
  sep := h.sep
  covered := h.covered
  tree := h.tree
  view k q := by
    by_cases e : k = j
    · subst k; rw [Views.view_setView_self, Views.view_setView_self]
    · rw [Views.view_setView_of_ne _ (mt (h.inj q p) e), Views.view_setView_of_ne _ e, h.view k q]
  mode := h.mode

theorem add (hk : Binds K) (ha : Sum.inl a ≠ i) (ht : HasSupp t) (V : RA.View A) :
    Socket i (insert a H) K (s.1.addThr a t, s.2.setView (.inl a) V)
      (c.1.addThr a (Tree.bind t K), c.2.setView (.inl a) V) := by
  have old : ∀ k, Local (insert a H) k → k ≠ Sum.inl a → Local H k := by
    rintro (b | _) p ne
    · exact (Finset.mem_insert.mp p).resolve_left fun e => ne (congrArg Sum.inl e)
    · trivial
  have diff : ∀ k, k ≠ Sum.inl a → slot i k ≠ Sum.inl a := by
    rintro (b | _) ne
    · exact ne
    · exact Ne.symm ha
  refine ⟨fun b hb => ?_, ?_, ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.mp hb with rfl | p
    · exact ha
    · exact h.sep b p
  · intro k mem
    rw [St.threads_addThr, Finset.mem_insert] at mem
    rcases mem with rfl | mem
    · exact Finset.mem_insert_self ..
    cases k
    · exact Finset.mem_insert_of_mem (h.covered _ mem)
    · trivial
  · intro k p
    by_cases e : k = .inl a
    · subst k; erw [St.tree_addThr_self _ _ (hk _ ht), St.tree_addThr_self _ _ ht, Option.map_some]
    · rw [St.tree_addThr_of_ne (diff k e), St.tree_addThr_of_ne e, h.tree k (old k p e)]
  · intro k p
    by_cases e : k = .inl a
    · subst k; exact (Views.view_setView_self c.2 (.inl a) V).trans (Views.view_setView_self s.2 (.inl a) V).symm
    · rw [Views.view_setView_of_ne _ (diff k e), Views.view_setView_of_ne _ e, h.view k (old k p e)]
  · intro b p
    by_cases e : b = a
    · subst b; rw [St.mode_addThr_self, St.mode_addThr_self]
    · rw [St.mode_addThr_of_ne e, St.mode_addThr_of_ne e, h.mode b ((Finset.mem_insert.mp p).resolve_left e)]

theorem drop (p : a ∈ H) :
    Socket i H K (s.1.dropThr a, s.2.dropThr a) (c.1.dropThr a, c.2.dropThr a) where
  sep := h.sep
  covered k mem := by
    rw [St.threads_dropThr, Finset.mem_erase] at mem
    exact h.covered k mem.2
  tree k q := by
    by_cases e : k = .inl a
    · subst k; erw [St.tree_dropThr_self, St.tree_dropThr_self, Option.map_none]
    · rw [St.tree_dropThr_of_ne (show slot i k ≠ .inl a from mt (h.inj (j := .inl a) q p) e),
        St.tree_dropThr_of_ne e, h.tree k q]
  view k q := by
    by_cases e : k = .inl a
    · subst k; erw [Views.view_dropThr_self, Views.view_dropThr_self]
    · rw [Views.view_dropThr_of_ne _ (show slot i k ≠ .inl a from mt (h.inj (j := .inl a) q p) e),
        Views.view_dropThr_of_ne _ e, h.view k q]
  mode b q := by
    by_cases e : b = a
    · subst b; rw [St.mode_dropThr_self, St.mode_dropThr_self]
    · rw [St.mode_dropThr_of_ne e, St.mode_dropThr_of_ne e, h.mode b q]

omit h in
theorem initial (tr : c.1.tree i = some (Tree.bind t K)) (ht : HasSupp t) :
    Socket i ∅ K (St.init t, Views.init (c.2.view i)) c where
  sep _ e := (Finset.notMem_empty _ e).elim
  covered _ e := by rw [St.threads_init, Finset.mem_singleton] at e; subst_vars; trivial
  tree j p := by
    cases j
    · exact (Finset.notMem_empty _ p).elim
    · erw [St.tree_init_main ht, Option.map_some]; exact tr
  view j p := by cases j; exact (Finset.notMem_empty _ p).elim; rfl
  mode _ e := (Finset.notMem_empty _ e).elim

end Socket

end
end SSA.CASChild.Proofs
