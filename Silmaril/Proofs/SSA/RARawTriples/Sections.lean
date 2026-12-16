module

public import Silmaril.SSA.RARawTriples.Defs
import Silmaril.Proofs.SSA.RARawTriples.Locks
import Silmaril.Proofs.SSA.RARawTriples.Initial

/-! Applying the named rule to Neel Krishnaswami's critical sections. -/

public section

namespace Silmaril.Proofs.SSA.RARawTriples

open _root_.SSA Nom RA Machine SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A V Sorts X : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {El : Sorts → Type} [∀ i, Nominal A (El i)] {K : Finset A}

theorem static_memOp (a : (raSig A V).Act) : Acts (staticFamilies K) (memOp El a) :=
  Acts.op trivial

theorem static_withLock {s : Sorts} (f : Fam A (El s) (WStore A V)) (l τ : A)
    {body : Tree (raLockSig A V El).R X} (hf : supp f ⊆ K)
    (hb : Acts (staticFamilies K) body) : Acts (staticFamilies K) (withLock f l τ body) := by
  refine Acts.bind (Acts.op hf) fun _ => Acts.bind (static_memOp _) fun _ => Acts.bind hb fun x =>
    Acts.bind (static_memOp _) fun n => Acts.bind (Acts.op hf) fun _ => Acts.ret _ _

theorem supports_withLock [Nominal A X] {s : Sorts} (f : Fam A (El s) (WStore A V)) (l τ : A)
    {body : Tree (raLockSig A V El).R X} {d : Finset A} (hb : Supports (↑d : Set A) body) :
    Supports (↑(insert l (insert τ (supp f ∪ d))) : Set A) (withLock f l τ body) := by
  intro π hπ
  have hl := hπ l (by simp)
  have ht := hπ τ (by simp)
  have hf : π • f = f := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
  have hbody := hb π fun a ha => hπ a (by simp [Finset.mem_coe.mp ha])
  have htake : π • takeOp f = takeOp f := by
    unfold takeOp
    erw [Tree.smul_op (S := raLockSig A V El)]
    change takeOp (π • f) = takeOp f
    rw [hf]
  have hex : π • exhaleOp f = exhaleOp f := by
    unfold exhaleOp
    erw [Tree.smul_op (S := raLockSig A V El)]
    change exhaleOp (π • f) = exhaleOp f
    rw [hf]
  have hj : π • memOp El (⟨.join, (l, τ)⟩ : (raSig A V).Act) = memOp El ⟨.join, (l, τ)⟩ := by
    unfold memOp
    erw [Tree.smul_op (S := raLockSig A V El)]
    change memOp El (⟨.join, (π l, π τ)⟩ : (raSig A V).Act) = _
    rw [hl, ht]
    rfl
  have hfork : π • memOp El (⟨.fork, l⟩ : (raSig A V).Act) = memOp El ⟨.fork, l⟩ := by
    unfold memOp
    erw [Tree.smul_op (S := raLockSig A V El)]
    change memOp El (⟨.fork, π l⟩ : (raSig A V).Act) = _
    rw [hl]
    rfl
  unfold withLock
  simp only [Tree.smul_bind, htake, hj, hbody, hfork, hex, Tree.smul_ret, Prod.smul_mk,
    smul_inv_smul]

private theorem cell_thread (l τ x : A) (v : V) :
    (raLockM A V One).Thread (TAct One (raW A V)) (cellThread l τ x v)
      (scA τ (fun _ => none)) (cellPost v) := by
  have hmem (a : (raSig A V).Act) : Acts (TAct One (raW A V)) (memOp One a) :=
    Acts.op (TAct.base (ActSig.Act.mk (S := ghostSig A (raSig A V) One (WStore A V))
      (.inl a.kind) a.arg) (GAct.loc (GLocal.base a (raW_localAct a))))
  have he : FunSupports (↑(∅ : Finset A) : Set A) (fun _ : A => (none : Option V)) :=
    fun _ _ _ => rfl
  refine ⟨acts_withLock _ _ _ _ _ (Acts.bind (hmem _) fun _ => hmem _), ?_, ?_, ?_⟩
  · have h := raLock_write_read (El := One) (l := l) (τ := τ) (x := x) () () v he rfl
    simpa only [cellThread, cellPost, and_assoc, exists_and_left, exists_eq_left] using h
  · obtain ⟨s, hs⟩ := exists_supports_memOp (El := One) (⟨.write, (l, x, v)⟩ : (raSig A V).Act)
    obtain ⟨t, ht⟩ := exists_supports_memOp (El := One) (⟨.read, (l, x)⟩ : (raSig A V).Act)
    refine ⟨_, supports_withLock (d := s ∪ t) _ _ _ ?_⟩
    rw [Finset.coe_union]
    exact Tree.supports_bind hs fun π hf _ => ht π hf
  · refine ⟨supp v, supports_set fun π hf q ⟨hv, hs⟩ => ⟨?_, ?_⟩⟩
    · change π • q.1.1 = v
      rw [hv, supp_supports v π hf]
    · change SC q.2.val q.1.2 (fun _ => none) at hs
      exact SC.smul π hs

theorem cells_par (l τ υ x : A) (v u : V) :
    (lockMachine (oneLock (cellInv (𝕍 := V) x) l)).Triple
      ((oneSched (cellInv x) l).inter (cellThread l τ x v) (cellThread l υ x u))
      (star (up Unit (star (scA τ (fun _ => none)) (scA υ (fun _ => none))))
        (LockInv (oneLock (cellInv x) l)))
      (starPost (upPost Unit (parPost A (cellPost v) (cellPost u))) (LockInv (oneLock (cellInv x) l))) := by
  let f := viewLock (El := One) (cellInv (𝕍 := V) x) l () ()
  have hc (t : A) (v : V) : Acts (staticFamilies (supp f)) (cellThread l t x v) :=
    static_withLock f l t Finset.Subset.rfl (Acts.bind (static_memOp _) fun _ => static_memOp _)
  exact raLocks_par (El := One) (fun _ => cellInv x) (fun _ => l) (fun _ => ()) (fun _ => ())
    (one_inj _ _) (fun _ => Finset.Subset.rfl) (fun _ _ _ => rfl)
    (cell_thread l τ x v) (cell_thread l υ x u) (hc τ v) (hc υ u)

theorem cells_par_start (l τ υ x : A) (v : Val A) (htu : τ ≠ υ) (hlx : l ≠ x)
    (hd : Disjoint ({τ, υ} : Finset A) {l, x}) :
    ∃ w : WStore A (Val A), (w, Free.some {()}) ∈
      star (up Unit (star (scA τ (fun _ => none)) (scA υ (fun _ => none))))
        (LockInv (oneLock (cellInv x) l)) ∧
      w.val.val x = some (.hist (Hist.empty.add 0 (v, View.zero))) := by
  let seed (D : Finset A) (h : Heap A) : WStore A (Val A) := ⟨initial D h, initial_wf D h⟩
  let a := seed {τ} Heap.empty
  let b := seed {υ} Heap.empty
  let c := seed {l} (Heap.single x v)
  let k := seed ({τ} ∪ {υ}) (Heap.union Heap.empty Heap.empty)
  let w := seed (({τ} ∪ {υ}) ∪ {l}) (Heap.union (Heap.union Heap.empty Heap.empty) (Heap.single x v))
  have hab : Join a b k := initial_join {τ} {υ} Heap.empty Heap.empty (by simp [Heap.empty, htu])
  have hkc : Join k c w := initial_join ({τ} ∪ {υ}) {l} _ _ (by
    simpa [Heap.union, Heap.single, Heap.empty] using hd)
  have hc : c ∈ (oneLock (cellInv x) l).R () := by
    refine ⟨rfl, (Heap.single x v).val, fun y => ?_, initial_sc _ _ (by simp [Heap.single_val, hlx])⟩
    simp [Heap.single_val]
  refine ⟨w, ⟨(k, .none), (c, .some {()}),
    ⟨⟨a, b, initial_sc τ Heap.empty rfl, initial_sc υ Heap.empty rfl, hab⟩, rfl⟩,
    ⟨{()}, c, emp, rfl, BigStar.cons (Finset.notMem_empty _) hc BigStar.nil (join_emp _), join_emp _⟩,
    hkc, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  apply Store.join_val (join_comm (show Join k.val c.val w.val from hkc))
  simp [c, seed, initial, hlx.symm, Heap.single_val]

end Silmaril.Proofs.SSA.RARawTriples
