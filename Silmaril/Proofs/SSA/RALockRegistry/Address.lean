module

public import Silmaril.SSA.RALockRegistry.Address.Defs

/-! A fresh guarded location need not be the lock name or its view key.
Neel Krishnaswami, Threads §§2–4 and Parallel §9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry.Proofs

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ x : A}
  {v : Val A} {m : Memory A} {D B : Finset A}

private theorem smul_address (π : FinPerm A) (n : ℕ) (x : A) :
    π • guardAddress n x = guardAddress n (π x) := by
  unfold guardAddress
  erw [Tree.smul_node_mk (S := thrSigF A (Std.Fml A) (RAModelBridge.Sig A))]
  simp only [Tree.smul_ret]
  rfl

private theorem support_address (n : ℕ) (hx : x ∈ D) :
    Supports (↑D : Set A) (guardAddress n x) := fun π hπ => by
  rw [smul_address, hπ x hx]

private theorem support_alloc (n : ℕ) (hv : supp v ⊆ D) :
    Supports (↑D : Set A) (allocateGuard v n) := by
  intro π hπ
  have he : π • v = v := smul_eq_of_fixes_supp (fun a ha => hπ a (hv ha))
  unfold allocateGuard
  erw [Tree.smul_node_mk (S := thrSigF A (Std.Fml A) (RAModelBridge.Sig A))]
  change Tree.node (R := (thrSigF A (Std.Fml A) (RAModelBridge.Sig A)).R) ⟨.inl (.inl .alloc), π • v⟩
    (fun a => π • guardAddress n (π⁻¹ a)) = _
  rw [he]
  congr 1
  funext a
  change A at a
  rw [smul_address, FinPerm.apply_inv_self]

omit [Infinite A] in
theorem guarded_mono (n : ℕ) (D : Finset A) : Monotone (guarded n D) := by
  rintro _ _ h _ ⟨hx, he, l, hl, hm, ht⟩
  exact ⟨hx, h he, l, hl, h hm, ht⟩

/-- This is a safe standard client from the empty part, for every
payload supported by the initial knowledge. -/
theorem allocateGuard_safe (n : ℕ) (hv : supp v ⊆ D) :
    (Std.model A).Mt.SafeD (Std.thr A).sem (guarded n D) (fun _ => ∅) D (allocateGuard v n) emp := by
  refine Machine.safeD_base (support_alloc n hv) ?_
  intro g w hj
  have he := join_func hj (join_comm (join_emp g))
  subst w
  refine ⟨?_, ?_⟩
  · erw [Std.mt_step .alloc v g]
    erw [Std.step_alloc v g]
    exact Option.some_ne_none _
  rintro B x w' ⟨O, ho, hm, hsub, hdg⟩ hd
  change A at x
  erw [Std.mt_step .alloc v g] at ho
  obtain ⟨rfl, hx, -, rfl⟩ := Std.alloc_mem ho hm hsub (hd.mono_right hv) hdg
  let E := D ∪ supp g ∪ supp (x, g.set x v)
  let R : Std.Fml A := ⟨.ptAny x, n⟩
  have hxE : x ∈ E := Finset.mem_union_right _ (hsub (Finset.mem_singleton_self _))
  refine ⟨_, join_comm (Heap.join_single (fun h => hx (Heap.dom_subset_supp g h)) v), ?_⟩
  have hR : (Heap.single x v, emp) ∈ (Std.thr A).sem R := ⟨v, rfl⟩
  refine Machine.safeD_newlock (support_address n hxE) (Std.thr_precise R) hR (join_emp _) ?_
  intro l hl p hp
  have hy : x ∈ insert l E := Finset.mem_insert_of_mem hxE
  have ha : Supports (↑(insert l E) : Set A) (Tree.ret x : (Std.thr A).Tr A) := by
    intro π hπ
    rw [Tree.smul_ret]
    exact congrArg Tree.ret (hπ _ hy)
  have incl : insert x D ⊆ E :=
    Finset.insert_subset hxE (Finset.subset_union_left.trans Finset.subset_union_left)
  exact Machine.safeD_ret (Q := guarded n D) ha
    ⟨Finset.disjoint_singleton_left.mp hd, hy, l, fun h => hl (incl h),
      Finset.mem_insert_self _ _, join_func hp (join_comm (join_emp _))⟩

omit [Infinite A] in
/-- The nominal post needs no fresh name as a parameter. -/
theorem guardToken_support (n : ℕ) (D : Finset A) :
    Supports (↑D : Set A) (guardToken n D) := by
  refine supports_set fun π hπ z hz => ?_
  obtain ⟨hx, l, hl, hp⟩ := hz
  have out (a : A) (ha : a ∉ D) : π a ∉ D := fun hm =>
    ha ((π.toPerm.injective (hπ (π a) hm)) ▸ hm)
  rw [Finset.mem_insert, not_or] at hl
  refine ⟨out _ hx, π l, ?_, ?_⟩
  · change π l ∉ insert (π z.1) D
    rw [Finset.mem_insert, not_or]
    exact ⟨fun eq => hl.1 (π.toPerm.injective eq), out _ hl.2⟩
  · change π • z.2 = _
    rw [hp, smul_cell]
    rfl

/-- The framed contract of Threads §4.2(b) for a dynamically named
family. Its local post contains a token and its pool post projects the heap. -/
theorem allocateGuard_correct (n : ℕ) (hw : m.WF) (hd : insert root (supp m.heap) ⊆ D)
    (hv : supp v ⊆ D) :
    Correct root (startKnown (allocateGuard v n) m D) m.heap (Machine.plus (guardToken n D)) := by
  refine supported_correct hw (join_comm (join_emp _)) (fun _ he => (Finset.notMem_empty _ he).elim)
    hd (allocateGuard_safe n hv) (guardToken_support n D) ?_
  rintro E z ⟨hx, -, l, hl, -, hp⟩
  exact ⟨hx, l, hl, hp⟩

/-- Every fresh address (at clock zero) and distinct fresh lock ID
give a real RA exit. Publication copies the view after allocation. -/
theorem allocateGuard_exit (n : ℕ) (hw : m.WF) (hd : insert root (supp m.heap) ⊆ D)
    (hv : supp v ⊆ D) (hx : x ∉ D) (hz : m.clock.ts x = 0) (hl : ℓ ∉ insert x D) :
    ∃ d, Exits root (startKnown (allocateGuard v n) m D) {x, ℓ} x d ∧
      d.pool.lk.val ℓ = some .free ∧ d.known = insert ℓ (insert x D) ∧
      d.mem = (m.alloc root x v).publish root (.inr ℓ) := by
  let c := startKnown (allocateGuard v n) m D
  have hs := allocateGuard_safe n hv
  have hc : Certified root c := (closed_safe hw (join_comm (join_emp m.heap))
    (fun _ he => (Finset.notMem_empty _ he).elim) hd hs).1
  have fresh {a : A} {s : Config A A} (h : Certified root s) (ha : a ∉ s.known) :
      a ∉ supp s.pool ∧ a ∉ supp s.mem.heap := by
    obtain ⟨-, _, _, _, hr, -, hsub, -, hm⟩ := h
    exact ⟨fun e => ha (hsub (supp_subset hr.corr.supports e)), fun e => ha (hm e)⟩
  have hnew := fresh hc hx
  let κ := fun x : A => Tree.forget (guardAddress n x)
  have hhead : c.pool.tree Thr.main = some (Tree.node ⟨.inl (.inl .alloc), v⟩ κ) :=
    (St.tree_init_main ⟨D, Tree.forget_supports hs.supports⟩).trans
      (congrArg some (Tree.forget_node (𝔸 := A) (Fml := Std.Fml A)
        (S := RAModelBridge.Sig A) (.inl (.inl .alloc)) v (guardAddress (A := A) n)))
  let d : Config A A := ⟨c.pool.setTree Thr.main (κ x), m.alloc root x v, insert x D⟩
  have ha : Step root c {x} d :=
    ⟨.base hhead (.alloc hnew.2 (fun he => hx (hv he)) hz) (Finset.disjoint_singleton_left.mpr hnew.1),
      Finset.disjoint_singleton_left.mpr hx, (Finset.union_singleton _ _).symm⟩
  have hnew' := fresh (step_certified hc ha) hl
  have hs' := Tree.forget_supports (support_address n (Finset.mem_singleton_self x))
  have hmain : d.pool.main.1 = κ x := Tree.fs_val hs'
  have ht : d.pool.tree Thr.main = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ (fun _ => Tree.ret x)) := by
    rw [St.tree_main, hmain]
    unfold κ guardAddress
    erw [Tree.forget_node]
    simp only [Tree.forget_ret]
    rfl
  let e : Config A A := ⟨(d.pool.setTree Thr.main (Tree.ret x)).setLock ℓ .free,
    d.mem.publish root (.inr ℓ), insert ℓ (insert x D)⟩
  have hb : Step root d {ℓ} e :=
    ⟨.newlock ht hnew'.1 hnew'.2, Finset.disjoint_singleton_left.mpr hl, (Finset.union_singleton _ _).symm⟩
  have he : Run root c {x, ℓ} e := by
    simpa only [Finset.union_empty, Finset.singleton_union] using (Machine.Chain.step ha (.step hb (.refl e)))
  refine ⟨e, ⟨he, ?_, fun _ _ h => nomatch h⟩, FMap.val_insert_self _ _ _, rfl, rfl⟩
  refine Tree.fs_val (s := {x}) fun π hπ => ?_
  rw [Tree.smul_ret]
  exact congrArg Tree.ret (hπ x (Finset.mem_singleton_self _))

omit [Infinite A] in
/-- For the pinned one-cell invariant the footprint includes the data
address even when the lock's view is represented by a different key. -/
theorem cell_footprint (l y : A) :
    footprint (RA.cellInv (𝕍 := Val A) y) l = {l, y} := by
  ext a
  change (a = l ∨ ∃ σ : A → Option (Val A), (∀ b, σ b ≠ none ↔ b = y) ∧ σ a ≠ none) ↔ a = l ∨ a = y
  apply or_congr_right
  constructor
  · rintro ⟨σ, hσ, ha⟩
    exact (hσ a).mp ha
  · intro he
    let p := Heap.single y (.num 0)
    have hm (b : A) : p.val b ≠ none ↔ b = y := by
      rw [← p.hdom, Heap.single_dom, Finset.mem_singleton]
    exact ⟨p.val, hm, (hm _).mpr he⟩

/-- A reply naming the key or a guarded location of a free entry
cannot match a privately bound reply even up to renaming. The view
key need not coincide with the lock ID or the address returned. -/
theorem private_reply_ne {Srt L : Type} {El : Srt → Type} [∀ s, Nominal A (El s)] [DecidableEq L]
    {g : RALockTranslation.Registry A L El} {i : L} {F : Finset L}
    {c : Tree (raLockSig A (Val A) El).R A}
    {P : Set (RA.WStore A (Val A) × Free L)} {Q : Set (A × (RA.WStore A (Val A) × Free L))}
    (hQ : ∀ z ∈ Q, z.2 ∈ Machine.LockInv g.locks) (tr : (Machine.lockMachine g.locks).Triple c P Q)
    {p f w : RA.WStore A (Val A) × Free L} (hp : p ∈ P) (hj : Join p f w)
    {y : A} {u : RA.WStore A (Val A)} {C : Finset A}
    (he : (Machine.lockMachine g.locks).Exits c w C y (u, Free.some F)) (hi : i ∈ F)
    (hy : y ∈ footprint (g.inv i) (g.key i)) (hx : x ∈ B) :
    Res.mk C y ≠ Res.mk B x := by
  have hm := exit_public hQ tr hp hj he hi hy
  rw [Res.supp_mk] at hm
  have hC : y ∉ C := (Finset.mem_sdiff.mp hm).2
  have hy' : y ∈ supp (𝔸 := A) (Res.mk C y) := by
    rw [Res.supp_mk, Nom.supp_name]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, hC⟩
  intro h
  rw [h, Res.supp_mk, Nom.supp_name, Finset.mem_sdiff, Finset.mem_singleton] at hy'
  exact hy'.2 (hy'.1.symm ▸ hx)

end SSA.RALockRegistry.Proofs
