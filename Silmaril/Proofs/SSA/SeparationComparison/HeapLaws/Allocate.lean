module

public import Silmaril.SSA.SeparationComparison.HeapLaws.Defs
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Writes

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.3, 9.6.
See `NOTICES/KrishnaswamiSSA` for the source attribution and revision. -/

public section
namespace SSA.SeparationComparison.HeapLaws.Proofs
open Nom Machine RA Silmaril.SSA.RARawTriples Silmaril.SSA.RAMovingFrame

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {τ x : A} {h : WStore A (Val A)} {U : View A} {H : Hist A (Val A)}

private noncomputable def publish (τ : A) (b v : Val A) (f : A → X) : Tree (raSig A (Val A)).R X :=
  Tree.node (⟨.alloc, (τ, b)⟩ : (raSig A (Val A)).Act) fun x : A =>
    storeThen τ x v (Tree.ret (f x))

private theorem supports_publish (τ : A) (b v : Val A) (f : A → X)
    (hf : ∀ (π : FinPerm A) x, π • f x = f (π x)) :
    Supports (↑(insert τ (supp (𝔸 := A) b ∪ supp (𝔸 := A) v)) : Set A) (publish τ b v f) := by
  intro π fix
  have ht : π τ = τ := fix τ (Finset.mem_insert_self ..)
  have hb : π • b = b := supp_supports b π fun y e => fix y (by simp [e])
  have hv : π • v = v := supp_supports v π fun y e => fix y (by simp [e])
  unfold publish
  rw [Tree.smul_node]
  change Tree.node (⟨.alloc, (π τ, π • b)⟩ : (raSig A (Val A)).Act)
    (fun x : A => π • storeThen τ (π⁻¹ x) v (Tree.ret (f (π⁻¹ x)))) = _
  rw [ht, hb]
  congr 1
  funext x
  unfold storeThen
  rw [Tree.smul_node]
  change Tree.node (⟨.write, (π τ, π (π⁻¹ x), π • v)⟩ : (raSig A (Val A)).Act)
    (fun _ => π • Tree.ret (f (π⁻¹ x))) = _
  rw [ht, hv, Tree.smul_ret, hf, show π (π⁻¹ x) = x from π.toPerm.apply_symm_apply x]

-- Pick a representative fresh for both programs, including the overwritten payload.
private theorem fresh_publish (key : h.val.val τ = some (.view U)) (b v : Val A) (f : A → X)
    (hf : ∀ (π : FinPerm A) x, π • f x = f (π x)) :
    ∃ x k K t, (raW A (Val A)).Exits (publish τ b v f) h {x} (f x) k ∧
      x ∉ supp h.val ∧ x ∉ supp v ∧ k.val.val x = some (.hist K) ∧ 0 < t ∧ K.msg t ≠ none := by
  let s := insert τ (supp (𝔸 := A) b ∪ supp (𝔸 := A) v)
  obtain ⟨x, no⟩ := Infinite.exists_notMem_finset (s ∪ supp h.val)
  have hs : x ∉ s := fun e => no (Finset.mem_union_left _ e)
  have hw : x ∉ supp h.val := fun e => no (Finset.mem_union_right _ e)
  obtain ⟨ne, nb, nv⟩ : x ≠ τ ∧ x ∉ supp b ∧ x ∉ supp v := by
    simpa only [s, Finset.mem_insert, Finset.mem_union, not_or] using hs
  let H := Hist.empty.add 0 (b, U)
  let w := h.val.put x (some (.hist H))
  have st : (raMachine A (Val A)).Step (publish τ b v f) h.val {x}
      (storeThen τ x v (Tree.ret (f x))) w := by
    refine ⟨⟨.alloc, (τ, b)⟩, _, _, x, rfl, newStep_some key rfl, ⟨x, hw, nb, rfl⟩, ?_,
      ⟨s, supports_publish τ b v f hf, Finset.disjoint_singleton_left.mpr hs⟩,
      Finset.disjoint_singleton_left.mpr hw, rfl⟩
    change {x} ⊆ supp (𝔸 := A) (x, w)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨l, e, step⟩ := st.sub ra_keeps
  have a : l.val.val τ = some (.view U) := by rw [e]; exact (Store.put_val_ne _ _ ne.symm).trans key
  have m : l.val.val x = some (.hist H) := by rw [e]; exact Store.put_val_self ..
  obtain ⟨k, r, _, K, t, hit, lt, msg⟩ := written a m v (f x)
  exact ⟨x, k, K, t, by simpa using Exits.step (M := raW A (Val A)) step r, hw, nv, hit, lt, msg⟩

theorem alloc_free (key : h.val.val τ = some (.view U)) (v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ ((alloc v).bind free)) (Tree.ret Tick.tick) h := by
  have eq : lower τ ((alloc v).bind free) = publish τ v (.num 0) (fun _ => .tick) := by
    simp only [lower, alloc, free, Tree.mapSig_bind, Tree.mapSig_op, Tree.bind_node, Tree.ret_bind]
    rfl
  rw [eq]
  intro ref
  obtain ⟨x, k, K, _, r, fresh, _, hit, _⟩ := fresh_publish key v (.num 0) (fun _ => Tick.tick)
    (fun _ _ => rfl)
  rw [(unchanged ref r).2, Store.val_eq_none fresh] at hit
  cases hit

theorem alloc_write (key : h.val.val τ = some (.view U)) (b v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (allocWrite b v)) (lower τ (alloc v)) h := by
  have eq : lower τ (allocWrite b v) = publish τ b v id := by
    simp only [lower, allocWrite, alloc, write, Tree.mapSig_bind, Tree.mapSig_op, Tree.bind_node,
      Tree.ret_bind, Tree.mapSig_ret]
    rfl
  let a : (raSig A (Val A)).Act := ⟨.alloc, (τ, v)⟩
  have op : lower τ (alloc v) = Tree.op a := Tree.mapSig_op _ _ _
  rw [eq, op]
  intro ref
  have safe : ¬ (raW A (Val A)).Faults (Tree.op a) h := by
    rw [faults_op_iff]
    exact sub_step_ne_none.mpr (alloc_ne_none_iff.mpr ⟨U, key⟩)
  obtain ⟨x, k, K, t, run, nw, nv, hit, lt, msg⟩ := fresh_publish key b v id (fun _ _ => rfl)
  -- The shorter program would have to admit the same *restricted* outcome.
  have matchRun := (ref.resolve_left safe).2.1 _ ⟨{x}, x, k, run, rfl⟩
  obtain ⟨_, st, mem⟩ := exitsTo_op_iff.mp matchRun
  obtain ⟨_, raw, rfl⟩ := sub_step_eq st
  have sub : {x} ⊆ supp (𝔸 := A) (x, k.val) := by
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨_, _, key', new, _, _, _, update⟩ := newStep_mem
    (fun _ _ _ e fix fs => allocF_fix e fix (smul_eq_of_fixes_supp fs))
    raw (mem_subSet.mp mem) sub (Finset.disjoint_singleton_left.mpr nw)
    (Finset.disjoint_singleton_left.mpr nv)
  cases key.symm.trans key'
  cases new
  rw [update, Store.put_val_self] at hit
  cases hit
  simp [Hist.empty, Hist.add_msg, Nat.ne_of_gt lt] at msg

end SSA.SeparationComparison.HeapLaws.Proofs
