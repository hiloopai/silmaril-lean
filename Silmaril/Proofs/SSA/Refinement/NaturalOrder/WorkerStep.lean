module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Workers

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

theorem read_step {f : Val A → Code A} {x : Val A} {tok : Tok A (Std.Fml A)}
    (hs : Step M sem σ g i B N τ) (ht : σ.pool.val i = some (read l f, Heap.single l x, tok)) :
    τ = σ.setThr i (f x) (Heap.single l x, tok) := by
  obtain ⟨e, z, b, w, h, _, hj, ⟨_, st, hm, hb, _⟩, h', _, rfl⟩ := hs.base_inv ht
  have he := Heap.join_val hj.1 (Std.single_val_self l x)
  obtain ⟨_, rfl, rfl⟩ := Std.read_memD16 he ((Std.mt_stepD16 ..).symm.trans st) hm hb
  have eq := join_cancel h' hj.1
  subst h
  rfl

theorem write_step {r : Code A} {x y : Val A} {tok : Tok A (Std.Fml A)}
    (hs : Step M sem σ g i B N τ) (ht : σ.pool.val i = some (write l y r, Heap.single l x, tok)) :
    τ = σ.setThr i r (Heap.single l y, tok) := by
  obtain ⟨e, z, _, _, h, _, hj, ⟨_, st, hm, hb, _⟩, h', _, rfl⟩ := hs.base_inv ht
  have he := Heap.mem_dom_of_eq_some (Heap.join_val hj.1 (Std.single_val_self l x))
  obtain ⟨_, rfl⟩ := Std.write_memD16 he ((Std.mt_stepD16 ..).symm.trans st) hm hb
  have eq := join_cancel h' (Heap.join_set hj.1
    (Finset.disjoint_left.mp hj.1.1 (Std.mem_dom_single l x)) y)
  change h = (Heap.single l x).set l y at eq
  rw [Std.set_single] at eq
  subst h
  rfl

private theorem acquire_step (hs : Step M sem σ g i B N τ) (hl : Lock σ l a k)
    (ht : σ.pool.val i = some (increment l a, share a (occupied l))) :
    k.2 = none ∧ τ = (σ.withTbl (σ.toTbl.lkIns a (occupied l, .held))).setThr i
      (readInc l a) (owned l a k.1) := by
  obtain ⟨r, p, T, _, _, h, rfl⟩ := hs.acquire_inv ht
  cases h with
  | acquire _ cl _ _ hj hlock hflip hg =>
    rw [hl] at hlock
    cases ho : k.2 with
    | some _ => rw [ho] at hlock; cases (Prod.mk.inj (Option.some.inj hlock)).2
    | none =>
      rw [ho] at hlock
      obtain ⟨ef, er⟩ := Prod.mk.inj (Option.some.inj hlock)
      have er' := LockE.free.inj er
      subst r
      have ep := join_func hflip (flip_share hj (.inr rfl))
      rw [ep] at hg
      have eq := join_func hg (join_comm (combine (Heap.single l (.num k.1)) (heldShare a (occupied l)).2))
      exact ⟨rfl, by rw [← ef, eq]⟩

private theorem release_step (hs : Step M sem σ g i B N τ) (hl : Lock σ l a k)
    (ht : σ.pool.val i = some (deposit a, owned l a (k.1+1))) :
    τ = (σ.withTbl (σ.toTbl.lkIns a (occupied l, .free (part l (.num (k.1+1)))))).setThr i
      (stop A) (share a (occupied l)) := by
  obtain ⟨r, p, T, _, _, h, rfl⟩ := hs.release_inv ht
  cases h with
  | release _ cl _ held hj hlock hm hf hg =>
    have eq := (Prod.mk.inj (Option.some.inj (hlock.symm.trans hl))).1
    rw [eq] at hm
    obtain ⟨rest, h₁, h₂⟩ := join_assoc hf (flip_share (b := false) hj (.inl held))
    have ep := join_func h₁ hg
    subst rest
    have hj' := combine (Heap.single l (.num (k.1+1))) (share a (occupied l)).2
    have er := Std.precise (occupied l) _ _ _ hm (show part l (.num (k.1+1)) ∈ sem (occupied l) from ⟨_, rfl⟩)
      ⟨_, join_comm h₂⟩ ⟨_, join_comm hj'⟩
    subst r
    have ep := join_cancel (join_comm h₂) (join_comm hj')
    rw [eq, ep]
    rfl

/-- Only a release increases the count. A transition preserves every
other worker's view and does not disturb another owner. -/
theorem Worker.step {f : ℕ} (w : Worker σ l a i k u f) (hl : Lock σ l a k) (hs : Step M sem σ g i B N τ) :
    ∃ d k' f', f = f'+1 ∧ k'.1 = k.1+d ∧ Lock τ l a k' ∧ Worker τ l a i k' (u+d) f' ∧
      (τ.out = σ.out ∧ τ.rest = σ.rest ∧ ∀ b, b ≠ a → τ.lk.val b = σ.lk.val b) ∧
      (∀ j, j ≠ i → View σ τ j ∧ (k.2 = some j → k' = k)) := by
  cases w with
  | waiting run ht =>
    obtain ⟨ho, rfl⟩ := acquire_step hs hl ht
    refine ⟨0, (k.1, some i), 4, rfl, rfl, FMap.val_insert_self .., .reading run rfl (FMap.val_insert_self ..),
      ⟨rfl, rfl, fun _ hn => FMap.val_insert_of_ne _ hn _⟩, ?_⟩
    exact fun _ hn => ⟨⟨FMap.val_insert_of_ne _ hn _, rfl, rfl⟩, by simp [ho]⟩
  | reading run ho ht =>
    rw [read_step hs ht]
    exact ⟨0, k, 3, rfl, rfl, hl, .writing run ho (FMap.val_insert_self ..),
      ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ hn => ⟨⟨FMap.val_insert_of_ne _ hn _, rfl, rfl⟩, fun _ => rfl⟩⟩
  | writing run ho ht =>
    rw [write_step hs ht]
    exact ⟨0, k, 2, rfl, rfl, hl, .leaving run ho (FMap.val_insert_self ..),
      ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ hn => ⟨⟨FMap.val_insert_of_ne _ hn _, rfl, rfl⟩, fun _ => rfl⟩⟩
  | leaving run ho ht =>
    rw [release_step hs hl ht]
    refine ⟨1, (k.1+1, none), 1, rfl, rfl, FMap.val_insert_self .., .stopping run (FMap.val_insert_self ..),
      ⟨rfl, rfl, fun _ hn => FMap.val_insert_of_ne _ hn _⟩, ?_⟩
    exact fun _ hn => ⟨⟨FMap.val_insert_of_ne _ hn _, rfl, rfl⟩,
      fun eq => (hn (Option.some.inj (eq.symm.trans ho))).elim⟩
  | stopping run ht =>
    obtain ⟨_, _, _, rfl⟩ := hs.stop_inv ht run.1 run.2
    exact ⟨0, k, 0, rfl, rfl, hl, .stopped (FMap.val_insert_self ..) (FMap.val_erase_self ..) (FMap.val_erase_self ..),
      ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ hn => ⟨⟨FMap.val_erase_of_ne _ hn, FMap.val_erase_of_ne _ hn, FMap.val_insert_of_ne _ hn _⟩,
        fun _ => rfl⟩⟩
  | stopped _ ht _ => exact (FMap.not_mem_dom_iff.mpr ht hs.mem_pool).elim

end SSA.Refinement.NaturalOrder.N8.Proofs
