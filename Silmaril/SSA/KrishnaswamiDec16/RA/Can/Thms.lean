module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed4.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Can

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Can.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The step of a safe thread, with what it does to the parts

`Thread/PoolClosed.lean` has `can_fork`, …, `can_destroy`: a thread that is safe with its part, in a
pool that fits, takes the step of its node.  Those statements give the pool after the step, and
not how the new parts are made of the old.  The RA model needs that: the view of a thread is
current for its part, and it has to be current for the new part.  The lemmas here are the same,
with the products of the step: nothing in them is about the RA model.

* `can_fork_parts`: the part is the part of the child and the part of the parent; the parent gets
  the handle.
* `can_join_parts`, `can_acquire_parts`, `can_destroy_parts`: the new part is a part of the old one
  and what the child left, or what the lock kept.
* `can_detach_parts`: the new part is a part of the old one.
* `can_newlock_parts`, `can_release_parts`: the part of the lock and the new part are parts of the
  old one.
* `can_base_parts`: an action of the model: the frame of the step is the product `e` of the other
  parts, and the action does not fault from the part of the thread alone.
* `FitsAt.sub_thr`: the part of a thread is a part of the whole.
* `sub_thr_of_others`, `sub_lock_of_others`, `sub_ent_of_others`: the part of another thread, of
  a lock, and of a thread of the table are parts of the product of the other parts.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

section Sub

variable {σ : Cfg 𝔸 S W Fml X} {g z e : Part 𝔸 W Fml} {t : 𝔸}

/-- The part of a thread of a pool that fits is a part of the whole. -/
theorem FitsAt.sub_thr (hF : FitsAt sem σ g z) {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : σ.pool.val t = some (c, p)) : Sub p.1 z.1 := by
  obtain ⟨E, -, hpE⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some h))
  rw [Cfg.part_thr_of h] at hpE
  exact (Sub.of_join_left hpE).fst

/-- The part of another thread is a part of the product of the other parts. -/
theorem sub_thr_of_others (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) {t' : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : σ.pool.val t' = some (c, p))
    (hne : t' ≠ t) : Sub p.1 e.1 :=
  proof_sub_thr_of_others he h hne

/-- The part that a lock keeps is a part of the product of the other parts. -/
theorem sub_lock_of_others (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) {ℓ : 𝔸}
    {en : Fml × LockE (Part 𝔸 W Fml)} (h : σ.lk.val ℓ = some en) : Sub en.2.part.1 e.1 :=
  proof_sub_lock_of_others he h

/-- The part that a thread of the table left is a part of the product of the other parts. -/
theorem sub_ent_of_others (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) {a : 𝔸}
    {en : Fml × ThrE (Part 𝔸 W Fml)} (h : σ.th.val a = some en) : Sub en.2.part.1 e.1 :=
  proof_sub_ent_of_others he h

end Sub

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}

/-- An action of the model: the action does not fault from the part of the thread alone, and
each step of the machine from the whole is a step of the thread, whose frame is the product `e`
of the other parts. -/
theorem can_base_parts {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p) :
    M.step ⟨k, v⟩ p.1 ≠ none ∧
      ∃ e : Part 𝔸 W Fml, BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ Join p e z ∧
        ∀ (B : Finset 𝔸) (b : S.Ret k) (w' : W), M.ActStep ⟨k, v⟩ z.1 B b w' → Disjoint B D →
          ∃ h' : W, Join h' e.1 w' ∧
            Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
            FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) :=
  proof_can_base_parts hF ht hs

/-- `fork[P, Q]`: the part is the part of the child and a part of the parent, which gets the
handle. -/
theorem can_fork_parts {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp pp' : Part 𝔸 W Fml, Join pc pp p ∧ Join pp (hdl W a Qf) pp' ∧
      Step M sem σ g t {a} {a}
        ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Qf, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Qf) :=
  proof_can_fork_parts hF ht hs hap hao hath haz

/-- `join a`: the new part is a part of the old one and what the child left. -/
theorem can_join_parts {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .join, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p₀ p' : Part 𝔸 W Fml, Join p₀ (hdl W a Qa) p ∧ Join p₀ pq p' ∧
      Step M sem σ g t ∅ (supp pq)
        ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_can_join_parts hF ht hs hth

/-- `detach a`: the new part is a part of the old one. -/
theorem can_detach_parts {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qa : Fml} {e : ThrE (Part 𝔸 W Fml)} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .detach, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, e)) :
    ∃ p' : Part 𝔸 W Fml, Join p' (hdl W a Qa) p ∧ Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_can_detach_parts hF ht hs hth

/-- `newlock[R]`: the part of the lock and a part `p₀` are the old part; the new part is `p₀` with
the cell. -/
theorem can_newlock_parts {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p₀ p' : Part 𝔸 W Fml, Join r p₀ p ∧ Join p₀ (cell W ℓ (LCell.full false R)) p' ∧
      Step M sem σ g t {ℓ} {ℓ}
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') :=
  proof_can_newlock_parts hF ht hs hl

/-- `acquire ℓ`: a part `p₀` of the old part, with the cell held, and what the lock kept. -/
theorem can_acquire_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ (cl : LCell Fml) (p₀ p₁ p' : Part 𝔸 W Fml), Join p₀ (cell W ℓ cl) p ∧
      Join p₀ (cell W ℓ (cl.setHeld true)) p₁ ∧ Join p₁ r p' ∧
      Step M sem σ g t ∅ (supp r)
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') :=
  proof_can_acquire_parts hF ht hs hl

/-- `release ℓ`: a part `p₀` of the old part is the part of the lock and a part `p₁`; the new part
is `p₁` with the cell not held. -/
theorem can_release_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .release, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .held)) :
    ∃ (cl : LCell Fml) (r p₀ p₁ p' : Part 𝔸 W Fml), Join p₀ (cell W ℓ cl) p ∧ Join r p₁ p₀ ∧
      Join p₁ (cell W ℓ (cl.setHeld false)) p' ∧
      Step M sem σ g t ∅ ∅
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') :=
  proof_can_release_parts hF ht hs hl

/-- `destroy ℓ`: the new part is a part of the old one and what the lock kept. -/
theorem can_destroy_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p₀ p' : Part 𝔸 W Fml, Join p₀ (cell W ℓ (LCell.full false R)) p ∧ Join p₀ r p' ∧
      Step M sem σ g t ∅ (supp r)
        ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') :=
  proof_can_destroy_parts hF ht hs hl

end Pool

end SSA
