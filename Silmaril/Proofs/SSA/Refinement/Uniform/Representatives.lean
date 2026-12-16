module

public import Silmaril.SSA.Refinement.Uniform.Model.Defs
public import Silmaril.Proofs.SSA.Refinement.Uniform.Write

/-!
# Representatives of a private allocation

Adapts the Silmaril `PoolTraces.Uniformity` allocation proof to a local machine.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

theorem renameTicket (π : FinPerm ℤ) (k : ℤ) (v : Credit) :
    π • ticket k v = ticket (π k) (π • v) :=
  Subtype.ext (Prod.ext (FMap.smul_single π k (Excl.mk v)) rfl)

theorem equivSem (π : FinPerm ℤ) (k : Formula) (p : Share) (h : p ∈ sem k) :
    π • p ∈ sem (π • k) := by
  rcases k with _ | k
  · exact h.elim
  obtain ⟨v, rfl⟩ := h
  exact ⟨_, Prod.ext (renameTicket π k v) (NomSepAlg.smul_emp π)⟩

theorem precise (k : Formula) : Precise sem k := by
  rcases k with _ | k
  · exact fun _ _ _ h => h.elim
  rintro _ _ _ ⟨v, rfl⟩ ⟨u, rfl⟩ ⟨_, hj⟩ ⟨_, hh⟩
  have hv := extendsMap (join_comm hj).1.1 (FMap.val_single_self k (Excl.mk v))
  have hu := extendsMap (join_comm hh).1.1 (FMap.val_single_self k (Excl.mk u))
  have he := Excl.mk.inj (Option.some.inj (hv.symm.trans hu))
  rw [he]

variable {a : Unit ⊕ ℤ} {w w' : World} {k : ℤ} {B : Finset ℤ} {i : ℕ} {v : Rank ⊕ ℤ}

theorem keySupp {u : Credit} : k ∈ supp (𝔸 := ℤ) (ticket k u) := by
  rw [supp_world]
  exact FMap.dom_subset_supp _ (Finset.mem_singleton_self k)

theorem prevSupp {r : ℤ} : r ∈ supp (𝔸 := ℤ) (ticket k (i, .inr r)) := by
  have h : Supports (↑(supp (𝔸 := ℤ) (ticket k (i, .inr r))) : Set ℤ) r := by
    intro π hp
    have he := supp_supports (𝔸 := ℤ) (ticket k (i, .inr r)) π hp
    rw [renameTicket, hp k keySupp] at he
    have hf := congrArg (fun w : World => w.val.1.val k) he
    simp only [ticket, FMap.val_single_self] at hf
    exact Sum.inr.inj (congrArg (fun x => x.val.2) (Option.some.inj hf))
  exact supp_subset h (by rw [supp_name]; exact Finset.mem_singleton_self _)

theorem suppRank {r : Rank} : supp (𝔸 := ℤ) (ticket k (i, .inl r)) ⊆ {k} := by
  apply supp_subset
  intro π hp
  rw [renameTicket, hp k (Finset.mem_singleton_self k)]
  rfl

theorem permitFix (hv : allowed a v) (π : FinPerm ℤ) (h : π • a = a) :
    π • v = v := by
  cases v with
  | inl _ => rfl
  | inr r =>
    have he : π • a = a := h
    rw [show a = .inr r from hv] at he
    exact congrArg Sum.inr (Sum.inr.inj he)

theorem suppTicket (hv : allowed a v) :
    supp (𝔸 := ℤ) (ticket k (i, v)) ⊆ insert k (supp a) := by
  apply supp_subset
  intro π hp
  rw [renameTicket, hp k (Finset.mem_insert_self _ _)]
  exact congrArg (fun u => ticket k (i, u))
    (permitFix hv π (supp_supports _ π (fun b hb => hp b (Finset.mem_insert_of_mem hb))))

theorem repr (hm : Res.mk B (k, w') ∈ outcomes a w) (hB : B ⊆ supp (𝔸 := ℤ) (k, w')) :
    B = {k} ∧ ∃ i v, allowed a v ∧ Writes w k i v w' := by
  obtain ⟨j, l, u, z, hu, hl, hw, ⟨hj, hJ⟩, he⟩ := hm
  obtain ⟨π, hp, hfix⟩ := Res.mk_eq_mk.1 he.symm
  dsimp only at hp hfix
  obtain ⟨hk, hz⟩ := Prod.mk.inj hp
  have hlk : π l = k := hk
  have hsl : l ∈ supp (𝔸 := ℤ) (l, z) := by simp [supp_prod, supp_name]
  have heB : B = {k} := by
    apply Finset.Subset.antisymm
    · intro r hr
      have hr' := hB hr
      rw [←hp] at hr'
      have hrr := supp_smul_subset hr'
      have h1 := (hfix _ hrr).2.2 (by simpa using hr)
      exact Finset.mem_singleton.2 (by simpa [hlk] using congrArg π (Finset.mem_singleton.1 h1))
    · rw [Finset.singleton_subset_iff, ←hlk]
      exact (hfix l hsl).2.1 (Finset.mem_singleton_self _)
  refine ⟨heB, j, u, hu, hj, ?_⟩
  have fix (r : ℤ) (hr : r ∈ supp z) (hne : r ≠ l) : π r = r :=
    (hfix r (by rw [supp_prod]; exact Finset.mem_union_right _ hr)).1
      (fun hh => hne (Finset.mem_singleton.1 hh))
  have fw : π • w = w := supp_supports _ π (fun r hr => fix r
    (by rw [w1 _ _ _ hJ, advance_supp]; exact Finset.mem_union_right _ hr) (fun e => hw (e ▸ hr)))
  have fu : π • u = u := by
    cases u with
    | inl _ => rfl
    | inr b =>
      have hd : b ∈ supp a := by
        have hs : Supports (↑(supp (𝔸 := ℤ) a) : Set ℤ) b := by
          intro ρ hρ
          exact Sum.inr.inj (permitFix hu ρ (supp_supports _ ρ hρ))
        exact supp_subset hs (by simp [supp_name])
      exact congrArg Sum.inr (fix b
        (by rw [w1 _ _ _ hJ]; exact Finset.mem_union_left _ prevSupp) (fun e => hl (e ▸ hd)))
  have hj' := NomSepAlg.join_smul π hJ
  rw [advance_smul, fw, hz, renameTicket, hlk, show π • (j, u) = (j, u) from congrArg (Prod.mk j) fu] at hj'
  exact hj'

theorem plain_step (a : Unit ⊕ ℤ) (w : World) :
    baseMachine.step ⟨true, a⟩ w =
      if w.val.2.1.n = 0 then none else some (outcomes a w) := rfl

theorem alloc_step (a : Unit ⊕ ℤ) (w : World) :
    machine.step (alloc a) w = baseMachine.step ⟨true, a⟩ w :=
  Machine.only_step_of (M := baseMachine.withGhost (Ref.TyDen model.base))
    (𝒜 := Machine.TStepD16 ℤ plain (Ref.TyDen model.base) World) (a := alloc a) trivial w

theorem act (wr : Writes w k i v w') (hv : allowed a v)
    (ha : k ∉ supp (𝔸 := ℤ) a) (hw : k ∉ supp (𝔸 := ℤ) w) :
    machine.ActStep (alloc a) w {k} k w' := by
  have e := wr.1
  have op : machine.step (alloc a) w = some (outcomes a w) := by
    rw [alloc_step, plain_step, e, ite_eq_right_iff.mpr (fun h => (Nat.succ_ne_zero i h).elim)]
  refine ⟨_, op, ⟨i, k, v, w', hv, ha, hw, wr, rfl⟩, ?_, Finset.disjoint_singleton_left.2 hw⟩
  change {k} ⊆ supp (𝔸 := ℤ) (k, w')
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

theorem actInv (h : machine.ActStep (alloc a) w B k w') :
    B = {k} ∧ ∃ i v, allowed a v ∧ Writes w k i v w' := by
  obtain ⟨O, he, hm, hB, _⟩ := h
  rw [alloc_step, plain_step] at he
  split at he
  · cases he
  · cases he
    exact repr hm hB

end Proofs

end SSA.Refinement.Uniform
