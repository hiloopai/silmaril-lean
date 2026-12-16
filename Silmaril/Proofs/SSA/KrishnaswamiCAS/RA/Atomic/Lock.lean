module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Lock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Lock.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem proof_lockCont_funSupports (s : Set 𝔸) : FunSupports s (lockCont 𝔸 Fml) := by
  intro π _ x
  by_cases hx : x = Val.num 0
  · subst hx
    show π • lockCont 𝔸 Fml (Val.num 0) = lockCont 𝔸 Fml (Val.num 0)
    rw [lockCont_zero]
    exact Tree.smul_ret π _
  · have hx' : π • x ≠ Val.num 0 := fun h => hx (by
      have := congrArg (fun v => π⁻¹ • v) h
      simpa using this)
    rw [lockCont_ne hx, lockCont_ne hx']
    exact Tree.smul_ret π _

theorem proof_lockBody_funSupports (k : 𝔸) :
    FunSupports (↑({k} : Finset 𝔸) : Set 𝔸) (lockBody Fml k) := by
  have hk : supp (𝔸 := 𝔸) ((k, Val.num 1) : 𝔸 × Val 𝔸) ⊆ {k} := by
    rw [supp_prod, supp_name, Val.supp_num, Finset.union_empty]
  have h := Tree.supports_bind (s := (↑({k} : Finset 𝔸) : Set 𝔸))
    (t := (↑({k} : Finset 𝔸) : Set 𝔸)) (c := opA Fml (.inr .xchg) (k, Val.num 1))
    (d := lockCont 𝔸 Fml) (supports_opA hk) (proof_lockCont_funSupports _)
  intro π hπ x
  exact h π fun a ha => hπ a (ha.elim id id)

namespace LockFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

theorem proof_mono (L : LockFam semR app Q J) (hmono : semR.Mono) : J.Mono := fun V V' h => by
  rw [← L.free V, ← L.free V']
  exact hmono _ V V' h

theorem proof_unlock (L : LockFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    ATriple semR app s (vstar (atTok Fml q k Q) J) (unlockAt Fml k) fun x =>
      vstar (atTok Fml q k Q) fun V =>
        {p | (x = Val.num 1 ∧ p = emp) ∨ (x = Val.num 0 ∧ p ∈ J V)} := by
  refine ATriple.xchg hmono (L.proof_mono hmono) (fun x V V' h p hp => ?_) (fun x V p hp => ?_) hk
    (by rw [Val.supp_num]; exact Finset.empty_subset s)
  · rcases hp with hp | ⟨hx, hp⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hx, L.proof_mono hmono V V' h hp⟩
  · obtain ⟨j, pq, hj, hjJ, hpq⟩ := hp
    have hfree : ∀ {r}, r ∈ J V → r ∈ semR (app Q (Val.num 0)) V := fun h => by
      rw [L.free V]
      exact h
    by_cases h0 : x = Val.num 0
    · subst h0
      exact ⟨pq, j, join_comm hj, hpq, Or.inr ⟨rfl, hjJ⟩⟩
    · by_cases h1 : x = Val.num 1
      · subst h1
        rw [L.held V] at hpq
        obtain rfl : pq = emp := hpq
        exact ⟨j, emp, hj, hfree hjJ, Or.inl ⟨rfl, rfl⟩⟩
      · rw [L.other x h0 h1 V] at hpq
        exact hpq.elim

theorem proof_lock (L : LockFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    ATriple semR app s (atTok Fml q k Q) (lockAt Fml k) fun _ => vstar (atTok Fml q k Q) J := by
  -- what one exchange leaves beside the token
  let R : Val 𝔸 → VAssn 𝔸 Fam Fml := fun x => if x = Val.num 0 then J else vpure 𝔸 Fam Fml True
  have hR : ∀ x, (R x).Mono := fun x => by
    by_cases hx : x = Val.num 0
    · have : R x = J := ite_eq_left_of_eq_true _ _ (eq_true hx)
      rw [this]
      exact L.proof_mono hmono
    · have : R x = vpure 𝔸 Fam Fml True := ite_eq_right_of_eq_false _ _ (eq_false hx)
      rw [this]
      exact vpure_mono True
  have hbody : ∀ x : PUnit.{1}, ATriple semR app (s ∪ supp x) (atTok Fml q k Q) (lockBody Fml k x)
      (Sum.elim (fun _ => vstar (atTok Fml q k Q) J) fun _ => atTok Fml q k Q) := by
    intro x
    have hk' : k ∈ s ∪ supp (𝔸 := 𝔸) x := Finset.mem_union_left _ hk
    refine ATriple.bind (M := fun y => vstar (atTok Fml q k Q) (R y))
      (proof_lockCont_funSupports _) ?_ ?_
    · refine (ATriple.xchg (P := vpure 𝔸 Fam Fml True) (R := R) hmono (vpure_mono True) hR
        (fun y V p hp => ?_) hk' (by rw [Val.supp_num]; exact Finset.empty_subset _)).conseq
        subset_rfl (fun V p hp => vstar_emp hp) fun _ _ => subset_rfl
      obtain ⟨e, pq, hj, ⟨-, rfl⟩, hpq⟩ := hp
      have hheld : (emp : APart 𝔸 Fam Fml) ∈ semR (app Q (Val.num 1)) V := by
        rw [L.held V]
        rfl
      by_cases h0 : y = Val.num 0
      · subst h0
        rw [L.free V] at hpq
        exact ⟨emp, pq, hj, hheld, hpq⟩
      · by_cases h1 : y = Val.num 1
        · subst h1
          rw [L.held V] at hpq
          obtain rfl : pq = emp := hpq
          refine ⟨emp, emp, hj, hheld, ?_⟩
          show emp ∈ (if Val.num 1 = Val.num 0 then J else vpure 𝔸 Fam Fml True) V
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
          exact ⟨trivial, rfl⟩
        · rw [L.other y h0 h1 V] at hpq
          exact hpq.elim
    · intro y
      by_cases hy : y = Val.num 0
      · subst hy
        rw [lockCont_zero]
        exact (ATriple.ret_of_supports (B := Sum.elim (fun _ => vstar (atTok Fml q k Q) J)
          fun _ => atTok Fml q k Q) (x := Sum.inl PUnit.unit)
          fun π _ => Tree.smul_ret π _).conseq subset_rfl (fun V p hp => hp) fun _ _ => subset_rfl
      · rw [lockCont_ne hy]
        refine (ATriple.ret_of_supports (B := Sum.elim (fun _ => vstar (atTok Fml q k Q) J)
          fun _ => atTok Fml q k Q) (x := Sum.inr PUnit.unit)
          fun π _ => Tree.smul_ret π _).conseq subset_rfl (fun V p hp => ?_) fun _ _ => subset_rfl
        obtain ⟨a, e, hj, ha, he⟩ := hp
        have he' : e ∈ vpure 𝔸 Fam Fml True V := by
          have : R y = vpure 𝔸 Fam Fml True := ite_eq_right_of_eq_false _ _ (eq_false hy)
          rw [← this]
          exact he
        obtain ⟨-, rfl⟩ := he'
        obtain rfl := join_func hj (join_emp a)
        exact ha
  have hsup : FunSupports (↑s : Set 𝔸) (lockBody Fml k) := fun π hπ x =>
    proof_lockBody_funSupports k π (fun a ha => hπ a (by
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha
      exact ha ▸ Finset.mem_coe.2 hk)) x
  exact (ATriple.dagger hsup hbody PUnit.unit).conseq
    (Finset.union_subset subset_rfl (supp_subset fun _ _ => rfl)) (fun _ => subset_rfl)
    fun _ _ => subset_rfl

theorem proof_destroy (L : LockFam semR app Q J) (hmono : semR.Mono) {k : 𝔸} (hk : k ∈ s) :
    ATriple semR app s (atTok Fml 1 k Q) (opA Fml (.inr .unshare) k) fun x =>
      vstar (ptsTo Fam Fml k x) fun V =>
        {p | (x = Val.num 0 ∧ p ∈ J V) ∨ (x = Val.num 1 ∧ p = emp)} := by
  refine (ATriple.unshare hmono hk).conseq subset_rfl (fun _ => subset_rfl) fun x V p hp => ?_
  obtain ⟨a, pq, hj, ha, hpq⟩ := hp
  refine ⟨a, pq, hj, ha, ?_⟩
  by_cases h0 : x = Val.num 0
  · subst h0
    rw [L.free V] at hpq
    exact Or.inl ⟨rfl, hpq⟩
  · by_cases h1 : x = Val.num 1
    · subst h1
      rw [L.held V] at hpq
      exact Or.inr ⟨rfl, hpq⟩
    · rw [L.other x h0 h1 V] at hpq
      exact hpq.elim

end LockFam

end Atomic

end RAV

end SSA
