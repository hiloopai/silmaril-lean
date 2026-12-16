module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.LockCas.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/LockCas.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem proof_casCont_funSupports (s : Set 𝔸) : FunSupports s (casCont 𝔸 Fml) := by
  intro π _ b
  cases b with
  | inl x => exact Tree.smul_ret π _
  | inr u => exact Tree.smul_ret π _

theorem proof_lockCasBody_funSupports (k : 𝔸) :
    FunSupports (↑({k} : Finset 𝔸) : Set 𝔸) (lockCasBody Fml k) := by
  have hk : supp (𝔸 := 𝔸) ((k, Val.num 0, Val.num 1) : 𝔸 × Val 𝔸 × Val 𝔸) ⊆ {k} := by
    rw [supp_prod, supp_prod, supp_name, Val.supp_num, Val.supp_num, Finset.union_empty,
      Finset.union_empty]
  have h := Tree.supports_bind (s := (↑({k} : Finset 𝔸) : Set 𝔸))
    (t := (↑({k} : Finset 𝔸) : Set 𝔸)) (c := opA Fml (.inr .cas) (k, Val.num 0, Val.num 1))
    (d := casCont 𝔸 Fml) (supports_opA hk) (proof_casCont_funSupports _)
  intro π hπ x
  exact h π fun a ha => hπ a (ha.elim id id)

omit [Infinite 𝔸] in
theorem proof_smul_lockAtCas (π : FinPerm 𝔸) (k : 𝔸) : π • lockAtCas Fml k = lockAtCas Fml (π k) := by
  refine Tree.smul_dagger π (c' := lockCasBody Fml (π k)) (fun x => ?_) PUnit.unit
  have e : π • opA Fml (.inr .cas) (k, Val.num 0, Val.num 1) =
      opA Fml (.inr .cas) (π k, Val.num 0, Val.num 1) := smul_opA π _ _
  show π • Tree.bind (opA Fml (.inr .cas) (k, Val.num 0, Val.num 1)) (casCont 𝔸 Fml) =
    Tree.bind (opA Fml (.inr .cas) (π k, Val.num 0, Val.num 1)) (casCont 𝔸 Fml)
  exact (smul_bind_of π (d' := casCont 𝔸 Fml)
    (proof_casCont_funSupports (∅ : Set 𝔸) π fun _ h => h.elim)).trans
    (congrArg (fun t => Tree.bind t (casCont 𝔸 Fml)) e)

namespace LockFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

theorem proof_lockCas (L : LockFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k Q) (lockAtCas Fml k) fun _ =>
      vstar (atTok Fml q k Q) J := by
  have hbody : ∀ x : PUnit.{1}, Protocols.ATriple semR app (s ∪ supp x) (atTok Fml q k Q)
      (lockCasBody Fml k x)
      (Sum.elim (fun _ => vstar (atTok Fml q k Q) J) fun _ => atTok Fml q k Q) := by
    intro x
    have hk' : k ∈ s ∪ supp (𝔸 := 𝔸) x := Finset.mem_union_left _ hk
    refine Protocols.ATriple.bind (M := fun b => vstar (atTok Fml q k Q) fun V =>
        {p | (∃ y, b = Sum.inl y ∧ y ≠ Val.num 0 ∧ True ∧ p ∈ vpure 𝔸 Fam Fml True V) ∨
          (b = Sum.inr PUnit.unit ∧ p ∈ J V)})
      (proof_casCont_funSupports _) ?_ ?_
    · refine (Protocols.ATriple.cas (P := vpure 𝔸 Fam Fml True) (R := J) (φ := fun _ => True) hmono
        (vpure_mono True) (L.mono hmono) (fun V p hp => ?_) (fun _ _ => trivial) hk'
        (by rw [Val.supp_num]; exact Finset.empty_subset _)
        (by rw [Val.supp_num]; exact Finset.empty_subset _)).conseq
        subset_rfl (fun V p hp => vstar_emp hp) fun _ _ => subset_rfl
      obtain ⟨e, pq, hj, ⟨-, rfl⟩, hpq⟩ := hp
      have hheld : (emp : APart 𝔸 Fam Fml) ∈ semR (app Q (Val.num 1)) V := by
        rw [L.held V]
        rfl
      rw [L.free V] at hpq
      exact ⟨emp, pq, hj, hheld, hpq⟩
    · intro b
      cases b with
      | inl y =>
        refine (Protocols.ATriple.ret_of_supports (B := Sum.elim (fun _ => vstar (atTok Fml q k Q) J)
          fun _ => atTok Fml q k Q) (x := Sum.inr PUnit.unit)
          fun π _ => Tree.smul_ret π _).conseq subset_rfl (fun V p hp => ?_) fun _ _ => subset_rfl
        obtain ⟨a, e, hj, ha, he⟩ := hp
        rcases he with ⟨_, -, -, -, -, rfl⟩ | ⟨h, -⟩
        · obtain rfl := join_func hj (join_emp a)
          exact ha
        · cases h
      | inr u =>
        refine (Protocols.ATriple.ret_of_supports (B := Sum.elim (fun _ => vstar (atTok Fml q k Q) J)
          fun _ => atTok Fml q k Q) (x := Sum.inl PUnit.unit)
          fun π _ => Tree.smul_ret π _).conseq subset_rfl (fun V p hp => ?_) fun _ _ => subset_rfl
        obtain ⟨a, e, hj, ha, he⟩ := hp
        rcases he with ⟨_, h, -⟩ | ⟨-, he⟩
        · cases h
        · exact ⟨a, e, hj, ha, he⟩
  have hsup : FunSupports (↑s : Set 𝔸) (lockCasBody Fml k) := fun π hπ x =>
    proof_lockCasBody_funSupports k π (fun a ha => hπ a (by
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha
      exact ha ▸ Finset.mem_coe.2 hk)) x
  exact (Protocols.ATriple.dagger hsup hbody PUnit.unit).conseq
    (Finset.union_subset subset_rfl (supp_subset fun _ _ => rfl)) (fun _ => subset_rfl)
    fun _ _ => subset_rfl

end LockFam

end Atomic

end RAV

end SSA
