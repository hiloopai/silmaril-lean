module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Counter.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Counter.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem proof_smul_incrBody (π : FinPerm 𝔸) (l : 𝔸) (x : Val 𝔸) :
    π • incrBody Fml l x = incrBody Fml (π l) (π • x) := by
  have e : π • opA Fml (.inr .cas) (l, x, vsucc x) =
      opA Fml (.inr .cas) (π l, π • x, vsucc (π • x)) := by
    rw [← smul_vsucc]
    exact smul_opA π _ _
  exact (smul_bind_of π (d' := incrCont Fml (π • x)) (smul_incrCont π x)).trans
    (congrArg (fun t => Tree.bind t (incrCont Fml (π • x))) e)

omit [Infinite 𝔸] in
theorem proof_incrBody_funSupports {l : 𝔸} {D : Finset 𝔸} (hl : l ∈ D) :
    FunSupports (↑D : Set 𝔸) (incrBody Fml l) := fun π hπ x => by
  rw [proof_smul_incrBody, hπ l hl]

omit [Infinite 𝔸] in
theorem proof_smul_incr (π : FinPerm 𝔸) (l : 𝔸) : π • incr Fml l = incr Fml (π l) :=
  Tree.smul_dagger π (c' := incrBody Fml (π l)) (fun x => proof_smul_incrBody π l x) (Val.num 0)

omit [Infinite 𝔸] in
theorem proof_supports_incr {l : 𝔸} {D : Finset 𝔸} (hl : l ∈ D) :
    Supports (↑D : Set 𝔸) (incr Fml l) := fun π hπ => by
  rw [proof_smul_incr, hπ l hl]

namespace CounterFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

theorem proof_incr (C : CounterFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {l : 𝔸} (hl : l ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q l Q) J) (incr Fml l) fun x V =>
      {p | (∃ n : ℕ, x = Val.num n) ∧ p ∈ atTok Fml q l Q V} := by
  have hbody : ∀ x : Val 𝔸, Protocols.ATriple semR app (s ∪ supp x)
      (fun V => {p | (∃ n : ℕ, x = Val.num n) ∧ p ∈ vstar (atTok Fml q l Q) J V})
      (incrBody Fml l x)
      (Sum.elim (fun y V => {p | (∃ n : ℕ, y = Val.num n) ∧ p ∈ atTok Fml q l Q V})
        fun y V => {p | (∃ n : ℕ, y = Val.num n) ∧ p ∈ vstar (atTok Fml q l Q) J V}) := by
    intro x
    refine Protocols.ATriple.of_pure fun hx => ?_
    obtain ⟨n, rfl⟩ := hx
    have hl' : l ∈ s ∪ supp (𝔸 := 𝔸) (Val.num n : Val 𝔸) := Finset.mem_union_left _ hl
    refine Protocols.ATriple.bind (M := fun b => vstar (atTok Fml q l Q) fun V =>
        {p | (∃ y, b = Sum.inl y ∧ y ≠ Val.num n ∧ (∃ m : ℕ, y = Val.num m) ∧ p ∈ J V) ∨
          (b = Sum.inr PUnit.unit ∧ p ∈ vpure 𝔸 Fam Fml True V)})
      (fun π _ b => smul_incrCont π (Val.num n) b) ?_ ?_
    · exact Protocols.ATriple.cas (P := J) (R := vpure 𝔸 Fam Fml True)
        (φ := fun y => ∃ m : ℕ, y = Val.num m) hmono C.mono (vpure_mono True)
        (fun V p hp => vstar_emp (C.step n V hp)) C.nat hl'
        (by rw [Val.supp_num]; exact Finset.empty_subset _)
        (by
          show supp (𝔸 := 𝔸) (Val.num (n + 1) : Val 𝔸) ⊆ _
          rw [Val.supp_num]
          exact Finset.empty_subset _)
    · intro b
      cases b with
      | inl y =>
        refine (Protocols.ATriple.ret_of_supports
          (B := Sum.elim (fun y V => {p | (∃ n : ℕ, y = Val.num n) ∧ p ∈ atTok Fml q l Q V})
            fun y V => {p | (∃ n : ℕ, y = Val.num n) ∧ p ∈ vstar (atTok Fml q l Q) J V})
          (x := Sum.inr y) ?_).conseq subset_rfl (fun V p hp => ?_) fun _ _ => subset_rfl
        · intro π hπ
          have h1 : π • (Sum.inl y : Val 𝔸 ⊕ PUnit.{1}) = Sum.inl y :=
            smul_eq_of_fixes_supp fun a ha =>
              hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))
          have h2 : π • y = y := Sum.inl.inj h1
          rw [Tree.smul_ret]
          show Tree.ret (Sum.inr (π • y)) = _
          rw [h2]
        · obtain ⟨a, e, hj, ha, he⟩ := hp
          rcases he with ⟨y', h, -, hy, he⟩ | ⟨h, -⟩
          · obtain rfl := Sum.inl.inj h
            exact ⟨hy, a, e, hj, ha, he⟩
          · cases h
      | inr u =>
        refine (Protocols.ATriple.ret_of_supports
          (B := Sum.elim (fun y V => {p | (∃ n : ℕ, y = Val.num n) ∧ p ∈ atTok Fml q l Q V})
            fun y V => {p | (∃ n : ℕ, y = Val.num n) ∧ p ∈ vstar (atTok Fml q l Q) J V})
          (x := Sum.inl (Val.num n)) fun π _ => Tree.smul_ret π _).conseq subset_rfl
          (fun V p hp => ?_) fun _ _ => subset_rfl
        obtain ⟨a, e, hj, ha, he⟩ := hp
        rcases he with ⟨_, h, -⟩ | ⟨-, he⟩
        · cases h
        · exact ⟨⟨n, rfl⟩, vstar_pure_right ⟨a, e, hj, ha, he⟩⟩
  exact (Protocols.ATriple.dagger (proof_incrBody_funSupports hl) hbody (Val.num 0)).conseq
    (Finset.union_subset subset_rfl (by rw [Val.supp_num]; exact Finset.empty_subset s))
    (fun V p hp => ⟨⟨0, rfl⟩, hp⟩) fun _ _ => subset_rfl

end CounterFam

namespace CounterFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

theorem proof_counterUse_triple (C : CounterFam semR app Q J) (hmono : semR.Mono)
    (hprec : ∀ u, RPrecise semR (app Q u)) :
    Protocols.ATriple semR app s (vstar (semR (app Q (Val.num 0))) (vstar J J)) (counterUse Fml)
      fun x _ => {_p | ∃ n : ℕ, x = Val.num n} := by
  refine Protocols.ATriple.bind (M := fun l => vstar (atTok Fml 1 l Q) (vstar J J)) ?_
    ((Protocols.ATriple.allocAt hmono hprec (by rw [Val.supp_num]; exact Finset.empty_subset s)).frame
      (vstar_mono C.mono C.mono)) fun l => ?_
  · intro π _ l
    show π • Tree.bind (Atomic.incr Fml l) (fun _ => Atomic.incr Fml l) =
      Tree.bind (Atomic.incr Fml (π l)) fun _ => Atomic.incr Fml (π l)
    rw [smul_seq, proof_smul_incr]
  · have hl : (l : 𝔸) ∈ s ∪ supp (𝔸 := 𝔸) (l : 𝔸) := Finset.mem_union_right _ (by
      rw [supp_name]
      exact Finset.mem_singleton_self _)
    refine Protocols.ATriple.seq (M := fun _ => vstar (atTok Fml 1 l Q) J) (proof_supports_incr hl) ?_ fun _ => ?_
    · have h1 := (C.proof_incr hmono (q := 1) hl).frame (F := J) C.mono
      refine h1.conseq subset_rfl (fun V p hp => vstar_assoc' hp) fun x V p hp => ?_
      obtain ⟨a, j, hj, ⟨-, ha⟩, hjJ⟩ := hp
      exact ⟨a, j, hj, ha, hjJ⟩
    · exact (C.proof_incr hmono (Finset.mem_union_left _ hl)).conseq subset_rfl
        (fun _ => subset_rfl) fun x V p hp => hp.1

end CounterFam

end Atomic

end RAV

end SSA
