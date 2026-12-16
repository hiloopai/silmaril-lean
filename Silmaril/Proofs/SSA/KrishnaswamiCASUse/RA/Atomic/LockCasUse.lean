module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.LockCasUse.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/LockCasUse.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem proof_smul_casTail (π : FinPerm 𝔸) (k c : 𝔸) :
    π • casTail Fml k c = casTail Fml (π k) (π c) := by
  have e1 : π • opA Fml (.inl SEOpD16.read) c = opA Fml (.inl SEOpD16.read) (π c) := smul_opA π _ _
  have e : π • Tree.bind (opA Fml (.inl SEOpD16.read) c) (useEnd Fml k) =
      Tree.bind (opA Fml (.inl SEOpD16.read) (π c)) (useEnd Fml (π k)) :=
    (smul_bind_of π (d' := useEnd Fml (π k)) (smul_useEnd π k)).trans
      (congrArg (fun t => Tree.bind t (useEnd Fml (π k))) e1)
  unfold casTail
  rw [smul_seq, smul_lockAtCas, e]

omit [Infinite 𝔸] in
theorem proof_smul_casLock (π : FinPerm 𝔸) (c : 𝔸) : π • casLock Fml c = casLock Fml (π c) := by
  have e : π • newlockAt Fml = newlockAt (𝔸 := 𝔸) Fml := smul_opA π _ _
  exact (smul_bind_of π (d' := fun k => casTail Fml k (π c)) fun k => proof_smul_casTail π k c).trans
    (congrArg (fun t => Tree.bind t fun k => casTail Fml k (π c)) e)

namespace FlipSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}
  (S : FlipSem semR app)

include S

theorem proof_casTail_triple {q : ℚ} {k c : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k (S.fam c)) (casTail Fml k c)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} := by
  have hcs : supp (𝔸 := 𝔸) c ⊆ s := by
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 hc
  have hR : Supports (↑s : Set 𝔸) (Tree.bind (opA Fml (.inl SEOpD16.read) c) (useEnd Fml k)) :=
    (Tree.supports_bind (s := (↑s : Set 𝔸)) (t := (↑s : Set 𝔸))
      (c := opA Fml (.inl SEOpD16.read) c) (d := useEnd Fml k) (supports_opA hcs)
      (useEnd_funSupports hk)).mono (Set.union_subset subset_rfl subset_rfl)
  refine Protocols.ATriple.seq hR ((S.lock c).lockCas S.mono hk) fun _ => ?_
  refine Protocols.ATriple.bind (useEnd_funSupports (Finset.mem_union_left _ hk))
    (bitAt_read (atTok_mono _ _ _) (Finset.mem_union_left _ hc)) fun x =>
      Protocols.ATriple.of_pure fun hx => ?_
  exact (S.useEnd_triple (c := c) hx
    (Finset.mem_union_left _ (Finset.mem_union_left _ hk))).conseq subset_rfl
    (fun _ _ ⟨f, j, hj, hf, hjp⟩ => ⟨f, j, hj, hf, x, hx, hjp⟩) fun _ _ => subset_rfl

theorem proof_casLock_triple {c : 𝔸} (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (casLock Fml c)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} := by
  refine Protocols.ATriple.bind ?_ ((S.lock c).newlock_protocol S.mono (S.fam_precise c)) fun k => ?_
  · intro π hπ k
    show π • casTail Fml k c = casTail Fml (π k) c
    rw [proof_smul_casTail, hπ c hc]
  · have e : supp (𝔸 := 𝔸) k = {(k : 𝔸)} := supp_name (k : 𝔸)
    have hk : (k : 𝔸) ∈ s ∪ supp (𝔸 := 𝔸) k := Finset.mem_union_right _ (by
      rw [e]
      exact Finset.mem_singleton_self _)
    exact S.proof_casTail_triple hk (Finset.mem_union_left _ hc)

theorem proof_lockCasUse_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (lockCasUse Fml)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} := by
  refine Protocols.ATriple.bind (M := fun c => bitAt Fam Fml c) ?_
    ((Protocols.ATriple.alloc (by rw [Val.supp_num]; exact Finset.empty_subset s)).conseq subset_rfl
      (fun _ => subset_rfl) fun c V p hp => ⟨Val.num 0, Or.inl rfl, hp⟩) fun c => ?_
  · intro π _ c
    exact proof_smul_casLock π c
  · have hc : (c : 𝔸) ∈ supp (𝔸 := 𝔸) (c : 𝔸) := by
      rw [supp_name]
      exact Finset.mem_singleton_self _
    exact S.proof_casLock_triple (Finset.mem_union_right _ hc)

end FlipSem

end Atomic

end RAV

end SSA
