module

public import Silmaril.SSA.KrishnaswamiB387.RA.PoolAdequacy.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]

variable (R : Over M Mem) {c : St 𝔸 S X × Views 𝔸} {m : Mem}

variable {R} {σ : St 𝔸 S X} {P : Set W} {Q : Set (X × W)}

theorem Over.PoolTripleF.proof_poolTriple (ht : R.PoolTripleF σ P Q) : R.PoolTriple σ P Q := by
  intro h hh V m hc
  obtain ⟨p, ⟨q, hq⟩, rfl, hcur⟩ := hc
  obtain ⟨hnf, hex⟩ := ht V p q m hh hcur (join_comm hq)
  refine ⟨hnf, fun g hj B x m' he => ?_⟩
  obtain rfl : R.erase q = g := R.erase_frame (join_comm hq) hj
  obtain ⟨B₁, x₁, p', m₁, heq, hd, hav, hj₁, hm⟩ := hex B x m' he
  refine ⟨B₁, x₁, R.erase p', R.erase m₁, ?_, hd.mono_right (R.supp_erase q), hav,
    R.erase_join hj₁, hm⟩
  have := congrArg R.eraseRun heq
  rwa [Over.eraseRun_mk, Over.eraseRun_mk] at this

section Closed

variable {Fml : Type} [Nominal 𝔸 Fml] [Nonempty Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

theorem proof_safeRet_poolTripleF {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.Triple (run (St.init (Tree.forget c))) P Q) :
    R.PoolTripleF (St.init (Tree.forget c)) P Q := by
  intro V p g m hh hcur hj
  obtain ⟨D, hD, hsafe⟩ := hs _ hh
  refine ⟨safeRet_not_rfaults hsafe hD (R.curAt_of_cur ⟨g, join_comm hj⟩ hcur),
    fun B x m' hex => ?_⟩
  obtain ⟨B₁, x₁, p', m₁, heq, hex₁, hd, hj₁⟩ :=
    safeRet_exits_frame hsafe hj hcur hex (supp g ∪ sQ)
  obtain ⟨h₁, hjh, hm⟩ := ht.exits hQ hh (R.erase_join hj) (hex₁.exits R)
    (hd.mono_right (Finset.union_subset_union_left (R.supp_erase g)))
  obtain rfl : R.erase p' = h₁ := join_cancel (R.erase_join hj₁) hjh
  exact ⟨B₁, x₁, p', m₁, heq, hd.mono_right Finset.subset_union_left,
    ⟨sQ, hQ, hd.mono_right Finset.subset_union_right⟩, hj₁, hm⟩

end Closed

end RAV

end SSA
