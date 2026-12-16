module

public import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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

theorem Over.proof_poolTripleTotal_of_tripleTotal
    (hK : ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
      ¬ RPoolFaults R.MR (σ, Views.init V) m)
    (ht : M.withSched.TripleTotal (run σ) P Q) : R.PoolTripleTotal σ P Q :=
  ⟨Over.poolTriple_of_triple hK ht.1, fun h hh V m hc => by
    obtain ⟨g, hj⟩ := hc.sub_erase
    obtain ⟨hd, hb⟩ := ht.2 h hh g _ (join_comm hj)
    exact ⟨fun h' => hd (h'.diverges R), fun h' => hb (h'.blocked R)⟩⟩

theorem Over.PoolTriple.proof_triple (ht : R.PoolTriple σ P Q) : M.withSched.Triple (run σ) P Q := by
  intro h hh g w hj
  have hc : R.CurAt (R.vlift w) h (R.lift w) :=
    R.curAt_of_whole (R.cur_lift w) (by rw [R.erase_lift]; exact Sub.of_join_left hj)
  obtain ⟨hnf, hex⟩ := ht h hh _ _ hc
  have hsc : ¬ M.withSched.Faults (run σ) w := fun hf => hnf (rpoolFaults_of_poolFaults R
    (c := (σ, Views.init (R.vlift w)))
    (by rw [R.erase_lift]; exact (faults_run_iff R.sc_equivariant).1 hf))
  refine ⟨hsc, fun B x w' he => ?_⟩
  obtain ⟨B₁, x₁, w₁, hp, heq⟩ := poolExits_of_exits R.sc_equivariant he
  obtain ⟨B₂, x₂, m₂, hr, heq'⟩ := rpoolExits_of_poolExits R (c := (σ, Views.init (R.vlift w)))
    hnf (by rw [R.erase_lift]; exact hp)
  obtain ⟨B₃, x₃, h', w₃, e3, h3⟩ := hex g (by rw [R.erase_lift]; exact hj) B₂ x₂ m₂ hr
  exact ⟨B₃, x₃, h', w₃, heq.trans (heq'.trans e3), h3⟩

section Holes

variable {Fml : Type} [Nominal 𝔸 Fml] {H : ActSig.{0}} [∀ k, Nominal 𝔸 (H.Arg k)]
  [∀ k, Nominal 𝔸 (H.Ret k)]

variable [Nonempty Fml] {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {s : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

theorem HoledRev.proof_outR_erase {X : Type} [Nominal 𝔸 X]
    {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {h : W} {V : RA.View 𝔸} {m : Mem} (hr : Fill.HasRev M sem ty s r)
    (hΦ : HoledRev M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml)) (hs : s ⊆ D)
    (hh : supp h ⊆ D) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget (Φ r)), Views.init V) m ∧
      (outR R.MR (St.init (Tree.forget (Φ r)), Views.init V) m).map
          (fun O => Option.map R.eraseRun '' O) =
        M.withSched.out (run (St.init (Tree.forget (Φ r)))) (R.erase m) := by
  have hsafe : SafeRetRev M sem D (Φ r) ((h, emp) : Part 𝔸 W Fml) :=
    (hΦ.safe hr hs).conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  exact ⟨safeRet_not_rfaults hsafe hh hc, safeRet_outR_erase hsafe hh hc⟩

theorem Over.proof_ctxEq_iff : R.CtxEq sem ty s r r' ↔ Fill.CtxEqRev M sem ty s r r' := by
  constructor
  · rintro ⟨hr, hr', h⟩
    refine ⟨hr, hr', fun X _ Φ Q D h₀ g w hΦ hs hh hg hj => ?_⟩
    have hc : R.CurAt (R.vlift w) h₀ (R.lift w) :=
      R.curAt_of_whole (R.cur_lift w) (by rw [R.erase_lift]; exact Sub.of_join_left hj)
    have e := h X Φ Q D h₀ g (R.vlift w) (R.lift w) hΦ hs hh hg
      (by rw [R.erase_lift]; exact hj) hc
    rw [(HoledRev.proof_outR_erase hr hΦ hs hh hc).2, (HoledRev.proof_outR_erase hr' hΦ hs hh hc).2,
      R.erase_lift] at e
    exact e
  · rintro ⟨hr, hr', h⟩
    refine ⟨hr, hr', fun X _ Φ Q D h₀ g V m hΦ hs hh hg hj hc => ?_⟩
    rw [(HoledRev.proof_outR_erase hr hΦ hs hh hc).2, (HoledRev.proof_outR_erase hr' hΦ hs hh hc).2]
    exact h X Φ Q D h₀ g _ hΦ hs hh hg hj

end Holes

end RAV

end SSA
