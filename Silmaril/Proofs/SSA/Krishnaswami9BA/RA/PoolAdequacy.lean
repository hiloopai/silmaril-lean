module

public import Silmaril.SSA.Krishnaswami9BA.RA.PoolAdequacy.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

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

theorem Over.proof_poolTripleTotal_of_tripleTotal9BA
    (hK : ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
      ¬ RPoolFaults R.MR (σ, Views.init V) m)
    (ht : M.withSched.TripleTotal (run σ) P Q) : R.PoolTripleTotal9BA σ P Q :=
  ⟨Over.poolTriple_of_triple hK ht.1, fun h hh V m hc => by
    obtain ⟨g, hj⟩ := hc.sub_erase
    obtain ⟨hd, hb⟩ := ht.2 h hh g _ (join_comm hj)
    exact ⟨fun h' => hd (h'.diverges R), fun h' => hb (h'.blocked R)⟩⟩

section Closed

variable {Fml : Type} [Nominal 𝔸 Fml] [Nonempty Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

theorem proof_safeRet_poolTripleTotal9BA
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q) :
    R.PoolTripleTotal9BA (St.init (Tree.forget c)) P Q :=
  Over.proof_poolTripleTotal_of_tripleTotal9BA (fun h hh _ _ hc => by
    obtain ⟨D, hD, hsafe⟩ := hs h hh
    exact safeRet_not_rfaults hsafe hD hc) ht

end Closed

section Views

variable (R)

variable {R} {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}

theorem Over.PoolTripleV.proof_poolTripleF {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hP : ∀ V p, R.erase p ∈ P → R.Cur V p → (V, p) ∈ PR)
    (hQR : ∀ x V p, (x, V, p) ∈ QR → (x, R.erase p) ∈ Q) (ht : R.PoolTripleV σ PR QR) :
    R.PoolTripleF σ P Q := by
  intro V p g m hh hcur hj
  obtain ⟨hnf, hex⟩ := ht V p g m (hP V p hh hcur) hj
  refine ⟨hnf, fun B x m' he => ?_⟩
  obtain ⟨V', heV⟩ := he.exitsV
  obtain ⟨B₁, x₁, V₁, p', m₁, heq, hd, hj₁, -, hq⟩ := hex B x V' m' heV (supp g ∪ sQ)
  exact ⟨B₁, x₁, p', m₁,
    congrArg (Res.map (fun y : X × RA.View 𝔸 × Mem => (y.1, y.2.2)) fun _ _ => rfl) heq,
    hd.mono_right Finset.subset_union_left, ⟨sQ, hQ, hd.mono_right Finset.subset_union_right⟩,
    hj₁, hQR _ _ _ hq⟩

variable {Fml : Type} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {𝒬 : Set (X × Part 𝔸 W Fml)}

variable [Nonempty Fml]

theorem proof_safeD_poolTripleV
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧
      M.SafeDRev sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) :
    R.PoolTripleV (St.init (Tree.forget c)) (R.upPre P) (plusR (R.upQ (fun _ => 𝒬) ∅)) := by
  rintro V p g m ⟨hh, hcur⟩ hj
  obtain ⟨D, hD, hsafe⟩ := hs _ hh
  refine ⟨safeRet_not_rfaults (hsafe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl) hD
    (R.curAt_of_cur ⟨g, join_comm hj⟩ hcur), fun B x V' m' hex F => ?_⟩
  obtain ⟨B₁, x₁, V₁, pm, r, p', m₁, τ, heq, hd, hj', hp', hV, hc, hq⟩ :=
    safeD_exits_main hsafe hj hcur hex F
  exact ⟨B₁, x₁, V₁, p', m₁, heq, hd, hj', hV, pm, τ, ⟨hq, hc⟩, Sub.of_join_left hp'⟩

theorem proof_safeD_poolTripleTotalV {Q₀ : Set (X × W)}
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧
      M.SafeDRev sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q₀) :
    R.PoolTripleTotalV (St.init (Tree.forget c)) (R.upPre P)
      (plusR (R.upQ (fun _ => 𝒬) ∅)) :=
  ⟨proof_safeD_poolTripleV hs, fun V p g _ hp hj =>
    (proof_safeRet_poolTripleTotal9BA (R := R) (fun h hh => by
      obtain ⟨D, hD, hsafe⟩ := hs h hh
      exact ⟨D, hD, hsafe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl⟩) ht).2 _ hp.1 V _
      (R.curAt_of_cur ⟨g, join_comm hj⟩ hp.2)⟩

end Views

end RAV

end SSA
