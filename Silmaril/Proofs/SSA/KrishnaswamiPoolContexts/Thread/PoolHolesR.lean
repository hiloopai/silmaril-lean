module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolHolesR.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolHolesR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

section Subst

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {X : Type u}
  [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

theorem HoledRev.proof_leR_above (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D)
    (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (hS : ∀ D, Sp D ⊆ Sp' D)
    (hSp' : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp' D₁ ⊆ Sp' D₂) :
    LeR M sem Sp' D (Φ r) (Φ r') p := by
  induction h generalizing Sp' with
  | tree hc =>
    exact LeR.refl ((hc.conseq (fun _ _ _ => trivial) hS).validRuns (fun _ _ _ => subset_rfl) hSp')
  | hole hj hp hγ hp₁ hQ =>
    exact LeR.stop_mono (LeRet.frame hW hsem
      ((hr.2 _ _ _ _ hsr hγ hp₁ hp).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      ((hr'.2 _ _ _ _ hsr hγ hp₁ hp).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      (hle _ _ _ _ hsr hγ hp₁ hp) hj) fun _ _ h => h.elim
  | bind hQ₁ hSpm hsΨ hΨ hΦ hΨh ihΦ ihΨ =>
    have hsd := Finset.union_subset hsΨ hsr
    have s0 := (hΦ.safe hr hsr).conseq (fun _ => subset_rfl)
      (Sp' := Sp') fun _ _ h => h.elim
    have s0' := (hΦ.safe hr' hsr).conseq (fun _ => subset_rfl)
      (Sp' := Sp') fun _ _ h => h.elim
    have hA := LeR.bind_right hW hM hE hI hsem hQ₁ hSp' (hΨ sr r hr.1) (hΨ sr r' hr'.1) hsd s0
      fun D' z p' hD hz hm => ihΨ D' z p' hD hz hm (hsr.trans hD) Sp' hS hSp'
    exact hA.trans (LeRet.bind_left hW hM hE hI hsem (hΨ sr r' hr'.1) hsd
      (ihΦ hsr (fun _ => ∅) (fun _ => subset_rfl) fun _ _ _ => subset_rfl)
      ((Machine.SafeDRev.bind (hΨ sr r' hr'.1) hsd s0 fun D' z p' hD hz hm =>
        ((hΨh D' z p' hD hz hm).safe hr' (hsr.trans hD)).conseq (fun _ _ _ => trivial) hS).validRuns
        (fun _ _ _ => subset_rfl) hSp')
      ((Machine.SafeDRev.bind (hΨ sr r' hr'.1) hsd s0' fun D' z p' hD hz hm =>
        ((hΨh D' z p' hD hz hm).safe hr' (hsr.trans hD)).conseq (fun _ _ _ => trivial) hS).validRuns
        (fun _ _ _ => subset_rfl) hSp'))
  | fork hP hpc hj hsK hact hK hc hp ihc ihp =>
    have hF := HoledRev.fork (M := M) (ty := ty) hP hpc hj hsK hact hK hc hp
    exact LeR.fork hW hM hE hI hsem
      (((hF.safe hr hsr).conseq (fun _ _ _ => trivial) hS).validRuns
        (fun _ _ _ => subset_rfl) hSp')
      (((hF.safe hr' hsr).conseq (fun _ _ _ => trivial) hS).validRuns
        (fun _ _ _ => subset_rfl) hSp')
      (fun a ha pc pp hpc hj => ihc a ha pc pp hpc hj (hsr.trans (Finset.subset_insert _ _))
        _ (fun _ => subset_rfl) fun _ _ _ => subset_rfl)
      (fun a ha pc pp pp' hpc hj hpp' =>
        ihp a ha pc pp pp' hpc hj hpp' (hsr.trans (Finset.subset_insert _ _)) Sp' hS hSp')
  | loop hJ hsC hC hCh ha hm ih =>
    exact LeR.stop_mono (LeRet.dagger hW hM hE hI hsem hJ (hC sr r hr.1) (hC sr r' hr'.1)
      (fun D' a p' hsd ha hm => ((hCh D' a p' (Finset.subset_union_left.trans hsd) ha hm).safe hr
        (Finset.subset_union_right.trans hsd)).conseq (fun _ => sumPost_subset_univ)
          fun _ => subset_rfl)
      (fun D' a p' hsd ha hm => ((hCh D' a p' (Finset.subset_union_left.trans hsd) ha hm).safe hr'
        (Finset.subset_union_right.trans hsd)).conseq (fun _ => sumPost_subset_univ)
          fun _ => subset_rfl)
      (fun D' a p' hsd ha hm => ih D' a p' (Finset.subset_union_left.trans hsd) ha hm
        (Finset.subset_union_right.trans hsd) (fun _ => ∅) (fun _ => subset_rfl)
          fun _ _ _ => subset_rfl)
      (Finset.union_subset hsC hsr) ha hm) hS
  | conseq _ _ hS₁ ih => exact ih hsr Sp' (fun D => (hS₁ D).trans (hS D)) hSp'

theorem HoledRev.proof_leR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeR M sem Sp D (Φ r) (Φ r') p :=
  HoledRev.proof_leR_above hW hM hE hI hsem hr hr' hle h hsr Sp (fun _ => subset_rfl) hSp

theorem HoledRev.proof_equivR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (heq : Fill.EquivR M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    EquivR M sem Sp D (Φ r) (Φ r') p :=
  ⟨HoledRev.proof_leR hW hM hE hI hsem hSp hr hr' (fun k γ D p h1 h2 h3 h4 => (heq k γ D p h1 h2 h3 h4).1)
      h hsr,
    HoledRev.proof_leR hW hM hE hI hsem hSp hr' hr (fun k γ D p h1 h2 h3 h4 => (heq k γ D p h1 h2 h3 h4).2)
      h hsr⟩

end Subst

end Pool

end SSA
