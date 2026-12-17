module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolHolesRuns.Defs
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLeRLoopRuns.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolHolesRuns.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

universe u

namespace SSA.V4b3f8f5b

open Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

section Subst

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {X : Type u}
  [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

theorem HoledRuns.proof_valid (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRuns M sem ty sr r) (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    ValidRuns M sem Q Sp D (Φ r) p := by
  induction h with
  | tree hc => exact hc
  | hole hj hp hγ hp₁ hQ =>
    exact (ValidRuns.frame hW hsem (hr.2 _ _ _ _ hsr hγ hp₁ hp) hj).conseq hQ
      fun _ _ h => h.elim
  | bind hsΨ hΨ _ _ ihΦ ihΨ =>
    exact ValidRuns.bind hW hM hE hI hsem (hΨ sr r hr.1) (Finset.union_subset hsΨ hsr)
      ((ihΦ hsr).conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      fun D' z p' hD hz hm => ihΨ D' z p' hD hz hm (hsr.trans hD)
  | fork hP hpc hj hsK hact hK _ _ ihc ihp =>
    exact ValidRuns.fork hW hM hE hI hsem
      (supports_node_fun hact (hK sr r hr.1) (Finset.union_subset hsK hsr)) hP
      ⟨_, _, hpc, hj⟩
      (fun a ha pc pp hpc hj => ihc a ha pc pp hpc hj (hsr.trans (Finset.subset_insert _ _)))
      (fun a ha pc pp pp' hpc hj hpp' =>
        ihp a ha pc pp pp' hpc hj hpp' (hsr.trans (Finset.subset_insert _ _)))
  | loop _ hQm hsC hC _ ha hm ih =>
    exact ValidRuns.dagger hW hM hE hI hsem hQm (hC sr r hr.1)
      (fun D' a p' hsd ha hm => ih D' a p' (Finset.subset_union_left.trans hsd) ha hm
        (Finset.subset_union_right.trans hsd))
      (Finset.union_subset hsC hsr) ha hm
  | conseq _ hQ hS ih => exact (ih hsr).conseq hQ hS

theorem HoledRuns.proof_leR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeR M sem Sp D (Φ r) (Φ r') p := by
  induction h with
  | tree hc => exact LeR.refl (hc.conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
  | hole hj hp hγ hp₁ hQ =>
    exact LeR.stop_mono (SSA.SC.Pool.LeRet.frame_runs hW hsem (hle _ _ _ _ hsr hγ hp₁ hp) hj)
      fun _ _ h => h.elim
  | @bind _ _ _ _ _ Sp₀ _ _ _ _ _ _ hsΨ hΨ hΦ hΨh ihΦ ihΨ =>
    have hsd := Finset.union_subset hsΨ hsr
    have v0 := (hΦ.proof_valid hW hM hE hI hsem hr hsr).conseq (fun _ => subset_rfl)
      (Sp' := Sp₀) fun _ _ h => h.elim
    have v0' := (hΦ.proof_valid hW hM hE hI hsem hr' hsr).conseq (fun _ => subset_rfl)
      (Sp' := Sp₀) fun _ _ h => h.elim
    have hA := LeR.bind_right_runs hW hM hE hI hsem (hΨ sr r hr.1) (hΨ sr r' hr'.1) hsd v0
      fun D' z p' hD hz hm => ihΨ D' z p' hD hz hm (hsr.trans hD)
    exact hA.trans (LeRet.bind_left hW hM hE hI hsem (hΨ sr r' hr'.1) hsd (ihΦ hsr)
      ((ValidRuns.bind hW hM hE hI hsem (hΨ sr r' hr'.1) hsd v0 fun D' z p' hD hz hm =>
        (hΨh D' z p' hD hz hm).proof_valid hW hM hE hI hsem hr' (hsr.trans hD)).conseq
        (fun _ _ _ => trivial) fun _ => subset_rfl)
      ((ValidRuns.bind hW hM hE hI hsem (hΨ sr r' hr'.1) hsd v0' fun D' z p' hD hz hm =>
        (hΨh D' z p' hD hz hm).proof_valid hW hM hE hI hsem hr' (hsr.trans hD)).conseq
        (fun _ _ _ => trivial) fun _ => subset_rfl))
  | fork hP hpc hj hsK hact hK hc hp ihc ihp =>
    have hF := HoledRuns.fork (M := M) (ty := ty) hP hpc hj hsK hact hK hc hp
    exact LeR.fork hW hM hE hI hsem
      ((hF.proof_valid hW hM hE hI hsem hr hsr).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      ((hF.proof_valid hW hM hE hI hsem hr' hsr).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      (fun a ha pc pp hpc hj => ihc a ha pc pp hpc hj (hsr.trans (Finset.subset_insert _ _)))
      (fun a ha pc pp pp' hpc hj hpp' =>
        ihp a ha pc pp pp' hpc hj hpp' (hsr.trans (Finset.subset_insert _ _)))
  | loop hJ _ hsC hC hCh ha hm ih =>
    exact LeRet.dagger_runs hW hM hE hI hsem hJ (hC sr r hr.1) (hC sr r' hr'.1)
      (fun D' a p' hsd ha hm => ((hCh D' a p' (Finset.subset_union_left.trans hsd) ha hm).proof_valid
        hW hM hE hI hsem hr (Finset.subset_union_right.trans hsd)).conseq
          (fun _ => sumPost_subset_univ) fun _ => subset_rfl)
      (fun D' a p' hsd ha hm => ((hCh D' a p' (Finset.subset_union_left.trans hsd) ha hm).proof_valid
        hW hM hE hI hsem hr' (Finset.subset_union_right.trans hsd)).conseq
          (fun _ => sumPost_subset_univ) fun _ => subset_rfl)
      (fun D' a p' hsd ha hm => ih D' a p' (Finset.subset_union_left.trans hsd) ha hm
        (Finset.subset_union_right.trans hsd))
      (Finset.union_subset hsC hsr) ha hm
  | conseq _ _ hS ih => exact (ih hsr).stop_mono hS

theorem HoledRuns.proof_equivR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (heq : Fill.EquivR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    EquivR M sem Sp D (Φ r) (Φ r') p :=
  ⟨HoledRuns.proof_leR hW hM hE hI hsem hr hr' (fun k γ D p h1 h2 h3 h4 => (heq k γ D p h1 h2 h3 h4).1)
      h hsr,
    HoledRuns.proof_leR hW hM hE hI hsem hr' hr (fun k γ D p h1 h2 h3 h4 => (heq k γ D p h1 h2 h3 h4).2)
      h hsr⟩

/-! ## (S) gives (R) -/

theorem Holed.proof_holedRuns (h : HoledRev M sem ty Φ Q Sp D p) :
    ∀ (Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D, Q D ⊆ Q' D) → (∀ D₁ D₂, D₁ ⊆ D₂ → Q' D₁ ⊆ Q' D₂) → (∀ D, Sp D ⊆ Sp' D) →
      (∀ D₁ D₂, D₁ ⊆ D₂ → Sp' D₁ ⊆ Sp' D₂) → HoledRuns M sem ty Φ Q' Sp' D p := by
  induction h with
  | tree hc =>
    intro Q' Sp' hQ hQm hS hSm
    exact .tree ((hc.conseq hQ hS).validRuns hQm hSm)
  | hole hj hp hγ hp₁ hQ₀ =>
    intro Q' Sp' hQ hQm hS hSm
    exact .hole hj hp hγ hp₁ fun D' => (hQ₀ D').trans (hQ D')
  | bind hQ₁ _ hsΨ hΨ _ _ ihΦ ihΨ =>
    intro Q' Sp' hQ hQm hS hSm
    exact .bind hsΨ hΨ
      (ihΦ _ _ (fun _ => subset_rfl) hQ₁ (fun _ => subset_rfl) fun _ _ _ => subset_rfl)
      fun D' z p' hD hz hm => ihΨ D' z p' hD hz hm Q' Sp' hQ hQm hS hSm
  | fork hP hpc hj hsK hact hK _ _ ihc ihp =>
    intro Q' Sp' hQ hQm hS hSm
    exact .fork hP hpc hj hsK hact hK
      (fun a ha pc pp hpc hj => ihc a ha pc pp hpc hj _ _ (fun _ => subset_rfl)
        (fun _ _ _ => subset_rfl) (fun _ => subset_rfl) fun _ _ _ => subset_rfl)
      (fun a ha pc pp pp' hpc hj hpp' => ihp a ha pc pp pp' hpc hj hpp' Q' Sp' hQ hQm hS hSm)
  | @loop _ _ _ _ Q₀ _ _ _ J _ _ hJ hsC hC _ ha hm ih =>
    intro Q' Sp' hQ hQm hS hSm
    refine .conseq (.loop hJ hQm hsC hC (fun D' a p' hsd ha hm =>
      ih D' a p' hsd ha hm (fun D => sumPost (Q' D) (J D)) (fun _ => ∅) ?_ ?_
        (fun _ => subset_rfl) fun _ _ _ => subset_rfl) ha hm) (fun _ => subset_rfl)
      fun D => Set.empty_subset _
    · rintro D₁ ⟨z, q⟩ he
      cases z with
      | inl y => exact hQ D₁ he
      | inr a => exact he
    · rintro D₁ D₂ hD ⟨z, q⟩ he
      cases z with
      | inl y => exact hQm D₁ D₂ hD he
      | inr a => exact hJ D₁ D₂ hD he
  | conseq _ hQ₀ hS₀ ih =>
    intro Q' Sp' hQ hQm hS hSm
    exact ih Q' Sp' (fun D => (hQ₀ D).trans (hQ D)) hQm (fun D => (hS₀ D).trans (hS D)) hSm

end Subst

end SC.Pool
end SSA.V4b3f8f5b
