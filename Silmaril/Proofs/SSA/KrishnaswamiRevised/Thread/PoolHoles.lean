module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHoles.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHoles.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

theorem HoledRev.proof_node {ty : HoleTy 𝔸 W Fml H} {X : Type u} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {a : (thrSigF 𝔸 Fml S).Act}
    {K : (thrSigF 𝔸 Fml S).R a → Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
    {Q₁ : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)} {sK : Finset 𝔸}
    (hQ₁ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₁ D₁ ⊆ Q₁ D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hsK : sK ⊆ D)
    (hK : ∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
      FunSupports (↑(sK ∪ s) : Set 𝔸) fun b => K b r)
    (ha : M.SafeDRev sem Q₁ (fun _ => ∅) D (Tree.op a) p)
    (hk : ∀ D' b p', D ⊆ D' →
      Supports (↑D' : Set 𝔸)
        (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (b, p') ∈ Q₁ D' → HoledRev M sem ty (K b) Q Sp D' p') :
    HoledRev M sem ty (fun r => Tree.node a fun b => K b r) Q Sp D p := by
  have e : (fun r : Fill 𝔸 S Fml H => Tree.bind (Tree.op a) fun b => K b r) =
      fun r => Tree.node a fun b => K b r := funext fun r => by
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  exact e ▸ HoledRev.bind hQ₁ hSpm hsK hK (HoledRev.tree ha) hk

section Facts

variable {X Y A : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]

theorem LeSRev.proof_stop_mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : LeSRev M sem Sp D c c' p)
    (hS : ∀ D, Sp D ⊆ Sp' D) : LeSRev M sem Sp' D c c' p :=
  ⟨h.safe.conseq (fun _ => subset_rfl) hS, h.safe'.conseq (fun _ => subset_rfl) hS,
    h.shows.stop_mono hS⟩

end Facts

section Subst

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {X : Type u}
  [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

theorem HoledRev.proof_safe (hr : Fill.HasRev M sem ty sr r) (h : HoledRev M sem ty Φ Q Sp D p)
    (hsr : sr ⊆ D) : M.SafeDRev sem Q Sp D (Φ r) p := by
  induction h with
  | tree hc => exact hc
  | hole hj hp hγ hp₁ hQ =>
    exact ((hr.2 _ _ _ _ hsr hγ hp₁ hp).frame hj).conseq hQ fun _ _ ⟨_, _, h⟩ => h.elim
  | bind _ _ hsΨ hΨ _ _ ihΦ ihΨ =>
    exact Machine.SafeDRev.bind (hΨ sr r hr.1) (Finset.union_subset hsΨ hsr)
      ((ihΦ hsr).conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      fun D' z p' hD hz hm => ihΨ D' z p' hD hz hm (hsr.trans hD)
  | fork hP hpc hj hsK hact hK _ _ ihc ihp =>
    refine Machine.safeD_forkRev (supports_node_fun hact (hK sr r hr.1)
      (Finset.union_subset hsK hsr)) hP hpc hj fun a ha => ⟨?_, fun pp' hpp' => ?_⟩
    · exact ihc a ha _ _ hpc hj (hsr.trans (Finset.subset_insert _ _))
    · exact ihp a ha _ _ pp' hpc hj hpp' (hsr.trans (Finset.subset_insert _ _))
  | loop _ hsC hC _ ha hm ih =>
    exact Machine.SafeDRev.dagger (hC sr r hr.1)
      (fun D' a p' hsd ha hm => ih D' a p' (Finset.subset_union_left.trans hsd) ha hm
        (Finset.subset_union_right.trans hsd))
      (Finset.union_subset hsC hsr) ha hm
  | conseq _ hQ hS ih => exact (ih hsr).conseq hQ hS

theorem HoledRev.proof_le (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeRev M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeSRev M sem Sp D (Φ r) (Φ r') p := by
  induction h with
  | tree hc => exact LeSRev.refl (hc.conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
  | hole hj hp hγ hp₁ hQ =>
    exact LeSRev.proof_stop_mono (LeRev.frame hW hsem (hle _ _ _ _ hsr hγ hp₁ hp) hj) fun _ _ h => h.elim
  | bind hQ₁ hSpm hsΨ hΨ hΦ hΨh ihΦ ihΨ =>
    have hsd := Finset.union_subset hsΨ hsr
    have s0 := hΦ.proof_safe hr hsr
    have s0' := hΦ.proof_safe hr' hsr
    have hA := LeSRev.bind_right hW hM hE hI hsem hQ₁ hSpm (hΨ sr r hr.1) (hΨ sr r' hr'.1) hsd
      (s0.conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      fun D' z p' hD hz hm => ihΨ D' z p' hD hz hm (hsr.trans hD)
    exact hA.trans (LeRev.bind_left_of_safeD hW hM hE hI hsem (hΨ sr r' hr'.1) hsd (ihΦ hsr)
      (s0.conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      (s0'.conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      fun D' z p' hD hz hm => ((hΨh D' z p' hD hz hm).proof_safe hr' (hsr.trans hD)).conseq
        (fun _ _ _ => trivial) fun _ => subset_rfl)
  | fork hP hpc hj hsK hact hK hc hp ihc ihp =>
    have hsd := Finset.union_subset hsK hsr
    have hF := HoledRev.fork (M := M) (ty := ty) hP hpc hj hsK hact hK hc hp
    exact LeSRev.fork hW hM hE hI hsem
      ((hF.proof_safe hr hsr).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      ((hF.proof_safe hr' hsr).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      (fun a ha pc pp hpc hj => ihc a ha pc pp hpc hj (hsr.trans (Finset.subset_insert _ _)))
      (fun a ha pc pp pp' hpc hj hpp' =>
        ihp a ha pc pp pp' hpc hj hpp' (hsr.trans (Finset.subset_insert _ _)))
  | loop hJ hsC hC hCh ha hm ih =>
    exact LeRev.dagger hW hM hE hI hsem hJ (hC sr r hr.1) (hC sr r' hr'.1)
      (fun D' a p' hsd ha hm => ((hCh D' a p' (Finset.subset_union_left.trans hsd) ha hm).proof_safe hr
        (Finset.subset_union_right.trans hsd)).conseq (fun _ => sumPost_subset_univ) fun _ => subset_rfl)
      (fun D' a p' hsd ha hm => ((hCh D' a p' (Finset.subset_union_left.trans hsd) ha hm).proof_safe hr'
        (Finset.subset_union_right.trans hsd)).conseq (fun _ => sumPost_subset_univ) fun _ => subset_rfl)
      (fun D' a p' hsd ha hm => ih D' a p' (Finset.subset_union_left.trans hsd) ha hm
        (Finset.subset_union_right.trans hsd))
      (Finset.union_subset hsC hsr) ha hm
  | conseq _ _ hS ih => exact (ih hsr).proof_stop_mono hS

end Subst

end Pool

end SSA
