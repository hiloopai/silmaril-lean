module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHoles.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

theorem Tree.proof_dagger_silent {Act : Type u} {R : Act → Type u} {X Y : Type u}
    {c : X → Tree R (Y ⊕ X)} {next : X → X} (h : ∀ x, c x = Tree.ret (Sum.inr (next x)))
    (x : X) : Tree.dagger c x = ⊥ := by
  refine le_bot_iff.1 (Tree.dagger_le c (φ := fun _ => ⊥) (fun x => ?_) x)
  show Tree.bind (c x) _ ≤ ⊥
  rw [h x, Tree.ret_bind]
  exact le_rfl

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

theorem Holed.proof_node {ty : HoleTy 𝔸 W Fml H} {X : Type u} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {a : (thrSigF 𝔸 Fml S).Act}
    {K : (thrSigF 𝔸 Fml S).R a → Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
    {Q₁ : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)} {sK : Finset 𝔸}
    (hQ₁ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₁ D₁ ⊆ Q₁ D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hsK : sK ⊆ D)
    (hK : ∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
      FunSupports (↑(sK ∪ s) : Set 𝔸) fun b => K b r)
    (ha : M.SafeD sem Q₁ (fun _ => ∅) D (Tree.op a) p)
    (hk : ∀ D' b p', D ⊆ D' →
      Supports (↑D' : Set 𝔸)
        (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (b, p') ∈ Q₁ D' → Holed M sem ty (K b) Q Sp D' p') :
    Holed M sem ty (fun r => Tree.node a fun b => K b r) Q Sp D p := by
  have e : (fun r : Fill 𝔸 S Fml H => Tree.bind (Tree.op a) fun b => K b r) =
      fun r => Tree.node a fun b => K b r := funext fun r => by
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  exact e ▸ Holed.bind hQ₁ hSpm hsK hK (Holed.tree ha) hk

section Facts

variable {X Y A : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 Y] [Nominal 𝔸 A] in
theorem proof_sumPost_subset_univ {Q : Set (Y × Part 𝔸 W Fml)} {J : Set (A × Part 𝔸 W Fml)} :
    sumPost Q J ⊆ sumPost Set.univ J := fun e he => by
  obtain ⟨z, q⟩ := e
  cases z with
  | inl y => exact trivial
  | inr a => exact he

omit [Infinite 𝔸] in
theorem proof_supports_node_fun {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X} {D sd : Finset 𝔸}
    (ha : Supports (↑D : Set 𝔸) a) (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D) :
    Supports (↑D : Set 𝔸) (Tree.node a κ) := by
  have e : Tree.bind (Tree.op a) κ = Tree.node a κ := by
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  have h := Tree.supports_bind (Tree.supports_op ha) hκ
  rw [e] at h
  exact h.mono (Set.union_subset subset_rfl (Finset.coe_subset.2 hsd))

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem ShowsLeS.proof_stop_mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : ShowsLeS M sem Sp D c c' p)
    (hS : ∀ D, Sp D ⊆ Sp' D) : ShowsLeS M sem Sp' D c c' p :=
  ⟨fun E _ D₁ q t T o hD hK hSt => h.ends E D₁ q t T o hD hK (hSt.mono hS),
    fun E _ D₁ q t T o hD hK hSt => h.covers E D₁ q t T o hD hK (hSt.mono hS),
    fun E _ D₁ q t T o hD hK hSt => h.divAt E D₁ q t T o hD hK (hSt.mono hS),
    fun E _ D₁ q t T o hD hK hSt => h.infs E D₁ q t T o hD hK (hSt.mono hS)⟩

theorem LeS.proof_stop_mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : LeS M sem Sp D c c' p)
    (hS : ∀ D, Sp D ⊆ Sp' D) : LeS M sem Sp' D c c' p :=
  ⟨h.safe.conseq (fun _ => subset_rfl) hS, h.safe'.conseq (fun _ => subset_rfl) hS,
    h.shows.proof_stop_mono hS⟩

end Facts

section Subst

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {X : Type u}
  [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

theorem Holed.proof_safe (hr : Fill.Has M sem ty sr r) (h : Holed M sem ty Φ Q Sp D p)
    (hsr : sr ⊆ D) : M.SafeD sem Q Sp D (Φ r) p := by
  induction h with
  | tree hc => exact hc
  | hole hj hp hγ hp₁ hQ =>
    exact ((hr.2 _ _ _ _ hsr hγ hp₁ hp).frame hj).conseq hQ fun _ _ ⟨_, _, h⟩ => h.elim
  | bind _ _ hsΨ hΨ _ _ ihΦ ihΨ =>
    exact Machine.SafeD.bind (hΨ sr r hr.1) (Finset.union_subset hsΨ hsr)
      ((ihΦ hsr).conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      fun D' z p' hD hz hm => ihΨ D' z p' hD hz hm (hsr.trans hD)
  | fork hP hpc hj hsK hact hK _ _ ihc ihp =>
    refine Machine.safeD_fork (proof_supports_node_fun hact (hK sr r hr.1)
      (Finset.union_subset hsK hsr)) hP hpc hj fun a ha => ⟨?_, fun pp' hpp' => ?_⟩
    · exact ihc a ha _ _ hpc hj (hsr.trans (Finset.subset_insert _ _))
    · exact ihp a ha _ _ pp' hpc hj hpp' (hsr.trans (Finset.subset_insert _ _))
  | loop _ hsC hC _ ha hm ih =>
    exact Machine.SafeD.dagger (hC sr r hr.1)
      (fun D' a p' hsd ha hm => ih D' a p' (Finset.subset_union_left.trans hsd) ha hm
        (Finset.subset_union_right.trans hsd))
      (Finset.union_subset hsC hsr) ha hm
  | conseq _ hQ hS ih => exact (ih hsr).conseq hQ hS

theorem Holed.proof_le (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.Has M sem ty sr r) (hr' : Fill.Has M sem ty sr r')
    (hle : Fill.Le M sem ty sr r r') (h : Holed M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeS M sem Sp D (Φ r) (Φ r') p := by
  induction h with
  | tree hc => exact LeS.refl (hc.conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
  | hole hj hp hγ hp₁ hQ =>
    exact LeS.proof_stop_mono (Le.frame hW hsem (hle _ _ _ _ hsr hγ hp₁ hp) hj) fun _ _ h => h.elim
  | bind hQ₁ hSpm hsΨ hΨ hΦ hΨh ihΦ ihΨ =>
    have hsd := Finset.union_subset hsΨ hsr
    have s0 := hΦ.proof_safe hr hsr
    have s0' := hΦ.proof_safe hr' hsr
    have hA := LeS.bind_right hW hM hE hI hsem hQ₁ hSpm (hΨ sr r hr.1) (hΨ sr r' hr'.1) hsd
      (s0.conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      fun D' z p' hD hz hm => ihΨ D' z p' hD hz hm (hsr.trans hD)
    exact hA.trans (Le.bind_left_of_safeD hW hM hE hI hsem (hΨ sr r' hr'.1) hsd (ihΦ hsr)
      (s0.conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      (s0'.conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      fun D' z p' hD hz hm => ((hΨh D' z p' hD hz hm).proof_safe hr' (hsr.trans hD)).conseq
        (fun _ _ _ => trivial) fun _ => subset_rfl)
  | fork hP hpc hj hsK hact hK hc hp ihc ihp =>
    have hsd := Finset.union_subset hsK hsr
    have hF := Holed.fork (M := M) (ty := ty) hP hpc hj hsK hact hK hc hp
    exact LeS.fork hW hM hE hI hsem
      ((hF.proof_safe hr hsr).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      ((hF.proof_safe hr' hsr).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      (fun a ha pc pp hpc hj => ihc a ha pc pp hpc hj (hsr.trans (Finset.subset_insert _ _)))
      (fun a ha pc pp pp' hpc hj hpp' =>
        ihp a ha pc pp pp' hpc hj hpp' (hsr.trans (Finset.subset_insert _ _)))
  | loop hJ hsC hC hCh ha hm ih =>
    exact Le.dagger hW hM hE hI hsem hJ (hC sr r hr.1) (hC sr r' hr'.1)
      (fun D' a p' hsd ha hm => ((hCh D' a p' (Finset.subset_union_left.trans hsd) ha hm).proof_safe hr
        (Finset.subset_union_right.trans hsd)).conseq (fun _ => proof_sumPost_subset_univ) fun _ => subset_rfl)
      (fun D' a p' hsd ha hm => ((hCh D' a p' (Finset.subset_union_left.trans hsd) ha hm).proof_safe hr'
        (Finset.subset_union_right.trans hsd)).conseq (fun _ => proof_sumPost_subset_univ) fun _ => subset_rfl)
      (fun D' a p' hsd ha hm => ih D' a p' (Finset.subset_union_left.trans hsd) ha hm
        (Finset.subset_union_right.trans hsd))
      (Finset.union_subset hsC hsr) ha hm
  | conseq _ _ hS ih => exact (ih hsr).proof_stop_mono hS

end Subst

end Pool

end SSA
