module

public import Silmaril.SSA.Krishnaswami.Thread.Bisim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/BisimLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

theorem Bisim.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {d d' : X → Tree (thrSigF 𝔸 Fml S).R Y} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d')
    (hc : M.Bisim c c') (hk : ∀ x, M.Bisim (d x) (d' x)) :
    M.Bisim (Tree.bind c d) (Tree.bind c' d') := by
  refine Bisim.coind_perm hE hI hW (fun t t' => ∃ c c' : Tree (thrSigF 𝔸 Fml S).R X,
    t = Tree.bind c d ∧ t' = Tree.bind c' d' ∧ M.Bisim c c') ?_ ⟨c, c', rfl, rfl, hc⟩
  clear hc
  rintro _ _ ⟨c, c', rfl, rfl, hc⟩
  have hF := hc.unfold
  obtain ⟨s, hs⟩ := hF.fs
  obtain ⟨s', hs'⟩ := hF.fs'
  refine ⟨⟨s ∪ sd, ?_⟩, ⟨s' ∪ sd, ?_⟩, fun h₀ => ⟨s ∪ s' ∪ sd ∪ supp h₀, ?_⟩⟩
  · rw [Finset.coe_union]
    exact Tree.supports_bind hs hd
  · rw [Finset.coe_union]
    exact Tree.supports_bind hs' hd'
  have k : s ⊆ s ∪ s' ∪ sd ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have k' : s' ⊆ s ∪ s' ∪ sd ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have ksd : sd ⊆ s ∪ s' ∪ sd ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have hcD := hs.mono (Finset.coe_subset.2 k)
  have hcD' := hs'.mono (Finset.coe_subset.2 k')
  have hh : supp h₀ ⊆ s ∪ s' ∪ sd ∪ supp h₀ := Finset.subset_union_right
  rw [Tree.cut_bind hcD, Tree.cut_bind hcD']
  refine RelNom.bind hE hI hW (Tree.supports_cut hcD) (Tree.supports_cut hcD') hh
    ((Tree.funSupports_cutThen hd).mono (Finset.coe_subset.2 ksd))
    ((Tree.funSupports_cutThen hd').mono (Finset.coe_subset.2 ksd)) (hF.seg _ h₀ hcD hcD' hh) ?_
  intro E _ D₂ q hD₂ hN hq hfit B N e h₁ q₁ B' e' ex ex' hee
  have kn : AKnown E D₂ (Tree.cut c) h₀ q :=
    ⟨hN, (Tree.supports_cut hcD).mono (Finset.coe_subset.2 hD₂), hh.trans hD₂, hq⟩
  have kn' := ex.known hI hW kn
  have hDG : D₂ ⊆ D₂ ∪ N ∪ (B ∪ B') := Finset.subset_union_left.trans Finset.subset_union_left
  rcases hee with ⟨x, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, ht, ht', hn⟩
  · -- an exit: the continuations, at the state there
    have hx : Supports (↑(D₂ ∪ N ∪ (B ∪ B')) : Set 𝔸) x :=
      Tree.supports_ret_iff.1 (supports_ret_of_inl
        (kn'.tree.mono (Finset.coe_subset.2 ends_sub_left)))
    have hsdG : sd ⊆ D₂ ∪ N ∪ (B ∪ B') := ksd.trans (hD₂.trans hDG)
    exact ((hk x).unfold.seg _ h₁ (hd.apply_of hsdG hx) (hd'.apply_of hsdG hx)
      (kn'.part.trans ends_sub_left)).mono subset_rfl fun _ _ _ _ he =>
        he.mono fun _ _ h => Or.inr h
  · -- a thread node: the segment ends, and the continuations are again such a pair
    exact RelNom.ret fun G₂ _ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl, Tree.fs_bind_node hd ht,
      Tree.fs_bind_node hd' ht', fun r => Or.inl ⟨κ r, κ' r, rfl, rfl, hn r⟩⟩

theorem Bisim.proof_thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : ∃ s : Finset 𝔸,
      Supports (↑s : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ))
    (hs' : ∃ s : Finset 𝔸,
      Supports (↑s : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ'))
    (hκ : ∀ r, M.Bisim (κ r) (κ' r)) :
    M.Bisim (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') :=
  Bisim.fold ⟨hs, hs', fun D h₀ hc hc' _ => by
    rw [Tree.cut_thr, Tree.cut_thr]
    exact RelNom.ret fun G _ => Or.inr ⟨_, _, k, v, κ, κ', rfl, rfl, Tree.fs_val hc,
      Tree.fs_val hc', hκ⟩⟩

/-! ## Trees of the model -/

/-- What an end of the first segment of a tree of the model gives back: its exit. -/
private noncomputable def unEnd : Tree.End 𝔸 Fml S X → Tree S.R X
  | .inl x => Tree.ret x
  | .inr _ => ⊥

omit [Infinite 𝔸] in
private theorem funSupports_unEnd (s : Set 𝔸) :
    FunSupports s (unEnd (𝔸 := 𝔸) (Fml := Fml) (S := S) (X := X)) := fun π _ z => by
  cases z with
  | inl x => exact Tree.smul_ret π x
  | inr t => exact Tree.smul_bot π

omit [Infinite 𝔸] in
private theorem bind_unEnd (c : Tree S.R X) :
    Tree.bind (Tree.bind c fun x => (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X)))
      unEnd = c := by
  rw [Tree.bind_assoc]
  have e : (fun x : X => Tree.bind (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))
      unEnd) = Tree.ret := funext fun x => Tree.ret_bind _ _
  rw [e, Tree.bind_ret]

theorem proof_bisim_thrF_iff (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c)
    (hc' : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c') :
    M.Bisim (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X) (Tree.thrF c') ↔
      ∀ (D : Finset 𝔸) (h : W), Supports (↑D : Set 𝔸) c → Supports (↑D : Set 𝔸) c' →
        supp h ⊆ D → M.AgreeNom D c c' h := by
  obtain ⟨s, hs⟩ := hc
  obtain ⟨s', hs'⟩ := hc'
  constructor
  · intro hb D h hcD hcD' hh
    have h1 := hb.unfold.seg D h (Tree.thrF_supports hcD) (Tree.thrF_supports hcD') hh
    rw [Tree.cut_thrF, Tree.cut_thrF] at h1
    have h2 : M.RelNom (fun _ x x' _ => x = x') D
        (Tree.bind (Tree.bind c fun x => (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X)))
          unEnd)
        (Tree.bind (Tree.bind c' fun x => (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X)))
          unEnd) h := by
      refine RelNom.bind hE hI hW ?_ ?_ hh (funSupports_unEnd _) (funSupports_unEnd _) h1 ?_
      · have := Tree.supports_bind hcD (Tree.funSupports_ret_inl (X := X) (Fml := Fml) (↑D : Set 𝔸))
        rwa [Set.union_self] at this
      · have := Tree.supports_bind hcD' (Tree.funSupports_ret_inl (X := X) (Fml := Fml) (↑D : Set 𝔸))
        rwa [Set.union_self] at this
      intro E _ D₂ q _ _ _ _ B N e h₁ q₁ B' e' _ _ hee
      rcases hee with ⟨x, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, -⟩
      · exact RelNom.ret fun _ _ => rfl
      · exact RelNom.refl fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
    rw [bind_unEnd, bind_unEnd] at h2
    exact (agreeNom_iff_relNom hE hI hW hcD hcD' hh).2 h2
  · intro hag
    refine (bisim_iff_exists hE hI hW).2 ⟨⟨s, Tree.thrF_supports hs⟩,
      ⟨s', Tree.thrF_supports hs'⟩, fun h₀ => ⟨s ∪ s' ∪ supp h₀, ?_⟩⟩
    have hcD : Supports (↑(s ∪ s' ∪ supp h₀) : Set 𝔸) c := hs.mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_left))
    have hcD' : Supports (↑(s ∪ s' ∪ supp h₀) : Set 𝔸) c' := hs'.mono (Finset.coe_subset.2
      (Finset.subset_union_right.trans Finset.subset_union_left))
    have hh : supp h₀ ⊆ s ∪ s' ∪ supp h₀ := Finset.subset_union_right
    rw [Tree.cut_thrF, Tree.cut_thrF]
    refine RelNom.bind hE hI hW hcD hcD' hh (Tree.funSupports_ret_inl _)
      (Tree.funSupports_ret_inl _)
      ((agreeNom_iff_relNom hE hI hW hcD hcD' hh).1 (hag _ h₀ hcD hcD' hh)) ?_
    intro E _ D₂ q _ _ _ _ B N x h₁ q₁ B' x' _ _ e
    subst e
    exact RelNom.ret fun G _ => Or.inl ⟨x, rfl, rfl⟩

end Machine

end SSA
