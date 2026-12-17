module

public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRLoop.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRLoop.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W}
  {A Y : Type u} [Nominal 𝔸 A] [Nominal 𝔸 Y]

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_eg_dagger_ret_or_bot {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (h : ∀ x, c x = ⊥ ∨ ∃ z, c x = Tree.ret z) (x : A) :
    Tree.dagger c x = ⊥ ∨ ∃ y, Tree.dagger c x = Tree.ret y := by
  by_cases h0 : Tree.dagger c x = ⊥
  · exact Or.inl h0
  · obtain ⟨x', -, hne, heq⟩ := Tree.dagger_ne_bot h0
    rw [Tree.dagger_fix c x'] at heq
    rcases h x' with hb | ⟨z, hz⟩
    · rw [hb, Tree.bot_bind] at heq
      exact Or.inl heq
    · cases z with
      | inl y =>
        rw [hz, Tree.ret_bind] at heq
        exact Or.inr ⟨y, heq⟩
      | inr x'' => exact (hne x'' hz).elim

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸} {Inv : A → Prop}
  {p : Part 𝔸 W Fml}

theorem proof_eg_roBody_cases (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (Inv : A → Prop) (p : Part 𝔸 W Fml) (a : A) :
    (roBody M sem D c Inv p a = ⊥ ∧
        ¬ ((supp a ⊆ D ∧ Inv a) ∧ ∃ z, LeRet M sem D (c a) (Tree.ret z) p)) ∨
      ∃ z, roBody M sem D c Inv p a = Tree.ret z ∧
        LeRet M sem D (c a) (Tree.ret z) p ∧ supp a ⊆ D ∧ Inv a := by
  unfold roBody
  split_ifs with h
  · exact Or.inr ⟨_, rfl, Classical.choose_spec h.2, h.1.1, h.1.2⟩
  · exact Or.inl ⟨rfl, h⟩

theorem proof_eg_roBody_funSupports :
    FunSupports (↑D : Set 𝔸) (roBody M sem D c Inv p) := by
  intro π hπ a
  by_cases ha : supp a ⊆ D
  · have e : π • a = a := smul_eq_of_fixes_supp fun b hb => hπ b (Finset.mem_coe.2 (ha hb))
    rw [e]
    rcases proof_eg_roBody_cases M sem D c Inv p a with ⟨h, -⟩ | ⟨z, hz, hle, -, -⟩
    · rw [h, Tree.smul_bot]
    · rw [hz]
      exact hle.valid'.sup π hπ
  · have ha' : ¬ supp (π • a) ⊆ D := by
      intro h
      apply ha
      intro b hb
      have h1 : π b ∈ supp (π • a) := by
        rw [supp_smul]
        exact Finset.mem_map_of_mem _ hb
      have h2 : π (π b) = π b := hπ _ (Finset.mem_coe.2 (h h1))
      have h3 : π b = b := π.toEmbedding.injective h2
      rw [← h3]
      exact h h1
    rcases proof_eg_roBody_cases M sem D c Inv p a with ⟨e1, -⟩ | ⟨z, -, -, h, -⟩
    · rcases proof_eg_roBody_cases M sem D c Inv p (π • a) with ⟨e2, -⟩ | ⟨z, -, -, h, -⟩
      · rw [e1, e2, Tree.smul_bot]
      · exact (ha' h).elim
    · exact (ha h).elim

theorem RoR.proof_eg_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hcs : FunSupports (↑sd : Set 𝔸) c) (hsd : sd ⊆ D)
    (hro : ∀ a, supp a ⊆ D → Inv a → RoR M sem D (c a) p)
    (hinv : HasStart S (Y ⊕ A) sem D p → ∀ a, supp a ⊆ D → Inv a → ∀ a',
      LeRet M sem D (c a) (Tree.ret (Sum.inr a')) p → Inv a')
    {a : A} (ha : supp a ⊆ D) (hm : Inv a) : RoR M sem D (Tree.dagger c a) p := by
  have hsupA : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    Machine.supports_ret_of_supp ha
  by_cases hs : HasStart S Y sem D p
  swap
  · refine RoR.of_not_hasStart hs fun π hπ => ?_
    rw [(hcs.mono (Finset.coe_subset.2 hsd)).dagger π hπ a,
      smul_eq_of_fixes_supp fun b hb => hπ b (Finset.mem_coe.2 (ha hb))]
  have hsA : HasStart S (Y ⊕ A) sem D p := hs.cast
  let c' := roBody M sem D c Inv p
  let J : Finset 𝔸 → Set (A × Part 𝔸 W Fml) := fun _ => {y | y.2 = p ∧ supp y.1 ⊆ D ∧ Inv y.1}
  have hle : ∀ a, supp a ⊆ D → Inv a → LeRet M sem D (c a) (c' a) p := by
    intro a ha hm
    show LeRet M sem D (c a) (roBody M sem D c Inv p a) p
    rcases proof_eg_roBody_cases M sem D c Inv p a with ⟨h, hn⟩ | ⟨z, hz, hle, -, -⟩
    · rw [h]
      rcases hro a ha hm with ⟨z, hz⟩ | h0
      · exact (hn ⟨⟨ha, hm⟩, z, hz⟩).elim
      · exact h0
    · rw [hz]
      exact hle
  have hv' : ∀ a, supp a ⊆ D → Inv a →
      ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D
        (c' a) p := by
    intro a ha hm
    rcases proof_eg_roBody_cases M sem D c Inv p a with ⟨h, -⟩ | ⟨z, hz, hle, -, -⟩
    · show ValidRuns M sem _ _ D (roBody M sem D c Inv p a) p
      rw [h]
      exact ValidRuns.bot _ _ D p
    · show ValidRuns M sem _ _ D (roBody M sem D c Inv p a) p
      rw [hz]
      refine ValidRuns.ret hle.valid'.sup fun D' _ => ?_
      cases z with
      | inl y => exact trivial
      | inr a' =>
        exact ⟨rfl, Machine.supported_ret_subset (Machine.supports_ret_inr.1 hle.valid'.sup),
          hinv hsA a ha hm a' hle⟩
  have hv : ∀ a, supp a ⊆ D → Inv a →
      ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D
        (c a) p := fun a ha hm =>
    LeR.validRuns hW (fun _ _ _ _ _ _ he => he) (hle a ha hm) (hv' a ha hm)
  have hmain : LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
    LeRet.dagger_runs hW hM hE hI hsem (J := J) (sd := D) (fun _ _ _ => Set.Subset.rfl)
      (hcs.mono (Finset.coe_subset.2 hsd)) proof_eg_roBody_funSupports
      (fun D' a p' hD _ hm => by
        obtain ⟨rfl, ha, hm⟩ := hm
        exact (hv a ha hm).mono hD)
      (fun D' a p' hD _ hm => by
        obtain ⟨rfl, ha, hm⟩ := hm
        exact (hv' a ha hm).mono hD)
      (fun D' a p' hD _ hm => by
        obtain ⟨rfl, ha, hm⟩ := hm
        exact (hle a ha hm).mono hD)
      subset_rfl hsupA ⟨rfl, ha, hm⟩
  rcases proof_eg_dagger_ret_or_bot (c := c') (fun x => by
      rcases proof_eg_roBody_cases M sem D c Inv p x with ⟨h, -⟩ | ⟨z, hz, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, hz⟩) a with h0 | ⟨y, hy⟩
  · rw [h0] at hmain
    exact Or.inr hmain
  · rw [hy] at hmain
    exact Or.inl ⟨y, hmain⟩

end Pool

end SSA
