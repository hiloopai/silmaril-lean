module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/SafeLoop.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X] {Y : Type} [Nominal 𝔸 Y]
  {E : XFam 𝔸 S Mem Fml}

theorem RSafeXF.proof_node_map {R₀ : RSafeRel 𝔸 S Mem Fml X} {R : RSafeRel 𝔸 S Mem Fml Y}
    {Q : RPostQ 𝔸 Mem Fml X} {Q' : RPostQ 𝔸 Mem Fml Y} {Sp Sp' : RPostS 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : RSafeXF MR semR E R₀ Q Sp D V (Tree.node a κ) p)
    (hstop : (V, p) ∈ Sp D → (V, p) ∈ Sp' D)
    (hmain : ∀ D' V' r p', D ⊆ D' → R₀ Q Sp D' V' (κ r) p' → R Q' Sp' D' V' (κ' r) p')
    (hchild : ∀ D' V' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ => ∅) (stopPost semR Qf) D' V' (κ r) p' →
      R (fun _ => ∅) (stopPost semR Qf) D' V' (κ' r) p') :
    RSafeXF MR semR E R Q' Sp' D V (Tree.node a κ') p where
  sup := hsup
  view := hF.view
  old ho := (hF.old fun k v κ₁ e => by
      obtain rfl := Tree.node_act_inj e
      exact ho k v _ rfl).node_map hsup hstop hmain hchild
  extra k v κ₁ C e hC := by
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact C.mono (fun D' V' b p' ⟨hD, h⟩ => hmain D' V' b p' hD h)
      (C.grow (hF.extra k v κ C rfl hC))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem xOld_ret (x : X) : XOld E (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
  xOld_of_not_base fun _ _ κ e => Tree.ret_ne_node _ _ κ e

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem xOld_bot : XOld E (⊥ : Tree (thrSigF 𝔸 Fml S).R X) :=
  xOld_of_not_base fun _ _ κ e => Tree.bot_ne_node _ κ e

theorem RSafeX.proof_dagger {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : RPostQ 𝔸 Mem Fml Y} {J : RPostQ 𝔸 Mem Fml X}
    {Sp : RPostS 𝔸 Mem Fml}
    (hc : ∀ D x V p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → supp (𝔸 := 𝔸) V ⊆ D →
      (x, V, p) ∈ J D → RSafeX MR semR E (fun D => sumPost (Q D) (J D)) Sp D V (c x) p)
    {D : Finset 𝔸} {x : X} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (x, V, p) ∈ J D) :
    RSafeX MR semR E Q Sp D V (Tree.dagger c x) p := by
  let res : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X) → Tree (thrSigF 𝔸 Fml S).R Y := fun e =>
    Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))
  -- the rest of a round, then the loop: of the thread of the loop, or of a child
  let R : RSafeRel 𝔸 S Mem Fml Y := fun Q' Sp' D V t k =>
    ∃ e, t = res e ∧ sc ⊆ D ∧
      ((Q = Q' ∧ Sp = Sp' ∧ RSafeX MR semR E (fun D => sumPost (Q D) (J D)) Sp D V e k) ∨
        RSafeX MR semR E (fun _ => ∅) Sp' D V e k)
  have hres : FunSupports (↑sc : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c)) := hcs.resume
  -- a node of a round
  have hnode : ∀ (Q₀ : RPostQ 𝔸 Mem Fml (Y ⊕ X)) Q' Sp' D V
      (a : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) k,
      sc ⊆ D → RSafeX MR semR E Q₀ Sp' D V (Tree.node a κ) k →
      (∀ D' V' r p', D ⊆ D' → RSafeX MR semR E Q₀ Sp' D' V' (κ r) p' →
        R Q' Sp' D' V' (res (κ r)) p') →
      RSafeXF MR semR E R Q' Sp' D V (res (Tree.node a κ)) k := by
    intro Q₀ Q' Sp' D V a κ k hscD he hmain
    have hsup := Tree.supports_bind he.supports hres
    rw [← Finset.coe_union, Tree.bind_node] at hsup
    show RSafeXF MR semR E R Q' Sp' D V (Tree.bind (Tree.node a κ) _) k
    rw [Tree.bind_node]
    exact he.unfold.proof_node_map (supports_mono (Finset.union_subset subset_rfl hscD) hsup) id hmain
      fun D' V' r p' Qf hD h => ⟨κ r, rfl, hscD.trans hD, Or.inr h⟩
  -- a round of a child
  have hchild : ∀ Q' Sp' D V e k, sc ⊆ D → RSafeX MR semR E (fun _ => ∅) Sp' D V e k →
      RSafeXF MR semR E R Q' Sp' D V (res e) k := by
    intro Q' Sp' D V e k hscD he
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · show RSafeXF MR semR E R Q' Sp' D V (Tree.bind ⊥ _) k
      rw [Tree.bot_bind]
      exact RSafeXF.of_old (rSafeDF_bot he.supp_view) xOld_bot
    · exact False.elim ((he.unfold.old (xOld_ret z)).ret z rfl)
    · exact hnode _ Q' Sp' D V a κ k hscD he fun D' V' r p' hD h =>
        ⟨κ r, rfl, hscD.trans hD, Or.inr h⟩
  -- a round that does not go back to the loop at once
  have aux : ∀ D V e k, sc ⊆ D →
      RSafeX MR semR E (fun D => sumPost (Q D) (J D)) Sp D V e k →
      (∀ x', e ≠ Tree.ret (Sum.inr x')) → RSafeXF MR semR E R Q Sp D V (res e) k := by
    intro D V e k hscD he hne
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · show RSafeXF MR semR E R Q Sp D V (Tree.bind ⊥ _) k
      rw [Tree.bot_bind]
      exact RSafeXF.of_old (rSafeDF_bot he.supp_view) xOld_bot
    · cases z with
      | inl y =>
        show RSafeXF MR semR E R Q Sp D V (Tree.bind (Tree.ret (Sum.inl y)) _) k
        rw [Tree.ret_bind]
        exact RSafeXF.of_old (rSafeDF_ret (Machine.supports_ret_inl.1 he.supports) he.supp_view
          ((he.unfold.old (xOld_ret _)).ret _ rfl)) (xOld_ret y)
      | inr x' => exact (hne x' rfl).elim
    · exact hnode _ Q Sp D V a κ k hscD he fun D' V' r p' hD h =>
        ⟨κ r, rfl, hscD.trans hD, Or.inl ⟨rfl, rfl, h⟩⟩
  refine RSafeX.coind (R := R) ?_ ⟨Tree.ret (Sum.inr x),
    (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm, hsc,
    Or.inl ⟨rfl, rfl, rSafeX_ret_iff.2 ⟨Machine.supports_ret_inr.2 hx, hV, hm⟩⟩⟩
  rintro Q' Sp' D V t k ⟨e, rfl, hscD, (⟨rfl, rfl, he⟩ | he)⟩
  · by_cases hne : ∀ x', e ≠ Tree.ret (Sum.inr x')
    · exact aux D V e k hscD he hne
    · obtain ⟨x', rfl⟩ : ∃ x', e = Tree.ret (Sum.inr x') := by
        by_contra hcon
        exact hne fun x' e' => hcon ⟨x', e'⟩
      have e0 : res (Tree.ret (Sum.inr x')) = Tree.dagger c x' := Tree.ret_bind _ _
      have hx' : Supports (↑D : Set 𝔸) (Tree.ret x' : Tree (thrSigF 𝔸 Fml S).R X) :=
        Machine.supports_ret_inr.1 he.supports
      have hVD : supp (𝔸 := 𝔸) V ⊆ D := he.supp_view
      have hm' : (x', V, k) ∈ J D := (he.unfold.old (xOld_ret _)).ret _ rfl
      by_cases hb : Tree.dagger c x' = ⊥
      · rw [e0, hb]
        exact RSafeXF.of_old (rSafeDF_bot hVD) xOld_bot
      · obtain ⟨x'', hsil, hnr, heq⟩ := Tree.dagger_ne_bot hb
        have hinv : ∀ {x₁ x₂ : X}, Tree.Silent c x₁ x₂ →
            Supports (↑D : Set 𝔸) (Tree.ret x₁ : Tree (thrSigF 𝔸 Fml S).R X) →
            (x₁, V, k) ∈ J D →
            Supports (↑D : Set 𝔸) (Tree.ret x₂ : Tree (thrSigF 𝔸 Fml S).R X) ∧
              (x₂, V, k) ∈ J D := by
          intro x₁ x₂ hs
          induction hs with
          | refl x => exact fun h1 h2 => ⟨h1, h2⟩
          | step h1 _ ih =>
            intro hs1 hm1
            have := hc D _ V k hscD hs1 hVD hm1
            rw [h1] at this
            exact ih (Machine.supports_ret_inr.1 this.supports)
              ((this.unfold.old (xOld_ret _)).ret _ rfl)
        obtain ⟨hx'', hm''⟩ := hinv hsil hx' hm'
        rw [e0, heq, Tree.dagger_fix]
        exact aux D V (c x'') k hscD (hc D x'' V k hscD hx'' hVD hm'') hnr
  · exact hchild Q' Sp' D V e k hscD he

end RAV

end SSA
