module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRo.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRo.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

section Safe

variable {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {d : X → Tree (thrSigF 𝔸 Fml S).R Y}

theorem SafeDRev.proof_of_bind_segEnd {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h h' : W}
    {τ : Tok 𝔸 Fml} {e : Tree.End 𝔸 Fml S X}
    (hs : M.SafeDRev sem Q' Sp D (Tree.bind c d) (h, τ))
    (hx : M.SegEnd D (Tree.cut c) h D' e h') :
    ∀ x, e = Sum.inl x → M.SafeDRev sem Q' Sp D' (d x) (h', τ) := by
  generalize hT : Tree.cut c = T at hx
  induction hx generalizing c with
  | ret D z h =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_ret _ hT).elim
    · rw [Tree.cut_ret] at hT
      obtain rfl := Tree.ret_inj hT
      intro x' e
      obtain rfl := Sum.inl.inj e
      rwa [Tree.ret_bind] at hs
    · rw [Tree.cut_node] at hT
      exact (Tree.ret_ne_node _ _ _ hT.symm).elim
    · rw [Tree.cut_thr] at hT
      obtain rfl := Tree.ret_inj hT
      intro x' e
      cases e
  | @step D D' k₀ v₀ κ₀ h g w w' h₀ h₁ B b z hw ha hd hw' hrest ih =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_node _ _ hT).elim
    · rw [Tree.cut_ret] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim
    · rw [Tree.cut_node] at hT
      cases (Tree.node_act_inj hT : (⟨k, v⟩ : S.Act) = ⟨k₀, v₀⟩)
      obtain rfl := Tree.node_inj hT
      obtain ⟨h'', hj'', hR⟩ := (hs.unfold.base k₀ v₀ (fun r => Tree.bind (κ r) d)
        (Tree.bind_node _ _ _) g w hw).2 B b w' ha hd
      obtain rfl : h'' = h₀ := join_cancel hj'' hw'
      exact ih hR rfl
    · rw [Tree.cut_thr] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim

theorem SafeDRev.proof_of_bind_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (Y × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀) (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hd : FunSupports (↑D : Set 𝔸) d) (hnf : ¬ M.Faults (Tree.cut c) p.1) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) p.1)
    (hs : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c d) p) :
    M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D (d x) p := by
  obtain ⟨D', hend⟩ := hx.segEnd hE hW hP (Tree.supports_cut hc) hnf (join_emp p.1)
  have h1 : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D' (d x) p :=
    SafeDRev.proof_of_bind_segEnd (τ := p.2) hs hend x rfl
  rw [← Finset.union_eq_right.2 hend.subset] at h1
  exact (h1.forget_names hE hW hsem hQ hS
    (supports_cont_of_agree_inl hI hW hc (supp_fst_sub hp) hd hx) hp).conseq
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

end Safe

theorem SafeDTotRev.proof_not_diverges_cut (hE : M.Equivariant) (hI : M.NoInvent) {tot : Prop} (ht : tot)
    {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) :
    ∀ g w, Join p.1 g w → ¬ M.Diverges (Tree.cut c) w := by
  refine SafeDTotRev.induction
    (P := fun _ _ _ c p _ _ => ∀ g w, Join p.1 g w → ¬ M.Diverges (Tree.cut c) w) ?_ hs
  intro Q Sp D c p m O hF g w hj hdiv
  obtain ⟨I, hI0, hstep⟩ := hdiv.divD hE hI (Tree.supports_cut hF.sup) D
  rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · exact hF.bot rfl ht
  · rw [Tree.cut_ret] at hdiv
    exact M.not_diverges_ret hdiv
  · rcases hstep D _ w hI0 with h0 | ⟨B, c', w', hst, hd, hI'⟩
    · rw [Tree.cut_node] at h0
      exact Tree.bot_ne_node _ _ h0.symm
    · rw [Tree.cut_node] at hst
      obtain ⟨a', κ', O', b, e, hO, hmem, hsub, -, hdis, rfl⟩ := hst
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      obtain ⟨h', hj', -, hP⟩ :=
        (hF.base k v κ rfl g w hj).2.2 B b w' ⟨O', hO, hmem, hsub, hdis⟩ hd
      exact hP g w' hj' (DivD.diverges ⟨I, hI', hstep⟩)
  · rw [Tree.cut_thr] at hdiv
    exact M.not_diverges_ret hdiv

section Eq

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem TEqRev.proof_of_bot (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D) (hs : M.SafeDRev sem Q Sp D c p)
    (hs' : M.SafeDRev sem Q Sp D c' p) (h0 : M.AgreeNom D (Tree.cut c) ⊥ p.1)
    (h0' : M.AgreeNom D (Tree.cut c') ⊥ p.1) : M.TEqRev sem Q Sp D c c' p :=
  TEqRev.fold ⟨hp, hs, hs', RelNom.of_bot hE hI hW (Tree.supports_cut hs.supports)
    (Tree.supports_cut hs'.supports) (supp_fst_sub hp) h0 h0'⟩

theorem TEqRev.proof_bind_ret_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} (hQ : Monotone Q) (hSp : Monotone Sp)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {t' : Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hd : FunSupports (↑D : Set 𝔸) d) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) p.1)
    (hs : M.SafeDRev sem Q Sp D (Tree.bind c d) p) (ht : M.TEqRev sem Q Sp D (d x) t' p) :
    M.TEqRev sem Q Sp D (Tree.bind c d) t' p := by
  have hh := supp_fst_sub hp
  have hcc := Tree.supports_cut hc
  have hret : Supports (↑D : Set 𝔸) (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X)) :=
    supports_ret_of_supp (hx.supp_ret hI hW hcc hh)
  have hct' := Tree.supports_cut ht.unfold.safe'.supports
  have key : M.RelNom (fun G e e' h' => EndRel sem (M.TEqRev sem) Q Sp G e e' (h', p.2)) D
      (Tree.bind (Tree.cut c) (Tree.cutThen d))
      (Tree.bind (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X)) fun _ => Tree.cut t')
      p.1 := by
    refine RelNom.bind hE hI hW hcc hret hh (Tree.funSupports_cutThen hd) (funSupports_const hct')
      ((agreeNom_iff_relNom hE hI hW hcc hret hh).1 hx) ?_
    intro E _ D₂ q hD₂ _ _ _ B N e h₁ q₁ B' e' _ ex' hee
    subst hee
    obtain ⟨-, rfl, rfl⟩ := ex'.of_ret
    exact (ht.weaken (hD₂.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (fun _ _ h => hQ h) fun _ _ h => hSp h).unfold.seg
  rw [Tree.ret_bind] at key
  refine TEqRev.fold ⟨hp, hs, ht.unfold.safe', ?_⟩
  rw [Tree.cut_bind hc]
  exact key

end Eq

section Laws

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem TEqRev.proof_discard_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y}
    (hc : Supports (↑D : Set 𝔸) c) (hro : M.RoSeg D c p.1)
    (htot : ¬ M.Diverges (Tree.cut c) p.1)
    (hs : M.SafeDRev sem Q Sp D (Tree.bind c fun _ => r) p) (hs' : M.SafeDRev sem Q Sp D r p) :
    M.TEqRev sem Q Sp D (Tree.bind c fun _ => r) r p := by
  rcases hro.cases hE hW hP hc (supp_fst_sub hp) with h0 | ⟨x, hx⟩
  · exact (htot h0.diverges_of_bot).elim
  · exact TEqRev.proof_bind_ret_left hE hI hW hQ hSp hp hc (funSupports_const hs'.supports) hx hs
      (TEqRev.refl hI hW hQ hSp hp hs')

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  {Q₀ : Set (Z × Part 𝔸 W Fml)}
  {S₀ : Set (Part 𝔸 W Fml)} (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
  (hp : supp p ⊆ D)

include hE hI hW hP hsem hQ hS hp

theorem TEqRev.proof_duplicate_ro {c : Tree (thrSigF 𝔸 Fml S).R X}
    {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z} (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : M.RoSeg D c p.1)
    (hs : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hs' : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c fun x => r x x) p) :
    M.TEqRev sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p := by
  have hh := supp_fst_sub hp
  have hd₁ : FunSupports (↑D : Set 𝔸) fun x => Tree.bind c fun y => r x y :=
    funSupports_bind_snd hc hr
  have hd₂ : FunSupports (↑D : Set 𝔸) fun x => r x x := funSupports_diag hr
  rcases hro.cases hE hW hP hc hh with h0 | ⟨x, hx⟩
  · exact TEqRev.proof_of_bot hE hI hW hp hs hs' (cut_bind_bot hE hI hW hc hh hd₁ h0)
      (cut_bind_bot hE hI hW hc hh hd₂ h0)
  · have hnf := psiRo_safe hro.psi
    have hdx : FunSupports (↑D : Set 𝔸) fun y => r x y := fun π hπ y => by
      have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
      rwa [supports_of_agree_inl hI hW hc hh hx π hπ] at h1
    have s1 := SafeDRev.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc hd₁ hnf hx hs
    have s2 := SafeDRev.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc hd₂ hnf hx hs'
    have t0 := TEqRev.refl hI hW monotone_const monotone_const hp s2
    have t1 := TEqRev.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc hdx hx s1 t0
    have t2 := TEqRev.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc hd₁ hx hs t1
    exact (TEqRev.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc hd₂ hx hs'
      t2.symm).symm

theorem TEqRev.proof_commute_ro {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z} (hc₁ : Supports (↑D : Set 𝔸) c₁)
    (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : M.RoSeg D c₁ p.1)
    (hro₂ : M.RoSeg D c₂ p.1)
    (hs : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hs' : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    M.TEqRev sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p := by
  have hh := supp_fst_sub hp
  have hd₁ : FunSupports (↑D : Set 𝔸) fun x => Tree.bind c₂ fun y => r x y :=
    funSupports_bind_snd hc₂ hr
  have hd₂ : FunSupports (↑D : Set 𝔸) fun y => Tree.bind c₁ fun x => r x y :=
    funSupports_bind_fst hc₁ hr
  have hl : ∀ {x : X}, M.AgreeNom D (Tree.cut c₁) (Tree.ret (Sum.inl x)) p.1 →
      FunSupports (↑D : Set 𝔸) fun y => r x y := fun {x} hx π hπ y => by
    have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
    rwa [supports_of_agree_inl hI hW hc₁ hh hx π hπ] at h1
  have hrt : ∀ {y : Y}, M.AgreeNom D (Tree.cut c₂) (Tree.ret (Sum.inl y)) p.1 →
      FunSupports (↑D : Set 𝔸) fun x => r x y := fun {y} hy π hπ x => by
    have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
    rwa [supports_of_agree_inl hI hW hc₂ hh hy π hπ] at h1
  rcases hro₁.cases hE hW hP hc₁ hh with h0 | ⟨x, hx⟩
  · refine TEqRev.proof_of_bot hE hI hW hp hs hs' (cut_bind_bot hE hI hW hc₁ hh hd₁ h0) ?_
    rcases hro₂.cases hE hW hP hc₂ hh with h0' | ⟨y, hy⟩
    · exact cut_bind_bot hE hI hW hc₂ hh hd₂ h0'
    · exact (cut_bind_ret hE hI hW hc₂ hh hd₂ hy).trans
        (cut_bind_bot hE hI hW hc₁ hh (hrt hy) h0)
  · rcases hro₂.cases hE hW hP hc₂ hh with h0' | ⟨y, hy⟩
    · exact TEqRev.proof_of_bot hE hI hW hp hs hs'
        ((cut_bind_ret hE hI hW hc₁ hh hd₁ hx).trans (cut_bind_bot hE hI hW hc₂ hh (hl hx) h0'))
        (cut_bind_bot hE hI hW hc₂ hh hd₂ h0')
    · have hnf₁ := psiRo_safe hro₁.psi
      have hnf₂ := psiRo_safe hro₂.psi
      have s1 := SafeDRev.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc₁ hd₁ hnf₁ hx hs
      have s2 := SafeDRev.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc₂ (hl hx) hnf₂ hy s1
      have s3 := SafeDRev.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc₂ hd₂ hnf₂ hy hs'
      have t0 := TEqRev.refl hI hW monotone_const monotone_const hp s2
      have t1 := TEqRev.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc₂ (hl hx) hy s1 t0
      have t2 := TEqRev.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc₁ hd₁ hx hs t1
      have t3 := TEqRev.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc₁ (hrt hy) hx s3
        t2.symm
      exact (TEqRev.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc₂ hd₂ hy hs' t3).symm

end Laws

end Machine

end SSA
