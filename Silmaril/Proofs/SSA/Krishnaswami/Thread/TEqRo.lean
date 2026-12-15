module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRo.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section NoExit

variable {X' : Type u} [Nominal 𝔸 X'] {s : Finset 𝔸} {h : W}

theorem RelHalf.proof_of_no_exit {ρ ρ' : Finset 𝔸 → X → X' → W → Prop}
    {ρ₀ : Finset 𝔸 → X → X → W → Prop} {c : Tree S.R X} {c' : Tree S.R X'}
    (r : M.RelHalf ρ s c c' h) (r0 : M.RelHalf ρ₀ s c ⊥ h) : M.RelHalf ρ' s c c' h :=
  ⟨fun E _ D q hsD hN hq hf B N x h' q'' e _ => by
      obtain ⟨B', x', e', -, -⟩ := r0.exits E D q hsD hN hq hf B N x h' q'' e ∅
      exact (AExits.not_bot e').elim,
    r.covers, r.divAt, r.infs⟩

theorem RelNom.proof_of_bot {ρ : Finset 𝔸 → X → X → W → Prop} (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {c c' : Tree S.R X} (hc : Supports (↑s : Set 𝔸) c)
    (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (h0 : M.AgreeNom s c ⊥ h)
    (h0' : M.AgreeNom s c' ⊥ h) : M.RelNom ρ s c c' h := by
  have hb : Supports (↑s : Set 𝔸) (⊥ : Tree S.R X) := fun π _ => Tree.smul_bot π
  have r := (agreeNom_iff_relNom hE hI hW hc hc' hh).1 (h0.trans h0'.symm)
  have r0 := (agreeNom_iff_relNom hE hI hW hc hb hh).1 h0
  have r0' := (agreeNom_iff_relNom hE hI hW hc' hb hh).1 h0'
  exact ⟨r.left.proof_of_no_exit r0.left, r.right.proof_of_no_exit r0'.left⟩

end NoExit

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

section Cut

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
  {h : W}

theorem proof_cut_bind_bot (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) (hd : FunSupports (↑D : Set 𝔸) d)
    (h0 : M.AgreeNom D (Tree.cut c) ⊥ h) : M.AgreeNom D (Tree.cut (Tree.bind c d)) ⊥ h := by
  rw [Tree.cut_bind hc]
  exact AgreeNom.bind_bot_left hE hI hW (Tree.supports_cut hc) hh (Tree.funSupports_cutThen hd) h0

theorem proof_cut_bind_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) (hd : FunSupports (↑D : Set 𝔸) d) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) h) :
    M.AgreeNom D (Tree.cut (Tree.bind c d)) (Tree.cut (d x)) h := by
  rw [Tree.cut_bind hc]
  exact AgreeNom.bind_ret_left hE hI hW (Tree.supports_cut hc) hh (Tree.funSupports_cutThen hd) hx

theorem proof_supports_of_agree_inl (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) h) : Supports (↑D : Set 𝔸) x := by
  have h1 := Tree.supports_ret_iff.1
    (supports_ret_of_supp (S := S) (hx.supp_ret hI hW (Tree.supports_cut hc) hh))
  intro π hπ
  have h2 := h1 π hπ
  rw [Sum.smul_inl] at h2
  exact Sum.inl.inj h2

theorem proof_supports_cont_of_agree_inl (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) (hd : FunSupports (↑D : Set 𝔸) d) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) h) : Supports (↑D : Set 𝔸) (d x) :=
  fun π hπ => by rw [hd π hπ, proof_supports_of_agree_inl hI hW hc hh hx π hπ]

end Cut

section Safe

variable {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {d : X → Tree (thrSigF 𝔸 Fml S).R Y}

theorem SafeD.proof_of_bind_segEnd {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h h' : W}
    {τ : Tok 𝔸 Fml} {e : Tree.End 𝔸 Fml S X}
    (hs : M.SafeD sem Q' Sp D (Tree.bind c d) (h, τ))
    (hx : M.SegEnd D (Tree.cut c) h D' e h') :
    ∀ x, e = Sum.inl x → M.SafeD sem Q' Sp D' (d x) (h', τ) := by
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

theorem SafeD.proof_of_bind_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (Y × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀) (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hd : FunSupports (↑D : Set 𝔸) d) (hnf : ¬ M.Faults (Tree.cut c) p.1) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) p.1)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c d) p) :
    M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D (d x) p := by
  obtain ⟨D', hend⟩ := hx.segEnd hE hW hP (Tree.supports_cut hc) hnf (join_emp p.1)
  have h1 : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D' (d x) p :=
    SafeD.proof_of_bind_segEnd (τ := p.2) hs hend x rfl
  rw [← Finset.union_eq_right.2 hend.subset] at h1
  exact (h1.forget_names hE hW hsem hQ hS
    (proof_supports_cont_of_agree_inl hI hW hc (supp_fst_sub hp) hd hx) hp).conseq
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

end Safe

theorem SafeDTot.proof_not_diverges_cut (hE : M.Equivariant) (hI : M.NoInvent) {tot : Prop} (ht : tot)
    {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) :
    ∀ g w, Join p.1 g w → ¬ M.Diverges (Tree.cut c) w := by
  refine SafeDTot.induction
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

theorem TEq.proof_of_bot (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D) (hs : M.SafeD sem Q Sp D c p)
    (hs' : M.SafeD sem Q Sp D c' p) (h0 : M.AgreeNom D (Tree.cut c) ⊥ p.1)
    (h0' : M.AgreeNom D (Tree.cut c') ⊥ p.1) : M.TEq sem Q Sp D c c' p :=
  TEq.fold ⟨hp, hs, hs', RelNom.proof_of_bot hE hI hW (Tree.supports_cut hs.supports)
    (Tree.supports_cut hs'.supports) (supp_fst_sub hp) h0 h0'⟩

theorem TEq.proof_bind_ret_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} (hQ : Monotone Q) (hSp : Monotone Sp)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {t' : Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hd : FunSupports (↑D : Set 𝔸) d) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) p.1)
    (hs : M.SafeD sem Q Sp D (Tree.bind c d) p) (ht : M.TEq sem Q Sp D (d x) t' p) :
    M.TEq sem Q Sp D (Tree.bind c d) t' p := by
  have hh := supp_fst_sub hp
  have hcc := Tree.supports_cut hc
  have hret : Supports (↑D : Set 𝔸) (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X)) :=
    supports_ret_of_supp (hx.supp_ret hI hW hcc hh)
  have hct' := Tree.supports_cut ht.unfold.safe'.supports
  have key : M.RelNom (fun G e e' h' => EndRel sem (M.TEq sem) Q Sp G e e' (h', p.2)) D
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
  refine TEq.fold ⟨hp, hs, ht.unfold.safe', ?_⟩
  rw [Tree.cut_bind hc]
  exact key

end Eq

theorem RoSeg.proof_cases (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} (hc : Supports (↑D : Set 𝔸) c)
    (hh : supp h ⊆ D) (hro : M.RoSeg D c h) :
    M.AgreeNom D (Tree.cut c) ⊥ h ∨
      ∃ x : X, M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) h := by
  have h1 := hro.psi.roAt
  rw [Finset.union_eq_left.2 hh] at h1
  rcases h1 with h0 | ⟨e, he⟩
  · exact Or.inl h0
  · obtain ⟨D', hend⟩ :=
      he.segEnd hE hW hP (Tree.supports_cut hc) (psiRo_safe hro.psi) (join_emp h)
    obtain ⟨x, rfl⟩ := hro.exit D' e h hend
    exact Or.inr ⟨x, he⟩

section Laws

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem TEq.proof_discard_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y}
    (hc : Supports (↑D : Set 𝔸) c) (hro : M.RoSeg D c p.1)
    (htot : ¬ M.Diverges (Tree.cut c) p.1)
    (hs : M.SafeD sem Q Sp D (Tree.bind c fun _ => r) p) (hs' : M.SafeD sem Q Sp D r p) :
    M.TEq sem Q Sp D (Tree.bind c fun _ => r) r p := by
  rcases hro.proof_cases hE hW hP hc (supp_fst_sub hp) with h0 | ⟨x, hx⟩
  · exact (htot h0.diverges_of_bot).elim
  · exact TEq.proof_bind_ret_left hE hI hW hQ hSp hp hc (funSupports_const hs'.supports) hx hs
      (TEq.refl hI hW hsemL hQ hSp hp hL hs')

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) {Q₀ : Set (Z × Part 𝔸 W Fml)}
  {S₀ : Set (Part 𝔸 W Fml)} (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
  (hp : supp p ⊆ D) (hL : LocksPrecise sem p)

include hE hI hW hP hsem hsemL hQ hS hp hL

theorem TEq.proof_duplicate_ro {c : Tree (thrSigF 𝔸 Fml S).R X}
    {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z} (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : M.RoSeg D c p.1)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hs' : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c fun x => r x x) p) :
    M.TEq sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p := by
  have hh := supp_fst_sub hp
  have hd₁ : FunSupports (↑D : Set 𝔸) fun x => Tree.bind c fun y => r x y :=
    funSupports_bind_snd hc hr
  have hd₂ : FunSupports (↑D : Set 𝔸) fun x => r x x := funSupports_diag hr
  rcases hro.proof_cases hE hW hP hc hh with h0 | ⟨x, hx⟩
  · exact TEq.proof_of_bot hE hI hW hp hs hs' (proof_cut_bind_bot hE hI hW hc hh hd₁ h0)
      (proof_cut_bind_bot hE hI hW hc hh hd₂ h0)
  · have hnf := psiRo_safe hro.psi
    have hdx : FunSupports (↑D : Set 𝔸) fun y => r x y := fun π hπ y => by
      have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
      rwa [proof_supports_of_agree_inl hI hW hc hh hx π hπ] at h1
    have s1 := SafeD.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc hd₁ hnf hx hs
    have s2 := SafeD.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc hd₂ hnf hx hs'
    have t0 := TEq.refl hI hW hsemL monotone_const monotone_const hp hL s2
    have t1 := TEq.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc hdx hx s1 t0
    have t2 := TEq.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc hd₁ hx hs t1
    exact (TEq.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc hd₂ hx hs'
      t2.symm).symm

theorem TEq.proof_commute_ro {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z} (hc₁ : Supports (↑D : Set 𝔸) c₁)
    (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : M.RoSeg D c₁ p.1)
    (hro₂ : M.RoSeg D c₂ p.1)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hs' : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    M.TEq sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p := by
  have hh := supp_fst_sub hp
  have hd₁ : FunSupports (↑D : Set 𝔸) fun x => Tree.bind c₂ fun y => r x y :=
    funSupports_bind_snd hc₂ hr
  have hd₂ : FunSupports (↑D : Set 𝔸) fun y => Tree.bind c₁ fun x => r x y :=
    funSupports_bind_fst hc₁ hr
  have hl : ∀ {x : X}, M.AgreeNom D (Tree.cut c₁) (Tree.ret (Sum.inl x)) p.1 →
      FunSupports (↑D : Set 𝔸) fun y => r x y := fun {x} hx π hπ y => by
    have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
    rwa [proof_supports_of_agree_inl hI hW hc₁ hh hx π hπ] at h1
  have hrt : ∀ {y : Y}, M.AgreeNom D (Tree.cut c₂) (Tree.ret (Sum.inl y)) p.1 →
      FunSupports (↑D : Set 𝔸) fun x => r x y := fun {y} hy π hπ x => by
    have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
    rwa [proof_supports_of_agree_inl hI hW hc₂ hh hy π hπ] at h1
  rcases hro₁.proof_cases hE hW hP hc₁ hh with h0 | ⟨x, hx⟩
  · refine TEq.proof_of_bot hE hI hW hp hs hs' (proof_cut_bind_bot hE hI hW hc₁ hh hd₁ h0) ?_
    rcases hro₂.proof_cases hE hW hP hc₂ hh with h0' | ⟨y, hy⟩
    · exact proof_cut_bind_bot hE hI hW hc₂ hh hd₂ h0'
    · exact (proof_cut_bind_ret hE hI hW hc₂ hh hd₂ hy).trans
        (proof_cut_bind_bot hE hI hW hc₁ hh (hrt hy) h0)
  · rcases hro₂.proof_cases hE hW hP hc₂ hh with h0' | ⟨y, hy⟩
    · exact TEq.proof_of_bot hE hI hW hp hs hs'
        ((proof_cut_bind_ret hE hI hW hc₁ hh hd₁ hx).trans (proof_cut_bind_bot hE hI hW hc₂ hh (hl hx) h0'))
        (proof_cut_bind_bot hE hI hW hc₂ hh hd₂ h0')
    · have hnf₁ := psiRo_safe hro₁.psi
      have hnf₂ := psiRo_safe hro₂.psi
      have s1 := SafeD.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc₁ hd₁ hnf₁ hx hs
      have s2 := SafeD.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc₂ (hl hx) hnf₂ hy s1
      have s3 := SafeD.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc₂ hd₂ hnf₂ hy hs'
      have t0 := TEq.refl hI hW hsemL monotone_const monotone_const hp hL s2
      have t1 := TEq.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc₂ (hl hx) hy s1 t0
      have t2 := TEq.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc₁ hd₁ hx hs t1
      have t3 := TEq.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc₁ (hrt hy) hx s3
        t2.symm
      exact (TEq.proof_bind_ret_left hE hI hW monotone_const monotone_const hp hc₂ hd₂ hy hs' t3).symm

end Laws

end Machine

end SSA
