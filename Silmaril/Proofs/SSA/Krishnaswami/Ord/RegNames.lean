module

public import Silmaril.SSA.Krishnaswami.Ord.RegNames.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

section Names

variable {T : S.Ty → Type} {Γ₁ Γ₂ Γ₃ : Ctx S} {ν₁ : ∀ ⦃A : S.Ty⦄, Var Γ₁ A → T A}
  {ν₂ : ∀ ⦃A : S.Ty⦄, Var Γ₂ A → T A} {ν₃ : ∀ ⦃A : S.Ty⦄, Var Γ₃ A → T A}

theorem proof_exists_NP (h : names ν₁ ⊆ names ν₂) : ∃ σ : Ren Γ₁ Γ₂, NP ν₁ ν₂ σ := by
  have h' : ∀ (A : S.Ty) (x : Var Γ₁ A), ∃ y : Var Γ₂ A, ν₂ y = ν₁ x := fun A x =>
    h (show (⟨A, ν₁ x⟩ : (A : S.Ty) × T A) ∈ names ν₁ from ⟨x, rfl⟩)
  choose σ hσ using h'
  exact ⟨fun A x => σ A x, fun A x => hσ A x⟩

end Names

section Ch

variable {N₀ N₁ N₂ R : Ctx S}

theorem proof_catCh_appL (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var N₀ A)
    (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var N₀ A) {A : S.Ty} (y : Var N₂ A) :
    catCh ch₂ ch₁ y.appL = ch₂ y :=
  SSA.Ord.Var.appCases_appL N₂ _ _ y

theorem proof_catCh_appR (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var N₀ A)
    (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var N₀ A) {A : S.Ty} (x : Var N₁ A) :
    catCh ch₂ ch₁ (Var.appR N₂ x) = ch₁ x :=
  SSA.Ord.Var.appCases_appR N₂ _ _ x

end Ch

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L}

section Lab

variable {Ks Ks' C C' N₁ N₂ : Ctx S}

theorem proof_labName_appL (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
    (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) {A : S.Ty} (c : Var C A) :
    P.labName C ch ν c.appL = .blk (ch c) :=
  SSA.Ord.Var.appCases_appL C _ _ c

theorem proof_labName_appR (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
    (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) {A : S.Ty} (k : Var Ks A) :
    P.labName C ch ν (Var.appR C k) = ν k :=
  SSA.Ord.Var.appCases_appR C _ _ k

theorem proof_NP_appLift {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {ν' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A}
    {lam : Ren Ks Ks'} (h : NP ν ν' lam) :
    NP (P.labName C ch ν) (P.labName C ch ν') (Ren.appLift C lam) := by
  intro A x
  rcases Var.app_cases C x with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · rw [Ren.appLift_appL, proof_labName_appL, proof_labName_appL]
  · rw [Ren.appLift_appR, proof_labName_appR, proof_labName_appR]
    exact h k

theorem proof_NP_appMap {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A} (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A)
    {π : Ren C C'} (hπ : ∀ ⦃A : S.Ty⦄ (c : Var C A), ch' (π c) = ch c) :
    NP (P.labName C ch ν) (P.labName C' ch' ν) (Ren.appMap Ks π) := by
  intro A x
  rcases Var.app_cases C x with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · rw [Ren.appMap_appL, proof_labName_appL, proof_labName_appL, hπ]
  · rw [Ren.appMap_appR, proof_labName_appR, proof_labName_appR]

theorem proof_NP_assocInv (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var P.N A)
    (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var P.N A) (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) :
    NP (P.labName N₂ ch₂ (P.labName N₁ ch₁ ν)) (P.labName (N₂ ++ N₁) (catCh ch₂ ch₁) ν)
      (Ren.assocInv N₂) := by
  intro A x
  rcases Var.app_cases N₂ x with ⟨y, rfl⟩ | ⟨x, rfl⟩
  · rw [Ren.assocInv_appL, proof_labName_appL, proof_labName_appL, proof_catCh_appL]
  · rcases Var.app_cases N₁ x with ⟨x, rfl⟩ | ⟨k, rfl⟩
    · rw [Ren.assocInv_appR_appL, proof_labName_appL, proof_labName_appR, proof_labName_appL, proof_catCh_appR]
    · rw [Ren.assocInv_appR_appR, proof_labName_appR, proof_labName_appR, proof_labName_appR]

theorem proof_NP_assoc (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var P.N A)
    (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var P.N A) (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) :
    NP (P.labName (N₂ ++ N₁) (catCh ch₂ ch₁) ν) (P.labName N₂ ch₂ (P.labName N₁ ch₁ ν))
      (Ren.assoc N₂) := by
  intro A x
  rcases Var.app_cases (N₂ ++ N₁) x with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · rcases Var.app_cases N₂ y with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · rw [Ren.assoc_appL_appL, proof_labName_appL, proof_labName_appL, proof_catCh_appL]
    · rw [Ren.assoc_appL_appR, proof_labName_appR, proof_labName_appL, proof_labName_appL, proof_catCh_appR]
  · rw [Ren.assoc_appR, proof_labName_appR, proof_labName_appR, proof_labName_appR]

theorem proof_Inj_labName {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A}
    (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c') (hν : Inj ν)
    (hd : ∀ ⦃A : S.Ty⦄ (c : Var C A) (k : Var Ks A), ν k ≠ .blk (ch c)) :
    Inj (P.labName C ch ν) := by
  intro A x y h
  rcases Var.app_cases C x with ⟨c, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases Var.app_cases C y with ⟨c', rfl⟩ | ⟨k', rfl⟩
  · rw [proof_labName_appL, proof_labName_appL] at h
    rw [hinj c c' (GLab.blk.inj h)]
  · rw [proof_labName_appL, proof_labName_appR] at h
    exact absurd h.symm (hd c k')
  · rw [proof_labName_appL, proof_labName_appR] at h
    exact absurd h (hd c' k)
  · rw [proof_labName_appR, proof_labName_appR] at h
    rw [hν k k' h]

end Lab

section Scope

variable {Γs Γs' : Ctx S}

theorem proof_scopeName_extR (n : P.Node) (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) {A : S.Ty}
    (y : Var (P.bnd n) A) : P.scopeName n ν (Var.extR y) = .bnd n y := by
  simp only [scopeName, Var.extSplit_extR]

theorem proof_scopeName_extL_appL (n : P.Node) (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) {A : S.Ty}
    (e : Var (ent n) A) : P.scopeName n ν (Var.extL e.appL) = P.entName n e := by
  simp only [scopeName, Var.extSplit_extL]
  exact SSA.Ord.Var.appCases_appL (ent n) _ _ e

theorem proof_scopeName_extL_appR (n : P.Node) (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) {A : S.Ty}
    (x : Var Γs A) : P.scopeName n ν (Var.extL (Var.appR (ent n) x)) = ν x := by
  simp only [scopeName, Var.extSplit_extL]
  exact SSA.Ord.Var.appCases_appR (ent n) _ _ x

theorem proof_NP_scope (n : P.Node) {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    {ν' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {σ : Ren Γs Γs'} (h : NP ν ν' σ) :
    NP (P.scopeName n ν) (P.scopeName n ν') (extLift (P.bnd n) (Ren.appLift (ent n) σ)) := by
  intro A x
  rcases Var.ext_cases (P.bnd n) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [extLift_extL]
    rcases Var.app_cases (ent n) y with ⟨e, rfl⟩ | ⟨z, rfl⟩
    · rw [Ren.appLift_appL, proof_scopeName_extL_appL, proof_scopeName_extL_appL]
    · rw [Ren.appLift_appR, proof_scopeName_extL_appR, proof_scopeName_extL_appR]
      exact h z
  · rw [extLift_extR, proof_scopeName_extR, proof_scopeName_extR]

theorem proof_ent_var_eq (n : P.Node) {A : S.Ty} (e e' : Var (ent n) A) : e = e' := by
  rcases n with _ | ⟨B, ℓ⟩
  · cases e
  · cases e with
    | s e => cases e
    | z =>
      cases e' with
      | z => rfl
      | s e' => cases e'

theorem proof_entName_ne_bnd (n m : P.Node) {A : S.Ty} (e : Var (ent n) A) (y : Var (P.bnd m) A) :
    P.entName n e ≠ .bnd m y := by
  rcases n with _ | ⟨B, ℓ⟩
  · cases e
  · cases e with
    | s e => cases e
    | z => intro h; cases h

theorem proof_Inj_scopeName (n : P.Node) {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} (hν : Inj ν)
    (hd : Disjoint (names ν) (P.flow.bound n)) : Inj (P.scopeName n ν) := by
  have hd' : ∀ ⦃A : S.Ty⦄ (x : Var Γs A),
      (⟨A, ν x⟩ : (A : S.Ty) × P.VarName A) ∉ P.flow.bound n :=
    fun A x hx => Set.disjoint_left.1 hd ⟨x, rfl⟩ hx
  intro A x y h
  rcases Var.ext_cases (P.bnd n) x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases Var.ext_cases (P.bnd n) y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases Var.app_cases (ent n) x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases Var.app_cases (ent n) y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [proof_ent_var_eq n x y]
    · rw [proof_scopeName_extL_appL, proof_scopeName_extL_appR] at h
      exact absurd (.inr ⟨x, h⟩) (hd' y)
    · rw [proof_scopeName_extL_appL, proof_scopeName_extL_appR] at h
      exact absurd (.inr ⟨y, h.symm⟩) (hd' x)
    · rw [proof_scopeName_extL_appR, proof_scopeName_extL_appR] at h
      rw [hν x y h]
  · rw [proof_scopeName_extR] at h
    rcases Var.app_cases (ent n) x with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [proof_scopeName_extL_appL] at h
      exact absurd h (proof_entName_ne_bnd n n x y)
    · rw [proof_scopeName_extL_appR] at h
      exact absurd (.inl ⟨y, h.symm⟩) (hd' x)
  · rw [proof_scopeName_extR] at h
    rcases Var.app_cases (ent n) y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [proof_scopeName_extL_appL] at h
      exact absurd h.symm (proof_entName_ne_bnd n n y x)
    · rw [proof_scopeName_extL_appR] at h
      exact absurd (.inl ⟨x, h⟩) (hd' y)
  · rw [proof_scopeName_extR, proof_scopeName_extR] at h
    cases h
    rfl

end Scope

variable {keep : Lab P.N → Prop}

section Enum

variable {C C' N₁ N₂ R Ks : Ctx S} {X X₁ X₂ : Set (P.KLab keep)}

theorem Enum.proof_map {X' : Set (P.KLab keep)} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A} (h : Enum C ch X) (h' : Enum C' ch' X')
    (hsub : X ⊆ X') : ∃ π : Ren C C', ∀ ⦃A : S.Ty⦄ (c : Var C A), ch' (π c) = ch c := by
  have key : ∀ (A : S.Ty) (c : Var C A), ∃ c' : Var C' A, ch' c' = ch c := fun A c => by
    obtain ⟨hk, hX⟩ := h.mem c
    exact h'.surj _ (hsub hX)
  choose π hπ using key
  exact ⟨fun A c => π A c, fun A c => hπ A c⟩

theorem Enum.proof_cat {ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var P.N A}
    {ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var P.N A} (h₂ : Enum N₂ ch₂ X₂) (h₁ : Enum N₁ ch₁ X₁)
    (hd : Disjoint X₂ X₁) : Enum (N₂ ++ N₁) (catCh ch₂ ch₁) (X₂ ∪ X₁) := by
  refine ⟨fun A x y h => ?_, fun A x => ?_, fun x hx => ?_⟩
  · rcases Var.app_cases N₂ x with ⟨c, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases Var.app_cases N₂ y with ⟨c', rfl⟩ | ⟨k', rfl⟩
    · rw [proof_catCh_appL, proof_catCh_appL] at h
      rw [h₂.inj c c' h]
    · rw [proof_catCh_appL, proof_catCh_appR] at h
      obtain ⟨hk, hX⟩ := h₂.mem c
      obtain ⟨hk', hX'⟩ := h₁.mem k'
      exact absurd hX' (Set.disjoint_left.1 hd (by simpa only [h] using hX))
    · rw [proof_catCh_appL, proof_catCh_appR] at h
      obtain ⟨hk, hX⟩ := h₂.mem c'
      obtain ⟨hk', hX'⟩ := h₁.mem k
      exact absurd hX' (Set.disjoint_left.1 hd (by simpa only [h] using hX))
    · rw [proof_catCh_appR, proof_catCh_appR] at h
      rw [h₁.inj k k' h]
  · rcases Var.app_cases N₂ x with ⟨c, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨hk, hX⟩ := h₂.mem c
      exact ⟨by rw [proof_catCh_appL]; exact hk, .inl (by simpa only [proof_catCh_appL] using hX)⟩
    · obtain ⟨hk, hX⟩ := h₁.mem k
      exact ⟨by rw [proof_catCh_appR]; exact hk, .inr (by simpa only [proof_catCh_appR] using hX)⟩
  · rcases hx with hx | hx
    · obtain ⟨c, hc⟩ := h₂.surj x hx
      exact ⟨c.appL, by rw [proof_catCh_appL, hc]⟩
    · obtain ⟨c, hc⟩ := h₁.surj x hx
      exact ⟨Var.appR N₂ c, by rw [proof_catCh_appR, hc]⟩

theorem Enum.proof_cons {ch : ∀ ⦃A : S.Ty⦄, Var R A → Var P.N A} (h : Enum R ch X) (b : P.KLab keep)
    (hb : b ∉ X) : Enum (b.1.1 :: R) (consCh b.1.2 ch) (insert b X) := by
  obtain ⟨⟨B, ℓ⟩, hkb⟩ := b
  refine ⟨fun A x y hxy => ?_, fun A x => ?_, fun x hx => ?_⟩
  · cases x with
    | z =>
      cases y with
      | z => rfl
      | s y =>
        obtain ⟨hk, hX⟩ := h.mem y
        have hxy' : ℓ = ch y := hxy
        have he : (⟨⟨B, ℓ⟩, hkb⟩ : P.KLab keep) = ⟨⟨B, ch y⟩, hk⟩ :=
          Subtype.ext (congrArg (Sigma.mk B) hxy')
        exact absurd (he ▸ hX) hb
    | s x =>
      cases y with
      | z =>
        obtain ⟨hk, hX⟩ := h.mem x
        have hxy' : ch x = ℓ := hxy
        have he : (⟨⟨B, ℓ⟩, hkb⟩ : P.KLab keep) = ⟨⟨B, ch x⟩, hk⟩ :=
          Subtype.ext (congrArg (Sigma.mk B) hxy'.symm)
        exact absurd (he ▸ hX) hb
      | s y => rw [h.inj x y hxy]
  · cases x with
    | z => exact ⟨hkb, .inl rfl⟩
    | s x =>
      obtain ⟨hk, hX⟩ := h.mem x
      exact ⟨hk, .inr hX⟩
  · rcases hx with rfl | hx
    · exact ⟨.z, rfl⟩
    · obtain ⟨c, hc⟩ := h.surj x hx
      exact ⟨.s c, hc⟩

theorem Enum.proof_names_labName {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (h : Enum C ch X)
    (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) :
    names (P.labName C ch ν) = names ν ∪ (P.flowOn keep).lab '' X := by
  rw [Iface.names_labName]
  congr 1
  ext ⟨A, w⟩
  constructor
  · intro hw
    obtain ⟨c, hc⟩ := mem_names.1 hw
    subst hc
    obtain ⟨hk, hX⟩ := h.mem c
    exact ⟨_, hX, rfl⟩
  · rintro ⟨⟨⟨B, ℓ⟩, hb⟩, hX, heq⟩
    obtain ⟨c, hc⟩ : ∃ c : Var C B, ch c = ℓ := h.surj _ hX
    subst hc
    cases heq
    exact ⟨c, rfl⟩

theorem Enum.proof_inj_labName {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (h : Enum C ch X)
    {ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} (hν : Inj ν)
    (hd : ∀ x ∈ X, (P.flowOn keep).lab x ∉ names ν) : Inj (P.labName C ch ν) := by
  refine proof_Inj_labName h.inj hν fun A c k hk => ?_
  obtain ⟨hkc, hX⟩ := h.mem c
  exact hd _ hX ⟨k, hk⟩

end Enum

section Good

variable {Γ₀ K₀ K₁ C : Ctx S} {par : P.KLab keep → Option (P.KLab keep)}

theorem Good.proof_child {n : Option (P.KLab keep)} {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A}
    {νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A} (hroot : Rooted par) (hg : Good par n ν₀ νK₀)
    {x : P.KLab keep} (hx : par x = n) {νK₁ : ∀ ⦃A : S.Ty⦄, Var K₁ A → P.LabName A}
    (hinj : Inj νK₁)
    (hK₁ : ∀ c, SAnc par (some x) (some c) → (P.flowOn keep).lab c ∉ names νK₁) :
    Good par (some x) (P.scopeName (n.map Subtype.val) ν₀) νK₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  have hnx : Anc par n (some x) := .step (hx ▸ .refl _)
  refine ⟨proof_Inj_scopeName _ h1 (h3 n (.refl _)), hinj, fun m hm => ?_, hK₁⟩
  rw [names_scopeName, Set.disjoint_union_left]
  refine ⟨h3 m (hnx.trans hm), Set.disjoint_left.2 fun v hv hv' => ?_⟩
  have hnm : n = m := (P.flowOn keep).bound_disj hv hv'
  subst hnm
  have hs : SAnc par (some x) (some x) := by
    show Anc par (some x) (par x)
    rw [hx]
    exact hm
  exact hroot.sanc_irrefl _ hs

theorem Good.proof_child_dom {n : Option (P.KLab keep)} {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A}
    {νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A} (hroot : Rooted par) (hg : Good par n ν₀ νK₀)
    {x : P.KLab keep} (hx : par x = n) {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    (hE : Enum C ch {y | par y = n}) :
    Good par (some x) (P.scopeName (n.map Subtype.val) ν₀) (P.labName C ch νK₀) := by
  have hnx : Anc par n (some x) := .step (hx ▸ .refl _)
  refine Good.proof_child hroot hg hx (hE.proof_inj_labName hg.2.1 fun y hy => ?_) fun c hc => ?_
  · have hy' : par y = n := hy
    exact hg.2.2.2 y (show Anc par n (par y) from hy' ▸ .refl _)
  · rw [hE.proof_names_labName]
    rintro (hc' | ⟨y, hy, hyc⟩)
    · exact hg.2.2.2 c (hnx.trans_sanc hc) hc'
    · obtain rfl : y = c := (P.flowOn keep).lab_inj hyc
      have hy' : par y = n := hy
      have hs : SAnc par (some x) (some x) := by
        show Anc par (some x) (par x)
        rw [hx, ← hy']
        exact hc
      exact hroot.sanc_irrefl _ hs

end Good

end Iface

end SSA.Ord
