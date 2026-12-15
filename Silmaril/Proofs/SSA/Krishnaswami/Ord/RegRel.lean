module

public import Silmaril.SSA.Krishnaswami.Ord.RegRel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegRel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop} (G : Prog P)
  {par par' : P.KLab keep → Option (P.KLab keep)}

variable {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
  {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {Γs' : Ctx S}
  {νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {Ks' : Ctx S}
  {νK' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A} {Γ₀ K₀ Γ₁ K₁ : Ctx S}

section Dom

variable (n : Option (P.KLab keep)) (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
  (hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩)
  (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n)
  (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c')
  (hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2)
  (ρ : Ren (P.use (n.map Subtype.val)) Γs)
  (hρ : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A), νΓ (ρ x) = P.useName _ x)
  (κ : Ren (P.jmp (n.map Subtype.val)) (C ++ Ks))
  (hκ : ∀ ⦃A : S.Ty⦄ (x : Var (P.jmp (n.map Subtype.val)) A),
    P.labName C ch νK (κ x) = P.jmpName _ x)
  (sub : ∀ ⦃A : S.Ty⦄ (c : Var C A),
    P.Der keep par (ext (ent (n.map Subtype.val) ++ Γs) (P.bnd (n.map Subtype.val)))
      (P.scopeName (n.map Subtype.val) νΓ) (C ++ Ks) (P.labName C ch νK)
      (some ⟨⟨A, ch c⟩, hk c⟩))

theorem Der.proof_rr_dom (σ : Ren Γs Γ₀) (lam : Ren Ks K₀) :
    (Der.dom n C ch hk hpar hinj hsurj ρ hρ κ hκ sub).rr G σ lam =
      lvl (G.blk (n.map Subtype.val)) (Ren.appLift _ (ρ.comp σ)) C (κ.comp (Ren.appLift C lam))
        (fun _ c => (sub c).rr G (extLift _ (Ren.appLift _ σ)) (Ren.appLift C lam)) := by
  refine (congrArg (fun r => Rgn.lren r lam) (lvl_ren (G.blk _) (Ren.appLift _ ρ) C κ
    (fun _ c => (sub c).reg G) (Ren.appLift _ σ))).trans ((lvl_lren _ _ _ _ _ _).trans ?_)
  rw [Ren.appLift_comp]
  rfl

theorem Der.proof_rr_eqv_lvl {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A}
    {νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A} (σ : Ren Γs Γ₀) (lam : Ren Ks K₀)
    (hσ : NP νΓ ν₀ σ) (hlam : NP νK νK₀ lam) (hν₀ : Inj ν₀) {C₀ : Ctx S}
    (ch₀ : ∀ ⦃A : S.Ty⦄, Var C₀ A → Var P.N A) (hE₀ : Enum C₀ ch₀ {x | par x = n})
    (hinjK : Inj (P.labName C₀ ch₀ νK₀)) (ρ₀ : Ren (P.use (n.map Subtype.val)) Γ₀)
    (hρ₀ : NP (P.useName (n.map Subtype.val)) ν₀ ρ₀)
    (κ₀ : Ren (P.jmp (n.map Subtype.val)) (C₀ ++ K₀))
    (hκ₀ : NP (P.jmpName (n.map Subtype.val)) (P.labName C₀ ch₀ νK₀) κ₀)
    (W₀ : ∀ ⦃A : S.Ty⦄, Var C₀ A →
      Rgn S (A :: ext (ent (n.map Subtype.val) ++ Γ₀) (P.bnd (n.map Subtype.val))) (C₀ ++ K₀))
    (hW : ∀ ⦃A : S.Ty⦄ (c : Var C A) (c₀ : Var C₀ A), ch c = ch₀ c₀ →
      ∀ μ : Ren (C ++ Ks) (C₀ ++ K₀), NP (P.labName C ch νK) (P.labName C₀ ch₀ νK₀) μ →
        Rgn.Eqv ((sub c).rr G (extLift _ (Ren.appLift _ σ)) μ) (W₀ c₀)) :
    Rgn.Eqv ((Der.dom n C ch hk hpar hinj hsurj ρ hρ κ hκ sub).rr G σ lam)
      (lvl (G.blk (n.map Subtype.val)) (Ren.appLift _ ρ₀) C₀ κ₀ W₀) := by
  rw [Der.proof_rr_dom]
  obtain rfl : ρ.comp σ = ρ₀ := NP.unique (NP.comp hρ hσ) hρ₀ hν₀
  have hE : Enum C ch {x | par x = n} := Enum.of_dom hk hpar hinj hsurj
  obtain ⟨π, hπ⟩ := hE₀.bij hE
  obtain ⟨πd, hπd⟩ := hE.bij hE₀
  refine (lvl_perm _ _ π πd (fun A x => hinj _ _ ((hπ _).trans (hπd x))) κ₀ _ ?_ W₀ _ ?_).symm
  · exact NP.unique hκ₀ (NP.comp (NP.comp hκ (NP_appLift hlam)) (NP_appMap _ hπd)) hinjK
  · intro A x
    exact ((Rgn.Eqv.of_eq (Der.rr_lren G (sub (π x)) _ _ _)).trans
      (hW (π x) x (hπ x) _ (NP.comp (NP_appLift hlam) (NP_appMap _ hπd)))).symm

end Dom

variable {G}

theorem Rel₁.proof_of_rel {A : S.Ty} {x x' : Var P.N A} {hx : keep ⟨A, x⟩} {hx' : keep ⟨A, x'⟩}
    (e : x = x') (d : P.Der keep par Γs νΓ Ks νK (some ⟨⟨A, x⟩, hx⟩))
    (d' : P.Der keep par' Γs' νΓ' Ks' νK' (some ⟨⟨A, x'⟩, hx'⟩))
    (h : ∀ d'' : P.Der keep par' Γs' νΓ' Ks' νK' (some ⟨⟨A, x⟩, hx⟩), Rel G d d'') :
    Rel₁ G d d' := by
  subst e
  exact h d'

theorem Rel.proof_dom (hroot' : Rooted par') {n : Option (P.KLab keep)}
    (hch : ∀ x, par x = n ↔ par' x = n)
    {C : Ctx S} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩}
    {hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n}
    {hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c'}
    {hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2}
    {ρ : Ren (P.use (n.map Subtype.val)) Γs}
    {hρ : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A), νΓ (ρ x) = P.useName _ x}
    {κ : Ren (P.jmp (n.map Subtype.val)) (C ++ Ks)}
    {hκ : ∀ ⦃A : S.Ty⦄ (x : Var (P.jmp (n.map Subtype.val)) A),
      P.labName C ch νK (κ x) = P.jmpName _ x}
    {sub : ∀ ⦃A : S.Ty⦄ (c : Var C A),
      P.Der keep par (ext (ent (n.map Subtype.val) ++ Γs) (P.bnd (n.map Subtype.val)))
        (P.scopeName (n.map Subtype.val) νΓ) (C ++ Ks) (P.labName C ch νK)
        (some ⟨⟨A, ch c⟩, hk c⟩)}
    {C' : Ctx S} {ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A}
    {hk' : ∀ ⦃A : S.Ty⦄ (c : Var C' A), keep ⟨A, ch' c⟩}
    {hpar' : ∀ ⦃A : S.Ty⦄ (c : Var C' A), par' ⟨⟨A, ch' c⟩, hk' c⟩ = n}
    {hinj' : ∀ ⦃A : S.Ty⦄ (c c' : Var C' A), ch' c = ch' c' → c = c'}
    {hsurj' : ∀ b : P.KLab keep, par' b = n → ∃ c : Var C' b.1.1, ch' c = b.1.2}
    {ρ' : Ren (P.use (n.map Subtype.val)) Γs'}
    {hρ' : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A), νΓ' (ρ' x) = P.useName _ x}
    {κ' : Ren (P.jmp (n.map Subtype.val)) (C' ++ Ks')}
    {hκ' : ∀ ⦃A : S.Ty⦄ (x : Var (P.jmp (n.map Subtype.val)) A),
      P.labName C' ch' νK' (κ' x) = P.jmpName _ x}
    {sub' : ∀ ⦃A : S.Ty⦄ (c : Var C' A),
      P.Der keep par' (ext (ent (n.map Subtype.val) ++ Γs') (P.bnd (n.map Subtype.val)))
        (P.scopeName (n.map Subtype.val) νΓ') (C' ++ Ks') (P.labName C' ch' νK')
        (some ⟨⟨A, ch' c⟩, hk' c⟩)}
    (hsub : ∀ ⦃A : S.Ty⦄ (c : Var C A) (c' : Var C' A), ch c = ch' c' →
      Rel₁ G (sub c) (sub' c')) :
    Rel G (Der.dom n C ch hk hpar hinj hsurj ρ hρ κ hκ sub)
      (Der.dom n C' ch' hk' hpar' hinj' hsurj' ρ' hρ' κ' hκ' sub') := by
  intro Γ₀ K₀ ν₀ νK₀ σ σ' lam lam' hσ hσ' hlam hlam' hg
  have hE' : Enum C' ch' {x | par' x = n} := Enum.of_dom hk' hpar' hinj' hsurj'
  have hE₀ : Enum C' ch' {x | par x = n} := by
    have hset : {x | par x = n} = {x | par' x = n} := Set.ext hch
    rw [hset]
    exact hE'
  refine (Der.proof_rr_eqv_lvl G n C ch hk hpar hinj hsurj ρ hρ κ hκ sub σ lam hσ hlam hg.1 ch' hE₀
    (hE'.inj_labName hg.2.1 ?_) (ρ'.comp σ') (NP.comp hρ' hσ') _
    (NP.comp hκ' (NP_appLift hlam')) _ ?_).trans (Rgn.Eqv.of_eq (Der.proof_rr_dom G ..).symm)
  · intro x hx
    have hx' : par' x = n := hx
    exact hg.2.2.2 x (show Anc par' n (par' x) from hx' ▸ .refl _)
  · intro A c c' hcc' μ hμ
    exact hsub c c' hcc' _ _ _ _ _ _ (NP_scope _ hσ) (NP_scope _ hσ') hμ (NP_appLift hlam')
      (hg.child_dom hroot' (hpar' c') hE')

theorem RelAt.proof_of_agree (hroot' : Rooted par') (Q Sp : Set (Option (P.KLab keep)))
    (hQ : ∀ n ∈ Q, ∀ x, par x = n ↔ par' x = n)
    (hQc : ∀ n ∈ Q, ∀ x, par' x = n → some x ∈ Q ∨ some x ∈ Sp)
    (hSp : ∀ n ∈ Sp, RelAt G par par' n) : ∀ n ∈ Q, RelAt G par par' n := by
  have key : ∀ {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
      {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
      (d : P.Der keep par Γs νΓ Ks νK n), n ∈ Q →
      ∀ ⦃Γs' Ks' : Ctx S⦄ ⦃νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A⦄
        ⦃νK' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A⦄
        (d' : P.Der keep par' Γs' νΓ' Ks' νK' n), Rel G d d' := by
    intro Γs νΓ Ks νK n d
    induction d with
    | @dom Γs νΓ Ks νK n C ch hk hpar hinj hsurj ρ hρ κ hκ sub ih =>
      intro hn Γs' Ks' νΓ' νK' d'
      cases d' with
      | dom _ C' ch' hk' hpar' hinj' hsurj' ρ' hρ' κ' hκ' sub' =>
        refine Rel.proof_dom hroot' (hQ n hn) fun A c c' hcc' => ?_
        have hpx : par' ⟨⟨A, ch c⟩, hk c⟩ = n := (hQ n hn _).1 (hpar c)
        refine Rel₁.proof_of_rel hcc' _ _ fun d'' => ?_
        rcases hQc n hn _ hpx with h | h
        · exact ih c h d''
        · exact hSp _ h (sub c) d''
  exact fun n hn _ _ _ _ _ _ _ _ d d' => key d hn d'

end Iface

end SSA.Ord
