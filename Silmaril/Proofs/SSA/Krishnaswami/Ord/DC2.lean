module

public import Silmaril.SSA.Krishnaswami.Ord.DC2.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/DC2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

theorem proof_lvl_dc1 {Γ' Γ Δ J K : Ctx S} (B : Blk S Γ' Δ J) (ρ : Ren Γ' Γ) {C₁ C₂ : Ctx S}
    (κ : Ren J (C₁ ++ K)) (W₁ : ∀ ⦃A : S.Ty⦄, Var C₁ A → Rgn S (A :: ext Γ Δ) (C₁ ++ K))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var C₂ A → Rgn S (A :: ext Γ Δ) (C₂ ++ (C₁ ++ K))) :
    Rgn.Eqv
      (lvl B ρ (C₂ ++ C₁) ((κ.comp (Ren.appR C₂)).comp (Ren.assocInv C₂))
        (Rgn.catBlocks (fun _ x => (W₁ x).lren (Ren.appR C₂)) W₂))
      (lvl B ρ C₁ κ W₁) := by
  simp only [lvl]
  rw [Blk.lets_ren_lab ((κ.comp (Ren.appR C₂)).comp (Ren.assocInv C₂)) κ, ← Blk.tmr_rgn_lren,
    ← Blk.tmr_rgn_lren]
  exact Lets.plug_congr _ (Rgn.wh_dc1 _ W₁ W₂)

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep keep' : Lab P.N → Prop}

theorem proof_kincl_injective (hsub : ∀ b, keep' b → keep b) :
    Function.Injective (kincl (P := P) hsub) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : P.KLab keep => x.1) h)

theorem proof_map_val_kincl (hsub : ∀ b, keep' b → keep b) (n : Option (P.KLab keep')) :
    (n.map (kincl hsub)).map Subtype.val = n.map Subtype.val := by
  cases n <;> rfl

open Classical in
theorem proof_isRestr_restrictPar (hsub : ∀ b, keep' b → keep b)
    (par : P.KLab keep → Option (P.KLab keep))
    (hcl : ∀ (b : P.KLab keep') (p : P.KLab keep), par (kincl hsub b) = some p → keep' p.1) :
    IsRestr hsub par (restrictPar hsub par) := by
  intro b
  unfold restrictPar
  cases hp : par (kincl hsub b) with
  | none => rfl
  | some p =>
    show (if h : keep' p.1 then some ⟨p.1, h⟩ else none : Option (P.KLab keep')).map (kincl hsub) =
      some p
    rw [dite_eq_left_of_eq_true (eq_true (hcl b p hp))]
    rfl

section Restr

variable {hsub : ∀ b, keep' b → keep b} {par : P.KLab keep → Option (P.KLab keep)}
  {par' : P.KLab keep' → Option (P.KLab keep')}

theorem IsRestr.proof_anc_lift (h : IsRestr hsub par par') {a : Option (P.KLab keep)}
    {n' : Option (P.KLab keep')} (ha : Anc par a (n'.map (kincl hsub))) :
    ∃ a', a'.map (kincl hsub) = a ∧ Anc par' a' n' := by
  generalize hn : n'.map (kincl hsub) = n at ha
  induction ha generalizing n' with
  | refl => exact ⟨n', hn, .refl _⟩
  | @step b _ ih =>
    cases n' with
    | none => cases hn
    | some b' =>
      obtain rfl : kincl hsub b' = b := Option.some.inj hn
      obtain ⟨a', ha', hanc⟩ := ih (n' := par' b') (h b')
      exact ⟨a', ha', .step hanc⟩

theorem IsRestr.proof_rooted (h : IsRestr hsub par par') (hroot : Rooted par) : Rooted par' := by
  intro b'
  obtain ⟨a', ha', hanc⟩ := h.proof_anc_lift (n' := some b') (hroot (kincl hsub b'))
  cases a' with
  | none => exact hanc
  | some _ => cases ha'

theorem IsRestr.proof_isDer (h : IsRestr hsub par par')
    (hedge : ∀ (n' : Option (P.KLab keep')) (c : P.KLab keep),
      (P.flowOn keep).edge (n'.map (kincl hsub)) c → keep' c.1)
    (hD : (P.flowOn keep).IsDer par) : (P.flowOn keep').IsDer par' := by
  refine ⟨h.proof_rooted hD.rooted, fun n' x hx => ?_, fun n' y hy => ?_⟩
  · have hx' : x ∈ (P.flowOn keep).use (n'.map (kincl hsub)) := by cases n' <;> exact hx
    rcases hD.scope _ hx' with hx | ⟨a, ha, hxa⟩
    · exact .inl hx
    · cases n' with
      | none => exact (show False from ha).elim
      | some b' =>
        have ha' : Anc par a ((par' b').map (kincl hsub)) := by
          rw [h b']
          exact ha
        obtain ⟨a', rfl, hanc⟩ := h.proof_anc_lift ha'
        exact .inr ⟨a', hanc, by cases a' <;> exact hxa⟩
  · have hy' : y ∈ (P.flowOn keep).jump (n'.map (kincl hsub)) := by cases n' <;> exact hy
    rcases hD.jump _ hy' with hy | ⟨c, rfl, hanc⟩
    · exact .inl hy
    · have hkc : keep' c.1 := hedge n' c hy'
      have hanc' : Anc par ((par' ⟨c.1, hkc⟩).map (kincl hsub)) (n'.map (kincl hsub)) := by
        rw [h ⟨c.1, hkc⟩]
        exact hanc
      obtain ⟨a', ha', hanc''⟩ := h.proof_anc_lift hanc'
      obtain rfl : a' = par' ⟨c.1, hkc⟩ := Option.map_injective (proof_kincl_injective hsub) ha'
      exact .inr ⟨⟨c.1, hkc⟩, rfl, hanc''⟩

theorem IsRestr.proof_enum (h : IsRestr hsub par par') {n' : Option (P.KLab keep')} {C : Ctx S}
    {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep' ⟨A, ch c⟩)
    (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par' ⟨⟨A, ch c⟩, hk c⟩ = n')
    (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c')
    (hsurj : ∀ b : P.KLab keep', par' b = n' → ∃ c : Var C b.1.1, ch c = b.1.2) :
    Enum (keep := keep) C ch {x | par x = n'.map (kincl hsub) ∧ keep' x.1} := by
  refine ⟨hinj, fun A c => ⟨hsub _ (hk c), ?_, hk c⟩, fun x hx => ?_⟩
  · have h1 := h ⟨⟨A, ch c⟩, hk c⟩
    rw [hpar c] at h1
    exact h1.symm
  · obtain ⟨hx, hkx⟩ := hx
    have h1 := h ⟨x.1, hkx⟩
    have h2 : par' ⟨x.1, hkx⟩ = n' :=
      Option.map_injective (proof_kincl_injective hsub) (h1.trans hx)
    exact hsurj ⟨x.1, hkx⟩ h2

end Restr

section Reg

variable (G : Prog P) {par : P.KLab keep → Option (P.KLab keep)}

theorem Der.proof_rr_eqv_lvl_sub (hroot : Rooted par) (keep' : Lab P.N → Prop) {Γs : Ctx S}
    {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) {m : Option (Lab P.N)} (hn : n.map Subtype.val = m)
    {Γ₀ K₀ : Ctx S} {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A}
    {νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A} (σ : Ren Γs Γ₀) (lam : Ren Ks K₀)
    (hσ : NP νΓ ν₀ σ) (hlam : NP νK νK₀ lam) (hg : Good par n ν₀ νK₀) {C' : Ctx S}
    (ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A)
    (hE : Enum (keep := keep) C' ch' {x | par x = n ∧ keep' x.1})
    (ρ₀ : Ren (P.use m) Γ₀) (hρ₀ : NP (P.useName m) ν₀ ρ₀) (κ₀ : Ren (P.jmp m) (C' ++ K₀))
    (hκ₀ : NP (P.jmpName m) (P.labName C' ch' νK₀) κ₀)
    (W' : ∀ ⦃A : S.Ty⦄, Var C' A → Rgn S (A :: ext (ent m ++ Γ₀) (P.bnd m)) (C' ++ K₀))
    (hW : ∀ ⦃A : S.Ty⦄ (c' : Var C' A) (x : Var P.N A) (hx : keep ⟨A, x⟩), ch' c' = x →
      ∀ {Γc Kc : Ctx S} {νc : ∀ ⦃A : S.Ty⦄, Var Γc A → P.VarName A}
        {νKc : ∀ ⦃A : S.Ty⦄, Var Kc A → P.LabName A}
        (dc : P.Der keep par Γc νc Kc νKc (some ⟨⟨A, x⟩, hx⟩)) {K₁ : Ctx S}
        (νK₁ : ∀ ⦃A : S.Ty⦄, Var K₁ A → P.LabName A)
        (σc : Ren Γc (ext (ent m ++ Γ₀) (P.bnd m))) (μ : Ren Kc K₁) (μ' : Ren (C' ++ K₀) K₁),
        NP νc (P.scopeName m ν₀) σc → NP νKc νK₁ μ → NP (P.labName C' ch' νK₀) νK₁ μ' →
        Good par (some ⟨⟨A, x⟩, hx⟩) (P.scopeName m ν₀) νK₁ →
        Rgn.Eqv (dc.rr G σc μ) ((W' c').lren μ')) :
    Rgn.Eqv (castN hn (d.rr G σ lam)) (lvl (G.blk m) (Ren.appLift _ ρ₀) C' κ₀ W') := by
  subst hn
  cases d with
  | dom _ C ch hk hpar hinj hsurj ρ hρ κ hκ sub =>
    have hE0 : Enum C ch {x | par x = n} := Enum.of_dom hk hpar hinj hsurj
    obtain ⟨C₂, ch₂, hE₂⟩ :=
      Enum.exists (P := P) (keep := keep) {x | par x = n ∧ ¬ keep' x.1}
    have hdisj : Disjoint {x : P.KLab keep | par x = n ∧ ¬ keep' x.1}
        {x | par x = n ∧ keep' x.1} :=
      Set.disjoint_left.2 fun x h₂ h₁ => h₂.2 h₁.2
    have hset : {x : P.KLab keep | par x = n ∧ ¬ keep' x.1} ∪ {x | par x = n ∧ keep' x.1} =
        {x | par x = n} := by
      ext x
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        by_cases hk' : keep' x.1
        · exact .inr ⟨h, hk'⟩
        · exact .inl ⟨h, hk'⟩
    have hEc : Enum (C₂ ++ C') (catCh ch₂ ch') {x | par x = n} := hset ▸ hE₂.cat hE hdisj
    have hinjK : Inj (P.labName (C₂ ++ C') (catCh ch₂ ch') νK₀) :=
      hEc.inj_labName hg.2.1 fun x hx =>
        hg.2.2.2 x (show Anc par n (par x) from (show par x = n from hx) ▸ .refl _)
    obtain ⟨π, hπ⟩ := hE0.bij hEc
    obtain ⟨π₂, hπ₂⟩ := hE₂.map hE0 fun x hx => hx.1
    have hμ₂ := NP.comp (NP.comp (NP_appLift (ch := ch) hlam) (NP_appMap νK₀ hπ))
      (NP_assoc ch₂ ch' νK₀)
    have hμ' := NP.comp (NP_appR ch₂ (P.labName C' ch' νK₀)) (NP_assocInv ch₂ ch' νK₀)
    refine (Der.rr_eqv_lvl G n C ch hk hpar hinj hsurj ρ hρ κ hκ sub σ lam hσ hlam hg.1
      (catCh ch₂ ch') hEc hinjK ρ₀ hρ₀ ((κ₀.comp (Ren.appR C₂)).comp (Ren.assocInv C₂))
      (NP.comp (NP.comp hκ₀ (NP_appR ch₂ _)) (NP_assocInv ch₂ ch' νK₀))
      (Rgn.catBlocks (fun _ c' => (W' c').lren (Ren.appR C₂)) fun _ y =>
        (sub (π₂ y)).rr G (extLift _ (Ren.appLift _ σ))
          (((Ren.appLift C lam).comp (Ren.appMap K₀ π)).comp (Ren.assoc C₂))) ?_).trans
      (proof_lvl_dc1 _ _ κ₀ W' _)
    intro A c c₀ hc μ hμ
    rcases Var.app_cases C₂ c₀ with ⟨y, rfl⟩ | ⟨c', rfl⟩
    · rw [catCh_appL] at hc
      obtain rfl : c = π₂ y := hinj _ _ (hc.trans (hπ₂ y).symm)
      refine Rgn.Eqv.of_eq (Eq.trans ?_ (Rgn.catBlocks_appL _ _ y).symm)
      rw [NP.unique hμ (NP.comp hμ₂ (NP_assocInv ch₂ ch' νK₀)) hinjK]
      exact (Der.rr_lren G _ _ _ _).symm
    · rw [catCh_appR] at hc
      refine Rgn.Eqv.trans ?_ (Rgn.Eqv.of_eq
        ((Rgn.catBlocks_appR _ _ c').trans (Rgn.lren_lren _ _ _)).symm)
      exact hW c' (ch c) (hk c) hc.symm (sub c) _ _ μ _ (NP_scope _ hσ) hμ hμ'
        (hg.child_dom hroot (hpar c) hEc)

variable {hsub : ∀ b, keep' b → keep b} {par' : P.KLab keep' → Option (P.KLab keep')}

theorem Der.proof_rr_eqv_restrict (hR : IsRestr hsub par par') (hroot : Rooted par) {Γs' : Ctx S}
    {νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {Ks' : Ctx S}
    {νK' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A} {n' : Option (P.KLab keep')}
    (d' : P.Der keep' par' Γs' νΓ' Ks' νK' n') :
    ∀ {n : Option (P.KLab keep)} (hn : n.map Subtype.val = n'.map Subtype.val) {Γs : Ctx S}
      {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
      {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} (d : P.Der keep par Γs νΓ Ks νK n)
      {Γ₀ K₀ : Ctx S} (ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A)
      (νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A) (σ : Ren Γs Γ₀) (σ' : Ren Γs' Γ₀)
      (lam : Ren Ks K₀) (lam' : Ren Ks' K₀), NP νΓ ν₀ σ → NP νΓ' ν₀ σ' → NP νK νK₀ lam →
      NP νK' νK₀ lam' → Good par n ν₀ νK₀ →
      Rgn.Eqv (castN hn (d.rr G σ lam)) (d'.rr G σ' lam') := by
  induction d' with
  | @dom Γs' νΓ' Ks' νK' n' C' ch' hk' hpar' hinj' hsurj' ρ' hρ' κ' hκ' sub' ih =>
    intro n hn Γs νΓ Ks νK d Γ₀ K₀ ν₀ νK₀ σ σ' lam lam' hσ hσ' hlam hlam' hg
    obtain rfl : n = n'.map (kincl hsub) :=
      Option.map_injective Subtype.val_injective (hn.trans (proof_map_val_kincl hsub n').symm)
    rw [Der.rr_dom]
    refine Der.proof_rr_eqv_lvl_sub G hroot keep' d hn σ lam hσ hlam hg ch'
      (hR.proof_enum hk' hpar' hinj' hsurj') (ρ'.comp σ') (NP.comp hρ' hσ') _
      (NP.comp hκ' (NP_appLift hlam')) _ ?_
    intro A c' x hx e Γc Kc νc νKc dc K₁ νK₁ σc μ μ' hσc hμ hμ' hgc
    subst e
    exact (ih c' (n := some ⟨⟨A, ch' c'⟩, hx⟩) rfl dc _ νK₁ σc _ μ _ hσc (NP_scope _ hσ') hμ
      (NP.comp (NP_appLift hlam') hμ') hgc).trans
      (Rgn.Eqv.of_eq (Der.rr_lren G (sub' c') _ _ μ').symm)

theorem Der.proof_reg_eqv_restrict (hR : IsRestr hsub par par') (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none)
    (d' : P.Der keep' par' Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (d'.reg G) := by
  have h : Rgn.Eqv (d.rr G (Ren.id _) (Ren.id _)) (d'.rr G (Ren.id _) (Ren.id _)) :=
    Der.proof_rr_eqv_restrict G hR hroot d' (n := none) rfl d P.inpName P.exitName _ _ _ _ (NP.id _)
      (NP.id _) (NP.id _) (NP.id _) (Good.root par)
  rwa [Der.rr_id, Der.rr_id] at h

end Reg

section Reach

theorem proof_reach_kincl (n' : Option (P.KLab (P.reachKeep keep))) :
    (P.flowOn keep).Reach (n'.map (kincl reachKeep_sub)) := by
  cases n' with
  | none => exact reach_main
  | some b => exact b.2.2

theorem proof_path_restrict (hsub : ∀ b, keep' b → keep b)
    (hr : ∀ b : P.KLab keep, (P.flowOn keep).Reach (some b) → keep' b.1)
    {n : Option (P.KLab keep)} {l : List (Option (P.KLab keep))}
    (h : (P.flowOn keep).Path none n l) :
    ∃ n' l', (P.flowOn keep').Path none n' l' ∧ n'.map (kincl hsub) = n := by
  induction h with
  | nil => exact ⟨none, _, .nil none, rfl⟩
  | @snoc j i l hl he ih =>
    obtain ⟨j', l', hl', rfl⟩ := ih
    have hki : keep' i.1 := hr i ⟨_, hl.snoc he⟩
    have he' : (P.flowOn keep').edge j' ⟨i.1, hki⟩ := by cases j' <;> exact he
    exact ⟨some ⟨i.1, hki⟩, _, hl'.snoc he', rfl⟩

theorem proof_reach_reachKeep (b : P.KLab (P.reachKeep keep)) :
    (P.flowOn (P.reachKeep keep)).Reach (some b) := by
  obtain ⟨l, hl⟩ := b.2.2
  obtain ⟨n', l', hl', hn'⟩ := proof_path_restrict reachKeep_sub (fun c hc => ⟨c.2, hc⟩) hl
  cases n' with
  | none => cases hn'
  | some c =>
    obtain rfl : c = b := proof_kincl_injective reachKeep_sub (Option.some.inj hn')
    exact ⟨l', hl'⟩

variable {par par' : P.KLab keep → Option (P.KLab keep)}

theorem proof_isRestr_reachPar (hD : (P.flowOn keep).IsDer par) :
    IsRestr reachKeep_sub par (reachPar par) :=
  proof_isRestr_restrictPar _ _ fun b p hp =>
    ⟨p.2, hD.reach_anc (a := some p) (n := some (kincl reachKeep_sub b))
      (.step (hp ▸ .refl _)) b.2.2⟩

theorem proof_isDer_reachPar (hD : (P.flowOn keep).IsDer par) :
    (P.flowOn (P.reachKeep keep)).IsDer (reachPar par) :=
  (proof_isRestr_reachPar hD).proof_isDer (fun n' c he => ⟨c.2, (proof_reach_kincl n').edge he⟩) hD

theorem Der.proof_rooted_reachPar (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none) : Rooted (reachPar par) :=
  (proof_isDer_reachPar (derives_iff.1 ⟨hroot, ⟨d⟩⟩)).rooted

theorem Der.proof_exists_der_reachPar (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none) :
    Nonempty (P.Der (P.reachKeep keep) (reachPar par) Γ P.inpName L P.exitName none) :=
  exists_der (proof_isDer_reachPar (derives_iff.1 ⟨hroot, ⟨d⟩⟩))

variable {G : Prog P}

theorem Der.proof_reg_eqv_reachPar (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none)
    (d' : P.Der (P.reachKeep keep) (reachPar par) Γ P.inpName L P.exitName none) :
    Rgn.Eqv (d.reg G) (d'.reg G) :=
  Der.proof_reg_eqv_restrict G (proof_isRestr_reachPar (derives_iff.1 ⟨hroot, ⟨d⟩⟩)) hroot d d'

theorem Der.proof_reg_eqv_general (hroot : Rooted par) (hroot' : Rooted par')
    (d : P.Der keep par Γ P.inpName L P.exitName none)
    (d' : P.Der keep par' Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (d'.reg G) := by
  obtain ⟨e⟩ := Der.proof_exists_der_reachPar hroot d
  obtain ⟨e'⟩ := Der.proof_exists_der_reachPar hroot' d'
  exact ((Der.proof_reg_eqv_reachPar hroot d e).trans
    (Der.reg_eqv proof_reach_reachKeep (Der.proof_rooted_reachPar hroot d) (Der.proof_rooted_reachPar hroot' d')
      e e')).trans (Der.proof_reg_eqv_reachPar hroot' d' e').symm

end Reach

end Iface

end SSA.Ord
