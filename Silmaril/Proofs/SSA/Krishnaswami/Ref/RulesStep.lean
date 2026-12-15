module

public import Silmaril.SSA.Krishnaswami.Ref.RulesStep.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/RulesStep.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

theorem Nom.Res.proof_move_rep {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]
    {B : Finset 𝔸} {x : X} (F D : Finset 𝔸) (hB : Disjoint B F)
    (hs : supp (Res.mk B x) ⊆ F) :
    ∃ ρ : FinPerm 𝔸, (∀ a ∈ F, ρ a = a) ∧ Disjoint (B.map ρ.toEmbedding) D ∧
      Res.mk B x = Res.mk (B.map ρ.toEmbedding) (ρ • x) := by
  obtain ⟨ρ, hρ, hρd⟩ := exists_fresh_perm B F D hB
  refine ⟨ρ, hρ, hρd, ?_⟩
  have : ρ • Res.mk B x = Res.mk B x := smul_eq_of_fixes_supp fun b hb => hρ b (hs hb)
  rw [← this, Res.smul_mk]

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem proof_holds_step {m : Mode} {ε₁ ε : Fx} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {X : Type}
    [Nominal 𝔸 X] {c : I.T X} {r : RTm I (A :: Γ) l .reg} {P' : Assn I (A :: Γ)} (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) {Pre : Set W}
    (hstep : I.M.Holds m ε₁ (supp γ) c Pre {q | q.2 ∈ P'.sat (γ, j q.1)})
    (hr : ValidReg m L.wk r P' ε) :
    I.M.HoldsL m (ε₁.both ε) (supp γ) (Tree.bind c fun x => r.den (γ, j x)) Pre (L.post γ)
      L.fx := by
  have hjs : ∀ x, supp (𝔸 := 𝔸) (j x) ⊆ supp x := fun x =>
    supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  refine Machine.Holds.bindL (Machine.withGhost_equivariant hE)
    (Machine.withGhost_noInvent hI hW1) hW1 hc (sd := supp γ) (sQ := supp γ) ?_ ?_
    (L.supports_post γ) L.fx_inv hstep fun x => ?_
  · intro π hπ x
    have h : π • r.den (γ, j x) = r.den (π • ((γ, j x) : I.env (A :: Γ))) :=
      RTm.den_smul π r (γ, j x)
    rw [h]
    show r.den (π • γ, π • j x) = r.den (γ, j (π • x))
    rw [smul_eq_of_fixes_supp hπ, hj]
  · refine supports_set fun π hπ q hq => ?_
    have := P'.smul_mem π (γ, j q.1) q.2 hq
    show π • q.2 ∈ P'.sat (γ, j (π • q.1))
    rw [hj]
    have e : (π • ((γ, j q.1) : I.env (A :: Γ))) = (γ, π • j q.1) := by
      show (π • γ, π • j q.1) = _
      rw [smul_eq_of_fixes_supp hπ]
    rwa [e] at this
  · have := hr (γ, j x)
    rw [LTyR.post_wk, LTyR.fx_wk, supp_cons] at this
    exact this.monoD (by
      intro a
      have := @hjs x a
      simp only [Finset.mem_union]
      tauto)

omit hE hI hW1 in
theorem proof_supports_act {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.act f (I.val v γ)) := fun π hπ => by
  rw [I.smul_act, ← I.val_smul, smul_eq_of_fixes_supp hπ]

omit hE hI hW1 in
theorem proof_supports_inhale {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.inhale A (P.fam γ)) := fun π hπ => by
  rw [I.smul_inhale, P.fam_smul, smul_eq_of_fixes_supp hπ]

omit hE hI hW1 in
theorem proof_supports_exhale {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.exhale A (P.fam γ)) := fun π hπ => by
  rw [I.smul_exhale, P.fam_smul, smul_eq_of_fixes_supp hπ]

omit hE hI hW1 in
theorem proof_supports_observe {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.observe A (P.fam γ)) := fun π hπ => by
  rw [I.smul_observe, P.fam_smul, smul_eq_of_fixes_supp hπ]

omit hE hI hW1 in
theorem proof_supports_postOf {A : S.Ty} {X : Type} [Nominal 𝔸 X] (P' : Assn I (A :: Γ)) (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : X × W | q.2 ∈ P'.sat (γ, j q.1)} := by
  refine supports_set fun π hπ q hq => ?_
  have := P'.smul_mem π (γ, j q.1) q.2 hq
  show π • q.2 ∈ P'.sat (γ, j (π • q.1))
  rw [hj]
  have e : (π • ((γ, j q.1) : I.env (A :: Γ))) = (γ, π • j q.1) := by
    show (π • γ, π • j q.1) = _
    rw [smul_eq_of_fixes_supp hπ]
  rwa [e] at this

variable {m : Mode} {ε : Fx} {l : S.LTy} {L : LTyR I Γ l}

theorem ValidReg.proof_inhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (hr : ValidReg .part L.wk r (P.star F.wk) ε) :
    ValidReg .part L (.inhale A P r) F (Fx.none.both ε) := fun γ =>
  proof_holds_step hE hI hW1 (P' := P.star F.wk) γ id (fun _ _ => rfl) (proof_supports_inhale P γ)
    ⟨triple_inhale (M₀ := I.mach) hW1 (P.fam γ) (F.supports γ), False.elim, False.elim,
      False.elim⟩ hr

theorem ValidReg.proof_exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : ValidReg m L.wk r (F.wk.and (Assn.eqTop e)) ε) :
    ValidReg m L (.exhale A P r) ((P.subst e).star F) (Fx.detNb.both ε) := fun γ =>
  proof_holds_step hE hI hW1 (P' := F.wk.and (Assn.eqTop e)) γ id (fun _ _ => rfl)
    (proof_supports_exhale P γ)
    ⟨Machine.TripleM.of_total (triple_exhale (M₀ := I.mach) hW1 (hdet γ) (I.val e γ) (F.supports γ)),
      False.elim, fun _ => det_exhale hW1 (hdet γ) _ _,
      fun _ => nb_exhale hW1 (hdet γ) _ _ (P.supp_fam γ)⟩ hr

theorem ValidReg.proof_observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : ValidReg m L.wk r (((P.subst e).star F).wk.and (Assn.eqTop e)) ε) :
    ValidReg m L (.observe A P r) ((P.subst e).star F) (Fx.one.both ε) := fun γ => by
  have hPe : ((P.subst e).star F).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
    fun w ⟨h, f, hh, _, hj⟩ => ⟨h, f, hh, trivial, hj⟩
  exact proof_holds_step hE hI hW1 (P' := ((P.subst e).star F).wk.and (Assn.eqTop e)) γ id
    (fun _ _ => rfl) (proof_supports_observe P γ)
    ⟨Machine.TripleM.of_total
        (triple_observe (M₀ := I.mach) hW1 (hfun γ) (I.val e γ) (((P.subst e).star F).supports γ) hPe),
      fun _ => ro_observe hW1 (hfun γ) _ hPe, fun _ => (ro_observe hW1 (hfun γ) _ hPe).det,
      fun _ => nb_observe hW1 (hfun γ) _ hPe (P.supp_fam γ)⟩ hr

theorem ValidReg.proof_new {P : Assn I Γ} {r : RTm I (.base I.loc :: Γ) l .reg}
    (hr : ValidReg m L.wk r (P.wk.and Assn.fresh) ε) :
    ValidReg m L (.new r) P (Fx.detNb.both ε) := fun γ => by
  let j : 𝔸 → I.ty (.base I.loc) := fun x => I.ofName x
  have hj : ∀ (π : FinPerm 𝔸) (x : 𝔸), j (π • x) = π • j x := I.ofName_smul
  have hsub : ∀ x : 𝔸, supp (𝔸 := 𝔸) (j x) ⊆ {x} := fun x => by
    rw [← supp_name x]
    exact supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  have hT := Machine.TripleM.conseq (m := m) (Machine.withGhost_equivariant hE)
    (supports_newPost (P.supports γ) (supp γ))
    (proof_supports_postOf (P.wk.and Assn.fresh) γ j hj)
    (Machine.TripleM.of_total
      (triple_new (M₀ := I.mach) (El := TyDen I.base) (P.supports γ) (supp γ)))
    (le_refl _) (fun q hq => ⟨hq.1, Finset.disjoint_left.2 fun a ha hγ => by
      have := hsub q.1 ha
      rw [Finset.mem_singleton] at this
      exact hq.2 (this ▸ hγ)⟩)
  exact proof_holds_step hE hI hW1 (P' := P.wk.and Assn.fresh) γ j hj (fun π _ => I.smul_new π)
    ⟨hT, False.elim, fun _ => det_new _, fun _ => nb_new hW1 _ _⟩ hr

omit hE hI hW1 in
theorem proof_disjoint_smul_of_fixes {X : Type} [Nominal 𝔸 X] {D₀ : Finset 𝔸} {π : FinPerm 𝔸}
    (hπ : ∀ c ∈ D₀, π c = c) {x : X} (h : Disjoint (supp (𝔸 := 𝔸) x) D₀) :
    Disjoint (supp (𝔸 := 𝔸) (π • x)) D₀ := by
  rw [Finset.disjoint_left] at h ⊢
  intro c hc hcD
  have hc' : π⁻¹ c ∈ supp x := mem_supp_smul.1 hc
  have h2 : π c = c := hπ c hcD
  have h3 : π⁻¹ c = c := by
    conv_lhs => rw [← h2]
    exact FinPerm.inv_apply_self π c
  rw [h3] at hc'
  exact h hc' hcD

omit hE in
theorem proof_holds_act {f : S.EOp} (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (a : I.ty (S.esrc f))
    (b : I.ty sp.G) {D₀ : Finset 𝔸} (hD : supp a ∪ supp b ⊆ D₀) :
    I.M.Holds m ⟨ro, det, True⟩ D₀ (I.act f a) (sp.pre a b)
      {q | q.2 ∈ sp.post a b q.1 ∧ (fr → Disjoint (supp q.1) D₀)} := by
  have hfix : ∀ π : FinPerm 𝔸, (∀ c ∈ D₀, π c = c) → π • a = a ∧ π • b = b := fun π hπ =>
    ⟨smul_eq_of_fixes_supp fun c hc => hπ c (hD (by simp [hc])),
      smul_eq_of_fixes_supp fun c hc => hπ c (hD (by simp [hc]))⟩
  have hQ : Supports (↑D₀ : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ sp.post a b q.1 ∧ (fr → Disjoint (supp q.1) D₀)} := by
    refine supports_set fun π hπ q hq => ⟨?_, fun hfr => proof_disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
    have := sp.post_smul π a b q.1 q.2 hq.1
    rwa [(hfix π hπ).1, (hfix π hπ).2] at this
  refine ⟨Machine.TripleM.of_total (Machine.TripleTotal.op fun h hh g w hj => ?_),
    fun e h hh g w hj => ?_, fun e h hh g w hj => ?_, fun _ => Machine.Nb.op fun h hh g w hj => ?_⟩
  · obtain ⟨O, hstep, hne, hO⟩ := hsp a b h hh g w hj
    refine ⟨O, hstep, hne, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', rfl, hB, hj', hpost, -, hfr⟩ := hO o ho
    have hw := hW1 _ _ _ hj
    have hso : supp (𝔸 := 𝔸) (Res.mk B (x, w')) ⊆ supp a ∪ supp b ∪ supp w := by
      have := hI ⟨f, a⟩ w O hstep _ ho
      rw [ActSig.supp_act] at this
      exact this.trans (by intro c; simp only [Finset.mem_union]; tauto)
    obtain ⟨ρ, hρ, hρd, heq⟩ := Res.proof_move_rep (supp a ∪ supp b ∪ supp w) (D₀ ∪ supp g)
      (by rw [hw]; exact hB.mono_right (by intro c; simp only [Finset.mem_union]; tauto)) hso
    have hρa : ρ • a = a := smul_eq_of_fixes_supp fun c hc => hρ c (by simp [hc])
    have hρb : ρ • b = b := smul_eq_of_fixes_supp fun c hc => hρ c (by simp [hc])
    have hρg : ρ • g = g := smul_eq_of_fixes_supp fun c hc => hρ c (by simp [hw, hc])
    refine ⟨B.map ρ.toEmbedding, ρ • x, ρ • h', ρ • w', heq,
      hρd.mono_right Finset.subset_union_right,
      ⟨D₀, hQ, hρd.mono_right Finset.subset_union_left⟩, ?_, ?_, fun hf => ?_⟩
    · have := NomSepAlg.join_smul ρ hj'
      rwa [hρg] at this
    · have := sp.post_smul ρ a b x h' hpost
      rwa [hρa, hρb] at this
    · show Disjoint (supp (ρ • x)) D₀
      rw [supp_smul]
      exact (hρd.mono_right Finset.subset_union_left).mono_left (Finset.map_subset_map.2 (hfr hf))
  · obtain ⟨O, hstep, -, -⟩ := hsp a b h hh g w hj
    obtain ⟨x, rfl⟩ := hro e a w O hstep
    exact Machine.roOut_op (M := I.M) (a := ⟨.inl f, a⟩) (x := x) hstep
  · obtain ⟨O, hstep, hne, -⟩ := hsp a b h hh g w hj
    obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hO : O = {o} := Set.eq_singleton_iff_unique_mem.2
      ⟨ho, fun o' ho' => hdet e a w O hstep o' ho' o ho⟩
    subst hO
    exact Machine.oneOut_op (M := I.M) (a := ⟨.inl f, a⟩) hstep
  · obtain ⟨O, hstep, hne, hO⟩ := hsp a b h hh g w hj
    refine ⟨O, hstep, hne, fun B x w' hmem hB => ?_⟩
    obtain ⟨B₂, x₂, h₂, w₂, heq, hB₂, hj₂, -, hs₂, -⟩ := hO _ hmem
    obtain ⟨h', hj', hs'⟩ := Machine.nb_rep hW1 (D₀ := supp a ∪ supp b) heq
      (hB.mono_right (by
        intro c
        have := @hD c
        simp only [Finset.mem_union] at this ⊢
        tauto)) hB₂ hj₂ hs₂
    exact ⟨h', hj', hs'.trans (by
      intro c
      have := @hD c
      simp only [Finset.mem_union] at this ⊢
      tauto)⟩

theorem proof_holds_act_frame {f : S.EOp} (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr)
    {ro det : Prop} (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (F : Assn I Γ) (γ : I.env Γ) :
    I.M.Holds m ⟨ro, det, True⟩ (supp γ) (I.act f (I.val v γ))
      (((sp.preAt v e).star F).sat γ)
      {q | q.2 ∈ ((sp.postAt v e).star F.wk).sat (γ, q.1) ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
  have hD : supp (𝔸 := 𝔸) (I.val v γ) ∪ supp (I.val e γ) ⊆ supp γ :=
    Finset.union_subset (supp_val v γ) (supp_val e γ)
  have h0 := proof_holds_act hI hW1 (m := m) sp hsp hro hdet (I.val v γ) (I.val e γ) hD
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ sp.post (I.val v γ) (I.val e γ) q.1 ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
    refine supports_set fun π hπ q hq => ⟨?_, fun hfr => proof_disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
    have := sp.post_smul π _ _ q.1 q.2 hq.1
    rwa [← I.val_smul, ← I.val_smul, smul_eq_of_fixes_supp hπ] at this
  have hQ' : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ ((sp.postAt v e).star F.wk).sat (γ, q.1) ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
    refine supports_set fun π hπ q hq => ⟨?_, fun hfr => proof_disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
    exact Supports.smul_mem (proof_supports_postOf ((sp.postAt v e).star F.wk) γ id fun _ _ => rfl)
      hπ (p := q) hq.1
  have h1 := h0.frame hW1 hQ (F.supports γ)
  have hQ₁ := supports_starPost hQ (F.supports γ)
  rw [Set.union_self] at hQ₁
  exact h1.conseq (Machine.withGhost_equivariant hE) hQ₁ hQ'
    (le_refl _) fun q ⟨h, f', hq, hf, hj⟩ => ⟨⟨h, f', hq.1, hf, hj⟩, hq.2⟩

theorem ValidReg.proof_op {f : S.EOp} (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : Assn I Γ} {r : RTm I (S.etrg f :: Γ) l .reg}
    (hr : ValidReg m L.wk r ((sp.postAt v e).star F.wk) ε) :
    ValidReg m L (.op f v r) ((sp.preAt v e).star F) ((Fx.mk ro det True).both ε) := fun γ => by
  have h0 := proof_holds_act_frame hE hI hW1 (m := m) sp hsp hro hdet v e F γ
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ ((sp.postAt v e).star F.wk).sat (γ, q.1) ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} :=
    supports_set fun π hπ q hq => ⟨Supports.smul_mem
      (proof_supports_postOf ((sp.postAt v e).star F.wk) γ id fun _ _ => rfl) hπ (p := q) hq.1,
      fun hfr => proof_disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  exact proof_holds_step hE hI hW1 (P' := (sp.postAt v e).star F.wk) γ id (fun _ _ => rfl)
    (proof_supports_act v γ)
    (h0.conseq (Machine.withGhost_equivariant hE) hQ
      (proof_supports_postOf ((sp.postAt v e).star F.wk) γ id fun _ _ => rfl) (le_refl _)
      fun q hq => hq.1) hr

theorem ValidReg.proof_opFresh {f : S.EOp} (sp : Spec I f) (hsp : sp.Valid True) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : Assn I Γ} {r : RTm I (S.etrg f :: Γ) l .reg}
    (hr : ValidReg m L.wk r (((sp.postAt v e).star F.wk).and Assn.fresh) ε) :
    ValidReg m L (.op f v r) ((sp.preAt v e).star F) ((Fx.mk ro det True).both ε) := fun γ => by
  have h0 := proof_holds_act_frame hE hI hW1 (m := m) sp hsp hro hdet v e F γ
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ ((sp.postAt v e).star F.wk).sat (γ, q.1) ∧
        (True → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} :=
    supports_set fun π hπ q hq => ⟨Supports.smul_mem
      (proof_supports_postOf ((sp.postAt v e).star F.wk) γ id fun _ _ => rfl) hπ (p := q) hq.1,
      fun hfr => proof_disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  exact proof_holds_step hE hI hW1 (P' := ((sp.postAt v e).star F.wk).and Assn.fresh) γ id
    (fun _ _ => rfl) (proof_supports_act v γ)
    (h0.conseq (Machine.withGhost_equivariant hE) hQ
      (proof_supports_postOf (((sp.postAt v e).star F.wk).and Assn.fresh) γ id fun _ _ => rfl)
      (le_refl _) fun q hq => ⟨hq.1, hq.2 trivial⟩) hr

end

end Ref

end SSA
