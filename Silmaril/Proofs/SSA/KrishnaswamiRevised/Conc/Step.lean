module

public import Silmaril.SSA.Krishnaswami.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Step.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

section

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem proof_safe_stepRev {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X} {r : CTm T (A :: Γ) l .reg}
    {P' : CAssn T (A :: Γ)} {F : CAssn T Γ} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) (hA : Machine.Acts I.TAct c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P'.sat (γ, j x))
    (hr : CValidRegRev L.wk r P') {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    SafeAtRev L γ D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => r.den (γ, j x)) q := by
  have hs : I.Mt.Safe {emp} D c h (fun _ => Qs) :=
    Model.safe_mt hA
      (Machine.Triple.safe hW1 (I.tAct_persAct hW1) hA hT hQs (supports_mono hD hc) hD hh)
  have e0 : supp (𝔸 := 𝔸) q.1 = supp ((h, emp) : Part 𝔸 W T.Fml) ∪ supp f.1 :=
    part_W1 hW1 _ _ _ hjq.1
  rw [e0] at hqD
  -- the step alone, with the names of its part known at the end
  have hQ₁ : Supports (↑D : Set 𝔸)
      {y : X × Part 𝔸 W T.Fml | y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs} :=
    supports_set fun π hπ y hy => ⟨(congrArg (π • ·) hy.1).trans (NomSepAlg.smul_emp π),
      Supports.smul_mem hQs (fun a ha => hπ a (hD ha)) (p := (y.1, y.2.1)) hy.2⟩
  have h1 := Machine.SafeDRev.names (Model.mt_equivariant hE) hW1 T.sem_smul
    (Q₀ := {y : X × Part 𝔸 W T.Fml | y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs}) (S₀ := ∅) hQ₁
    (supports_emptyParts _) (Tree.thrF_supports (supports_mono hD hc))
    (Finset.union_subset_left hqD)
    (Machine.Safe.safeDRev (sem := T.sem) hs (emp : Tok 𝔸 T.Fml) (fun _ => ∅))
  have h2 := Machine.SafeDRev.frame h1 hjq.1
  have hjs : ∀ x, supp (𝔸 := 𝔸) (j x) ⊆ supp x := fun x =>
    supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => r.den (γ, j x) := fun π hπ x => by
    have h0 : π • r.den (γ, j x) = r.den (π • ((γ, j x) : I.env (A :: Γ))) :=
      CTm.den_smul π r (γ, j x)
    rw [h0]
    show r.den (π • γ, π • j x) = r.den (γ, j (π • x))
    rw [smul_eq_of_fixes_supp hπ, hj]
  unfold SafeAtRev
  refine Machine.SafeDRev.bind hd hD
    (Machine.SafeDRev.conseq h2 (fun _ => subset_rfl) fun _ y hy => ?_) fun D' x p' hDD hx hm => ?_
  · obtain ⟨p, -, hp⟩ := hy
    exact hp.1
  · obtain ⟨p, hp, ⟨hτ, hm⟩, hpD⟩ := hm
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D' := by
      rw [part_W1 hW1 _ _ _ hp]
      exact Finset.union_subset hpD ((Finset.union_subset_right hqD).trans hDD)
    have hp' : Join ((p.1, emp) : Part 𝔸 W T.Fml) f.1 p' := by
      have e : p = (p.1, emp) := Prod.ext rfl hτ
      rw [← e]
      exact hp
    have hsub : supp (𝔸 := 𝔸) ((γ, j x) : I.env (A :: Γ)) ⊆ D' :=
      (Finset.subset_of_eq (supp_cons γ (j x))).trans
        (Finset.union_subset (hD.trans hDD) ((hjs x).trans (supp_of_supports_ret hx)))
    have := hr (γ, j x) (p', q.2) (hlink x p.1 hm f hf (p', q.2) ⟨hp', hjq.2⟩) D' hsub hp'D
    unfold SafeAtRev at this
    rwa [postD_wk] at this

omit hE hW1 in
/-- The postcondition of an action is supported by the names of the environment. -/
private theorem supports_actPost {f : S.EOp} (sp : Spec I f) (fr : Prop)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ sp.post (I.val v γ) (I.val e γ) q.1 ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
  refine supports_set fun π hπ q hq => ⟨?_, fun hfr => disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  have := sp.post_smul π _ _ q.1 q.2 hq.1
  rwa [← I.val_smul, ← I.val_smul, smul_eq_of_fixes_supp hπ] at this

/-- op and its variant for a fresh action, with any use of the postcondition. -/
theorem proof_op_auxRev (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {P' : CAssn T (S.etrg f :: Γ)}
    {r : CTm T (S.etrg f :: Γ) l .reg}
    (hP' : ∀ (γ : I.env Γ) (x : I.ty (S.etrg f)) (q : LPart 𝔸 W T.Fml),
      q ∈ ((liftA T (sp.postAt v e)).star F.wk).sat (γ, x) →
      (fr → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) → q ∈ P'.sat (γ, x))
    (hr : CValidRegRev L.wk r P') :
    CValidRegRev L (.op f v r) ((liftA T (sp.preAt v e)).star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hT := (holds_act hI hW1 (m := .part) sp hsp (ro := False) (det := False) False.elim
    False.elim (I.val v γ) (I.val e γ) (D₀ := supp γ)
    (Finset.union_subset (supp_val v γ) (supp_val e γ))).1
  exact proof_safe_stepRev hE hW1 (P' := P') γ id (fun _ _ => rfl) (supports_act v γ)
    (Machine.Acts.op (Or.inl (.loc (.base ⟨f, I.val v γ⟩ (hL _))))) hT
    (supports_actPost sp fr v e γ)
    (fun x h hx g hg qf hj => hP' γ x qf ⟨stPart T h, g, ⟨hx.1, rfl, rfl⟩, hg, hj⟩ hx.2)
    hr hpre hf hjq hD hqD

theorem CValidRegRev.proof_inhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (hr : CValidRegRev L.wk r ((liftA T P).star F.wk)) :
    CValidRegRev L (.inhale A P r) F := fun γ q hq D hD hqD => by
  have hT := triple_inhale (M₀ := I.mach) (El := TyDen I.base) hW1 (P.fam γ)
    (supports_empSet (W := W) (supp (𝔸 := 𝔸) γ))
  have hQ := supports_mono (Finset.union_subset (P.supp_fam γ) subset_rfl)
    (supports_inhalePost (P.fam γ) (supports_empSet (W := W) (supp (𝔸 := 𝔸) γ)))
  exact proof_safe_stepRev hE hW1 (P' := (liftA T P).star F.wk) γ id (fun _ _ => rfl) (supports_inhale P γ)
    (Machine.Acts.op (Or.inl (.inhale (P.fam γ)))) hT hQ
    (fun x h hx g hg qf hj => by
      obtain ⟨p, e, hp, he, hpe⟩ := hx
      rw [Set.mem_singleton_iff] at he
      rw [he] at hpe
      have e1 : h = p := join_func hpe (join_emp p)
      exact ⟨stPart T h, g, ⟨e1 ▸ hp, rfl, rfl⟩, hg, hj⟩)
    hr rfl hq (join_stPart_emp q) hD hqD

theorem CValidRegRev.proof_exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : CValidRegRev L.wk r (F.wk.and (Assn.eqTop e))) :
    CValidRegRev L (.exhale A P r) ((liftA T (P.subst e)).star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hT := (triple_exhale (M₀ := I.mach) (El := TyDen I.base) hW1 (hdet γ) (I.val e γ)
    (supports_empSet (W := W) (supp (𝔸 := 𝔸) γ))).1
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      {q : I.ty A × W | q.2 ∈ ({emp} : Set W) ∧ q.1 = I.val e γ} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem (supports_empSet (supp γ)) hπ hq.1, ?_⟩
    show π • q.1 = I.val e γ
    rw [hq.2, ← I.val_smul, smul_eq_of_fixes_supp hπ]
  exact proof_safe_stepRev hE hW1 (P' := F.wk.and (Assn.eqTop e)) γ id (fun _ _ => rfl)
    (supports_exhale P γ) (Machine.Acts.op (Or.inl (.loc (.exhale (P.fam γ) (hdet γ))))) hT hQ
    (fun x h hx g hg qf hj => by
      obtain ⟨he, hx⟩ := hx
      have he' : h = emp := he
      have hx' : x = I.val e γ := hx
      rw [he'] at hj
      rw [eq_of_join_stPart_emp hj]
      exact ⟨hg, hx'.trans (T.val_eq e γ).symm⟩)
    hr ⟨q₁.1.1, emp, hpre, rfl, join_emp _⟩ hf hjq hD hqD

theorem CValidRegRev.proof_observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : CValidRegRev L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    CValidRegRev L (.observe A P r) ((liftA T (P.subst e)).star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hPe : (P.subst e).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
    fun w hw => ⟨w, emp, hw, trivial, join_emp w⟩
  have hT := (triple_observe (M₀ := I.mach) (El := TyDen I.base) hW1 (hfun γ) (I.val e γ)
    ((P.subst e).supports γ) hPe).1
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      {q : I.ty A × W | q.2 ∈ (P.subst e).sat γ ∧ q.1 = I.val e γ} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem ((P.subst e).supports γ) hπ hq.1, ?_⟩
    show π • q.1 = I.val e γ
    rw [hq.2, ← I.val_smul, smul_eq_of_fixes_supp hπ]
  exact proof_safe_stepRev hE hW1 (P' := ((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) γ id
    (fun _ _ => rfl) (supports_observe P γ)
    (Machine.Acts.op (Or.inl (.loc (.observe (P.fam γ) (hfun γ))))) hT hQ
    (fun x h hx g hg qf hj => by
      obtain ⟨hh, hx⟩ := hx
      have hx' : x = I.val e γ := hx
      exact ⟨⟨stPart T h, g, ⟨hh, rfl, rfl⟩, hg, hj⟩, hx'.trans (T.val_eq e γ).symm⟩)
    hr hpre hf hjq hD hqD

theorem CValidRegRev.proof_new {P : CAssn T Γ} {r : CTm T (.base I.loc :: Γ) l .reg}
    (hr : CValidRegRev L.wk r (P.wk.and Assn.fresh)) : CValidRegRev L (.new r) P :=
  fun γ q hq D hD hqD => by
    let j : 𝔸 → I.ty (.base I.loc) := fun x => I.ofName x
    have hj : ∀ (π : FinPerm 𝔸) (x : 𝔸), j (π • x) = π • j x := I.ofName_smul
    have hsub : ∀ x : 𝔸, supp (𝔸 := 𝔸) (j x) ⊆ {x} := fun x => by
      rw [← supp_name x]
      exact supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
    have hT := (triple_new (M₀ := I.mach) (El := TyDen I.base)
      (supports_empSet (W := W) (supp (𝔸 := 𝔸) γ)) (supp γ)).1
    have hQ := supports_newPost (supports_empSet (W := W) (supp (𝔸 := 𝔸) γ)) (supp γ)
    rw [Finset.union_self] at hQ
    exact proof_safe_stepRev hE hW1 (P' := P.wk.and Assn.fresh) γ j hj (fun π _ => I.smul_new π)
      (Machine.Acts.op (Or.inl (.loc .new))) hT hQ
      (fun x h hx g hg qf hj' => by
        obtain ⟨he, hx⟩ := hx
        have he' : h = emp := he
        rw [he'] at hj'
        rw [eq_of_join_stPart_emp hj']
        refine ⟨hg, Finset.disjoint_left.2 fun a ha hγ => ?_⟩
        have := hsub x ha
        rw [Finset.mem_singleton] at this
        exact hx (this ▸ hγ))
      hr rfl hq (join_stPart_emp q) hD hqD

end

end Ref

end SSA
