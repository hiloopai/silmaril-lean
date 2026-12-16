module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.SafeNames.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyStep.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyRel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyStep.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem}
  {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {l : S.LTy}

theorem proof_ra_stepK {Post : PostL T l} {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {d : I.ty A → T.Tr (I.lab l)}
    {P' : I.ty A → Set (LPart 𝔸 W T.Fml)} {F : CAssn T Γ} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c)
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach) c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P' (j x))
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hr : ∀ x : I.ty A, (raPart R T).ValidAt Post (supp ((γ, x) : I.env (A :: Γ))) (d x) (P' x))
    {h : W} (hh : h ∈ Pre) {f : LPart 𝔸 W T.Fml} (hf : f ∈ F.sat γ) {ρ : (raPart R T).Rs}
    (hjq : Join (stPart T h) f ((raPart R T).er ρ)) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hK : (raPart R T).Kn D ρ) :
    (raPart R T).safe Post D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => d (j x)) ρ := by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hV, hqD⟩ := hK
  have hjq1 : Join ((h, emp) : Part 𝔸 W T.Fml) f.1 (R.eraseP q.1) := hjq.1
  have hjq2 : Join Obs.none f.2 q.2 := hjq.2
  have hW1 : NomSepAlg.W1 𝔸 W := R.sc_w1
  obtain ⟨r₁, r₂, hjr, e1, e2⟩ := R.eraseP_split hjq1
  have hc12 := (R.cur_join hjr.1).1 hcur
  -- the step alone is SC-safe from the erasure of its part
  have hs : I.Mt.Safe {emp} D c h (fun _ => Qs) :=
    Model.safe_mt hA
      (Machine.Triple.safe hW1 (fun _ h => h.persAct hW1) hA hT hQs (supports_mono hD hc) hD hh)
  have h0 : I.Mt.SafeDRev T.sem
      (fun _ => {y : X × Part 𝔸 W T.Fml | y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs}) (fun _ => ∅) D
      (Tree.thrF c) (R.eraseP r₁) := by
    rw [e1]
    exact Machine.Safe.safeDRev (sem := T.sem) hs (emp : Tok 𝔸 T.Fml) (fun _ => ∅)
  -- so it is RA-safe at the view, which is current for its part
  have h1 := R.rSafeD_of_safeD (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hc12.1 hV h0
  -- the frame is kept, and the view at the end is current for it
  have h2 := RAV.RSafeD.frame_sem R.viewGrows
    (F := fun V' => {r : Part 𝔸 Mem T.Fml | r = r₂ ∧ R.Cur V' r.1})
    (fun _ _ hVV _ hr => ⟨hr.1, R.cur_mono hr.2 hVV⟩) h1 hjr ⟨rfl, hc12.2⟩
  -- the names of the part are known at the end
  have h3 := RAV.RSafeD.names_via_map R.w1 h2 hqD
  have hjs : ∀ x, supp (𝔸 := 𝔸) (j x) ⊆ supp x := fun x =>
    supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => d (j x) := fun π hπ x => by
    show π • d (j x) = d (j (π • x))
    rw [hds π hπ, hj]
  refine RAV.RSafeD.bind hd hD
    (RAV.RSafeD.conseq h3 (fun _ => subset_rfl) fun _ y hy => ?_)
    fun D' x V' p' hDD hx hV' hm => ?_
  · obtain ⟨⟨p, f', -, hp, -⟩, -⟩ := hy
    exact hp.1.elim
  · obtain ⟨⟨p, f', hp, ⟨⟨hτ, hm⟩, hcp⟩, rfl, hcf⟩, hp'D⟩ := hm
    have hp' : Join ((R.erase p.1, emp) : Part 𝔸 W T.Fml) f.1 (R.eraseP p') := by
      have e : R.eraseP p = (R.erase p.1, emp) := Prod.ext rfl hτ
      rw [← e, ← e2]
      exact R.eraseP_join hp
    have hsub : supp (𝔸 := 𝔸) ((γ, j x) : I.env (A :: Γ)) ⊆ D' :=
      (Finset.subset_of_eq (supp_cons γ (j x))).trans
        (Finset.union_subset (hD.trans hDD) ((hjs x).trans (supp_of_supports_ret hx)))
    exact hr (j x) (V', (p', q.2))
      (hlink x (R.erase p.1) hm f hf (R.eraseP p', q.2) ⟨hp', hjq2⟩) D' hsub
      ⟨(R.cur_join hp.1).2 ⟨hcp, hcf⟩, hV', hp'D⟩

/-- The postcondition of an action is supported by the names of the environment. -/
private theorem supports_actPostR {f : S.EOp} (sp : Spec I.toInterpretation f) (fr : Prop)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ sp.post (I.val v γ) (I.val e γ) q.1 ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
  refine supports_set fun π hπ q hq => ⟨?_, fun hfr => disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  have := sp.post_smul π _ _ q.1 q.2 hq.1
  rwa [← I.val_smul, ← I.val_smul, smul_eq_of_fixes_supp hπ] at this

theorem proof_raPart_opAt {f : S.EOp} (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr) :
    (raPart R T).OpAt sp fr :=
  fun {Γ l Post} v e {F γ d} hds hr ρ hq D hD hK => by
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hT := (holds_act (mach_noInvent_of_over R) R.sc_w1 (m := .part) sp hsp (ro := False)
    (det := False) False.elim False.elim (I.val v γ) (I.val e γ) (D₀ := supp γ)
    (Finset.union_subset (supp_val v γ) (supp_val e γ))).1
  exact proof_ra_stepK (R := R) (T := T)
    (P' := fun x => {q : LPart 𝔸 W T.Fml | q ∈ ((liftA T (sp.postAt v e)).star F.wk).sat (γ, x) ∧
      (fr → Disjoint (supp (𝔸 := 𝔸) x) (supp γ))})
    γ id (fun _ _ => rfl) (supports_act v γ)
    (Machine.Acts.op (.base ⟨f, I.val v γ⟩ (mach_localAct_of_over R _))) hT
    (supports_actPostR sp fr v e γ)
    (fun x h hx g hg qf hj => ⟨⟨stPart T h, g, ⟨hx.1, rfl, rfl⟩, hg, hj⟩, hx.2⟩)
    hds (fun x ρ' hq' D' hD' hK' => hr x hq'.2 ρ' hq'.1 D' hD' hK') hpre hf hjq hD hK

theorem proof_raPart_observe : (raPart R T).Observe :=
  fun {Γ l Post A P F} e {γ d} hfun _ hds hr ρ hq D hD hK => by
  have hq' : eraseL R ρ.2 ∈ ((liftA T (P.subst e)).star F).sat γ := hq
  have hne : (((liftA T (P.subst e)).star F).sat γ).Nonempty := ⟨_, hq'⟩
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hPe : (P.subst e).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
    fun w hw => ⟨w, emp, hw, trivial, join_emp w⟩
  have hT := (triple_observe (M₀ := I.mach) (El := TyDen I.base) R.sc_w1 (hfun hne) (I.val e γ)
    ((P.subst e).supports γ) hPe).1
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      {q : I.ty A × W | q.2 ∈ (P.subst e).sat γ ∧ q.1 = I.val e γ} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem ((P.subst e).supports γ) hπ hq.1, ?_⟩
    show π • q.1 = I.val e γ
    rw [hq.2, ← I.val_smul, smul_eq_of_fixes_supp hπ]
  exact proof_ra_stepK (R := R) (T := T)
    (P' := fun x => (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)).sat (γ, x)) γ id
    (fun _ _ => rfl) (supports_observe P γ)
    (Machine.Acts.op (.observe (P.fam γ) (hfun hne))) hT hQ
    (fun x h hx g hg qf hj => by
      obtain ⟨hh, hx⟩ := hx
      have hx' : x = I.val e γ := hx
      exact ⟨⟨stPart T h, g, ⟨hh, rfl, rfl⟩, hg, hj⟩, hx'.trans (T.val_eq e γ).symm⟩)
    hds hr hpre hf hjq hD hK

end Ref

end SSA.Designated
