module

public import Silmaril.SSA.Krishnaswami9BA.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/StepTot.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {l : S.LTy}

section

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem proof_safe_stepT {Post : PostL T l} {A : S.Ty} {a : I.sig.Act} {d : I.ty A → T.Tr (I.lab l)}
    {P' : I.ty A → Set (LPart 𝔸 W T.Fml)} {F : CAssn T Γ} (γ : I.env Γ)
    (j : I.sig.R a → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.op a : I.T (I.sig.R a)))
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach)
      (Tree.op a : I.T (I.sig.R a)))
    {Pre : Set W} {Qs : Set (I.sig.R a × W)} (hT : I.M.TripleTotal (Tree.op a) Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P' (j x))
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hr : ∀ x : I.ty A, ∀ q ∈ P' x, ∀ D : Finset 𝔸,
      supp ((γ, x) : I.env (A :: Γ)) ⊆ D → supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ),
      q.2.Allows m O → SafePT Post D (d x) q m O)
    {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {m : WithTop ℕ} {O : Finset ℕ} (ha : q.2.Allows m O) :
    SafePT Post D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op a : I.T (I.sig.R a)))
        fun x => d (j x)) q m O := by
  have hs : I.Mt.Safe {emp} D (Tree.op a) h (fun _ => Qs) :=
    Model.safe_mt hA
      (Machine.Triple.safe hW1 (fun _ h => h.persAct hW1) hA hT.1 hQs (supports_mono hD hc) hD hh)
  have e0 : supp (𝔸 := 𝔸) q.1 = supp ((h, emp) : Part 𝔸 W T.Fml) ∪ supp f.1 :=
    part_W1 hW1 _ _ _ hjq.1
  rw [e0] at hqD
  -- the step alone, with the names of its part known at the end
  let Q₀ : Finset ℕ → Set (I.sig.R a × Part 𝔸 W T.Fml) := fun O' =>
    {y | O' = O ∧ y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs}
  have hQ₁ : ∀ O', Supports (↑D : Set 𝔸) (Q₀ O') := fun O' =>
    supports_set fun π hπ y hy => ⟨hy.1, (congrArg (π • ·) hy.2.1).trans (NomSepAlg.smul_emp π),
      Supports.smul_mem hQs (fun a ha => hπ a (hD ha)) (p := (y.1, y.2.1)) hy.2.2⟩
  have h0 : I.Mt.SafeDTotRev True T.sem T.lvl (fun O' _ => Q₀ O') (fun _ _ => ∅) D
      (Tree.thrF (Tree.op a)) ((h, emp) : Part 𝔸 W T.Fml) m O :=
    Machine.Safe.safeDTot_opRev (tot := True) (sem := T.sem) (lvl := T.lvl) hs
      (fun _ g w hjw he => (hT.2 h hh g w hjw).2 (Machine.blocked_op_iff.2 (I.mt_sub.step_some he)))
      (emp : Tok 𝔸 T.Fml) (fun _ _ => ∅) m O
  have h1 := Machine.SafeDTotRev.names (Model.mt_equivariant hE) hW1 T.sem_smul T.lvl_smul
    (S₀ := fun _ => ∅) hQ₁ (fun _ => supports_emptyParts _)
    (Tree.thrF_supports (supports_mono hD hc)) (Finset.union_subset_left hqD) h0
  have h2 := Machine.SafeDTotRev.frame h1 hjq.1
  have hjs : ∀ x, supp (𝔸 := 𝔸) (j x) ⊆ supp x := fun x =>
    supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => d (j x) := fun π hπ x => by
    show π • d (j x) = d (j (π • x))
    rw [hds π hπ, hj]
  unfold SC.SafePT
  refine Machine.SafeDTotRev.bind hd hD
    (Machine.SafeDTotRev.conseq h2 (fun _ _ => subset_rfl) fun _ _ y hy => ?_)
    fun O' D' x p' hDD hx hm => ?_
  · obtain ⟨p, -, hp⟩ := hy
    exact hp.1
  · obtain ⟨p, hp, ⟨hO, hτ, hm⟩, hpD⟩ := hm
    have hO' : O' = O := hO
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
    have this : SafePT Post D' (d (j x)) (p', q.2) m O :=
      hr (j x) (p', q.2) (hlink x p.1 hm f hf (p', q.2) ⟨hp', hjq.2⟩) D' hsub hp'D m O ha
    rw [hO']
    exact this

omit hE hW1 in
/-- The postcondition of an action is supported by the names of the environment. -/
private theorem supports_actPost {f : S.EOp} (sp : Spec I.toInterpretation f) (fr : Prop)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ sp.post (I.val v γ) (I.val e γ) q.1 ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
  refine supports_set fun π hπ q hq => ⟨?_, fun hfr => disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  have := sp.post_smul π _ _ q.1 q.2 hq.1
  rwa [← I.val_smul, ← I.val_smul, smul_eq_of_fixes_supp hπ] at this

theorem proof_scTot_opAt (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr) : (scTot T).OpAt sp fr :=
  fun {Γ l Post} v e {F γ d} hds hr (q : LPart 𝔸 W T.Fml) hq D hD hqD m O ha => by
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hT : I.M.TripleTotal _ _ _ := (holds_act hI hW1 (m := .tot) sp hsp (ro := False)
    (det := False) False.elim False.elim (I.val v γ) (I.val e γ) (D₀ := supp γ)
    (Finset.union_subset (supp_val v γ) (supp_val e γ))).1
  show SafePT Post D _ q m O
  exact proof_safe_stepT hE hW1
    (P' := fun x => {q | q ∈ ((liftA T (sp.postAt v e)).star F.wk).sat (γ, x) ∧
      (fr → Disjoint (supp (𝔸 := 𝔸) x) (supp γ))})
    γ id (fun _ _ => rfl) (supports_act v γ)
    (Machine.Acts.op (.base ⟨f, I.val v γ⟩ (hL _))) hT (supports_actPost sp fr v e γ)
    (fun x h hx g hg qf hj => by exact ⟨⟨stPart T h, g, ⟨hx.1, rfl, rfl⟩, hg, hj⟩, hx.2⟩)
    hds (fun x q hq D hD hqD => hr x hq.2 q hq.1 D hD hqD) hpre hf hjq hD hqD ha

theorem proof_scTot_observe : (scTot T).Observe :=
  fun {Γ l Post A P F} e {γ d} hfun _ hds hr (q : LPart 𝔸 W T.Fml) hq D hD hqD m O ha => by
  change q ∈ _ at hq
  have hne : (((liftA T (P.subst e)).star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hPe : (P.subst e).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
    fun w hw => ⟨w, emp, hw, trivial, join_emp w⟩
  have hT := (triple_observe (M₀ := I.mach) (El := TyDen I.base) hW1 (hfun hne) (I.val e γ)
    ((P.subst e).supports γ) hPe)
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      {q : I.ty A × W | q.2 ∈ (P.subst e).sat γ ∧ q.1 = I.val e γ} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem ((P.subst e).supports γ) hπ hq.1, ?_⟩
    show π • q.1 = I.val e γ
    rw [hq.2, ← I.val_smul, smul_eq_of_fixes_supp hπ]
  show SafePT Post D _ q m O
  exact proof_safe_stepT hE hW1
    (P' := fun x => (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)).sat (γ, x)) γ id
    (fun _ _ => rfl) (supports_observe P γ)
    (Machine.Acts.op (.observe (P.fam γ) (hfun hne))) hT hQ
    (fun x h hx g hg qf hj => by
      obtain ⟨hh, hx⟩ := hx
      have hx' : x = I.val e γ := hx
      exact ⟨⟨stPart T h, g, ⟨hh, rfl, rfl⟩, hg, hj⟩, hx'.trans (T.val_eq e γ).symm⟩)
    hds (fun x q hq D hD hqD => hr x q hq D hD hqD) hpre hf hjq hD hqD ha

end

end Ref

end SSA.Designated
