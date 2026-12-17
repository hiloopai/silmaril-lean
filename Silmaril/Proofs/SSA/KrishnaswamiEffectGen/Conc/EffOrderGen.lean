module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderGen.lean
   Revisions d3fc7e26a9140566dfc09284fab29b798806d60e
   and 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

theorem _root_.SSA.Designated.SC.proof_eg_unitR_bind (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {π : Pred}
    (hDS : π = .det → DetSeq T) {Z Y : Type} [Nominal 𝔸 Z] [Nominal 𝔸 Y] {D sd : Finset 𝔸}
    {c : T.Tr Z} {d : Z → T.Tr Y} {p : Part 𝔸 W T.Fml}
    {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W T.Fml)}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hp : supp p ⊆ D)
    (hc : _root_.SSA.Pool.ValidRuns I.Mt T.sem Mid (fun _ => ∅) D c p)
    (hu : _root_.SSA.Pool.UnitR I.Mt T.sem π D c p)
    (hk : ∀ D' z r, D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret z : T.Tr Z) → supp r ⊆ D' →
      (∃ D'', D' ⊆ D'' ∧ (z, r) ∈ Mid D'') → _root_.SSA.Pool.UnitR I.Mt T.sem π D' (d z) r)
    (hv : _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    _root_.SSA.Pool.UnitR I.Mt T.sem π D (Tree.bind c d) p := by
  cases π with
  | ro =>
    refine _root_.SSA.Pool.RoR.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hd hsd hu (fun hs e hle => ?_) hv
    obtain ⟨D', hDD, hm⟩ := _root_.SSA.Pool.LeRet.mem_post hs hle hc
    exact hk D e p subset_rfl hle.valid'.sup hp ⟨D', hDD, hm⟩
  | det => exact hDS rfl hd hsd hp hc hu hk hv
  | nb =>
    exact _root_.SSA.Pool.NbR.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hd hsd (_root_.SSA.Pool.ValidRuns.names hW1 hc) hu
      (fun D' z r hDD hz hm => hk D' z r hDD hz hm.2 ⟨D', subset_rfl, hm.1⟩) hv

section At

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {π : Pred} {D : Finset 𝔸}
  {q : LPart 𝔸 W T.Fml}

theorem _root_.SSA.Designated.SC.EffAtR.proof_eg_bindS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hDS : π = .det → DetSeq T)
    {M : LTyR T.parts Γ k} {γ : I.env Γ}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAtR π M D c q)
    (hR : _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => postP (M.at γ) q.2) (fun _ => ∅) D c q.1)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAtR π L D' (d x) q') :
    EffAtR π L D (Tree.bind c d) q := by
  have hboth := _root_.SSA.Pool.ValidRuns.inter hc.1 hR
  have hx : ExitsAt π L D (Tree.bind c d) q := by
    refine _root_.SSA.Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hd hD (_root_.SSA.Pool.ValidRuns.names hW1 hboth)
      fun D' z r hDD hz hm => ?_
    obtain ⟨⟨hπz, O, hO⟩, hr⟩ := hm
    exact (hk z hπz (r, q.2.set O) hO D'
      (Finset.union_subset (hD.trans hDD) (Machine.supported_ret_subset hz)) hr).1
  refine ⟨hx, proof_eg_unitR_bind hE hI hW1 hL hDS hd hD hq hboth hc.2
    (fun D' z r hDD hz hr hm => ?_) hx.univ⟩
  obtain ⟨D'', -, hπz, O, hO⟩ := hm
  exact (hk z hπz (r, q.2.set O) hO D'
    (Finset.union_subset (hD.trans hDD) (Machine.supported_ret_subset hz)) hr).2

end At

section Slet

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEffLabR.proof_eg_sletS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hDS : DetSeq T)
    {M : LTyR T.parts Γ k}
    {K : LTyR T.parts Γ k'} {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab k')}
    (ht : CEffLabR L t M) (hs : CEffLabR M s K) (hR : (scRuns T).ValidLab M s K) :
    CEffLabR L (.slet t s) K := fun π γ e hπ q hq D hD hqD =>
  EffAtR.proof_eg_bindS hE hI hW1 hL (fun _ => hDS) (t.funSupports_den γ)
    (Finset.subset_union_left.trans hD) hqD
    (hs π γ e hπ q hq D hD hqD) (scRuns_validLab.1 hR γ e q hq D hD hqD)
    (fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD')

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_sletS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hDS : DetSeq T)
    {M : LTyR T.parts Γ k}
    {P : CAssn T Γ} {δ : Fx} {t : CTm T Γ ξ l (.lab k)} {r : CTm T Γ ξ k .reg}
    (ht : CEffLabR L t M) (hr : CEffRegR M r P δ) (hR : (scRuns T).ValidReg M r P) :
    CEffRegR L (.slet t r) P δ := fun π hπ γ q hq D hD hqD =>
  EffAtR.proof_eg_bindS hE hI hW1 hL (fun _ => hDS) (t.funSupports_den γ) hD hqD
    (hr π hπ γ q hq D hD hqD)
    (scRuns_validReg.1 hR γ q hq D hD hqD)
    (fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD')

end Slet

section Step

variable {l : S.LTy} {L : LTyR T.parts Γ l}

theorem proof_eg_effR_stepK (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
    (hL : ∀ a, I.mach.LocalAct a) (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {π : Pred}
    (hDS : π = .det → DetSeq T)
    {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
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
    (hr : ∀ x : I.ty A, ∀ q ∈ P' x, ∀ D : Finset 𝔸,
      supp ((γ, x) : I.env (A :: Γ)) ⊆ D → supp q.1 ⊆ D → EffAtR π L D (d x) q)
    {h : W} (hh : h ∈ Pre) {D : Finset 𝔸} (hΨ : (EffSem.std hE hI hW1 hL).Ψ π X D c h)
    {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    EffAtR π L D (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => d (j x)) q := by
  have hqD₀ := hqD
  have hs : I.Mt.Safe {emp} D c h (fun _ => Qs) :=
    Model.safe_mt hA
      (Machine.Triple.safe hW1 (fun _ h => h.persAct hW1) hA hT hQs (supports_mono hD hc) hD hh)
  have e0 : supp (𝔸 := 𝔸) q.1 = supp ((h, emp) : Part 𝔸 W T.Fml) ∪ supp f.1 :=
    part_W1 hW1 _ _ _ hjq.1
  rw [e0] at hqD
  have hcD : Supports (↑D : Set 𝔸) c := supports_mono hD hc
  have hsD := Machine.Safe.safeDRev (sem := T.sem) hs (emp : Tok 𝔸 T.Fml) (fun _ => ∅)
  have hQ₁ : Supports (↑D : Set 𝔸)
      {y : X × Part 𝔸 W T.Fml | y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs} :=
    supports_set fun π hπ y hy => ⟨(congrArg (π • ·) hy.1).trans (NomSepAlg.smul_emp π),
      Supports.smul_mem hQs (fun a ha => hπ a (hD ha)) (p := (y.1, y.2.1)) hy.2⟩
  have h1 := Machine.SafeDRev.names (Model.mt_equivariant hE) hW1 T.sem_smul
    (Q₀ := {y : X × Part 𝔸 W T.Fml | y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs}) (S₀ := ∅) hQ₁
    (supports_emptyParts _) (Tree.thrF_supports hcD)
    (Finset.union_subset_left hqD) hsD
  have h2 := Machine.SafeDRev.frame h1 hjq.1
  have h3 := Machine.SafeDRev.conseq (Sp' := fun _ => (∅ : Set (Part 𝔸 W T.Fml))) h2
    (fun _ => subset_rfl) fun _ y hy => by
      obtain ⟨p, -, hp⟩ := hy
      exact hp.1
  have hv3 := Machine.SafeDRev.validRuns
    (fun D₁ D₂ h12 y hy => by
      obtain ⟨p, hp, hm, hpD⟩ := hy
      exact ⟨p, hp, hm, hpD.trans h12⟩) (fun _ _ _ => Set.Subset.rfl) h3
  have p1 : I.Mt.PiSafeRev T.sem ((EffSem.std hE hI hW1 hL).Ψ π) (thrGen π)
      (fun _ => {y : X × Part 𝔸 W T.Fml | y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs}) (fun _ => ∅) D
      (Tree.thrF c) ((h, emp) : Part 𝔸 W T.Fml) :=
    Machine.piSafe_thrFRev hcD
      (((EffSem.std hE hI hW1 hL).laws π).bind hcD (funSupports_retInl _) hΨ
        fun _ _ _ _ => ((EffSem.std hE hI hW1 hL).laws π).ret _ _ _)
      fun D' x h' hx => hsD.segEnd_thrF hx
  have p2 := Machine.PiSafeRev.frame ((EffSem.std hE hI hW1 hL).laws π) hW1
    (Model.mt_persAct hL hW1) (thrGen_frame π)
    (Machine.PiSafeRev.names hW1 (Finset.union_subset_left hqD) p1) hjq.1
  have p3 := Machine.PiSafeRev.conseq (Sp' := fun _ => ∅) p2 (fun _ => subset_rfl) fun _ y hy => by
    obtain ⟨p, -, hp⟩ := hy
    exact hp.1
  have hsU : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF c) q.1 :=
    Machine.SafeDRev.conseq h3 (fun _ _ _ => trivial) fun _ => subset_rfl
  have hU : _root_.SSA.Pool.UnitR I.Mt T.sem π D (Tree.thrF c) q.1 := by
    cases π with
    | ro =>
      exact _root_.SSA.Pool.RoR.of_piSafe hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
        (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (supp_state_sub hqD₀)
        hsU p3
    | det =>
      exact _root_.SSA.Pool.DetR.of_piSafe hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
        (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (supp_state_sub hqD₀)
        hsU p3
    | nb =>
      exact _root_.SSA.Pool.NbR.of_piSafe (Model.mt_not_blocked hnb) (fun _ _ _ => Set.Subset.rfl)
        hsU p3
  have hjs : ∀ x, supp (𝔸 := 𝔸) (j x) ⊆ supp x := fun x =>
    supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => d (j x) := fun π hπ x => by
    show π • d (j x) = d (j (π • x))
    rw [hds π hπ, hj]
  have hafter : ∀ (D' : Finset 𝔸) (x : X) (p' : Part 𝔸 W T.Fml), D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → supp p' ⊆ D' →
      (∃ D'' : Finset 𝔸, D' ⊆ D'' ∧ (x, p') ∈
        (fun D₁ : Finset 𝔸 => {y : X × Part 𝔸 W T.Fml | ∃ p : Part 𝔸 W T.Fml, Join p f.1 y.2 ∧
          (p.2 = emp ∧ (y.1, p.1) ∈ Qs) ∧ supp p ⊆ D₁}) D'') →
      EffAtR π L D' (d (j x)) (p', q.2) := by
    rintro D' x p' hDD hx hp'D ⟨D'', -, p, hp, ⟨hτ, hm⟩, -⟩
    have hp' : Join ((p.1, emp) : Part 𝔸 W T.Fml) f.1 p' := by
      have e : p = (p.1, emp) := Prod.ext rfl hτ
      rw [← e]
      exact hp
    have hsub : supp (𝔸 := 𝔸) ((γ, j x) : I.env (A :: Γ)) ⊆ D' :=
      (Finset.subset_of_eq (supp_cons γ (j x))).trans
        (Finset.union_subset (hD.trans hDD) ((hjs x).trans (Machine.supported_ret_subset
          hx)))
    exact hr (j x) (p', q.2) (hlink x p.1 hm f hf (p', q.2) ⟨hp', hjq.2⟩) D' hsub hp'D
  have hx : ExitsAt π L D (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => d (j x)) q :=
    _root_.SSA.Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hd hD (_root_.SSA.Pool.ValidRuns.names hW1 hv3)
      fun D' x p' hDD hx hm => (hafter D' x p' hDD hx hm.2 ⟨D', subset_rfl, hm.1⟩).1
  exact ⟨hx, proof_eg_unitR_bind hE hI hW1 hL hDS hd hD hqD₀ hv3 hU
    (fun D' x p' hDD hx hp'D hm => (hafter D' x p' hDD hx hp'D hm).2) hx.univ⟩

end Step

section Act

variable {l : S.LTy} {L : LTyR T.parts Γ l}

private theorem supports_actPostR {f : S.EOp} (sp : Spec I.toInterpretation f) (fr : Prop)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ sp.post (I.val v γ) (I.val e γ) q.1 ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
  refine supports_set fun π hπ q hq => ⟨?_, fun hfr => disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  have := sp.post_smul π _ _ q.1 q.2 hq.1
  rwa [← I.val_smul, ← I.val_smul, smul_eq_of_fixes_supp hπ] at this

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
  (hL : ∀ a, I.mach.LocalAct a) (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hDS : DetSeq T)

include hnb hDS

private theorem opR_aux {f : S.EOp} (sp : Spec I.toInterpretation f)
    {fr : Prop}
    (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {P' : CAssn T (S.etrg f :: Γ)} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std hE hI hW1 hL).Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hP' : ∀ (γ : I.env Γ) (x : I.ty (S.etrg f)) (q : LPart 𝔸 W T.Fml),
      q ∈ ((liftA T (sp.postAt v.lg e)).star F.wk).sat (γ, x) →
      (fr → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) → q ∈ P'.sat (γ, x))
    (hr : CEffRegR L.wk r P' δ) :
    CEffRegR L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
    have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
    rw [e1] at hjq
    have hT := (holds_act hI hW1 (m := .part) sp hsp (ro := False) (det := False) False.elim
      False.elim (I.val v.lg γ) (I.val e γ) (D₀ := supp γ)
      (Finset.union_subset (supp_val v.lg γ) (supp_val e γ))).1
    have hhD : supp (𝔸 := 𝔸) q₁.1.1 ⊆ D := by
      have e0 : supp (𝔸 := 𝔸) q.1 = supp ((q₁.1.1, emp) : Part 𝔸 W T.Fml) ∪ supp f'.1 :=
        part_W1 hW1 _ _ _ hjq.1
      rw [e0, supp_prod, NomSepAlg.supp_emp, Finset.union_empty] at hqD
      exact Finset.union_subset_left hqD
    exact proof_eg_effR_stepK hE hW1 hI hL hnb (fun _ => hDS) (P' := fun x => {q | q ∈ P'.sat (γ, x)}) γ id
      (fun _ _ => rfl) (supports_act v.lg γ)
      (Machine.Acts.op (.base ⟨f, I.val v.lg γ⟩ (hL _))) hT
      (supports_actPostR sp fr v.lg e γ)
      (fun x h hx g hg qf hj => hP' γ x qf ⟨stPart T h, g, ⟨hx.1, rfl, rfl⟩, hg, hj⟩ hx.2)
      ((CTm.lam r).funSupports_den γ)
      (fun x q hq D hD hqD => EffAtR.wk.1 (hr π hπδ (γ, x) q hq D hD hqD))
      hpre (hgen π hπg γ _ hpre D hD hhD) hf hjq hD hqD

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_op {f : S.EOp} (sp : Spec I.toInterpretation f)
    {fr : Prop}
    (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std hE hI hW1 hL).Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffRegR L.wk r ((liftA T (sp.postAt v.lg e)).star F.wk) δ) :
    CEffRegR L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  opR_aux hE hW1 hI hL hnb hDS sp hsp v e hgen (fun _ _ _ hq _ => hq) hr

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_opFresh {f : S.EOp}
    (sp : Spec I.toInterpretation f)
    (hsp : sp.Valid True) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std hE hI hW1 hL).Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffRegR L.wk r (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh) δ) :
    CEffRegR L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  opR_aux hE hW1 hI hL hnb hDS sp hsp v e
    (P' := ((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh)
    hgen (fun _ _ _ hq hfr => ⟨hq, hfr trivial⟩) hr

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_observe {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)}
    {F : CAssn T Γ}
    {r : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), (((liftA T (P.subst e)).star F).sat γ).Nonempty →
      ∀ h ∈ (P.subst e).sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std hE hI hW1 hL).Ψ π (I.ty A) D (I.observe A (P.fam γ)) h)
    (hr : CEffRegR L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) δ) :
    CEffRegR L (.observe A P r) ((liftA T (P.subst e)).star F) (g.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    have hne : (((liftA T (P.subst e)).star F).sat γ).Nonempty := ⟨q, hq⟩
    obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
    have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
    rw [e1] at hjq
    have hPe : (P.subst e).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
      fun w hw => ⟨w, emp, hw, trivial, join_emp w⟩
    have hT := (triple_observe (M₀ := I.mach) (El := TyDen I.base) hW1 (hfun γ hne) (I.val e γ)
      ((P.subst e).supports γ) hPe).1
    have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
        {q : I.ty A × W | q.2 ∈ (P.subst e).sat γ ∧ q.1 = I.val e γ} := by
      refine supports_set fun π hπ q hq =>
        ⟨Supports.smul_mem ((P.subst e).supports γ) hπ hq.1, ?_⟩
      show π • q.1 = I.val e γ
      rw [hq.2, ← I.val_smul, smul_eq_of_fixes_supp hπ]
    have hhD : supp (𝔸 := 𝔸) q₁.1.1 ⊆ D := by
      have e0 : supp (𝔸 := 𝔸) q.1 = supp ((q₁.1.1, emp) : Part 𝔸 W T.Fml) ∪ supp f'.1 :=
        part_W1 hW1 _ _ _ hjq.1
      rw [e0, supp_prod, NomSepAlg.supp_emp, Finset.union_empty] at hqD
      exact Finset.union_subset_left hqD
    have hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x : I.ty A => r.den (γ, x) :=
      fun π hπ x => by
        have h0 : π • r.den (γ, x) = r.den (π • ((γ, x) : I.env (A :: Γ))) :=
          CTm.den_smul π r (γ, x)
        rw [h0]
        show r.den (π • γ, π • x) = r.den (γ, π • x)
        rw [smul_eq_of_fixes_supp hπ]
    exact proof_eg_effR_stepK hE hW1 hI hL hnb (fun _ => hDS)
      (P' := fun x => {q | q ∈ (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)).sat (γ, x)})
      γ id (fun _ _ => rfl) (supports_observe P γ)
      (Machine.Acts.op (.observe (P.fam γ) (hfun γ hne))) hT hQ
      (fun x h hx g hg qf hj => by
        obtain ⟨hh, hx⟩ := hx
        have hx' : x = I.val e γ := hx
        exact ⟨⟨stPart T h, g, ⟨hh, rfl, rfl⟩, hg, hj⟩, hx'.trans (T.val_eq e γ).symm⟩)
      hds
      (fun x q hq D hD hqD => EffAtR.wk.1 (hr π hπδ (γ, x) q hq D hD hqD))
      hpre (hgen π hπg γ hne _ hpre D hD hhD) hf hjq hD hqD

end Act

section Ex

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}

theorem proof_eg_supports_postX (L : LTyR T.parts Γ l) (π : Pred) (s : Set 𝔸) :
    Supports s (postX L π) :=
  supports_set fun σ _ y hy => by
    show (L.fx (σ • y.1)).has π
    rw [LTyR.fx_smul]
    exact hy

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem _root_.SSA.Designated.SC.EffAtR.proof_eg_forget {π : Pred} {D s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hc : Supports (↑D : Set 𝔸) c) (hq : supp q.1 ⊆ D)
    (h : EffAtR π L (D ∪ s) c q) : EffAtR π L D c q := by
  have hx : ExitsAt π L D c q :=
    _root_.SSA.Pool.ValidRuns.forget_const hW1 (Model.mt_equivariant hE) T.sem_smul hc
      (proof_eg_supports_postX L π _) (supports_emptyParts _) h.1
  refine ⟨hx, ?_⟩
  cases π with
  | ro => exact _root_.SSA.Pool.RoR.forget hW1 (Model.mt_equivariant hE) T.sem_smul hx.univ hq h.2
  | det => exact _root_.SSA.Pool.DetR.forget h.2
  | nb => exact _root_.SSA.Pool.NbR.forget hW1 (Model.mt_equivariant hE) T.sem_smul hc h.2

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_ex {r : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)} {δ : Fx}
    (h : CEffRegR L.wk r.wkG P δ) : CEffRegR L r P.ex δ := fun π hπ γ q hq D hD hqD => by
  obtain ⟨a, ha⟩ := hq
  have h1 := h π hπ (γ, a) q ha (D ∪ supp a)
    (by rw [supp_cons]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left)
  rw [CTm.den_wkG] at h1
  exact EffAtR.proof_eg_forget hE hW1 (supports_mono hD (r.supports_den γ)) hqD (EffAtR.wk.1 h1)

theorem _root_.SSA.Designated.SC.CEffLabR.proof_eg_ex {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CEffLabR L.wk t.wkG M) : CEffLabR L t M.ex := fun π γ e hπ q hq D hD hqD => by
  rw [LTyR.fx_ex] at hπ
  rw [LTyR.at_ex] at hq
  obtain ⟨a, ha⟩ := hq
  have h1 := h π (γ, a) e hπ q ha (D ∪ supp a)
    (by
      rw [supp_cons]
      intro b hb
      have := @hD b
      simp only [Finset.mem_union] at hb this ⊢
      tauto)
    (hqD.trans Finset.subset_union_left)
  rw [CTm.den_wkG] at h1
  exact EffAtR.proof_eg_forget hE hW1 (supports_mono hD ((t.funSupports_den γ).apply e)) hqD
    (EffAtR.wk.1 h1)

end Ex

section Thread

variable {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem proof_eg_effAtR_thrNode {k : ThrKind.{0}} {v : ThrKind.ArgF 𝔸 T.Fml k}
    (hk : k ≠ .fork) (hk' : k ≠ .stop) (hj : k ≠ .join) (ha : k ≠ .acquire)
    {κ : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ → T.Tr (I.lab l)} {D sd : Finset 𝔸}
    {q : LPart 𝔸 W T.Fml} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hs : I.Mt.SafeDRev T.sem (fun D' => {y | EffAtR .nb L D' (κ y.1) (y.2, q.2)}) (fun _ => ∅) D
      (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1) :
    EffAtR .nb L D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) q := by
  have hv := Machine.SafeDRev.validRuns
    (Q := fun D' => {y : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ × Part 𝔸 W T.Fml |
      EffAtR .nb L D' (κ y.1) (y.2, q.2)})
    (fun D₁ D₂ h12 y hy => EffAtR.mono hy h12)
    (fun _ _ _ => Set.Subset.rfl) hs
  have e : Tree.bind (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) κ =
      Tree.node ⟨.inr k, v⟩ κ := by
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  have hx : ExitsAt .nb L D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) q := by
    rw [← e]
    exact _root_.SSA.Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hκ hsd hv fun D' z r _ _ hm => hm.1
  exact ⟨hx, _root_.SSA.Pool.NbR.node hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hκ hsd hv (_root_.SSA.Pool.NbR.thrOp hW1 hk hk' hj ha hv)
    (fun D' r p' _ _ hm => hm.2) hx.univ⟩

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_detach {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEffRegR L r F δ) :
    CEffRegR L (.detach v r) ((handle v.lg Q).star F) (Fx.nbOnly.both δ) :=
  fun π hπ γ q hq D hD hqD => by
  obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
  obtain rfl := Fx.eq_nb_of_nbOnly hπg
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hs := supports_mono hD ((CTm.detach v r).supports_den γ)
  have hj1 : Join f.1 (hdl W (T.tidN.nm (I.val v.lg γ)) (Q.at γ)) q.1 := by
    have := hj.1
    rw [hq₁] at this
    exact join_comm this
  rw [CTm.den_detach] at hs ⊢
  refine proof_eg_effAtR_thrNode hE hI hW1 hL (by simp) (by simp) (by simp) (by simp) (sd := supp γ)
    (fun π hπ _ => r.supports_den γ π hπ) hD
    (Machine.SafeDRev.fold (Machine.safeDF_detachRev (Tree.supports_op (Tree.supports_node_act hs)) hj1
      (he γ) (Machine.safeD_retRev (Tree.supports_ret_iff.2 fun π _ => rfl) ?_)))
  exact hr .nb hπδ γ f hf D hD hfD

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_newlock {R : FmlIn T Γ} {F : CAssn T Γ}
    {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    {δ : Fx} (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEffRegR L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    CEffRegR L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) := fun π hπ γ q hq D hD hqD => by
  have hne : ((R.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
  obtain rfl := Fx.eq_nb_of_nbOnly hπg
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hs := supports_mono hD ((CTm.newlock R r).supports_den γ)
  rw [CTm.den_newlock] at hs ⊢
  have hκ : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      fun ℓ : 𝔸 => r.den ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) := fun π hπ ℓ => by
    have h0 : π • r.den ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) =
        r.den (π • ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))) := CTm.den_smul π r _
    rw [h0]
    show r.den (π • γ, π • T.lckN.of ℓ) = r.den (γ, T.lckN.of (π • ℓ))
    rw [smul_eq_of_fixes_supp hπ, ← T.lckN.of_smul]
    rfl
  refine proof_eg_effAtR_thrNode hE hI hW1 hL (by simp) (by simp) (by simp) (by simp) hκ hD
    (Machine.SafeDRev.fold (Machine.safeDF_newlockRev (Tree.supports_op (Tree.supports_node_act hs))
      (hR γ hne) hq₁ hj.1 fun ℓ hl p' hp' => Machine.safeD_retRev
        (Tree.supports_ret_iff.2 fun π hπ =>
          hπ ℓ (Finset.mem_coe.2 (Finset.mem_insert_self ℓ D))) ?_))
  have hsub : supp (𝔸 := 𝔸) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) ⊆ insert ℓ D := by
    refine (Finset.subset_of_eq (supp_cons (A := .base T.lck) γ (T.lckN.of ℓ))).trans ?_
    refine Finset.union_subset (hD.trans (Finset.subset_insert ℓ D)) ((T.lckN.supp_of ℓ).trans ?_)
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self ℓ D)
  have hp'D : supp (𝔸 := 𝔸) p' ⊆ insert ℓ D := by
    rw [psupp hW1 hp', supp_cell]
    exact Finset.union_subset (hfD.trans (Finset.subset_insert ℓ D))
      (Finset.insert_subset_insert ℓ ((R.supp_at γ).trans hD))
  have hc : ((cell W ℓ (LCell.full false (R.at γ)), Obs.none) : LPart 𝔸 W T.Fml) ∈
      (lockA 1 one_pos (le_refl 1) (.var .z) R.wk).sat
        ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) := by
    refine ⟨?_, rfl, hR γ hne⟩
    show cell W ℓ (LCell.full false (R.at γ)) =
      cell W (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))))
        ⟨1, false, R.at γ, one_pos, le_refl 1⟩
    rw [val_var_z, T.lckN.nm_of]
    rfl
  exact EffAtR.wk.1 (hr .nb hπδ (γ, T.lckN.of ℓ) (p', f.2)
    ⟨(cell W ℓ (LCell.full false (R.at γ)), Obs.none), f, hc, hf, join_none (join_comm hp') f.2⟩
    (insert ℓ D) hsub hp'D)

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_destroy {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (hr : CEffRegR L r (R.assn.star F) δ) :
    CEffRegR L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v.lg R).star F)
      (Fx.nbOnly.both δ) :=
  fun π hπ γ q hq D hD hqD => by
  obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
  obtain rfl := Fx.eq_nb_of_nbOnly hπg
  obtain ⟨q₁, f, ⟨hq₁, hn₁, -⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hs := supports_mono hD ((CTm.destroy v r).supports_den γ)
  have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v.lg γ)) (LCell.full false (R.at γ))) q.1 := by
    have := hj.1
    rw [hq₁] at this
    exact join_comm this
  rw [CTm.den_destroy] at hs ⊢
  refine proof_eg_effAtR_thrNode hE hI hW1 hL (by simp) (by simp) (by simp) (by simp) (sd := supp γ)
    (fun π hπ _ => r.supports_den γ π hπ) hD
    (Machine.SafeDRev.fold (Machine.safeDF_destroyRev (Tree.supports_op (Tree.supports_node_act hs)) hj1
      fun pR hpR p' hp' => Machine.safeD_retRev (Tree.supports_ret_iff.2 fun π _ => rfl) ?_))
  exact hr .nb hπδ γ (p', f.2) ⟨(pR, Obs.none), f, ⟨hpR, rfl⟩, hf, join_none (join_comm hp') f.2⟩
    (D ∪ supp pR) (hD.trans Finset.subset_union_left)
    (by rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD)

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_release {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    {δ : Fx}
    (hr : CEffRegR L r (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v.lg R)).star F) δ) :
    CEffRegR L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v.lg R)).star F) (Fx.nbOnly.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
    obtain rfl := Fx.eq_nb_of_nbOnly hπg
    obtain ⟨q₁, f, ⟨q₂, qc, ⟨qo, qR, ⟨ho1, ho2⟩, ⟨hR1, hR2⟩, hj₀⟩, ⟨hc1, hc2, hc3⟩, hj₁⟩, hf, hj⟩ := hq
    have h21 : q₂.1 = qR.1 := by
      have := hj₀.1
      rw [ho1] at this
      exact join_func this (join_comm (join_emp _))
    have h22 : q₂.2 = Obs.obs m O := by
      have := hj₀.2
      rw [ho2, hR2] at this
      exact join_func this (Obs.join_none_right _)
    have h12 : q₁.2 = Obs.obs m O := by
      have := hj₁.2
      rw [h22, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hjR : Join qR.1 (cellAt x hx hx' true v.lg R γ) q₁.1 := by
      have := hj₁.1
      rwa [h21, hc1] at this
    obtain ⟨p₀, h5, h6⟩ : ∃ p₀, Join qR.1 f.1 p₀ ∧
        Join p₀ (cellAt x hx hx' true v.lg R γ) q.1 := by
      obtain ⟨cf, h1, h2⟩ := join_assoc hjR hj.1
      obtain ⟨p₀, h3, h4⟩ := join_assoc' h2 (join_comm h1)
      exact ⟨p₀, h3, h4⟩
    have hs := supports_mono hD ((CTm.release v r).supports_den γ)
    rw [CTm.den_release] at hs ⊢
    refine proof_eg_effAtR_thrNode hE hI hW1 hL (by simp) (by simp) (by simp) (by simp) (sd := supp γ)
      (fun π hπ _ => r.supports_den γ π hπ) hD
      (Machine.SafeDRev.fold (Machine.safeDF_releaseRev (Tree.supports_op (Tree.supports_node_act hs))
        (cl := ⟨x, true, R.at γ, hx, hx'⟩) rfl hc3 h6 hR1 h5
        fun p' hp' => Machine.safeD_retRev (Tree.supports_ret_iff.2 fun π _ => rfl) ?_))
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D := by
      have e1 : supp (𝔸 := 𝔸) q.1 = supp p₀ ∪ supp (cell W (T.lckN.nm (I.val v.lg γ))
          (⟨x, true, R.at γ, hx, hx'⟩ : LCell T.Fml)) := psupp hW1 h6
      rw [e1, psupp hW1 h5] at hqD
      rw [psupp hW1 hp', supp_cell_setHeld]
      exact Finset.union_subset
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans hqD)
        (Finset.subset_union_right.trans hqD)
    have hmem : ((p', Obs.obs m (O.erase R.lv)) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v.lg R)).star F).sat γ := by
      refine ⟨(cellAt x hx hx' false v.lg R γ, Obs.obs m (O.erase R.lv)), f,
        ⟨(emp, Obs.obs m (O.erase R.lv)), (cellAt x hx hx' false v.lg R γ, Obs.none), ⟨rfl, rfl⟩,
          ⟨rfl, rfl, hc3⟩, join_obs _ _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m (O.erase R.lv)) f.2 (Obs.obs m (O.erase R.lv))
      rw [hf2]
      exact Obs.join_none_right _
    exact hr .nb hπδ γ (p', Obs.obs m (O.erase R.lv)) hmem D hD hp'D

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_fork_d3fc {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegR (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hcR : (scRuns T).ValidReg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEffRegR L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegR L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
    fun π hπ γ q hq D hD hqD => by
  have hne : ((P.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
  obtain rfl := Fx.eq_nb_of_nbOnly hπg
  obtain ⟨hπc, hπδ⟩ := Fx.has_both.1 hπδ
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hs := supports_mono hD ((CTm.fork P Q c r).supports_den γ)
  rw [CTm.den_fork] at hs ⊢
  have hmem : ((q₁.1, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil).sat γ :=
    ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none), ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩, hne⟩
  have hchild : ∀ a ∉ D,
      _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => (∅ : Set (I.lab l × Part 𝔸 W T.Fml)))
        (fun _ => T.sem (Q.at γ)) (insert a D)
        (Tree.bind (c.den γ) fun _ => Tree.stopT) q₁.1 ∧
      _root_.SSA.Pool.NbR I.Mt T.sem (fun _ => T.sem (Q.at γ)) (insert a D)
        (Tree.bind (c.den γ) fun _ => (Tree.stopT : T.Tr (I.lab l))) q₁.1 := by
    intro a _
    have hDa := hD.trans (Finset.subset_insert a D)
    have hqa := hq₁D.trans (Finset.subset_insert a D)
    have h0 := scRuns_validReg.1 hcR γ _ hmem (insert a D) hDa hqa
    have h1 := _root_.SSA.Pool.ValidRuns.conseq (Sp' := fun _ => T.sem (Q.at γ)) h0
      (fun _ => subset_rfl) fun _ _ hy => hy.elim
    have hstop : ∀ (D' : Finset 𝔸) (x : I.lab (.arr .unit)) (p' : Part 𝔸 W T.Fml),
        (x, p') ∈ postP ((LTyR.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ).at γ)
          (Obs.obs Q.lv ∅) →
        _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => (∅ : Set (I.lab l × Part 𝔸 W T.Fml)))
          (fun _ => T.sem (Q.at γ)) D' Tree.stopT p' := by
      intro D' x p' hm
      obtain ⟨O', e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩ := hm
      have hp' : p' = pq.1 := by
        have h2 : Join e.1 pq.1 p' := hj'.1
        rw [he] at h2
        exact join_func h2 (join_comm (join_emp pq.1))
      rw [Tree.stopT_eq]
      refine _root_.SSA.Pool.ValidRuns.stop (fun _ _ _ => Set.Subset.rfl) ?_ ?_
      · rw [← Tree.stopT_eq]
        exact Tree.supports_stopT _
      · rw [hp']
        exact hpq
    have hvc := _root_.SSA.Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1 fun D' x p' _ _ hm => hstop D' x p' hm
    refine ⟨hvc, _root_.SSA.Pool.NbR.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1
      (_root_.SSA.Pool.NbR.stop_mono (hc .nb hπc γ _ hmem (insert a D) hDa hqa).2
        fun _ => Set.empty_subset _)
      (fun D' x p' _ _ hm => ?_)
      (_root_.SSA.Pool.ValidRuns.conseq hvc (fun _ => Set.subset_univ _) fun _ => subset_rfl)⟩
    have h2 := hstop D' x p' hm
    rw [Tree.stopT_eq] at h2 ⊢
    exact _root_.SSA.Pool.NbR.stopNode hW1 h2
  have hparent : ∀ a ∉ D, ∀ pp', Join f.1 (hdl W a (Q.at γ)) pp' →
      EffAtR .nb L (insert a D) (r.den ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))
        (pp', q.2) := by
    intro a _ pp' hpp
    have hsub : supp (𝔸 := 𝔸) ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_cons (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [psupp hW1 hpp, supp_hdl]
      exact Finset.union_subset (hfD.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handle (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_z, T.tidN.nm_of]
    exact EffAtR.wk.1 (hr .nb hπδ (γ, T.tidN.of a) (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_none (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD)
  have huniq : ∀ pc' pp', pc' ∈ T.sem (P.at γ) → Join pc' pp' q.1 → pc' = q₁.1 ∧ pp' = f.1 := by
    intro pc' pp' hpc' hj'
    obtain rfl : pc' = q₁.1 :=
      hP γ hne _ _ _ hpc' hq₁ (Sub.of_join_left hj') (Sub.of_join_left hj.1)
    exact ⟨rfl, join_cancel (join_comm hj') (join_comm hj.1)⟩
  have hx : ExitsAt .nb L D (Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ :
      (thrSigF 𝔸 T.Fml I.sig).Act) (Sum.elim (fun a => r.den (γ, T.tidN.of a))
        fun _ => Tree.bind (c.den γ) fun _ => Tree.stopT)) q :=
    _root_.SSA.Pool.ValidRuns.fold hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ => Set.Subset.rfl)
      (fun _ _ _ => Set.Subset.rfl)
      (Machine.safeDF_forkRev (R := fun Q Sp D c p => _root_.SSA.Pool.ValidRuns I.Mt T.sem Q Sp D c p)
        hs (hP γ hne) hq₁ hj.1 fun a ha =>
          ⟨(hchild a ha).1, fun pp' hpp => (hparent a ha pp' hpp).1⟩)
  refine ⟨hx, _root_.SSA.Pool.NbR.fork hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hx.univ (fun a ha pc' pp' hpc' hj' => ?_)
    fun a ha pc' pp' pp'' hpc' hj' hjh => ?_⟩
  · obtain ⟨rfl, rfl⟩ := huniq pc' pp' hpc' hj'
    exact ⟨_root_.SSA.Pool.ValidRuns.conseq (hchild a ha).1 (fun _ => Set.subset_univ _)
      fun _ => subset_rfl, (hchild a ha).2⟩
  · obtain ⟨rfl, rfl⟩ := huniq pc' pp' hpc' hj'
    exact ⟨(hparent a ha pp'' hjh).1.univ, (hparent a ha pp'' hjh).2⟩

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_forkOf {P Q : FmlIn T Γ} {F : CAssn T Γ} {δc δ : Fx}
    {Lc : LTyR T.parts Γ (.arr .unit)}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hLc : ∀ (γ : I.env Γ) (x : I.lab (.arr .unit)) (p' : Part 𝔸 W T.Fml) (o : Obs),
      (x, p') ∈ postP (Lc.at γ) o → p' ∈ T.sem (Q.at γ))
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegR Lc c (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hcR : (scRuns T).ValidReg Lc c (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEffRegR L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegR L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
    fun π hπ γ q hq D hD hqD => by
  have hne : ((P.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
  obtain rfl := Fx.eq_nb_of_nbOnly hπg
  obtain ⟨hπc, hπδ⟩ := Fx.has_both.1 hπδ
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hs := supports_mono hD ((CTm.fork P Q c r).supports_den γ)
  rw [CTm.den_fork] at hs ⊢
  have hmem : ((q₁.1, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil).sat γ :=
    ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none), ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩, hne⟩
  have hchild : ∀ a ∉ D,
      _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => (∅ : Set (I.lab l × Part 𝔸 W T.Fml)))
        (fun _ => T.sem (Q.at γ)) (insert a D)
        (Tree.bind (c.den γ) fun _ => Tree.stopT) q₁.1 ∧
      _root_.SSA.Pool.NbR I.Mt T.sem (fun _ => T.sem (Q.at γ)) (insert a D)
        (Tree.bind (c.den γ) fun _ => (Tree.stopT : T.Tr (I.lab l))) q₁.1 := by
    intro a _
    have hDa := hD.trans (Finset.subset_insert a D)
    have hqa := hq₁D.trans (Finset.subset_insert a D)
    have h0 := scRuns_validReg.1 hcR γ _ hmem (insert a D) hDa hqa
    have h1 := _root_.SSA.Pool.ValidRuns.conseq (Sp' := fun _ => T.sem (Q.at γ)) h0
      (fun _ => subset_rfl) fun _ _ hy => hy.elim
    have hstop : ∀ (D' : Finset 𝔸) (x : I.lab (.arr .unit)) (p' : Part 𝔸 W T.Fml),
        (x, p') ∈ postP (Lc.at γ) (Obs.obs Q.lv ∅) →
        _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => (∅ : Set (I.lab l × Part 𝔸 W T.Fml)))
          (fun _ => T.sem (Q.at γ)) D' Tree.stopT p' := by
      intro D' x p' hm
      rw [Tree.stopT_eq]
      refine _root_.SSA.Pool.ValidRuns.stop (fun _ _ _ => Set.Subset.rfl) ?_ (hLc γ x p' _ hm)
      rw [← Tree.stopT_eq]
      exact Tree.supports_stopT _
    have hvc := _root_.SSA.Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1 fun D' x p' _ _ hm => hstop D' x p' hm
    refine ⟨hvc, _root_.SSA.Pool.NbR.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1
      (_root_.SSA.Pool.NbR.stop_mono (hc .nb hπc γ _ hmem (insert a D) hDa hqa).2
        fun _ => Set.empty_subset _)
      (fun D' x p' _ _ hm => ?_)
      (_root_.SSA.Pool.ValidRuns.conseq hvc (fun _ => Set.subset_univ _) fun _ => subset_rfl)⟩
    have h2 := hstop D' x p' hm
    rw [Tree.stopT_eq] at h2 ⊢
    exact _root_.SSA.Pool.NbR.stopNode hW1 h2
  have hparent : ∀ a ∉ D, ∀ pp', Join f.1 (hdl W a (Q.at γ)) pp' →
      EffAtR .nb L (insert a D) (r.den ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))
        (pp', q.2) := by
    intro a _ pp' hpp
    have hsub : supp (𝔸 := 𝔸) ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_cons (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [psupp hW1 hpp, supp_hdl]
      exact Finset.union_subset (hfD.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handle (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_z, T.tidN.nm_of]
    exact EffAtR.wk.1 (hr .nb hπδ (γ, T.tidN.of a) (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_none (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD)
  have huniq : ∀ pc' pp', pc' ∈ T.sem (P.at γ) → Join pc' pp' q.1 → pc' = q₁.1 ∧ pp' = f.1 := by
    intro pc' pp' hpc' hj'
    obtain rfl : pc' = q₁.1 :=
      hP γ hne _ _ _ hpc' hq₁ (Sub.of_join_left hj') (Sub.of_join_left hj.1)
    exact ⟨rfl, join_cancel (join_comm hj') (join_comm hj.1)⟩
  have hx : ExitsAt .nb L D (Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ :
      (thrSigF 𝔸 T.Fml I.sig).Act) (Sum.elim (fun a => r.den (γ, T.tidN.of a))
        fun _ => Tree.bind (c.den γ) fun _ => Tree.stopT)) q :=
    _root_.SSA.Pool.ValidRuns.fold hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ => Set.Subset.rfl)
      (fun _ _ _ => Set.Subset.rfl)
      (Machine.safeDF_forkRev (R := fun Q Sp D c p => _root_.SSA.Pool.ValidRuns I.Mt T.sem Q Sp D c p)
        hs (hP γ hne) hq₁ hj.1 fun a ha =>
          ⟨(hchild a ha).1, fun pp' hpp => (hparent a ha pp' hpp).1⟩)
  refine ⟨hx, _root_.SSA.Pool.NbR.fork hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hx.univ (fun a ha pc' pp' hpc' hj' => ?_)
    fun a ha pc' pp' pp'' hpc' hj' hjh => ?_⟩
  · obtain ⟨rfl, rfl⟩ := huniq pc' pp' hpc' hj'
    exact ⟨_root_.SSA.Pool.ValidRuns.conseq (hchild a ha).1 (fun _ => Set.subset_univ _)
      fun _ => subset_rfl, (hchild a ha).2⟩
  · obtain ⟨rfl, rfl⟩ := huniq pc' pp' hpc' hj'
    exact ⟨(hparent a ha pp'' hjh).1.univ, (hparent a ha pp'' hjh).2⟩

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegR (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hcR : (scRuns T).ValidReg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEffRegR L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegR L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffRegR.proof_eg_forkOf hE hI hW1 hL (fun γ x p' o hm => by
    obtain ⟨O', e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩ := hm
    have h2 : Join e.1 pq.1 p' := hj'.1
    rw [he] at h2
    rw [join_func h2 (join_comm (join_emp pq.1))]
    exact hpq) hP hc hcR hr

theorem _root_.SSA.Designated.SC.CEffRegR.proof_eg_forkObs {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegR (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hcR : (scRuns T).ValidReg (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEffRegR L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegR L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffRegR.proof_eg_forkOf hE hI hW1 hL (fun γ x p' o hm => by
    obtain ⟨O', e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩ := hm
    have h2 : Join e.1 pq.1 p' := hj'.1
    rw [he] at h2
    rw [join_func h2 (join_comm (join_emp pq.1))]
    exact hpq) hP hc hcR hr

end Thread

end Ref

end SSA.Designated
