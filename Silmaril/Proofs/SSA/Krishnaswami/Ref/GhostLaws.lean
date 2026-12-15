module

public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/GhostLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

theorem RTm.proof_den_havoc (Q : Assn I Γ) (r : RTm I Γ l .reg) (γ : I.env Γ) :
    (RTm.havoc Q r).den γ = Tree.bind (I.havocT ((Q.wk (A := .unit)).fam γ)) fun _ => r.den γ := by
  show Tree.bind (I.exhale .unit (Q.wk.fam γ)) (fun a =>
    Tree.bind (I.inhale .unit (Q.wk.wk.fam (γ, a))) fun b => r.wk.wk.den ((γ, a), b)) = _
  unfold Model.havocT
  rw [Tree.bind_assoc]
  congr 1
  funext a
  have e : (Q.wk.wk.fam ((γ, a) : I.env (.unit :: Γ)) : Fam 𝔸 (I.ty .unit) W) = Q.wk.fam γ := rfl
  rw [e]
  congr 1
  funext b
  rw [RTm.den_wk, RTm.den_wk]

theorem proof_supports_havocT (Q : Assn I Γ) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.havocT ((Q.wk (A := .unit)).fam γ)) := by
  have h := Tree.supports_bind (supports_exhale (Q.wk (A := .unit)) γ)
    (d := fun _ : I.ty .unit => I.inhale .unit ((Q.wk (A := .unit)).fam γ))
    (t := (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)) (fun π hπ _ => supports_inhale (Q.wk (A := .unit)) γ π hπ)
  rwa [Set.union_self] at h

theorem proof_supports_ret_val {A : S.Ty} (e : Tm S .pure Γ A) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.ret (I.val e γ) : I.T (I.ty A)) := fun π hπ => by
  rw [Tree.smul_ret, ← I.val_smul, smul_eq_of_fixes_supp hπ]

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem AgreeReg.proof_observeLaw {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ}
    (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((P.subst e).star .top)) (r : RTm I (A :: Γ) l .reg) :
    AgreeReg (.observe A P r) (r.subst₁ e) R := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have key : I.M.Agree (Tree.bind (I.observe A (P.fam γ)) fun a => r.den (γ, a))
      (Tree.bind (Tree.ret (I.val e γ)) fun a => r.den (γ, a)) (R.sat γ) := by
    refine Machine.Agree.prefix hM hN (supports_observe P γ) (proof_supports_ret_val e γ)
      (funSupports_cont r γ id fun _ _ => rfl) ?_
    intro h hh g w hj
    obtain ⟨p, t, hp, -, hpt⟩ := hR γ hh
    obtain ⟨tg, h1, h2⟩ := join_assoc hpt hj
    have hset := observeSet_eq (hfun γ) (join_comm h2) hp hW1
    refine Machine.out_op_uniq hM hN ?_
    show orFault (observeSet (A := I.ty A) (P.fam γ) w) = _
    rw [hset, orFault_singleton]
    rfl
  rw [Tree.ret_bind] at key
  show I.M.Agree _ ((r.subst₁ e).den γ) _
  rw [RTm.den_subst₁]
  exact key

theorem AgreeReg.proof_exhaleWeaken {A : S.Ty} {P P' : Assn I (A :: Γ)} {F : Assn I Γ}
    (e : Tm S .pure Γ A) (hPP' : P.Entails P') (hdet : ∀ γ, (P'.fam γ).Determinate)
    (r : RTm I (A :: Γ) l .reg) :
    AgreeReg (.exhale A P' r) (.exhale A P r) ((P.subst e).star F) := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  show I.M.Agree (Tree.bind (I.exhale A (P'.fam γ)) fun a => r.den (γ, a))
    (Tree.bind (I.exhale A (P.fam γ)) fun a => r.den (γ, a)) _
  refine Machine.Agree.prefix hM hN (supports_exhale P' γ) (supports_exhale P γ)
    (funSupports_cont r γ id fun _ _ => rfl) ?_
  rintro h ⟨p, f, hp, -, hpf⟩ g w hj
  obtain ⟨fg, h1, h2⟩ := join_assoc hpf hj
  have hdetP : (P.fam γ).Determinate := fun _ _ _ _ _ _ _ j1 j2 m1 m2 =>
    hdet γ j1 j2 (hPP' _ m1) (hPP' _ m2)
  have hset' := exhaleSet_eq (hdet γ) (join_comm h2) (hPP' _ hp) hW1
  have hset := exhaleSet_eq hdetP (join_comm h2) hp hW1
  have o1 : I.M.out (I.exhale A (P'.fam γ)) w = I.M.out (Tree.ret (I.val e γ)) fg :=
    Machine.out_op_uniq hM hN (by
      show orFault (exhaleSet (A := I.ty A) (P'.fam γ) w) = _
      rw [hset', orFault_singleton]
      rfl)
  have o2 : I.M.out (I.exhale A (P.fam γ)) w = I.M.out (Tree.ret (I.val e γ)) fg :=
    Machine.out_op_uniq hM hN (by
      show orFault (exhaleSet (A := I.ty A) (P.fam γ) w) = _
      rw [hset, orFault_singleton]
      rfl)
  exact o1.trans o2.symm

theorem AgreeReg.proof_exhaleInhale {P F : Assn I Γ} (hsex : ∀ γ, (P.sat γ).Subsingleton)
    (r : RTm I Γ l .reg) : AgreeReg (RTm.havoc P r) r (P.star F) := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have key : I.M.Agree (Tree.bind (I.havocT ((P.wk (A := .unit)).fam γ)) fun _ => r.den γ)
      (Tree.bind (Tree.ret (PUnit.unit : I.ty .unit)) fun _ => r.den γ) ((P.star F).sat γ) := by
    refine Machine.Agree.prefix hM hN (proof_supports_havocT P γ) (s' := ∅) (sd := supp γ)
      (fun π _ => Tree.smul_ret π _) (fun π hπ _ => r.supports_den γ π hπ) ?_
    rintro h ⟨p₀, f, hp, -, hpf⟩ g w hj
    obtain ⟨fg, h1, h2⟩ := join_assoc hpf hj
    let 𝓟 : Fam 𝔸 (I.ty .unit) W := (P.wk (A := .unit)).fam γ
    have hp' : p₀ ∈ 𝓟.sat PUnit.unit := hp
    have hdet : 𝓟.Determinate := fun _ _ _ _ _ _ _ j1 j2 m1 m2 => by
      have e : _ = _ := hsex γ m1 m2
      subst e
      exact ⟨rfl, join_cancel j1 j2⟩
    have hset := exhaleSet_eq hdet (join_comm h2) hp' hW1
    have step1 : I.M.out (I.havocT 𝓟) w = I.M.out (I.inhale .unit 𝓟) fg :=
      Machine.out_op_bind_uniq hM hN (sd := supp γ)
        (fun π hπ _ => supports_inhale (P.wk (A := .unit)) γ π hπ) (by
          show orFault (exhaleSet (A := I.ty .unit) 𝓟 w) = _
          rw [hset, orFault_singleton]
          rfl)
    have hempty : ∀ a : I.ty .unit, supp (𝔸 := 𝔸) (a, p₀) \ supp 𝓟 = ∅ := fun a => by
      rw [Finset.sdiff_eq_empty_iff_subset]
      refine supp_subset fun π hπ => Prod.ext rfl ?_
      exact hsex γ (Fam.smul_mem (𝓟 := 𝓟) hπ hp') hp
    have hinh : inhaleSet 𝓟 fg = {Res.mk ∅ ((PUnit.unit : I.ty .unit), w)} := by
      ext o
      constructor
      · rintro ⟨a, p, wp, hpa, hjp, -, rfl⟩
        have e : p = p₀ := hsex γ hpa hp
        subst e
        obtain rfl := join_func hjp (join_comm h2)
        rw [hempty a]
        rfl
      · rintro rfl
        refine ⟨PUnit.unit, p₀, w, hp', join_comm h2, ?_, ?_⟩
        · rw [hempty]
          exact Finset.disjoint_empty_left _
        · rw [hempty]
    have step2 : I.M.out (I.inhale .unit 𝓟) fg = I.M.out (Tree.ret (PUnit.unit : I.ty .unit)) w :=
      Machine.out_op_uniq hM hN (by
        show some (inhaleSet (A := I.ty .unit) 𝓟 fg) = _
        rw [hinh]
        rfl)
    exact step1.trans step2
  rw [Tree.ret_bind] at key
  show I.M.Agree ((RTm.havoc P r).den γ) _ _
  rw [RTm.proof_den_havoc]
  exact key

theorem AgreeReg.proof_newDiscard (r : RTm I Γ l .reg) (P : Assn I Γ) :
    AgreeReg (.new r.wk) r P := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have hsnew : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (I.new : I.T 𝔸) := fun π _ => I.smul_new π
  have hsu : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun _ : 𝔸 => (Tree.ret (PUnit.unit : I.ty .unit) : I.T (I.ty .unit))) :=
    fun π _ _ => Tree.smul_ret π _
  have key : I.M.Agree
      (Tree.bind (Tree.bind I.new fun _ => (Tree.ret (PUnit.unit : I.ty .unit) : I.T (I.ty .unit)))
        fun _ => r.den γ)
      (Tree.bind (Tree.ret (PUnit.unit : I.ty .unit)) fun _ => r.den γ) (P.sat γ) := by
    have hs1 := Tree.supports_bind hsnew hsu
    rw [Set.union_self] at hs1
    refine Machine.Agree.prefix hM hN hs1 (s' := ∅) (sd := supp γ)
      (fun π _ => Tree.smul_ret π _) (fun π hπ _ => r.supports_den γ π hπ) ?_
    intro h _ g w _
    have hnew : I.M.OutIs I.new w (newSet w) := Machine.outIs_op rfl
    have hb := Machine.OutIs.bind hM hN hsnew hsu hnew ∅ (Finset.Subset.refl _)
      (O' := fun _ _ w' => {Res.mk ∅ ((PUnit.unit : I.ty .unit), w')})
      (fun _ _ w' _ _ => Machine.outIs_ret _ w')
    refine (hb.congr ?_).out_eq (Machine.outIs_ret _ w)
    have hmk : ∀ B : Finset 𝔸, Disjoint B (supp w) →
        Res.mk B ((PUnit.unit : I.ty .unit), w) = Res.mk ∅ ((PUnit.unit : I.ty .unit), w) :=
      fun B hB => Res.mk_congr fun a ha => by
        have hu : supp (𝔸 := 𝔸) (PUnit.unit : I.ty .unit) ⊆ ∅ := supp_subset fun _ _ => rfl
        rw [supp_prod, Finset.mem_union] at ha
        rcases ha with ha | ha
        · exact absurd (hu ha) (by simp)
        · simp [Finset.disjoint_right.1 hB ha]
    ext o
    constructor
    · rintro ⟨B, x, w', o', hex, -, ho', rfl⟩
      obtain ⟨rfl, -, hBw⟩ := exits_new hex
      rw [Set.mem_singleton_iff.1 ho', Res.nu_mk, Finset.union_empty]
      exact hmk B hBw
    · rintro rfl
      obtain ⟨o₀, ho₀⟩ := newSet_nonempty (𝔸 := 𝔸) w
      obtain ⟨B, x, w', hex, -⟩ := (hnew.2.2 o₀).2 ho₀
      obtain ⟨rfl, -, hBw⟩ := exits_new hex
      refine ⟨B, x, w', _, hex, Finset.disjoint_empty_right _, rfl, ?_⟩
      rw [Res.nu_mk, Finset.union_empty]
      exact (hmk B hBw).symm
  rw [Tree.ret_bind, Tree.bind_assoc] at key
  show I.M.Agree (Tree.bind I.new fun x : 𝔸 =>
    (r.wk (A := .base I.loc)).den ((γ, I.ofName x) : I.env (.base I.loc :: Γ))) _ _
  have e : (fun x : 𝔸 => (r.wk (A := .base I.loc)).den ((γ, I.ofName x) : I.env (.base I.loc :: Γ))) =
      fun x => Tree.bind (Tree.ret (PUnit.unit : I.ty .unit)) fun _ => r.den γ := by
    funext x
    rw [Tree.ret_bind]
    exact RTm.den_wk r γ _
  rw [e]
  exact key

end

theorem proof_supp_fam_subset {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    supp (𝔸 := 𝔸) (P.fam γ) ⊆ supp γ :=
  supp_subset fun π hπ => by rw [P.fam_smul, smul_eq_of_fixes_supp hπ]

theorem proof_mk_unit_eq {w : W} {B : Finset 𝔸} (hB : Disjoint B (supp w)) :
    Res.mk B ((PUnit.unit : PUnit.{1}), w) = Res.mk ∅ ((PUnit.unit : PUnit.{1}), w) :=
  Res.mk_congr fun a ha => by
    have hu : supp (𝔸 := 𝔸) (PUnit.unit : PUnit.{1}) ⊆ ∅ := supp_subset fun _ _ => rfl
    rw [supp_prod, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact absurd (hu ha) (by simp)
    · simp [Finset.disjoint_right.1 hB ha]

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem proof_outIs_inhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)}
    (hprec : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) (γ : I.env Γ) (w : W)
    (hav : ∃ (a : I.ty A) (p : W), p ∈ P.sat (γ, a) ∧ ∃ wp, Join w p wp) :
    I.M.OutIs ((RTm.inhale A P (.exhale .unit P.wk (RTm.exit .unit)) :
      RTm I Γ (.arr .unit) .reg).den γ) w {Res.mk ∅ ((PUnit.unit : I.ty .unit), w)} := by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  let u : I.ty .unit := PUnit.unit
  let dt : RTm I (A :: Γ) (.arr .unit) .reg := .exhale .unit P.wk (RTm.exit .unit)
  have hinh : I.M.OutIs (I.inhale A (P.fam γ)) w (inhaleSet (P.fam γ) w) :=
    Machine.outIs_op rfl
  have hb := Machine.OutIs.bind hM hN (supports_inhale P γ)
    (funSupports_cont dt γ id fun _ _ => rfl) hinh (supp γ) (Finset.Subset.refl _)
    (O' := fun _ _ _ => {Res.mk ∅ (u, w)}) (fun B a w' hex hdis => by
      obtain ⟨O, hstep, hmem, hsub, -, hdw⟩ := Machine.exits_op_iff.1 hex
      have h' : some (inhaleSet (A := I.ty A) (P.fam γ) w) = some O := hstep
      obtain rfl := Option.some.inj h'
      obtain ⟨p, hp, hj, -⟩ := inhaleSet_mk (A := I.ty A) hW1 hmem hsub
        (Finset.disjoint_union_right.2 ⟨hdw, hdis.mono_right (proof_supp_fam_subset P γ)⟩)
      have hp' : p ∈ ((P.wk (A := .unit)).fam ((γ, a) : I.env (A :: Γ))).sat u := hp
      have hset := exhaleSet_eq (hprec (γ, a)) hj hp' hW1
      refine (Machine.outIs_ret u w).of_out_eq ?_
      exact Machine.out_op_bind_uniq hM hN (sd := ∅) (fun π _ _ => Tree.smul_ret π _) (by
        show orFault (exhaleSet (A := I.ty .unit) ((P.wk (A := .unit)).fam (γ, a)) w') = _
        rw [hset, orFault_singleton]
        rfl))
  refine hb.congr ?_
  ext o
  constructor
  · rintro ⟨B, x, w', o', hex, -, ho', rfl⟩
    obtain ⟨O, -, -, -, -, hdw⟩ := Machine.exits_op_iff.1 hex
    rw [Set.mem_singleton_iff.1 ho', Res.nu_mk, Finset.union_empty]
    exact proof_mk_unit_eq hdw
  · rintro rfl
    obtain ⟨a₀, p₀, hp₀, hc₀⟩ := hav
    obtain ⟨o₀, ho₀⟩ := inhaleSet_nonempty hW2 (P.fam γ) hp₀ hc₀
    obtain ⟨B, x, w', hex, -⟩ := (hinh.2.2 o₀).2 ho₀
    obtain ⟨B₁, x₁, w₁, hex₁, -, hdis₁⟩ := hex.exists_rep_disjoint hM (supp γ)
    obtain ⟨O, -, -, -, -, hdw⟩ := Machine.exits_op_iff.1 hex₁
    refine ⟨B₁, x₁, w₁, _, hex₁, hdis₁, rfl, ?_⟩
    rw [Res.nu_mk, Finset.union_empty]
    exact (proof_mk_unit_eq hdw).symm

theorem AgreeReg.proof_inhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)}
    {F : Assn I Γ} (hav : P.Avail)
    (hprec : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (r : RTm I Γ l .reg) :
    AgreeReg (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  let u : I.ty .unit := PUnit.unit
  let dt : RTm I (A :: Γ) (.arr .unit) .reg := .exhale .unit P.wk (RTm.exit .unit)
  let pt : RTm I Γ (.arr .unit) .reg := .inhale A P dt
  have key : I.M.Agree (Tree.bind (pt.den γ) fun _ => r.den γ)
      (Tree.bind (Tree.ret u) fun _ => r.den γ) (F.sat γ) :=
    Machine.Agree.prefix hM hN (pt.supports_den γ) (s' := ∅) (sd := supp γ)
      (fun π _ => Tree.smul_ret π _) (fun π hπ _ => r.supports_den γ π hπ) fun h _ g w _ =>
        (proof_outIs_inhaleExhale hE hI hW1 hW2 hprec γ w (hav γ w)).out_eq (Machine.outIs_ret u w)
  rw [Tree.ret_bind] at key
  have e : (RTm.inhale A P (.exhale .unit P.wk r.wk.wk)).den γ =
      Tree.bind (pt.den γ) fun _ => r.den γ := by
    show Tree.bind (I.inhale A (P.fam γ)) (fun a => Tree.bind
      (I.exhale .unit ((P.wk (A := .unit)).fam ((γ, a) : I.env (A :: Γ)))) fun b =>
        r.wk.wk.den (((γ, a), b) : I.env (.unit :: A :: Γ))) =
      Tree.bind (Tree.bind (I.inhale A (P.fam γ)) fun a => Tree.bind
        (I.exhale .unit ((P.wk (A := .unit)).fam ((γ, a) : I.env (A :: Γ)))) fun _ =>
          Tree.ret u) fun _ => r.den γ
    rw [Tree.bind_assoc]
    congr 1
    funext a
    rw [Tree.bind_assoc]
    congr 1
    funext b
    rw [Tree.ret_bind, RTm.den_wk, RTm.den_wk]
  show I.M.Agree ((RTm.inhale A P (.exhale .unit P.wk r.wk.wk)).den γ) _ _
  rw [e]
  exact key

end

theorem _root_.SSA.Nom.Res.proof_nu_eq_of_disjoint {α : Type*} [Nominal 𝔸 α] {B : Finset 𝔸}
    {o : Res 𝔸 α} (h : Disjoint B (supp o)) : Res.nu B o = o := by
  induction o using Res.ind with
  | h C x =>
    rw [Res.nu_mk]
    refine Res.mk_congr fun a ha => ?_
    rw [Finset.mem_union]
    refine ⟨fun h' => h'.elim (fun hB => ?_) id, Or.inr⟩
    by_contra hC
    exact Finset.disjoint_left.1 h hB (by rw [Res.supp_mk, Finset.mem_sdiff]; exact ⟨ha, hC⟩)

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem AgreeReg.proof_havocAbsorb (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR I Γ l} {Q Q' R : Assn I Γ}
    {ε : Fx} (hQQ : Q'.Entails Q)
    (hprec : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) {r : RTm I Γ l .reg}
    (hl : ValidReg .part L (RTm.havoc Q' (RTm.havoc Q r)) R ε) :
    AgreeReg (RTm.havoc Q' (RTm.havoc Q r)) (RTm.havoc Q r) R := fun γ => by
  have hprec' : ∀ γ, ((Q'.wk (A := .unit)).fam γ).Determinate :=
    fun γ _ _ _ _ _ _ _ j1 j2 h1 h2 => hprec γ j1 j2 (hQQ γ h1) (hQQ γ h2)
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  let u : I.ty .unit := PUnit.unit
  let 𝓠 : Fam 𝔸 (I.ty .unit) W := (Q.wk (A := .unit)).fam γ
  let 𝓠' : Fam 𝔸 (I.ty .unit) W := (Q'.wk (A := .unit)).fam γ
  have hsQ : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (fun _ : I.ty .unit => I.havocT 𝓠) :=
    fun π hπ _ => proof_supports_havocT Q γ π hπ
  have hsI : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (fun _ : I.ty .unit => I.inhale .unit 𝓠) :=
    fun π hπ _ => supports_inhale (Q.wk (A := .unit)) γ π hπ
  have hsc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.bind (I.havocT 𝓠') fun _ => I.havocT 𝓠) := by
    have := Tree.supports_bind (proof_supports_havocT Q' γ) hsQ
    rwa [Set.union_self] at this
  have hsk : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (fun _ : I.ty .unit => r.den γ) :=
    fun π hπ _ => r.supports_den γ π hπ
  have e1 : (RTm.havoc Q' (RTm.havoc Q r)).den γ =
      Tree.bind (Tree.bind (I.havocT 𝓠') fun _ => I.havocT 𝓠) fun _ => r.den γ := by
    rw [RTm.proof_den_havoc, Tree.bind_assoc]
    congr 1
    funext _
    exact RTm.proof_den_havoc Q r γ
  have hnf : ∀ h ∈ R.sat γ, ∀ g w, Join h g w →
      ¬ I.M.Faults (Tree.bind (Tree.bind (I.havocT 𝓠') fun _ => I.havocT 𝓠) fun _ => r.den γ) w := by
    intro h hh g w hj
    have := ((hl γ).triple h hh g w hj).1
    rwa [e1] at this
  show I.M.Agree ((RTm.havoc Q' (RTm.havoc Q r)).den γ) ((RTm.havoc Q r).den γ) _
  rw [e1, RTm.proof_den_havoc]
  refine Machine.Agree.prefix hM hN hsc (proof_supports_havocT Q γ) hsk ?_
  intro h hh g w hj
  -- the first exhale does not fault
  have hnf1 : ¬ I.M.Faults (I.exhale .unit 𝓠') w :=
    Machine.not_faults_of_bind hM (sd := supp γ)
      (fun π hπ _ => supports_inhale (Q'.wk (A := .unit)) γ π hπ)
      (Machine.not_faults_of_bind hM hsQ (Machine.not_faults_of_bind hM hsk (hnf h hh g w hj)))
  have hne : (exhaleSet (A := I.ty .unit) 𝓠' w).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    refine hnf1 (Machine.faults_op_iff.2 ?_)
    show orFault (exhaleSet (A := I.ty .unit) 𝓠' w) = none
    rw [h0]
    simp [orFault]
  obtain ⟨_, a, w₀, q', hj', hq', -⟩ := hne
  have hq'u : q' ∈ 𝓠'.sat u := hq'
  have hqu : q' ∈ 𝓠.sat u := hQQ γ hq'
  -- the two exhales from `w`
  have sQ' : I.M.out (Tree.bind (I.exhale .unit 𝓠')
      fun _ => Tree.bind (I.inhale .unit 𝓠') fun _ => I.havocT 𝓠) w =
      I.M.out (Tree.bind (I.inhale .unit 𝓠') fun _ => I.havocT 𝓠) w₀ :=
    Machine.out_op_bind_uniq hM hN (sd := supp γ)
      (a := exhA (actSigOf S I.base) (.unit : S.Ty) 𝓠') (x := (u : I.ty .unit))
      (fun π hπ _ => by
        have := Tree.supports_bind (supports_inhale (Q'.wk (A := .unit)) γ) hsQ
        rw [Set.union_self] at this
        exact this π hπ) (by
        show orFault (exhaleSet (A := I.ty .unit) 𝓠' w) = _
        rw [exhaleSet_eq (hprec' γ) hj' hq'u hW1, orFault_singleton]
        rfl)
  have hhv : ∀ w₁ q₁, q₁ ∈ 𝓠.sat u → Join w₀ q₁ w₁ →
      I.M.OutIs (I.havocT 𝓠) w₁ (inhaleSet 𝓠 w₀) := fun w₁ q₁ hq₁ hj₁ =>
    (Machine.outIs_op (a := inhA (actSigOf S I.base) (.unit : S.Ty) 𝓠) rfl).of_out_eq
      (Machine.out_op_bind_uniq hM hN (a := exhA (actSigOf S I.base) (.unit : S.Ty) 𝓠)
        (x := (u : I.ty .unit)) hsI (by
        show orFault (exhaleSet (A := I.ty .unit) 𝓠 w₁) = _
        rw [exhaleSet_eq (hprec γ) hj₁ hq₁ hW1, orFault_singleton]
        rfl))
  have hinh : I.M.OutIs (I.inhale .unit 𝓠') w₀ (inhaleSet 𝓠' w₀) := Machine.outIs_op rfl
  have hb := Machine.OutIs.bind hM hN (supports_inhale (Q'.wk (A := .unit)) γ) hsQ hinh (supp γ)
    (Finset.Subset.refl _) (O' := fun _ _ _ => inhaleSet 𝓠 w₀) (fun B x w₁ hex hdis => by
      obtain ⟨O, hstep, hmem, hsub, -, hdw⟩ := Machine.exits_op_iff.1 hex
      have h' : some (inhaleSet (A := I.ty .unit) 𝓠' w₀) = some O := hstep
      obtain rfl := Option.some.inj h'
      obtain ⟨q₁, hq₁, hj₁, -⟩ := inhaleSet_mk (A := I.ty .unit) hW1 hmem hsub
        (Finset.disjoint_union_right.2 ⟨hdw, hdis.mono_right (proof_supp_fam_subset _ γ)⟩)
      exact hhv w₁ q₁ (hQQ γ hq₁) hj₁)
  have hlhs : I.M.OutIs (Tree.bind (I.havocT 𝓠') fun _ => I.havocT 𝓠) w (inhaleSet 𝓠 w₀) := by
    refine (hb.congr ?_).of_out_eq ?_
    · ext o
      constructor
      · rintro ⟨B, x, w₁, o', hex, hdis, ho', rfl⟩
        obtain ⟨O, -, -, -, -, hdw⟩ := Machine.exits_op_iff.1 hex
        rw [Res.proof_nu_eq_of_disjoint]
        · exact ho'
        · refine Disjoint.mono_right (inhaleSet_supp ho') ?_
          exact Finset.disjoint_union_right.2 ⟨hdis.mono_right (proof_supp_fam_subset _ γ), hdw⟩
      · intro ho
        obtain ⟨o₀, ho₀⟩ := inhaleSet_nonempty hW2 𝓠' hq'u ⟨w, hj'⟩
        obtain ⟨B, x, w', hex, -⟩ := (hinh.2.2 o₀).2 ho₀
        obtain ⟨B₁, x₁, w₁, hex₁, -, hdis₁⟩ := hex.exists_rep_disjoint hM (supp γ)
        obtain ⟨O, -, -, -, -, hdw⟩ := Machine.exits_op_iff.1 hex₁
        refine ⟨B₁, x₁, w₁, o, hex₁, hdis₁, ho, ?_⟩
        rw [Res.proof_nu_eq_of_disjoint]
        refine Disjoint.mono_right (inhaleSet_supp ho) ?_
        exact Finset.disjoint_union_right.2 ⟨hdis₁.mono_right (proof_supp_fam_subset _ γ), hdw⟩
    · refine Eq.trans ?_ sQ'
      unfold Model.havocT
      rw [Tree.bind_assoc]
  exact hlhs.out_eq (hhv w q' hqu hj')

end

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem AgreeReg.proof_newInhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: .base I.loc :: Γ)} {F : Assn I Γ} (hav : P.AvailNu)
    (hprec : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (r : RTm I Γ l .reg) :
    AgreeReg (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  let u : I.ty .unit := PUnit.unit
  let it : RTm I (.base I.loc :: Γ) (.arr .unit) .reg :=
    .inhale A P (.exhale .unit P.wk (RTm.exit .unit))
  let pt : RTm I Γ (.arr .unit) .reg := .new it
  have hsnew : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.new : I.T 𝔸) := fun π _ => I.smul_new π
  have key : I.M.Agree (Tree.bind (pt.den γ) fun _ => r.den γ)
      (Tree.bind (Tree.ret u) fun _ => r.den γ) (F.sat γ) := by
    refine Machine.Agree.prefix hM hN (pt.supports_den γ) (s' := ∅) (sd := supp γ)
      (fun π _ => Tree.smul_ret π _) (fun π hπ _ => r.supports_den γ π hπ) ?_
    intro h _ g w _
    have hnew : I.M.OutIs I.new w (newSet w) := Machine.outIs_op rfl
    have hb := Machine.OutIs.bind hM hN hsnew
      (funSupports_cont it γ I.ofName fun π x => I.ofName_smul π x) hnew (supp γ)
      (Finset.Subset.refl _) (O' := fun _ _ _ => {Res.mk ∅ (u, w)}) (fun B x w' hex hdis => by
        obtain ⟨rfl, hxB, hBw⟩ := exits_new hex
        exact proof_outIs_inhaleExhale hE hI hW1 hW2 hprec ((γ, I.ofName x) : I.env (.base I.loc :: Γ))
          w' (hav γ w' x (Finset.disjoint_left.1 hdis hxB) (Finset.disjoint_left.1 hBw hxB)))
    refine (hb.congr ?_).out_eq (Machine.outIs_ret u w)
    ext o
    constructor
    · rintro ⟨B, x, w', o', hex, -, ho', rfl⟩
      obtain ⟨rfl, -, hBw⟩ := exits_new hex
      rw [Set.mem_singleton_iff.1 ho', Res.nu_mk, Finset.union_empty]
      exact proof_mk_unit_eq hBw
    · rintro rfl
      obtain ⟨o₀, ho₀⟩ := newSet_nonempty (𝔸 := 𝔸) w
      obtain ⟨B, x, w', hex, -⟩ := (hnew.2.2 o₀).2 ho₀
      obtain ⟨B₁, x₁, w₁, hex₁, -, hdis₁⟩ := hex.exists_rep_disjoint hM (supp γ)
      obtain ⟨rfl, -, hBw⟩ := exits_new hex₁
      refine ⟨B₁, x₁, w₁, _, hex₁, hdis₁, rfl, ?_⟩
      rw [Res.nu_mk, Finset.union_empty]
      exact (proof_mk_unit_eq hBw).symm
  rw [Tree.ret_bind] at key
  have e : (RTm.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))).den γ =
      Tree.bind (pt.den γ) fun _ => r.den γ := by
    show Tree.bind I.new (fun x : 𝔸 => Tree.bind
        (I.inhale A (P.fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun a => Tree.bind
        (I.exhale .unit ((P.wk (A := .unit)).fam
          (((γ, I.ofName x), a) : I.env (A :: .base I.loc :: Γ)))) fun b =>
        r.wk.wk.wk.den ((((γ, I.ofName x), a), b) : I.env (.unit :: A :: .base I.loc :: Γ))) =
      Tree.bind (Tree.bind I.new fun x : 𝔸 => Tree.bind
        (I.inhale A (P.fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun a => Tree.bind
        (I.exhale .unit ((P.wk (A := .unit)).fam
          (((γ, I.ofName x), a) : I.env (A :: .base I.loc :: Γ)))) fun _ =>
          Tree.ret u) fun _ => r.den γ
    rw [Tree.bind_assoc]
    congr 1
    funext x
    rw [Tree.bind_assoc]
    congr 1
    funext a
    rw [Tree.bind_assoc]
    congr 1
    funext b
    rw [Tree.ret_bind, RTm.den_wk, RTm.den_wk, RTm.den_wk]
  show I.M.Agree ((RTm.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))).den γ) _ _
  rw [e]
  exact key

omit hE hI hW1 in
theorem proof_supp_ofName_subset (x : 𝔸) : supp (𝔸 := 𝔸) (I.ofName x) ⊆ {x} :=
  supp_subset fun π hπ => by
    have h : π x = x := hπ x (by simp)
    rw [← I.ofName_smul, h]

theorem AgreeReg.proof_newInhale (hsurj : Function.Surjective I.ofName)
    (r : RTm I (.base I.loc :: Γ) l .reg) (P : Assn I Γ) :
    AgreeReg (.new r) (.inhale (.base I.loc) Assn.emp r) P := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  let 𝓔 : Fam 𝔸 (I.ty (.base I.loc)) W := (Assn.emp : Assn I (.base I.loc :: Γ)).fam γ
  have hsE : supp (𝔸 := 𝔸) 𝓔 = ∅ := Finset.subset_empty.1 (supp_subset fun π _ => by
    show π • (Assn.emp : Assn I (.base I.loc :: Γ)).fam γ = _
    rw [Assn.fam_smul]
    rfl)
  have hse : supp (𝔸 := 𝔸) (SepAlg.emp : W) = ∅ :=
    Finset.subset_empty.1 (supp_subset fun π _ => NomSepAlg.smul_emp (𝔸 := 𝔸) π)
  have hsnew : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (I.new : I.T 𝔸) := fun π _ => I.smul_new π
  have hsu : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun x : 𝔸 => (Tree.ret (I.ofName x) : I.T (I.ty (.base I.loc)))) := fun π _ x => by
    rw [Tree.smul_ret, ← I.ofName_smul]
    rfl
  have hs1 := Tree.supports_bind hsnew hsu
  rw [Set.union_self] at hs1
  have key : I.M.Agree
      (Tree.bind (Tree.bind I.new fun x : 𝔸 =>
        (Tree.ret (I.ofName x) : I.T (I.ty (.base I.loc)))) fun a => r.den (γ, a))
      (Tree.bind (I.inhale (.base I.loc) 𝓔) fun a => r.den (γ, a)) (P.sat γ) := by
    refine Machine.Agree.prefix hM hN hs1 (supports_inhale _ γ)
      (funSupports_cont r γ id fun _ _ => rfl) ?_
    intro h _ g w _
    have hnew : I.M.OutIs I.new w (newSet w) := Machine.outIs_op rfl
    have hinh : I.M.OutIs (I.inhale (.base I.loc) 𝓔) w (inhaleSet 𝓔 w) := Machine.outIs_op rfl
    have hb := Machine.OutIs.bind hM hN hsnew hsu hnew ∅ (Finset.Subset.refl _)
      (O' := fun _ x w' => {Res.mk ∅ (I.ofName x, w')})
      (fun _ x w' _ _ => Machine.outIs_ret _ w')
    refine (hb.congr ?_).out_eq hinh
    ext o
    constructor
    · rintro ⟨B, x, w', o', hex, -, ho', rfl⟩
      obtain ⟨rfl, hxB, hBw⟩ := exits_new hex
      have hxw : x ∉ supp (𝔸 := 𝔸) w' := Finset.disjoint_left.1 hBw hxB
      rw [Set.mem_singleton_iff.1 ho', Res.nu_mk, Finset.union_empty]
      refine ⟨I.ofName x, SepAlg.emp, w', rfl, join_emp w', ?_, ?_⟩
      · refine Finset.disjoint_left.2 fun c hc hcw => ?_
        rw [Finset.mem_sdiff, supp_prod, hse, Finset.union_empty] at hc
        have := proof_supp_ofName_subset x hc.1
        rw [Finset.mem_singleton] at this
        exact hxw (this ▸ hcw)
      · refine Res.mk_congr fun c hc => ?_
        rw [hsE, Finset.sdiff_empty, supp_prod, hse, Finset.union_empty]
        rw [supp_prod, Finset.mem_union] at hc
        rcases hc with hc | hc
        · have hcx := proof_supp_ofName_subset x hc
          rw [Finset.mem_singleton] at hcx
          subst hcx
          exact ⟨fun _ => hc, fun _ => hxB⟩
        · refine ⟨fun hB => absurd hc (Finset.disjoint_left.1 hBw hB), fun hc' => ?_⟩
          have hcx := proof_supp_ofName_subset x hc'
          rw [Finset.mem_singleton] at hcx
          exact absurd hc (hcx ▸ hxw)
    · rintro ⟨a, p, wp, hp, hj, hdis, rfl⟩
      obtain rfl : p = SepAlg.emp := hp
      obtain rfl := join_func (join_emp w) hj
      obtain ⟨x, rfl⟩ := hsurj a
      rw [hsE, Finset.sdiff_empty, supp_prod, hse, Finset.union_empty] at hdis ⊢
      -- a name for the location that is not a name of the state
      have hx' : ∃ x' : 𝔸, x' ∉ supp (𝔸 := 𝔸) w ∧ I.ofName x' = I.ofName x ∧
          supp (𝔸 := 𝔸) (I.ofName x) ⊆ {x'} := by
        by_cases hx : x ∈ supp (𝔸 := 𝔸) (I.ofName x)
        · exact ⟨x, Finset.disjoint_left.1 hdis hx, rfl, proof_supp_ofName_subset x⟩
        · have h0 : supp (𝔸 := 𝔸) (I.ofName x) = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
            have hcx := proof_supp_ofName_subset x hc
            rw [Finset.mem_singleton] at hcx
            exact hx (hcx ▸ hc)
          obtain ⟨x', hx'⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
          refine ⟨x', hx', ?_, by rw [h0]; exact Finset.empty_subset _⟩
          have h1 : FinPerm.swap x x' • I.ofName x = I.ofName x :=
            smul_eq_of_fixes_supp fun c hc => by rw [h0] at hc; simp at hc
          rw [← I.ofName_smul, FinPerm.swap_apply_left] at h1
          exact h1
      obtain ⟨x', hx'w, hxx, hsub⟩ := hx'
      have hex : I.M.Exits I.new w {x'} x' w := Machine.exits_op_iff.2
        ⟨newSet w, rfl, ⟨x', hx'w, rfl⟩, by
          show ({x'} : Finset 𝔸) ⊆ supp (𝔸 := 𝔸) ((x', w) : 𝔸 × W)
          rw [supp_prod, supp_name]
          exact Finset.subset_union_left, by
          show Disjoint _ (supp (𝔸 := 𝔸) (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W))
          rw [supp_newA]
          exact Finset.disjoint_empty_right _, Finset.disjoint_singleton_left.2 hx'w⟩
      refine ⟨{x'}, x', w, _, hex, Finset.disjoint_empty_right _, rfl, ?_⟩
      rw [Res.nu_mk, Finset.union_empty, hxx]
      refine Res.mk_congr fun c hc => ?_
      rw [supp_prod, Finset.mem_union] at hc
      rcases hc with hc | hc
      · exact ⟨fun _ => hsub hc, fun _ => hc⟩
      · refine ⟨fun hc' => absurd hc (Finset.disjoint_left.1 hdis hc'), fun hc' => ?_⟩
        rw [Finset.mem_singleton] at hc'
        exact absurd hc (hc' ▸ hx'w)
  rw [Tree.bind_assoc] at key
  simp only [Tree.ret_bind] at key
  exact key

end

end Ref

end SSA
