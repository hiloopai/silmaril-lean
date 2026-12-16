module

public import Silmaril.SSA.LocalOutcomes.Composition.Thms
public import Silmaril.SSA.LocalOutcomes.Typing.Defs
public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l k k' : S.LTy}

private theorem out_act {f : S.EOp} {a : I.ty (S.esrc f)} {w : W}
    {O : Set (Res 𝔸 (I.ty (S.etrg f) × W))} (st : I.mach.step ⟨f, a⟩ w = some O) :
    I.M.out (I.act f a) w = some (some '' O) := by
  let a' : I.sig.Act := ⟨.inl f, a⟩
  have hs : I.M.step a' w = some O := st
  refine out_set.mpr ⟨fun hf => ?_, ?_, fun o => ?_⟩
  · have h := (faults_op_iff (a := a')).mp hf
    rw [hs] at h
    contradiction
  · exact iff_of_false (by simp) (not_diverges_op (a := a'))
  · change some o ∈ some '' O ↔ I.M.ExitsTo (Tree.op a') w o
    constructor
    · rintro ⟨z, hz, eq⟩
      exact (exitsTo_op_iff (a := a')).mpr ⟨O, hs, Option.some.inj eq ▸ hz⟩
    · intro he
      obtain ⟨O', eq, hm⟩ := (exitsTo_op_iff (a := a')).mp he
      exact ⟨o, Option.some.inj (eq.symm.trans hs) ▸ hm, rfl⟩

/-- Turn the primitive specification law into locality in the ghost-extended machine. -/
theorem Proofs.local_action (hW : NomSepAlg.W1 𝔸 W) (h9 : I9 Sg) (f : S.EOp)
    (a : I.ty (S.esrc f)) (b : I.ty (Sg.sp f).G) :
    Local I.M (I.act f a) ((Sg.sp f).pre a b) := by
  intro h hh
  obtain ⟨O, hs, H⟩ := h9 f a b h hh
  apply (localAt_iff_framed hW).mpr
  refine ⟨_, out_act hs, fun g w j => ?_⟩
  obtain ⟨hf, O', st, eq⟩ := H g w j
  exact ⟨hf, (out_act st).trans (congrArg some eq)⟩

/-- The port's global step law implies (I9) on the precondition of
every valid specification. -/
theorem Proofs.i9_of_localAct (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (ha : ∀ a, I.mach.LocalAct a) : I9 Sg := by
  intro f a b h hh
  obtain ⟨O, st, _⟩ := hSg f a b h hh _ _ (join_emp h)
  let a' : I.sig.Act := ⟨.inl f, a⟩
  have hs : I.M.step a' h = some O := st
  have ha' : I.M.LocalAct a' := GLocal.localAct hW (.base ⟨f, a⟩ (ha _))
  have L : LocalAt I.M (I.act f a) h :=
    of_localAct (withGhost_equivariant hE) ha' (fun hn => Option.some_ne_none _ (hs.symm.trans hn))
  obtain ⟨O₀, eq, H⟩ := (localAt_iff_framed hW).mp L
  rw [Option.some.inj (eq.symm.trans (out_act st))] at H
  refine ⟨O, st, fun g w j => ?_⟩
  obtain ⟨O', st', _⟩ := hSg f a b h hh g w j
  exact ⟨(H g w j).1, O', st', Option.some.inj ((out_act st').symm.trans (H g w j).2)⟩

private theorem ghost_step (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {a : I.sig.Act} {P : Set W} {Q : Set (I.sig.R a × W)}
    (ha : GLocal (TyDen I.base) I.mach a) (ht : I.M.Triple (Tree.op a) P Q) :
    Local I.M (Tree.op a) P := by
  intro h hh
  exact of_localAct (withGhost_equivariant hE) (ha.localAct hW)
    (fun hf => (ht h hh _ _ (join_emp h)).1 (faults_op_iff.mpr hf))

/-- Both action rules, with freshness available when specified. -/
theorem Proofs.region_op (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (h9 : I9 Sg) {f : S.EOp} (hsp : (Sg.sp f).Valid (Sg.fresh f))
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) (F : Assn I Γ)
    {r : RTm I (S.etrg f :: Γ) l .reg}
    (hr : ∀ γ x p, p ∈ (((Sg.sp f).postAt v e).star F.wk).sat (γ, x) →
      (Sg.fresh f → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) → LocalAt I.M (r.den (γ, x)) p) :
    Region (.op f v r) (((Sg.sp f).preAt v e).star F) := by
  intro γ
  have ht := holds_act_frame hE hI hW (m := .part) (Sg.sp f) hsp False.elim False.elim v e F γ
  refine local_bind (withGhost_equivariant hE) (withGhost_noInvent hI hW) hW (supports_act v γ)
    (funSupports_cont r γ id (fun _ _ => rfl)) (sQ := supp γ) ?_ ht.1 ?_
    (fun x p hp => hr γ x p hp.1 hp.2)
  · exact supports_set fun π hπ q hq => ⟨Supports.smul_mem
      (supports_postOf (((Sg.sp f).postAt v e).star F.wk) γ id fun _ _ => rfl) hπ (p := q) hq.1,
      fun hf => disjoint_smul_of_fixes hπ (hq.2 hf)⟩
  · rintro _ ⟨p, g, hp, _, j⟩
    exact frame hW (Proofs.local_action hW h9 f _ _ p hp) j

/-- Determinate exhale removes the prescribed part, independently of the frame. -/
theorem Proofs.region_exhale (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : Region r (F.wk.and (Assn.eqTop e))) :
    Region (.exhale A P r) ((P.subst e).star F) := by
  intro γ
  have ht := (triple_exhale (M₀ := I.mach) hW (hdet γ) (I.val e γ) (F.supports γ)).1
  exact local_bind (withGhost_equivariant hE) (withGhost_noInvent hI hW) hW (supports_exhale P γ)
    (funSupports_cont r γ id (fun _ _ => rfl))
    (supports_postOf (F.wk.and (Assn.eqTop e)) γ id (fun _ _ => rfl)) ht
    (ghost_step hE hW (.exhale _ (hdet γ)) ht) (fun x => hr (γ, x))

/-- Functional observation reads the same witness in every frame. -/
theorem Proofs.region_observe (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : Region r (((P.subst e).star F).wk.and (Assn.eqTop e))) :
    Region (.observe A P r) ((P.subst e).star F) := by
  intro γ
  have ht := (triple_observe (M₀ := I.mach) hW (hfun γ) (I.val e γ)
    (((P.subst e).star F).supports γ) (fun _ ⟨p, g, hp, _, j⟩ => ⟨p, g, hp, trivial, j⟩)).1
  exact local_bind (withGhost_equivariant hE) (withGhost_noInvent hI hW) hW (supports_observe P γ)
    (funSupports_cont r γ id (fun _ _ => rfl))
    (supports_postOf (((P.subst e).star F).wk.and (Assn.eqTop e)) γ id (fun _ _ => rfl)) ht
    (ghost_step hE hW (.observe _ (hfun γ)) ht) (fun x => hr (γ, x))

/-- Name generation is local modulo restriction. -/
theorem Proofs.region_new (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {P : Assn I Γ} {r : RTm I (.base I.loc :: Γ) l .reg}
    (hr : Region r (P.wk.and Assn.fresh)) : Region (.new r) P := by
  intro γ
  have ht := (triple_new (M₀ := I.mach) (El := TyDen I.base) (P.supports γ) (supp γ)).1
  refine local_bind (withGhost_equivariant hE) (withGhost_noInvent hI hW) hW
    (s := supp γ) (fun π _ => I.smul_new π) (funSupports_cont r γ I.ofName I.ofName_smul)
    (supports_newPost (P.supports γ) (supp γ)) ht (ghost_step hE hW .new ht) ?_
  intro x p hp
  have hsub : supp (𝔸 := 𝔸) (I.ofName x) ⊆ {x} := by
    rw [← supp_name x]
    exact supp_subset fun π hπ => by
      rw [← I.ofName_smul, hπ x (by simp [supp_name])]
  exact hr (γ, I.ofName x) p ⟨hp.1, (Finset.disjoint_singleton_left.mpr hp.2).mono_left hsub⟩

end SSA.LocalOutcomes
