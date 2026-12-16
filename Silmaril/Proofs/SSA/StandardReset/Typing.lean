module

public import Silmaril.Proofs.SSA.StandardReset.Predicates

/-! Induction lemmas for effect annotations in Neel Krishnaswami's Ref.Der. -/

@[expose] public noncomputable section
namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg Machine
variable {Γ : Ctx sig} {k l a : sig.LTy} {T : sig.Ty} {X : Type} [Nominal ℕ X]
  {K : LTyR I Γ k} {J : LTyR I Γ l} {N : LTyR I Γ a} {m : Mode}

theorem Plain.good {c : I.T X} {P D} (p : Plain c) (h : I.M.Nb D c P) : Good c P := by
  intro h' hp g w hj i
  refine ⟨?_,fun _ _ _ he => p.keeps he⟩
  obtain d|⟨_,_,_,_,e,_⟩ := (h h' hp g w hj).2.1
  · exact .inl (divergence_lifts d i)
  · obtain ⟨_,eq⟩ := exits_lift e i
    exact .inr ⟨_,_,_,_,eq,rfl⟩

theorem good_slet {u : RTm I Γ l (.lab k)} {c : I.T (I.lab k)} {P π}
    (γ : I.env Γ) (h : G (.lab m J u K)) {d : Finset ℕ} (hc : Supports (↑d : Set ℕ) c)
    (ht : I.M.Triple c P (Fx.restr (K.post γ) K.fx π)) (hg : Good c P) :
    Good (c.bind (u.den γ)) P :=
  hg.bind hc (u.funSupports_den γ) (Fx.supports_restr (K.supports_post γ) K.fx_inv) ht
    (fun x w hw => h γ x π hw.2 w hw.1)

theorem good_fix {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k a) (.lab a)}
    (hs : G (.lab m J s K)) (ht : ValidLab .part (.prod K N) t N)
    (gt : G (.lab .part (.prod K N) t N)) : G (.lab m J (.fix s t) N) := by
  intro γ x π hx
  let C := Fx.restr (K.post γ) K.fx π
  let B := Fx.restr (N.post γ) N.fx π
  have ee : Fx.restr ((K.prod N).post γ) (K.prod N).fx π = sumPost C B := by
    rw [LTyR.post_prod,LTyR.fx_prod,Fx.restr_sumPost]
  have hC := Fx.supports_restr (π := π) (K.supports_post γ) K.fx_inv
  have hB := ee ▸ Fx.supports_restr (π := π) ((K.prod N).supports_post γ) (K.prod N).fx_inv
  have body (x) : I.M.Triple (t.den γ x) {h | (x,h) ∈ B} (sumPost C B) := by
    intro w h
    rw [←ee]
    exact ((ht γ x).2 π h.2).2 w h.1
  have good (x) : Good (t.den γ x) {h | (x,h) ∈ B} := fun w h => gt γ x π h.2 w h.1
  have dg := Good.dagger (t.funSupports_den γ) hC hB body good x
  have dt := Triple.dagger (withGhost_equivariant equivariant) (t.funSupports_den γ) hC hB body x
  exact (good_slet γ hs ((FunSupports.dagger (t.funSupports_den γ)).apply x) dt dg).mono
    (fun _ h => ⟨h,hx⟩)

theorem good_ex {u : RTm I Γ l (.lab k)} {J' : LTyR I (T :: Γ) l}
    {K : LTyR I (T :: Γ) k} (h : G (.lab m J' u.wk K)) : G (.lab m J u K.ex) := by
  intro γ x π hx w hw
  rw [LTyR.fx_ex] at hx
  rw [LTyR.at_ex] at hw
  obtain ⟨n,hp⟩ := hw
  have k := h (γ,n) x π hx w hp
  rwa [RTm.den_wk] at k

theorem total_body {N : LTyR I (T :: Γ) a} {t : RTm I Γ (.prod k a) (.lab a)}
    {ρ : I.ty T → I.ty T → Prop} {hρ}
    (ht : ValidLab .tot (.prod K.wk (N.lower ρ hρ)) t.wk N) :
    ValidLab .part (.prod K N.ex) t N.ex := by
  apply ValidLab.ex noInvent w1
  refine ValidLab.narrow equivariant ht.forget ⟨?_,?_⟩
  · rintro ⟨γ,n⟩ (x|x)
    · exact fun _ h => h
    · change (N.lower ρ hρ).at (γ,n) x ⊆ N.ex.wk.at (γ,n) x
      rw [LTyR.at_lower,LTyR.at_wk,LTyR.at_ex]
      exact fun _ ⟨y,_,h⟩ => ⟨y,h⟩
  · intro x
    rw [LTyR.fx_wk,LTyR.fx_prod,LTyR.fx_prod,LTyR.fx_lower,LTyR.fx_wk,LTyR.fx_ex]
    exact Fx.le_refl _

variable {P : Assn I (T :: Γ)} {F : Assn I Γ} {r : RTm I (T :: Γ) l .reg} {ε : E.E Γ}

theorem good_exhale (e : Tm sig .pure Γ T) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : G (.reg m J.wk r (F.wk.and (Assn.eqTop e)) (E.wk ε))) :
    G (.reg m J (.exhale T P r) ((P.subst e).star F) (E.seq E.exhale ε)) := by
  intro γ π hp
  have hb := nb_exhale (M₀ := I.mach) (El := TyDen I.base) w1 (hdet γ) (I.val e γ) (F.sat γ)
    (P.supp_fam γ)
  exact Good.bind (supports_exhale P γ) (funSupports_cont r γ id fun _ _ => rfl)
    (supports_postOf (F.wk.and (Assn.eqTop e)) γ id fun _ _ => rfl)
    (triple_exhale w1 (hdet γ) (I.val e γ) (F.supports γ)).1 ((plain_exhale ..).good hb)
    (fun x => hr (γ,x) π ((E.fx_seq _ _).has hp |> Fx.has_both.mp).2)

theorem good_observe (e : Tm sig .pure Γ T) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : G (.reg m J.wk r (((P.subst e).star F).wk.and (Assn.eqTop e)) (E.wk ε))) :
    G (.reg m J (.observe T P r) ((P.subst e).star F) (E.seq E.observe ε)) := by
  intro γ π hp
  have pe : ((P.subst e).star F).sat γ ⊆ star ((P.fam γ).sat (I.val e γ)) Set.univ :=
    fun _ ⟨q,f,hq,_,hj⟩ => ⟨q,f,hq,trivial,hj⟩
  have hb := nb_observe (M₀ := I.mach) (El := TyDen I.base) w1 (hfun γ) (I.val e γ) pe
    (P.supp_fam γ)
  exact Good.bind (supports_observe P γ) (funSupports_cont r γ id fun _ _ => rfl)
    (supports_postOf (((P.subst e).star F).wk.and (Assn.eqTop e)) γ id fun _ _ => rfl)
    (triple_observe w1 (hfun γ) (I.val e γ) (((P.subst e).star F).supports γ) pe).1
    ((plain_observe ..).good hb)
    (fun x => hr (γ,x) π ((E.fx_seq _ _).has hp |> Fx.has_both.mp).2)

theorem good_new {r : RTm I (.base I.loc :: Γ) l .reg}
    (hr : G (.reg m J.wk r (F.wk.and Assn.fresh) (E.wk ε))) :
    G (.reg m J (.new r) F (E.seq E.new ε)) := by
  intro γ π hp
  let j : ℕ → I.ty (.base I.loc) := I.ofName
  have hj : ∀ (σ : FinPerm ℕ) x, j (σ • x) = σ • j x := I.ofName_smul
  have hc : Supports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) I.new := fun σ _ => I.smul_new σ
  have hb : I.M.Nb (supp γ) I.new (F.sat γ) :=
    nb_new (M₀ := I.mach) (El := TyDen I.base) w1 (F.sat γ) (supp γ)
  let P' := F.wk.and (Assn.fresh (A := .base I.loc))
  have hT : I.M.Triple I.new (F.sat γ) {q | q.2 ∈ P'.sat (γ,j q.1)} :=
    triple_new_fresh (I := I) equivariant F γ
  have hπ := ((E.fx_seq _ _).has hp |> Fx.has_both.mp).2
  change Good (I.new.bind fun x => r.den (γ,j x)) _
  refine Good.bind hc (funSupports_cont r γ j hj) (supports_postOf P' γ j hj)
    hT (plain_new.good hb) ?_
  exact fun x => hr (γ,j x) π hπ

open scoped Pointwise

variable {f : sig.EOp} (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (sg.sp f).G)

def actPost (F : Assn I Γ) (γ : I.env Γ) : Set (I.ty (sig.etrg f) × W) :=
  {q | q.2 ∈ (((sg.sp f).postAt v e).star F.wk).sat (γ,q.1) ∧
    (sg.fresh f → Disjoint (supp (𝔸 := ℕ) q.1) (supp γ))}

theorem act_contract (F : Assn I Γ) (γ : I.env Γ) :
    I.M.Holds .part ⟨False,False,True⟩ (supp γ) (I.act f (I.val v γ))
      ((((sg.sp f).preAt v e).star F).sat γ) (actPost v e F γ) :=
  holds_act_frame equivariant noInvent w1 _ (Std.specs_valid f) False.elim False.elim v e F γ

theorem act_support (F : Assn I Γ) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) (actPost v e F γ) :=
  supports_set fun _ hπ q hq => ⟨Supports.smul_mem
    (supports_postOf (((sg.sp f).postAt v e).star F.wk) γ id fun _ _ => rfl) hπ (p := q) hq.1,
    fun hfr => disjoint_smul_of_fixes hπ (hq.2 hfr)⟩

theorem good_op {r : RTm I (sig.etrg f :: Γ) l .reg} {P : Assn I (sig.etrg f :: Γ)}
    (hp : ∀ γ x w, (x,w) ∈ actPost v e F γ → w ∈ P.sat (γ,x))
    (hr : G (.reg m J.wk r P (E.wk ε))) :
    G (.reg m J (.op f v r) (((sg.sp f).preAt v e).star F) (E.seq (E.act f v) ε)) := by
  intro γ π h
  have d := act_contract v e F γ
  exact Good.bind (supports_act v γ) (funSupports_cont r γ id fun _ _ => rfl) (act_support v e F γ)
    d.1 ((plain_act ..).good (d.2.2.2 trivial))
    (fun x w hw => hr (γ,x) π (Fx.has_both.mp ((E.fx_seq _ _).has h)).2 w (hp γ x w hw))

end SSA.StandardReset.Proofs
