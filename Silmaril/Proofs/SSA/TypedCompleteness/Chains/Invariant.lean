module

public import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Pass
public import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Growth
public import Silmaril.SSA.AllocationFreshness.Support.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Chains.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {l : sig.LTy} {L K : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r : RTm (model N) Γ l .reg}

private abbrev Test (L : LTyR (model N) Γ l) (r : RTm (model N) Γ l .reg)
    (P : Assn (model N) Γ) := Chain r → Uniform L r P

private theorem mono (h : Test L r P) (sub : Q.Entails P)
    (post : ∀ γ a, L.at γ a ⊆ K.at γ a) : Test K r Q := by
  intro hc
  obtain ⟨k, hk⟩ := h hc
  exact ⟨k, fun γ w hw => pass_mono hc (hk γ w (sub γ hw)) le_rfl (post γ)⟩

private theorem union (hp : Test L r P) (hq : Test L r Q) : Test L r (P.or Q) := by
  intro hc
  obtain ⟨k, hk⟩ := hp hc
  obtain ⟨j, hj⟩ := hq hc
  refine ⟨max k j, ?_⟩
  rintro γ w (hw | hw)
  · exact pass_mono hc (hk γ w hw) (le_max_left ..) (fun _ => Set.Subset.rfl)
  · exact pass_mono hc (hj γ w hw) (le_max_right ..) (fun _ => Set.Subset.rfl)

private theorem frame (h : Test L r P) (F : Assn (model N) Γ) :
    Test (L.star F) r (P.star F) := by
  intro hc
  obtain ⟨k, hk⟩ := h hc
  refine ⟨k, ?_⟩
  rintro γ w ⟨p, g, hp, hg, hj⟩
  refine pass_frame hc (hk γ p hp) hj (fun a u q hu he => ?_)
  rw [LTyR.at_star]
  exact ⟨u, g, hu, hg, he⟩

private theorem hide {R : Assn (model N) (A :: Γ)}
    (h : Test L.wk r.wk R) : Test L r R.ex := by
  intro hc
  obtain ⟨k, hk⟩ := h (chain_ren hc Ren.wk)
  refine ⟨k, ?_⟩
  rintro γ w ⟨b, hb⟩
  have hm := (pass_ren hc Ren.wk (γ, b)).mp (hk (γ, b) w hb)
  rw [Model.renEnv_wk, show L.wk.at (γ, b) = L.at γ from funext (LTyR.at_wk L (γ, b))] at hm
  exact hm

private theorem jump (t : RTm (model N) Γ l (.lab (.arr A))) (v : Tm sig .pure Γ A)
    (ht : TypReg L (.app t v) P) : Test L (.app t v) P := by
  intro hc
  cases hc
  refine ⟨0, fun γ w hw => ?_⟩
  obtain ⟨u, hj, hu⟩ := (ht γ).exits (L.supports_post γ) hw (join_emp w)
    (.ret _ _) (Finset.disjoint_empty_left _)
  rw [join_func hj (join_emp u)]
  exact hu

private theorem action {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
    (e : Tm sig .pure Γ ((specs N).sp f).G) {s : RTm (model N) (sig.etrg f :: Γ) l .reg}
    {F : Assn (model N) Γ}
    (h : Test L.wk s (((((specs N).sp f).postAt v e).star F.wk).and Assn.fresh)) :
    Test L (.op f v s) ((((specs N).sp f).preAt v e).star F) := by
  intro hc
  cases hc with
  | alloc _ hs =>
    obtain ⟨j, hj⟩ := h hs
    obtain ⟨k, hk⟩ := AllocationFreshness.context_bound (N := N) Γ
    refine ⟨max k j, ?_⟩
    rintro γ w ⟨_, g, rfl, hg, he⟩
    have hw : w ∈ F.sat γ := by rwa [join_func (join_comm he) (join_emp g)]
    refine ⟨supp γ, (hk γ).trans (le_max_left ..), fun x hx u hu => ?_⟩
    have hf : Disjoint (supp (𝔸 := N) x) (supp γ) := by
      rwa [supp_name, Finset.disjoint_singleton_left]
    have hh := hj (γ, x) u ⟨⟨_, w, rfl, hw, hu⟩, hf⟩
    exact pass_mono hs hh (le_max_right ..) (fun a => by rw [LTyR.at_wk])

private theorem read_only {m : Mode} {ε : Fx} (ht : ValidReg m L r P ε) (hr : ε.ro)
    (F' F : Assn (model N) Γ) (δ : Fx)
    (hv : TypReg (((L.and F').star F).seq δ) r ((P.and F').star F)) :
    Test (((L.and F').star F).seq δ) r ((P.and F').star F) := by
  intro hc
  cases hc with
  | ret v => exact jump _ _ hv (.ret _)
  | alloc v hs =>
    refine ⟨0, ?_⟩
    rintro γ w ⟨p, g, ⟨hp, _⟩, _, hj⟩
    exact (growth_not_ro v hs γ w (((ht γ).2 .ro hr).1 p hp g w hj)).elim

private theorem plain {f : SEOp} {v v' : Tm sig .pure Γ (sig.esrc f)}
    (hv : (model N).ValEq v v') (e : Tm sig .pure Γ ((specs N).sp f).G)
    {t : RTm (model N) (sig.etrg f :: Γ) l .reg} {F : Assn (model N) Γ}
    (ht : Test L.wk t ((((specs N).sp f).postAt v e).star F.wk)) :
    Test L (.op f v' t) ((((specs N).sp f).preAt v e).star F) := by
  let s := (specs N).sp f
  have pre : s.preAt v e = s.preAt v' e :=
    Assn.ext fun γ => congrArg (fun x => s.pre x ((model N).val e γ)) (hv γ)
  have post : s.postAt v e = s.postAt v' e :=
    Assn.ext fun γ => congrArg (fun x => s.post x ((model N).val e γ.1) γ.2) (hv γ.1)
  unfold s at pre post
  rw [pre]
  rw [post] at ht
  exact action v' e (mono ht (fun _ _ h => h.1) (fun _ _ => Set.Subset.rfl))

private theorem empty : Test L r .bot := fun _ => ⟨0, fun _ _ h => h.elim⟩

private theorem narrow (h : Test L r P) (hK : SubD K L) : Test K r P :=
  mono h (fun _ => Set.Subset.rfl) hK.sound.1

private theorem conseq (h : Test L r P) (hQ : Q.Entails P) : Test L r Q :=
  mono h hQ (fun _ _ => Set.Subset.rfl)

private theorem effect (h : Test L r P) (he : L.set Fx.none = K.set Fx.none) : Test K r P :=
  mono h (fun _ => Set.Subset.rfl) (fun γ a => (LTyR.at_eq_of_set_eq he γ a).subset)

private def Invariant {E : EffAlg (model N)} : Judg (model N) E → Prop
  | .reg _ L r P _ => Test L r P
  | .eqReg L r t P => Test L r P ∧ Test L t P
  | _ => True

private theorem invariant {E : EffAlg (model N)} {j : Judg (model N) E}
    (d : Der (specs N) E j) : Invariant j := by
  have valid {i : Judg (model N) E} (h : Der (specs N) E i) : i.Valid :=
    Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ e => e.elim) h
  induction d with
  | app d v h _ => exact jump _ _ (valid (.app d v h)).typ
  | op v e _ ih => exact action v e (mono ih (fun _ _ h => h.1) (fun _ _ => Set.Subset.rfl))
  | opFresh v e _ _ ih => exact action v e ih
  | conseq _ h ih => exact conseq ih h
  | narrowReg _ h ih => exact narrow ih h
  | or _ _ ih ih' => exact union ih ih'
  | exReg _ ih => exact hide ih
  | bot => exact empty
  | frameReg _ F ih => exact frame ih F
  | subEffectReg _ _ ih => exact ih
  | eqEffectReg _ _ _ ih _ _ => exact ih
  | thenReg _ δ ih =>
    exact mono ih (fun _ => Set.Subset.rfl) (fun γ a => by rw [LTyR.at_seq])
  | roInv d hr F' F δ _ => exact read_only (valid d) hr F' F (E.fx δ) (valid (.roInv d hr F' F δ)).typ
  | forgetReg _ ih => exact ih
  | let_ | letpair | case | abort | sletReg | inhale | exhale | observe | new
  | par | inhaleTotal | refillTotal | newInhaleTotal => intro hc; cases hc
  | reflReg _ ih => exact ⟨ih, ih⟩
  | symmReg _ ih => exact ⟨ih.2, ih.1⟩
  | transReg _ _ ih ih' => exact ⟨ih.1, ih'.2⟩
  | conseqEq _ h ih => exact ⟨conseq ih.1 h, conseq ih.2 h⟩
  | narrowEq _ h ih => exact ⟨narrow ih.1 h, narrow ih.2 h⟩
  | orEq _ _ ih ih' => exact ⟨union ih.1 ih'.1, union ih.2 ih'.2⟩
  | exEq _ ih => exact ⟨hide ih.1, hide ih.2⟩
  | botEq => exact ⟨empty, empty⟩
  | frameEq _ F ih => exact ⟨frame ih.1 F, frame ih.2 F⟩
  | effEq _ h ih => exact ⟨effect ih.1 h, effect ih.2 h⟩
  | congApp d he _ =>
    have ht := valid (.congApp d he)
    exact ⟨jump _ _ ht.1.typ, jump _ _ ht.2.1.typ⟩
  | congOp e he _ ih => exact ⟨plain (fun _ => rfl) e ih.1, plain he e ih.2⟩
  | ax _ _ hax => exact hax.elim
  | det _ _ _ _ _ ih ih' _ => exact ⟨ih, ih'⟩
  | congLet | congLetpair | congCase | congSletReg | congInhale | congExhale
  | congObserve | congNew | ghostAssnInhale | ghostAssnExhale | ghostAssnObserve =>
    constructor <;> intro hc <;> cases hc
  | arrBeta | letBeta | prodBeta | prodEta | sumBetaL | sumBetaR | sumEta | stoupBetaReg
  | zeroEta | rewrite | observeLaw | exhaleWeaken | exhaleInhale | newDiscard | inhaleInhale
  | exhaleExhale | newCommOp | newCommInhale | newCommExhale | newCommObserve | newCommNew
  | inhaleExhale | newInhaleExhale | newInhale | havocIdem | havocAbsorb | discard | duplicate
  | commuteRo | replace => rename_i ih ih'; exact ⟨ih, ih'⟩
  | _ => exact True.intro

theorem necessary {E : EffAlg (model N)} {m : Mode} {ε : E.E Γ} (hc : Chain r)
    (d : Der (specs N) E (.reg m L r P ε)) : Uniform L r P :=
  invariant d hc

theorem necessary_eq {E : EffAlg (model N)} {t : RTm (model N) Γ l .reg}
    (hc : Chain r) (d : Der (specs N) E (.eqReg L r t P)) : Uniform L r P :=
  (invariant d).1 hc

end SSA.TypedCompleteness.Chains.Proofs
