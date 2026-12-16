module

public import Silmaril.SSA.LexicalReflection.Packing.Defs

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations

variable {S : Sig} {Γ Δ K L N : Ctx S} {A B : S.Ty}

theorem single_ext (f g : LSubst S Γ [A] L) (h : f .z = g .z) : f = g := by
  funext B x
  cases x with
  | z => exact h
  | s y => nomatch y

theorem dispatch_paper (K : Ctx S) (f : LSubst S Γ K L)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var K A), IsPaper (f x)) : IsPaper (dispatch K f) := by
  induction K with
  | nil => exact ⟨trivial, fun _ _ => trivial⟩
  | cons _ _ ih => exact ⟨Fragment.fits_up _ _, (ih _ fun _ x => h (.s x)).ren _, (h .z).ren _⟩

theorem wk_cancel (r : Rgn S (A :: Γ) L) (v : Tm S .pure Γ B) :
    (r.ren Ren.wk.lift).subst ((Subst.id Γ).cons v).lift = r := by
  simp only [ren_subst, ← Subst.lift_renL, Subst.renL_wk_cons, Subst.lift_id, region_subst_id]

theorem case_left (a : Tm S .pure Γ A) (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L)
    (hr : IsPaper r) (hs : IsPaper s) : RegionEq (.case (.inl a) r s) (r.subst₁ a) := by
  exact (RegionEq.step (.case_inl a r s) ⟨Fragment.fits_up _ _, hr, hs⟩
    ⟨Fragment.fits_up _ _, hr⟩).trans (.beta a hr)

theorem case_right (b : Tm S .pure Γ B) (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L)
    (hr : IsPaper r) (hs : IsPaper s) : RegionEq (.case (.inr b) r s) (s.subst₁ b) := by
  exact (RegionEq.step (.case_inr b r s) ⟨Fragment.fits_up _ _, hr, hs⟩
    ⟨Fragment.fits_up _ _, hs⟩).trans (.beta b hs)

/-- Dispatching an injected tag recovers the corresponding block. -/
theorem dispatch_tag (x : Var K A) (f : LSubst S Γ K L)
    (hf : ∀ ⦃B : S.Ty⦄ (y : Var K B), IsPaper (f y)) (v : Tm S .pure Γ A) :
    RegionEq ((dispatch K f).subst₁ (exitTag x v)) ((f x).subst₁ v) := by
  induction x with
  | z =>
    simp only [dispatch, exitTag, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure, wk_cancel]
    exact case_right v _ _ (dispatch_paper _ _ fun _ y => hf (.s y)) (hf .z)
  | s x ih =>
    simp only [dispatch, exitTag, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure, wk_cancel]
    exact (case_left _ _ _ (dispatch_paper _ _ fun _ y => hf (.s y)) (hf .z)).trans
      (ih _ (fun _ y => hf (.s y)) v)

theorem dispatch_ren (K : Ctx S) (f : LSubst S Γ K L) (ρ : Ren Γ Δ) :
    (dispatch K f).ren ρ.lift = dispatch K (fun _ x => (f x).ren ρ.lift) := by
  induction K with
  | nil => rfl
  | cons A K ih =>
    simp only [dispatch, Rgn.ren, Tm.ren, Ren.lift]
    rw [← ih (fun _ x => f (.s x))]
    simp only [Rgn.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]

theorem unpack_component (K : Ctx S) (f : LSubst S Γ K L)
    (hf : ∀ ⦃B : S.Ty⦄ (y : Var K B), IsPaper (f y)) (x : Var K A) :
    RegionEq (((dispatch K f).ren Ren.wk.lift).subst₁ (exitTag x (.var .z))) (f x) := by
  rw [dispatch_ren]
  simpa only [wk_var] using dispatch_tag x (fun _ y => (f y).ren Ren.wk.lift)
    (fun _ y => (hf y).ren _) (.var .z)

private theorem ext_paper (f : LSubst S Γ K (N ++ L))
    (hf : ∀ ⦃A : S.Ty⦄ (x : Var K A), IsPaper (f x)) (y : Var (K ++ L) B) :
    IsPaper (LSubst.ext N f y) := by
  refine Var.appCases K (motive := fun z => IsPaper (LSubst.ext N f z)) ?_ ?_ y
  · intro x
    simpa only [LSubst.ext, Var.appCases_appL] using hf x
  · intro x
    simp only [LSubst.ext, Var.appCases_appR, IsPaper]

/-- CFG dinaturality exchanges an arbitrary mutual group with one
tagged label. The inverse components reduce by ordinary case β. -/
theorem packWhere_eq (K : Ctx S) (r : Rgn S Γ (K ++ L)) (W : Blocks S Γ L K)
    (h : IsPaper (.wh K r W)) : RegionEq (packWhere K r W) (.wh K r W) := by
  let f : LSubst S Γ K ([Tag K] ++ L) := pack K .z
  let g : LSubst S Γ [Tag K] (K ++ L) := single (dispatch K W)
  have hf : ∀ ⦃A : S.Ty⦄ (x : Var (K ++ L) A), IsPaper (LSubst.ext [Tag K] f x) :=
    fun _ x => ext_paper f (fun _ _ => trivial) x
  have hg : ∀ ⦃A : S.Ty⦄ (y : Var [Tag K] A), IsPaper (g y) :=
    fun _ y => match y with | .z => dispatch_paper K W h.2
  have cancel : ∀ ⦃A : S.Ty⦄ (x : Var K A),
      RegionEq ((f x).lsubst (LSubst.ext K g).wk) (W x) :=
    fun _ x => unpack_component K W h.2 x
  have e := RegionEq.step (RegionRule.dinat r f g)
    ⟨h.1.lsubst _ hf, fun _ y => (hg y).lsubst _ (fun _ x => (hf x).ren _)⟩
    ⟨h.1, fun _ x => (cancel x).endpoints.1⟩
  have one : (fun _ y => (g y).lsubst (LSubst.ext [Tag K] f).wk) =
      Blocks.one ((dispatch K W).lsubst (LSubst.ext [Tag K] f).wk) :=
    single_ext _ _ rfl
  rw [one] at e
  exact e.trans (.wh_congr (.refl _ h.1) cancel)

/-- Each source group can independently use a single label. -/
theorem unary_eq (r : Rgn S Γ L) (h : IsPaper r) : RegionEq (unary r) r := by
  induction r with
  | br => exact .refl _ h
  | let_ _ _ ih => exact .let_congr (.refl _ h.1) (ih h.2)
  | letpair _ _ ih => exact .letpair_congr (.refl _ h.1) (ih h.2)
  | case _ _ _ ir is => exact .case_congr (.refl _ h.1) (ir h.2.1) (is h.2.2)
  | wh K r W ir iw =>
    have e := RegionEq.wh_congr (ir h.1) (fun _ x => iw x (h.2 x))
    exact (packWhere_eq K _ _ e.endpoints.1).trans e

private theorem unary_subst (r : Rgn S Γ L) (σ : Subst Γ Δ) :
    Unary (r.subst σ) ↔ Unary r := by
  induction r generalizing Δ <;> simp_all only [Rgn.subst, Unary]

private theorem unary_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) : Unary (r.ren ρ) ↔ Unary r := by
  rw [← region_subst_ofRen, unary_subst]

private theorem unary_lren (r : Rgn S Γ L) (ρ : Ren L K) : Unary (r.lren ρ) ↔ Unary r := by
  induction r generalizing K <;> simp_all only [Rgn.lren, Unary]

private theorem unary_wk {f : LSubst S Γ K L} (hf : ∀ ⦃A : S.Ty⦄ (x : Var K A), Unary (f x)) :
    ∀ ⦃A : S.Ty⦄ (x : Var K A), Unary (f.wk (B := B) x) :=
  fun _ x => (unary_ren _ _).2 (hf x)

private theorem unary_up {f : LSubst S Γ K L} (hf : ∀ ⦃A : S.Ty⦄ (x : Var K A), Unary (f x))
    (N : Ctx S) : ∀ ⦃A : S.Ty⦄ (x : Var (N ++ K) A), Unary (f.up N x) := by
  intro A x
  refine Var.appCases N (motive := fun z => Unary (f.up N z)) ?_ ?_ x
  · intro y
    simp only [LSubst.up, Var.appCases_appL, Unary]
  · intro y
    simpa only [LSubst.up, Var.appCases_appR, unary_lren] using hf y

theorem unary_lsubst {r : Rgn S Γ K} (h : Unary r) {f : LSubst S Γ K L}
    (hf : ∀ ⦃A : S.Ty⦄ (x : Var K A), Unary (f x)) : Unary (r.lsubst f) := by
  induction r generalizing L with
  | br x _ => exact (unary_subst _ _).2 (hf x)
  | let_ _ _ ih => exact ih h (unary_wk hf)
  | letpair _ _ ih => exact ih h (unary_wk (unary_wk hf))
  | case _ _ _ il ir => exact ⟨il h.1 (unary_wk hf), ir h.2 (unary_wk hf)⟩
  | wh N _ _ ir iw =>
    exact ⟨h.1, ir h.2.1 (unary_up hf N), fun _ x => iw x (h.2.2 x) (unary_wk (unary_up hf N))⟩

private theorem unary_dispatch (K : Ctx S) (f : LSubst S Γ K L)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var K A), Unary (f x)) : Unary (dispatch K f) := by
  induction K with
  | nil => exact ⟨rfl, trivial, fun _ _ => trivial⟩
  | cons _ _ ih =>
    exact ⟨(unary_ren _ _).2 (ih _ fun _ x => h (.s x)), (unary_ren _ _).2 (h .z)⟩

private theorem unary_pack (x : Var (K ++ L) A) :
    Unary (LSubst.ext [Tag K] (pack (Γ := Γ) K .z) x) := by
  refine Var.appCases K (motive := fun z =>
    Unary (LSubst.ext [Tag K] (pack (Γ := Γ) K .z) z)) ?_ ?_ x
  · intro y
    simp only [LSubst.ext, Var.appCases_appL, pack, Unary]
  · intro y
    simp only [LSubst.ext, Var.appCases_appR, Unary]

theorem unary_shape (r : Rgn S Γ L) : Unary (unary r) := by
  induction r with
  | br => trivial
  | let_ _ _ ih | letpair _ _ ih => exact ih
  | case _ _ _ il ir => exact ⟨il, ir⟩
  | wh N _ _ ir iw =>
    refine ⟨rfl, unary_lsubst ir (fun _ x => unary_pack x), ?_⟩
    intro A y
    cases y with
    | z => exact unary_lsubst (unary_dispatch N _ iw) (unary_wk (fun _ x => unary_pack x))
    | s y => nomatch y

/-- A left inverse to packing exits, in the unextended theory. -/
theorem unpack_pack (r : Rgn S Γ L) (hr : IsPaper r) :
    RegionEq ((r.lsubst (pack L .z)).lsubst (single (dispatch L (LSubst.ofRen (Ren.id L))))) r := by
  rw [lsubst_comp]
  have e : ∀ ⦃A : S.Ty⦄ (x : Var L A),
      RegionEq (compose (pack L .z) (single (dispatch L (LSubst.ofRen (Ren.id L)))) x)
        (LSubst.ofRen (Γ := Γ) (Ren.id L) x) :=
    fun _ x => unpack_component L (LSubst.ofRen (Γ := Γ) (Ren.id L)) (fun _ _ => trivial) x
  simpa only [lsubst_ofRen, lren_id] using lsubst_congr hr e

theorem pack_reflects (r s : Rgn S Γ L) (hr : IsPaper r) (hs : IsPaper s)
    (h : RegionEq (r.lsubst (pack L (.z : Var [Tag L] _))) (s.lsubst (pack L .z))) :
    RegionEq r s := by
  let d : LSubst S Γ [Tag L] L := single (dispatch L (LSubst.ofRen (Ren.id L)))
  have hd : ∀ ⦃A : S.Ty⦄ (x : Var [Tag L] A), RegionEq (d x) (d x) :=
    fun _ x => match x with
      | .z => .refl _ (dispatch_paper L (LSubst.ofRen (Ren.id L)) (fun _ _ => trivial))
  exact (unpack_pack r hr).symm.trans ((region_lsubst h hd).trans (unpack_pack s hs))

/-- At a fixed input context, single-exit programs with unary recursion
suffice for the whole converse. Neither the signature nor the input changes. -/
theorem unary_reflection_iff (Γ : Ctx S) :
    (∀ L (r s : Rgn S Γ L), IsPaper r → IsPaper s → Rgn.Eqv r s → RegionEq r s) ↔
    (∀ A (r s : Rgn S Γ [A]), Unary r → Unary s → IsPaper r → IsPaper s →
      Rgn.Eqv r s → RegionEq r s) := by
  constructor
  · exact fun H A r s _ _ => H [A] r s
  · intro H L r s hr hs h
    have er := unary_eq r hr
    have es := unary_eq s hs
    refine er.symm.trans (RegionEq.trans ?_ es)
    apply pack_reflects _ _ er.endpoints.1 es.endpoints.1
    let f : LSubst S Γ L [Tag L] := pack L .z
    have hf : ∀ ⦃A : S.Ty⦄ (x : Var L A), IsPaper (f x) := fun _ _ => trivial
    have hu : ∀ ⦃A : S.Ty⦄ (x : Var L A), Unary (f x) := fun _ _ => trivial
    exact H _ _ _ (unary_lsubst (unary_shape r) hu) (unary_lsubst (unary_shape s) hu)
      (er.endpoints.1.lsubst f hf) (es.endpoints.1.lsubst f hf)
      ((er.sound.trans (h.trans es.sound.symm)).lsubst fun _ x => Rgn.Eqv.refl (f x))

end SSA.LexicalReflection.Proofs
