module

public import Silmaril.SSA.LexicalReflection.RoundTrip.Defs
import Silmaril.SSA.LexicalComparison.Loops.Thms

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations LexicalComparison

variable {S : Sig} {Γ Δ K L : Ctx S} {A B : S.Ty} {ε : Eff}

private theorem tag_ren (x : Var L A) (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (exitTag x v).ren ρ = exitTag x (v.ren ρ) := by
  induction x <;> simp_all only [exitTag, Tm.ren]

private theorem tag_subst (x : Var L A) (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (exitTag x v).subst σ = exitTag x (v.subst σ) := by
  induction x <;> simp_all only [exitTag, Tm.subst]

private theorem pack_wk (x : Var K (Tag L)) :
    (pack (Γ := Γ) L x).wk (B := B) = pack (Γ := B :: Γ) L x := by
  funext A y
  simp only [LSubst.wk, pack, Rgn.ren, tag_ren, Tm.ren, Ren.lift]

private theorem pack_up_wk :
    ((pack (Γ := Γ) L (.z : Var [Tag L] _)).up [A]).wk (B := B) =
      (pack (Γ := B :: Γ) L .z).up [A] := by
  funext C x
  cases x with
  | z => rfl
  | s y =>
    change (br (.s .z) (exitTag y (.var .z))).ren Ren.wk.lift = .br (.s .z) (exitTag y (.var .z))
    simp only [Rgn.ren, tag_ren, Tm.ren, Ren.lift]

theorem packed_paper {r : Rgn S Γ L} (h : IsPaper r) : IsPaper (packed r) := by
  exact h.lsubst (pack L .z) fun _ _ => trivial

theorem packed_congr {r s : Rgn S Γ L} (h : RegionEq r s) : RegionEq (packed r) (packed s) := by
  exact region_lsubst h (f := pack L .z) (g := pack L .z) fun _ _ => .refl _ trivial

/-- Split off the head of a packed result. The tail still uses a single tag. -/
theorem packed_route (r : Rgn S Γ (A :: L)) (h : IsPaper r) :
    RegionEq (bindR (packed r) (route (Tag L) A)) (r.lsubst ((pack L .z).up [A])) := by
  rw [bindR, packed, lsubst_comp]
  refine lsubst_congr h ?_
  intro B x
  cases x with
  | z =>
    have e := inject_right (Γ := Γ) (jump (L := [A, Tag L]) (.s .z)) (jump .z) trivial trivial
    exact e
  | s y =>
    let v : Tm S .pure (B :: Γ) (Tag L) := exitTag y (.var .z)
    let k := jump (Γ := B :: Γ) (L := [A, Tag L]) (.s .z)
    let l := jump (Γ := B :: Γ) (L := [A, Tag L]) .z
    have e := case_left v k l trivial trivial
    rw [← branch_subst₁] at e
    have sub : k.subst₁ v = .br (.s .z) v := by
      simp only [k, jump, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure]
    rw [sub] at e
    exact e

private theorem pack_one (r : Rgn S Γ (A :: L)) (W : Blocks S Γ L [A]) :
    packed (.wh [A] r W) = .wh [A] (r.lsubst ((pack L .z).up [A]))
      (Blocks.one ((W .z).lsubst ((pack L .z).up [A]))) := by
  simp only [packed, lsubst, pack_up_wk]
  exact congrArg (wh [A] _) (single_ext _ _ rfl)

private theorem call_quote (b : Tm S .imp (A :: Γ) (.sum B A)) :
    quote (.iter (.var .z) b.wk₁) = call (bindR (quote b) (route B A)) := by
  simp only [quote, Tm.wk₁, quote_ren, call, bind_ren]
  rfl

private theorem quote_singleton (r : Rgn S Γ (A :: L)) (W : Blocks S Γ L [A])
    (hr : IsPaper r) (hs : IsPaper (W .z))
    (ir : RegionEq (quote r.tr.D) (packed r))
    (is : RegionEq (quote (W .z).tr.D) (packed (W .z))) :
    RegionEq (quote (.wh [A] r W : Rgn S Γ L).tr.D) (packed (.wh [A] r W)) := by
  refine (quote_eqv (D_singleton r W)).trans ?_
  let s := bindR (quote (W .z).tr.D) (route (Tag L) A)
  let t := bindR (quote r.tr.D) (route (Tag L) A)
  have er := (bind_congr ir (.refl _ (route_paper (Tag L) A))).trans (packed_route r hr)
  have es := (bind_congr is (.refl _ (route_paper (Tag L) A))).trans (packed_route (W .z) hs)
  rw [pack_one]
  have group : RegionEq (wh [A] t (Blocks.one s))
      (wh [A] (r.lsubst ((pack L .z).up [A])) (Blocks.one ((W .z).lsubst ((pack L .z).up [A])))) :=
    .wh_congr er (fun _ x => match x with | .z => es)
  have expand := wh_replace t s er.endpoints.1 es.endpoints.1
  simp only [t, bind_lsubst, route_lsubst, replace] at expand
  rw [quote_case, call_quote]
  exact expand.symm.trans group

private theorem quote_widen (a : Tm S ε Γ A) : quote (widen a) = quote a := by
  cases ε <;> simp only [widen, quote_up]

private theorem var_eq (x : Var Γ A) :
    ExprEq .paper (widen (.var (ε := .pure) x)) (widen (.var (ε := ε) x)) := by
  cases ε <;> simp only [widen, Tm.up] <;> exact .refl _ trivial

/-- Quoting a unary region's decoded code returns the same tagged exit. -/
theorem quote_unary (r : Rgn S Γ L) (h : IsPaper r) (u : Unary r) :
    RegionEq (quote r.tr.D) (packed r) := by
  induction r with
  | br x a =>
    simp only [D_br, quote_up, packed, lsubst, pack, Rgn.subst₁, Rgn.subst, tag_subst,
      Tm.subst, Subst.cons, Tm.up_pure]
    exact quote_pure _
  | let_ a r ih =>
    have er := ih h.2 u
    have e := (lower_eqv (.let_ a r)).trans (SSA.Eqv.let_congr (.refl _) (lower_eqv r).symm)
    refine (quote_eqv e).trans ?_
    simp only [quote, quote_widen, packed, lsubst, pack_wk]
    exact (quote_bind _ _ h.1 er.endpoints.1).trans (.let_congr (.refl _ h.1) er)
  | letpair a r ih =>
    have er := ih h.2 u
    have e := (lower_eqv (.letpair a r)).trans (SSA.Eqv.letpair_congr (.refl _) (lower_eqv r).symm)
    refine (quote_eqv e).trans ?_
    simp only [quote, quote_widen, packed, lsubst, pack_wk]
    have ep := RegionEq.step (RegionRule.letpair_bind a (packed r))
      ⟨h.1, er.endpoints.2⟩ ⟨h.1, (var_eq .z).endpoints.2, er.endpoints.2.ren _⟩
    refine RegionEq.trans ?_ ep.symm
    refine (quote_bind _ _ h.1 ?_).trans (.let_congr (.refl _ h.1)
      (.letpair_congr (var_eq .z) (er.ren _)))
    exact ⟨Fragment.fits_up _ _, er.endpoints.1.ren _⟩
  | case a r s ir is =>
    have er := ir h.2.1 u.1
    have es := is h.2.2 u.2
    have e := (lower_eqv (.case a r s)).trans
      (SSA.Eqv.case_congr (.refl _) (lower_eqv r).symm (lower_eqv s).symm)
    refine (quote_eqv e).trans ?_
    simp only [quote, quote_widen, packed, lsubst, pack_wk]
    have ep := RegionEq.step (RegionRule.case_bind a (packed r) (packed s))
      ⟨h.1, er.endpoints.2, es.endpoints.2⟩
      ⟨h.1, (var_eq .z).endpoints.2, er.endpoints.2.ren _, es.endpoints.2.ren _⟩
    refine RegionEq.trans ?_ ep.symm
    refine (quote_bind _ _ h.1 ?_).trans (.let_congr (.refl _ h.1)
      (.case_congr (var_eq .z) (er.ren _) (es.ren _)))
    exact branch_paper er.endpoints.1 es.endpoints.1
  | wh N r W ir iw =>
    obtain ⟨A, rfl⟩ := List.length_eq_one_iff.mp u.1
    exact quote_singleton r W h.1 (h.2 .z) (ir h.1 u.2.1) (iw .z (h.2 .z) (u.2.2 .z))

/-- For arbitrary mutual groups, use the independently derived change of
presentation before applying the unary round trip. -/
theorem quote_tr (r : Rgn S Γ L) (hr : IsPaper r) :
    RegionEq (quote r.tr.D) (packed r) := by
  have e := unary_eq r hr
  have d := SSA.Eqv.of_LEqv_reg e.symm.sound
  exact (quote_eqv d).trans ((quote_unary _ e.endpoints.1 (unary_shape r)).trans (packed_congr e))

private theorem dispatch_id_paper :
    IsPaper (dispatch L (LSubst.ofRen (Γ := Γ) (Ren.id L))) :=
  dispatch_paper _ _ fun _ _ => trivial

/-- Recover a paper derivation from any equation of λ_lab regions over list exits. -/
theorem recover_congr {u v : Reg S Γ (lty L)} (h : LEqv u v) :
    RegionEq (recover u) (recover v) :=
  bind_congr (quote_eqv (SSA.Eqv.of_LEqv_reg h)) (.refl _ dispatch_id_paper)

/-- Quotation and dispatch are a left inverse in the paper theory. -/
theorem recover_tr (r : Rgn S Γ L) (hr : IsPaper r) : RegionEq (recover r.tr) r :=
  (bind_congr (quote_tr r hr) (.refl _ dispatch_id_paper)).trans (unpack_pack r hr)

end SSA.LexicalReflection.Proofs
