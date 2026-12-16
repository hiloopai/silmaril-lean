module

public import Silmaril.SSA.ExpressionReflection.Focus.Defs

public section

namespace SSA.ExpressionReflection.Proofs

open LexEquations Tm

variable {S : Sig} {Γ Δ : Ctx S} {A B C : S.Ty} {F : Fragment} {a b : Tm S .imp Γ A}

private theorem simple_ren {v : Tm S .pure Γ A} (h : Simple v) (ρ : Ren Γ Δ) : Simple (v.ren ρ) := by
  cases h <;> constructor

theorem focus_ren (h : Focus a) (ρ : Ren Γ Δ) : Focus (a.ren ρ) := by
  induction h generalizing Δ with
  | ret | empty => constructor
  | pop _ _ _ ih | eop _ _ _ ih | split _ _ ih => constructor; exact ih _
  | branch _ _ _ l r => exact .branch _ (l _) (r _)
  | build h _ ih =>
    simp only [ren, ← up_ren]
    exact .build (simple_ren h ρ) (ih _)

private theorem back (h : ExprEq F a b) (k : Focusable F b) : Focusable F a :=
  let ⟨_, u, e⟩ := k
  ⟨_, u, h.trans e⟩

private theorem change_vars (k : Focusable F a) (ρ : Ren Γ Δ) : Focusable F (a.ren ρ) :=
  let ⟨_, u, e⟩ := k
  ⟨_, focus_ren u ρ, e.ren ρ⟩

private theorem add_let (ha : F.fits a) {k : Tm S .imp (A :: Γ) B} (hk : Focusable F k)
    (add : ∀ l : Tm S .imp (A :: Γ) B, Focus l → Focus (.let_ a l)) : Focusable F (.let_ a k) :=
  let ⟨_, u, e⟩ := hk
  ⟨_, add _ u, .let_congr (.refl _ ha) e⟩

private theorem under_let {x : Tm S .imp Γ A} {y : Tm S .imp (A :: Γ) B}
    (hx : F.fits (.let_ x y)) {k : Tm S .imp (B :: Γ) C} (hk : F.fits k)
    (ih : Focusable F (.let_ y k.wk₁))
    (add : ∀ l : Tm S .imp (A :: Γ) C, Focus l → Focus (.let_ x l)) :
    Focusable F (.let_ (.let_ x y) k) :=
  back (.step (.let_assoc x y k) ⟨hx, hk⟩ ⟨hx.1, hx.2, (F.fits_ren k _).2 hk⟩)
    (add_let hx.1 ih add)

private theorem cut (u : Focus a) (ha : F.fits a) {k : Tm S .imp (A :: Γ) B}
    (v : Focus k) (hk : F.fits k) : Focusable F (.let_ a k) := by
  induction u with
  | ret x =>
    refine ⟨.let_ (.var x) k, ?_, .refl _ ⟨ha, hk⟩⟩
    simpa only [Tm.up] using Focus.build (.var x) v
  | empty x => exact ⟨_, .empty x, .step (.initial x (.let_ (.abort (.var x)) k) (.abort (.var x))) ⟨ha, hk⟩ trivial⟩
  | build s _ ih =>
    exact under_let ha hk (ih ha.2 (focus_ren v _) ((F.fits_ren _ _).2 hk)) fun _ => .build s
  | pop p x _ ih =>
    exact under_let ha hk (ih ha.2 (focus_ren v _) ((F.fits_ren _ _).2 hk)) fun _ => .pop p x
  | eop f x _ ih =>
    exact under_let ha hk (ih ha.2 (focus_ren v _) ((F.fits_ren _ _).2 hk)) fun _ => .eop f x
  | @split _ _ _ _ x b _ ih =>
    obtain ⟨_, s, e⟩ := ih ha.2 (k := k.wk₁₂) (focus_ren v _) ((F.fits_ren _ _).2 hk)
    exact ⟨_, .split x s, (ExprEq.step (F := F) (.let_pair_assoc (.var x) b k) ⟨ha, hk⟩ ⟨trivial, e.endpoints.1⟩).trans
      (.letpair_congr (.refl _ trivial) e)⟩
  | @branch _ _ _ _ x b c _ _ il ir =>
    obtain ⟨_, s, e⟩ := il ha.2.1 (k := k.wk₁) (focus_ren v _) ((F.fits_ren _ _).2 hk)
    obtain ⟨_, t, f⟩ := ir ha.2.2 (k := k.wk₁) (focus_ren v _) ((F.fits_ren _ _).2 hk)
    exact ⟨_, .branch x s t,
      (ExprEq.step (F := F) (.let_case (.var x) b c k) ⟨ha, hk⟩ ⟨trivial, e.endpoints.1, f.endpoints.1⟩).trans
        (.case_congr (.refl _ trivial) e f)⟩

theorem focus_let (h : Focusable F a) {k : Tm S .imp (A :: Γ) B} (l : Focusable F k) :
    Focusable F (.let_ a k) := by
  obtain ⟨_, u, e⟩ := h
  obtain ⟨_, v, f⟩ := l
  exact back (.let_congr e f) (cut u e.endpoints.2 v f.endpoints.2)

private theorem eta (h : F.fits a) (u : Focus (.let_ a (.var .z))) : Focusable F a :=
  ⟨_, u, (ExprEq.step (.let_eta a) ⟨h, trivial⟩ h).symm⟩

private theorem build {v : Tm S .pure Γ A} (s : Simple v) : Focusable F v.up :=
  eta (F.fits_up v) (.build s (.ret .z))

private theorem aux {ε : Eff} (a : Tm S ε Γ A) (h : F.fits a) (hn : F ≠ .iter)
    (he : ε = .imp) : Focusable F (widen a) := by
  induction a with
  | var x => cases he; exact ⟨_, .ret x, .refl _ h⟩
  | @unit ε Γ =>
    cases he
    simpa only [widen, up] using build (F := F) (Γ := Γ) .unit
  | let_ a b ia ib => cases he; exact focus_let (ia h.1 rfl) (ib h.2 rfl)
  | pop p a ia =>
    cases he
    exact back (.pop_bind p a h) (focus_let (ia h rfl) (eta trivial (.pop p .z (.ret .z))))
  | eop f a ia =>
    exact back (.eop_bind f a h.1 h.2)
      (focus_let (ia h.2 rfl) (eta ⟨h.1, trivial⟩ (.eop f .z (.ret .z))))
  | @inl ε Γ A B a ia =>
    cases he
    refine back (.inl_bind a h) (focus_let (ia h rfl) ?_)
    simpa only [up] using build (F := F) (Γ := A :: Γ) (.inl (B := B) .z)
  | @inr ε Γ A B a ia =>
    cases he
    refine back (.inr_bind a h) (focus_let (ia h rfl) ?_)
    simpa only [up] using build (F := F) (Γ := B :: Γ) (.inr (A := A) .z)
  | @pair ε Γ A B a b ia ib =>
    cases he
    refine back (.pair_bind a b h.1 h.2) (focus_let (ia h.1 rfl)
      (focus_let (change_vars (ib h.2 rfl) _) ?_))
    simpa only [up] using build (F := F) (Γ := B :: A :: Γ) (.pair (.s .z) .z)
  | abort a ia =>
    cases he
    exact back (.abort_bind a h) (focus_let (ia h rfl) ⟨_, .empty .z, .refl _ trivial⟩)
  | iter => exact (hn h).elim
  | letpair a b ia ib =>
    cases he
    obtain ⟨_, v, e⟩ := ib h.2 rfl
    apply back (.step (.letpair_bind a b) h ⟨h.1, trivial, (F.fits_ren b _).2 h.2⟩)
    exact focus_let (ia h.1 rfl)
      ⟨_, .split .z (focus_ren v _), .letpair_congr (.refl _ trivial) (e.ren _)⟩
  | case a b c ia ib ic =>
    cases he
    obtain ⟨_, v, e⟩ := ib h.2.1 rfl
    obtain ⟨_, w, f⟩ := ic h.2.2 rfl
    apply back (.step (.case_bind a b c) h
      ⟨h.1, trivial, (F.fits_ren b _).2 h.2.1, (F.fits_ren c _).2 h.2.2⟩)
    exact focus_let (ia h.1 rfl)
      ⟨_, .branch .z (focus_ren v _) (focus_ren w _), .case_congr (.refl _ trivial) (e.ren _) (f.ren _)⟩

/-- Normalize evaluation order in either loop-free expression theory. -/
theorem focus (a : Tm S .imp Γ A) (h : F.fits a) (hn : F ≠ .iter) : Focusable F a :=
  aux a h hn rfl

end SSA.ExpressionReflection.Proofs
