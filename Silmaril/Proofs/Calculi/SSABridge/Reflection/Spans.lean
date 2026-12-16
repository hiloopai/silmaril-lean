module

public import Silmaril.Proofs.Calculi.SSABridge.Reflection.Squares

/-! # Common inputs for two typings of one expression -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSA

universe u v w

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [SSA.Distributive V]

/-- A span of pure changes of representation. -/
structure Span (X Y : V) where
  src : V
  l : src ⟶ X
  r : src ⟶ Y

namespace Span

variable {G H A A' B B' C C' : V}

abbrev diag (X : V) : Span X X := ⟨X, 𝟙 X, 𝟙 X⟩
abbrev empty (X Y : V) : Span X Y := ⟨𝟘_ V, Distributive.fromZero X, Distributive.fromZero Y⟩

abbrev prod (a : Span A A') (b : Span B B') : Span (A ⊗ B) (A' ⊗ B') :=
  ⟨_, a.l ⊗ₘ b.l, a.r ⊗ₘ b.r⟩

abbrev sum (a : Span A A') (b : Span B B') : Span (A ⊕ₒ B) (A' ⊕ₒ B') :=
  ⟨_, sumMap a.l b.l, sumMap a.r b.r⟩

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : SSA.Interp S K)

/-- Retain common constructors. A mismatch contributes no values. -/
noncomputable def ty : (X Y : S.Ty) → Span (I.ty X) (I.ty Y)
  | .base x, .base y => by
    classical
    exact if h : x = y then ⟨_, 𝟙 _, eqToHom (congrArg I.base h)⟩ else empty _ _
  | .unit, .unit => diag _
  | .zero, .zero => diag _
  | .prod a b, .prod c d => (ty a c).prod (ty b d)
  | .sum a b, .sum c d => (ty a c).sum (ty b d)
  | _, _ => empty _ _

noncomputable def ctx : (Γ Δ : SSA.Ctx S) → Span (I.ctx Γ) (I.ctx Δ)
  | [], [] => diag _
  | a :: Γ, b :: Δ => (ctx Γ Δ).prod (ty I a b)
  | _, _ => empty _ _

@[simp] theorem ty_self (X : S.Ty) : ty I X X = diag _ := by
  induction X with
  | base => simp [ty, diag]
  | unit | zero => rfl
  | prod _ _ ia ib => rw [ty, ia, ib]; simp [prod, diag]
  | sum _ _ ia ib => rw [ty, ia, ib]; simp [sum, diag]

@[simp] theorem ctx_self (Γ : SSA.Ctx S) : ctx I Γ Γ = diag _ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => rw [ctx, ih, ty_self]; simp [prod, diag]

variable {s : Span G H} {a : Span A A'} {b : Span B B'} {c : Span C C'}

/-- Both computations arise from the same computation on the common inputs. -/
def Related (K : IndexedElgotFreyd.{w} V) (s : Span G H) (a : Span A A')
    (f : K.Hom G A) (g : K.Hom H A') : Prop :=
  ∃ t, Square K s.l a.l t f ∧ Square K s.r a.r t g

namespace Related

theorem eq {f g : K.Hom G A} (h : Related K (diag G) (diag A) f g) : f = g := by
  obtain ⟨_, hl, hr⟩ := h
  simpa only [diag, K.reidx_id] using hl.symm.trans hr

theorem refl (f : K.Hom G A) : Related K (diag G) (diag A) f f :=
  ⟨f, (K.comp_id' f).trans (K.reidx_id f).symm, (K.comp_id' f).trans (K.reidx_id f).symm⟩

theorem pure {f : G ⟶ A} {g : H ⟶ A'} (t : s.src ⟶ a.src)
    (hl : t ≫ a.l = s.l ≫ f) (hr : t ≫ a.r = s.r ≫ g) :
    Related K s a (K.pure f) (K.pure g) := ⟨_, Square.pure hl, Square.pure hr⟩

theorem reidx {X Y : V} {e : Span X Y} {i : X ⟶ G} {j : Y ⟶ H}
    {f : K.Hom G A} {g : K.Hom H A'} (h : Related K s a f g)
    (u : e.src ⟶ s.src) (hl : u ≫ s.l = e.l ≫ i) (hr : u ≫ s.r = e.r ≫ j) :
    Related K e a (K.reidx i f) (K.reidx j g) :=
  let ⟨_, p, q⟩ := h
  ⟨_, p.reidx hl, q.reidx hr⟩

theorem bind {f : K.Hom G A} {g : K.Hom H A'}
    {l : K.Hom (G ⊗ A) B} {r : K.Hom (H ⊗ A') B'}
    (h : Related K s a f g) (k : Related K (s.prod a) b l r) :
    Related K s b (K.bind f l) (K.bind g r) :=
  let ⟨_, p, q⟩ := h
  let ⟨_, i, j⟩ := k
  ⟨_, p.bind i, q.bind j⟩

theorem cases {f : K.Hom (G ⊗ A) C} {g : K.Hom (H ⊗ A') C'}
    {l : K.Hom (G ⊗ B) C} {r : K.Hom (H ⊗ B') C'}
    (h : Related K (s.prod a) c f g) (k : Related K (s.prod b) c l r) :
    Related K (s.prod (a.sum b)) c (K.case f l) (K.case g r) :=
  let ⟨_, p, q⟩ := h
  let ⟨_, i, j⟩ := k
  ⟨_, p.cases i, q.cases j⟩

theorem iter {f : K.Hom (G ⊗ A) (B ⊕ₒ A)} {g : K.Hom (H ⊗ A') (B' ⊕ₒ A')}
    (h : Related K (s.prod a) (b.sum a) f g) :
    Related K (s.prod a) b (K.iter f) (K.iter g) :=
  let ⟨_, p, q⟩ := h
  ⟨_, p.iter, q.iter⟩

theorem first {f : K.Hom G B} {g : K.Hom H B'} (h : Related K s b f g) :
    Related K (s.prod a) b (K.reidx (fst G A) f) (K.reidx (fst H A') g) :=
  h.reidx (fst _ _) (by simp [prod]) (by simp [prod])

theorem second {f : K.Hom A B} {g : K.Hom A' B'} (h : Related K a b f g) :
    Related K (s.prod a) b (K.reidx (snd G A) f) (K.reidx (snd H A') g) :=
  h.reidx (snd _ _) (by simp [prod]) (by simp [prod])

theorem pair :
    Related K ((s.prod a).prod b) (a.prod b)
      (K.pure (lift (fst _ _ ≫ snd _ _) (snd _ _))) (K.pure (lift (fst _ _ ≫ snd _ _) (snd _ _))) := by
  apply pure (lift (fst _ _ ≫ snd _ _) (snd _ _)) <;> ext <;> simp [prod]

theorem unpair {f : K.Hom ((G ⊗ A) ⊗ B) C} {g : K.Hom ((H ⊗ A') ⊗ B') C'}
    (h : Related K ((s.prod a).prod b) c f g) :
    Related K (s.prod (a.prod b)) c (K.reidx (Interp.unpair G A B) f) (K.reidx (Interp.unpair H A' B') g) := by
  apply h.reidx (Interp.unpair _ _ _) <;> ext <;> simp [prod, Interp.unpair]

theorem inl :
    Related K (s.prod a) (a.sum b)
      (K.pure (snd _ _ ≫ Distributive.inl _ _)) (K.pure (snd _ _ ≫ Distributive.inl _ _)) := by
  apply pure (snd _ _ ≫ Distributive.inl _ _) <;> simp [prod, sum, sumMap]

theorem inr :
    Related K (s.prod b) (a.sum b)
      (K.pure (snd _ _ ≫ Distributive.inr _ _)) (K.pure (snd _ _ ≫ Distributive.inr _ _)) := by
  apply pure (snd _ _ ≫ Distributive.inr _ _) <;> simp [prod, sum, sumMap]

theorem abort : Related K (s.prod (diag (𝟘_ V))) a K.abort K.abort :=
  ⟨K.abort, K.abort_ext _ _, K.abort_ext _ _⟩

end Related
end Span
end Silmaril.Calculi.SSABridge.Proofs.Reflection
