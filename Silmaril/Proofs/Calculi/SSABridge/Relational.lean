module

public import Silmaril.Calculi.SSABridge.Relational.Defs
public import Silmaril.Calculi.SSABridge.Regions.Thms

/-! Adequacy for Neel Krishnaswami's finite-run relational semantics. -/

public section

namespace Silmaril.Calculi.SSABridge.Relational.Proofs

open Isotope (Value)
open Isotope.LetIter.Semantics (Eval Loop)
open SSA.TypeModel.Rel (Run)

universe u
variable {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{u})
  {Γ : SSA.Ctx S} {A B : S.Ty} {ε : SSA.Eff}

theorem pack_injective (A : S.Ty) : Function.Injective (pack I A) := by
  induction A with
  | base b =>
    intro x y h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Value.atom.inj h)).2
  | unit => rintro ⟨⟩ ⟨⟩ _; rfl
  | zero => intro x; exact x.elim
  | prod A B ih ik =>
    intro x y h
    obtain ⟨ha, hb⟩ := Value.pair.inj h
    exact Prod.ext (ih ha) (ik hb)
  | sum A B ih ik =>
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (ih (Value.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (ik (Value.inr.inj h))

theorem environment_index (x : SSA.Var Γ A) (d : I.ctx Γ) :
    environment I Γ d (index x) = pack I A (I.var x d) := by
  induction x with
  | z => rfl
  | s x ih => exact ih d.1

theorem eval_of_mem (a : SSA.Tm S ε Γ A) (d : I.ctx Γ) (y : I.ty A) (h : y ∈ I.interp a d) :
    Eval (step I) Empty.elim (environment I Γ d) (toIter a) () (pack I A y) () := by
  induction a with
  | var x =>
    change y = I.var x d at h
    rw [h, ← environment_index]
    exact .bv
  | unit => exact .unit
  | pop p a ih =>
    obtain ⟨x, hx, hy⟩ := h
    change y = I.pop p x at hy
    subst y
    exact .op (ih d x hx) ⟨x, rfl, rfl⟩
  | eop f a ih =>
    obtain ⟨x, hx, hy⟩ := h
    exact .op (ih d x hx) ⟨x, y, rfl, hy, rfl⟩
  | let_ a b ih ik =>
    obtain ⟨x, hx, hy⟩ := h
    exact .let₁ (ih d x hx) (ik (d, x) y hy)
  | pair a b ih ik =>
    obtain ⟨l, hl, r, hr, hy⟩ := h
    change y = (l, r) at hy
    subst y
    exact .pair (ih d l hl) (ik d r hr)
  | letpair a b ih ik =>
    obtain ⟨⟨l, r⟩, hx, hy⟩ := h
    exact .let₂ (ih d (l, r) hx) (ik ((d, l), r) y hy)
  | inl a ih =>
    obtain ⟨x, hx, hy⟩ := h
    change y = Sum.inl x at hy
    subst y
    exact .inl (ih d x hx)
  | inr b ih =>
    obtain ⟨x, hx, hy⟩ := h
    change y = Sum.inr x at hy
    subst y
    exact .inr (ih d x hx)
  | case a b c ih ik il =>
    obtain ⟨x | x, hx, hy⟩ := h
    · exact .case_inl (ih d (.inl x) hx) (ik (d, x) y hy)
    · exact .case_inr (ih d (.inr x) hx) (il (d, x) y hy)
  | abort a ih => obtain ⟨x, _⟩ := h; exact x.elim
  | iter a b ih ik =>
    obtain ⟨x, hx, hr⟩ := h
    refine .iter (ih d x hx) ?_
    change Run (I.interp b) d x y at hr
    clear hx
    induction hr with
    | done h => exact .done (ik _ _ h)
    | step h _ next => exact .step (ik _ _ h) next

private theorem unpack_left {x : I.ty (.sum A B)} {v : Value (Atom I)}
    (h : pack I (.sum A B) x = .inl v) : ∃ a, x = Sum.inl a ∧ pack I A a = v := by
  cases x with
  | inl a => exact ⟨a, rfl, Value.inl.inj h⟩
  | inr b => cases h

private theorem unpack_right {x : I.ty (.sum A B)} {v : Value (Atom I)}
    (h : pack I (.sum A B) x = .inr v) : ∃ b, x = Sum.inr b ∧ pack I B b = v := by
  cases x with
  | inl a => cases h
  | inr b => exact ⟨b, rfl, Value.inr.inj h⟩

private theorem run_of_loop (b : SSA.Tm S .imp (A :: Γ) (.sum B A)) (d : I.ctx Γ)
    (body : ∀ (d' : I.ctx (A :: Γ)) v,
      Eval (step I) Empty.elim (environment I (A :: Γ) d') (toIter b) () v () →
        ∃ y, y ∈ I.interp b d' ∧ pack I (.sum B A) y = v)
    {x : I.ty A} {v : Value (Atom I)}
    (h : Loop (step I) Empty.elim (environment I Γ d) (toIter b) (pack I A x) () v ()) :
    ∃ y, Run (I.interp b) d x y ∧ pack I B y = v := by
  refine Loop.induction_fixed (motive := fun current _ out _ =>
    ∀ x, pack I A x = current → ∃ y, Run (I.interp b) d x y ∧ pack I B y = out) ?_ ?_ h x rfl
  · intro current out _ _ ev x hx
    subst current
    obtain ⟨z, hz, he⟩ := body (d, x) _ ev
    obtain ⟨y, rfl, hy⟩ := unpack_left I he
    exact ⟨y, .done hz, hy⟩
  · intro current next out _ _ _ ev _ ih x hx
    subst current
    obtain ⟨z, hz, he⟩ := body (d, x) _ ev
    obtain ⟨x', rfl, hx'⟩ := unpack_right I he
    obtain ⟨y, hr, hy⟩ := ih x' hx'
    exact ⟨y, .step hz hr, hy⟩

theorem mem_of_eval (a : SSA.Tm S ε Γ A) (d : I.ctx Γ) (v : Value (Atom I))
    (h : Eval (step I) Empty.elim (environment I Γ d) (toIter a) () v ()) :
    ∃ y, y ∈ I.interp a d ∧ pack I A y = v := by
  induction a generalizing v with
  | var x =>
    cases h
    exact ⟨_, rfl, (environment_index I x d).symm⟩
  | unit =>
    cases h
    exact ⟨PUnit.unit, rfl, rfl⟩
  | pop p a ih =>
    cases h with
    | op arg action =>
      obtain ⟨x, hx, rfl⟩ := ih d _ arg
      obtain ⟨x', he, hv⟩ := action
      have eq := pack_injective I _ he
      subst x'
      exact ⟨I.pop p x, ⟨x, hx, rfl⟩, hv⟩
  | eop f a ih =>
    cases h with
    | op arg action =>
      obtain ⟨x, hx, rfl⟩ := ih d _ arg
      obtain ⟨x', y, he, hy, hv⟩ := action
      have eq := pack_injective I _ he
      subst x'
      exact ⟨y, ⟨x, hx, hy⟩, hv⟩
  | let_ a b ih ik =>
    cases h with
    | let₁ arg body =>
      obtain ⟨x, hx, rfl⟩ := ih d _ arg
      obtain ⟨y, hy, hv⟩ := ik (d, x) _ body
      exact ⟨y, ⟨x, hx, hy⟩, hv⟩
  | pair a b ih ik =>
    cases h with
    | pair left right =>
      obtain ⟨l, hl, rfl⟩ := ih d _ left
      obtain ⟨r, hr, rfl⟩ := ik d _ right
      exact ⟨(l, r), ⟨l, hl, r, hr, rfl⟩, rfl⟩
  | letpair a b ih ik =>
    cases h with
    | let₂ arg body =>
      obtain ⟨⟨l, r⟩, hx, he⟩ := ih d _ arg
      obtain ⟨rfl, rfl⟩ := Value.pair.inj he
      obtain ⟨y, hy, hv⟩ := ik ((d, l), r) _ body
      exact ⟨y, ⟨(l, r), hx, hy⟩, hv⟩
  | inl a ih =>
    cases h with
    | inl arg =>
      obtain ⟨x, hx, rfl⟩ := ih d _ arg
      exact ⟨.inl x, ⟨x, hx, rfl⟩, rfl⟩
  | inr a ih =>
    cases h with
    | inr arg =>
      obtain ⟨x, hx, rfl⟩ := ih d _ arg
      exact ⟨.inr x, ⟨x, hx, rfl⟩, rfl⟩
  | case a b c ih ik il =>
    cases h with
    | case_inl arg branch =>
      obtain ⟨z, hz, he⟩ := ih d _ arg
      obtain ⟨x, rfl, rfl⟩ := unpack_left I he
      obtain ⟨y, hy, hv⟩ := ik (d, x) _ branch
      exact ⟨y, ⟨.inl x, hz, hy⟩, hv⟩
    | case_inr arg branch =>
      obtain ⟨z, hz, he⟩ := ih d _ arg
      obtain ⟨x, rfl, rfl⟩ := unpack_right I he
      obtain ⟨y, hy, hv⟩ := il (d, x) _ branch
      exact ⟨y, ⟨.inr x, hz, hy⟩, hv⟩
  | abort => cases h
  | iter a b ih ik =>
    cases h with
    | iter seed loop =>
      obtain ⟨x, hx, rfl⟩ := ih d _ seed
      obtain ⟨y, hy, hv⟩ := run_of_loop I b d ik loop
      exact ⟨y, ⟨x, hx, hy⟩, hv⟩

theorem eval_iff (a : SSA.Tm S ε Γ A) (d : I.ctx Γ) (v : Value (Atom I)) :
    Eval (step I) Empty.elim (environment I Γ d) (toIter a) () v () ↔
      ∃ y, y ∈ I.interp a d ∧ pack I A y = v :=
  ⟨mem_of_eval I a d v, fun ⟨x, hx, he⟩ => he ▸ eval_of_mem I a d x hx⟩

open Isotope.Morphism.SSAIter (envOfBound envOfBound_agrees)

theorem region_iff (a : SSA.Tm S ε Γ A) (d : I.ctx Γ) (v : Value (Atom I)) (l : Nat) :
    Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
      (toRegion a) () l v () ↔ l = 0 ∧ ∃ y, y ∈ I.interp a d ∧ pack I A y = v := by
  rw [toRegion_eval_iff _ (envOfBound_agrees _), eval_iff]

theorem packed_region_iff (a : SSA.Tm S ε Γ A) (d : I.ctx Γ) (y : I.ty A) :
    Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
      (toRegion a) () 0 (pack I A y) () ↔ y ∈ I.interp a d := by
  rw [region_iff]
  constructor
  · rintro ⟨_, x, hx, he⟩
    exact pack_injective I A he ▸ hx
  · exact fun hy => ⟨rfl, y, hy, rfl⟩

theorem interp_eq_iff (a b : SSA.Tm S ε Γ A) :
    I.interp a = I.interp b ↔ ∀ d l v,
      Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (toRegion a) () l v () ↔
      Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (toRegion b) () l v () := by
  constructor
  · intro he d l v
    rw [region_iff, region_iff, he]
  · intro h
    funext d
    apply Set.ext
    intro y
    rw [← packed_region_iff, ← packed_region_iff]
    exact h _ _ _

end Silmaril.Calculi.SSABridge.Relational.Proofs
