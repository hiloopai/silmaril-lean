module

public import Silmaril.Proofs.SSA.ThreadLaws.Exchange

/-! First scheduled step of a given thread, including runs that never schedule it. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

-- Keep the actor, which EStep intentionally hides.
inductive By (M : Machine 𝔸 S W) (sem : Fml → Set Resource)
    (E : Env 𝔸 W Fml X) (t : 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {B N : Finset 𝔸} {z : Resource} :
      FitsAt sem σ (E.part q) z → Step M sem σ (E.part q) t B N τ → Disjoint B (D ∪ supp z.1) →
      By M sem E t (D, σ, q) (D ∪ N ∪ supp z.1, τ, q)

local notation "U" => sys M sem E
local notation "At" => By M sem E

def paused (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (E : Env 𝔸 W Fml X) (t : 𝔸) :
    Sys (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) :=
  { sys M sem E with step := fun u v => ∃ s ≠ t, By M sem E s u v }

local notation "V" => paused M sem E t

variable {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem By.step (h : At t u v) : (U).step u v := by
  cases h
  exact EStep.mk ‹_› ‹_› ‹_›

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem split_step (h : (U).step u v) : (V).step u v ∨ At t u v := by
  cases h with
  | @mk _ _ _ _ s _ _ _ hf hs hd =>
    by_cases he : s = t
    · subst s
      exact .inr (.mk hf hs hd)
    · exact .inl ⟨s, he, .mk hf hs hd⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem split_reach (h : (U).Reach u v) :
    (V).Reach u v ∨ ∃ x y, (V).Reach u x ∧ At t x y ∧ (U).Reach y v := by
  induction h with
  | refl => exact .inl Relation.ReflTransGen.refl
  | tail _ h ih =>
    rcases ih with ih | ⟨x, y, hx, hs, hy⟩
    · rcases h with hs | hm
      · rcases split_step (t := t) hs with hs | hs
        · exact .inl (ih.tail (.inl hs))
        · exact .inr ⟨_, _, ih, hs, Relation.ReflTransGen.refl⟩
      · exact .inl (ih.tail (.inr hm))
    · exact .inr ⟨x, y, hx, hs, hy.tail h⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem split_div (h : (U).Div u) :
    (V).Div u ∨ ∃ x y, (V).Reach u x ∧ At t x y ∧ y.2.2 = u.2.2 ∧ (U).Div y := by
  by_cases he : ∃ x y, (V).Reach u x ∧ At t x y ∧ y.2.2 = u.2.2 ∧ (U).Div y
  · exact .inr he
  left
  refine ⟨fun v => (V).Reach u v ∧ v.2.2 = u.2.2 ∧ (U).Div v, ⟨Relation.ReflTransGen.refl, rfl, h⟩, ?_⟩
  rintro v ⟨hr, hq, hd⟩
  rcases hd.unfold with hb | ⟨w, hs, hd'⟩
  · exact .inl hb
  · have hw : w.2.2 = u.2.2 := by cases hs; exact hq
    rcases split_step (t := t) hs with hs | hs
    · exact .inr ⟨w, hs, hr.tail (.inl hs), hw, hd'⟩
    · exact (he ⟨v, w, hr, hs, hw, hd'⟩).elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem split_inf (h : (U).Inf u) :
    (V).Inf u ∨ ∃ x y, (V).Reach u x ∧ At t x y ∧ (U).Inf y := by
  by_cases he : ∃ x y, (V).Reach u x ∧ At t x y ∧ (U).Inf y
  · exact .inr he
  left
  refine ⟨fun v => (V).Reach u v ∧ (U).Inf v, ⟨Relation.ReflTransGen.refl, h⟩, ?_⟩
  rintro v ⟨hr, hi⟩
  obtain ⟨v₁, v₂, h₁, hm, h₂⟩ := hi.unfold
  rcases split_reach (t := t) h₁ with h₁ | ⟨x, y, hx, hs, hy⟩
  · exact ⟨v₁, v₂, h₁, hm, (hr.trans h₁).tail (.inr ⟨true, hm⟩), h₂⟩
  · exact (he ⟨x, y, hr.trans hx, hs, Sys.Inf.of_reach (hy.tail (.inr ⟨true, hm⟩)) h₂⟩).elim

/-- Package the four actual observations to move one scheduled step at a time. -/
inductive Obs (S : ActSig) (E : Env 𝔸 W Fml X) where
  | ends : Cfg 𝔸 S W Fml X → E.Q → Obs S E
  | covers : E.Q → Obs S E
  | divAt : E.Q → Obs S E
  | infs

def Obs.seen (o : Obs S E) (L : Sys State) (u : State) : Prop :=
  match o with
  | .ends ξ q => ξ.pool.dom = ∅ ∧ ∃ D, L.Reach u (D, ξ, q)
  | .covers q => ∃ D ξ, L.Reach u (D, ξ, q)
  | .divAt q => ∃ D ξ, L.Reach u (D, ξ, q) ∧ L.Div (D, ξ, q)
  | .infs => L.Inf u

variable {o : Obs S E}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [MulAction (FinPerm 𝔸) E.Q] in
theorem Obs.pre {L : Sys State} (hr : L.Reach u v) (h : o.seen L v) : o.seen L u := by
  cases o with
  | ends => obtain ⟨he, _, hh⟩ := h; exact ⟨he, _, hr.trans hh⟩
  | covers => obtain ⟨_, _, hh⟩ := h; exact ⟨_, _, hr.trans hh⟩
  | divAt => obtain ⟨_, _, hh, hd⟩ := h; exact ⟨_, _, hr.trans hh, hd⟩
  | infs => exact Sys.Inf.of_reach hr h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem Obs.split (h : o.seen U u) :
    o.seen V u ∨ ∃ x y, (V).Reach u x ∧ At t x y ∧ o.seen U y := by
  cases o with
  | ends =>
    obtain ⟨he, _, hh⟩ := h
    rcases split_reach (t := t) hh with hr | ⟨x, y, hx, hs, hy⟩
    · exact .inl ⟨he, _, hr⟩
    · exact .inr ⟨x, y, hx, hs, he, _, hy⟩
  | covers =>
    obtain ⟨_, _, hh⟩ := h
    rcases split_reach (t := t) hh with hr | ⟨x, y, hx, hs, hy⟩
    · exact .inl ⟨_, _, hr⟩
    · exact .inr ⟨x, y, hx, hs, _, _, hy⟩
  | divAt =>
    obtain ⟨_, _, hh, hd⟩ := h
    rcases split_reach (t := t) hh with hr | ⟨x, y, hx, hs, hy⟩
    · rcases split_div (t := t) hd with hd | ⟨x, ⟨D, σ, q⟩, hx, hs, hq, hy⟩
      · exact .inl ⟨_, _, hr, hd⟩
      · simp only at hq
        subst q
        exact .inr ⟨_, _, hr.trans hx, hs, D, σ, Relation.ReflTransGen.refl, hy⟩
    · exact .inr ⟨x, y, hx, hs, _, _, hy, hd⟩
  | infs => exact split_inf h

end SSA.Pool.ThreadLaws
