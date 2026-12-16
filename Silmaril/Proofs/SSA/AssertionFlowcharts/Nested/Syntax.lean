module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

theorem realize_pure (t : LTm S Γ l p) (h : Partial.Pure t) : Pure (realize I t) := by
  induction t <;> simp_all only [realize, Pure, Partial.Pure, AssertionCompleteness.fragment,
    true_and, false_and, and_self]

/-- Count formers rather than values, so renaming leaves the induction measure unchanged. -/
@[expose] def depth {Γ : Ctx S} {l : S.LTy} {p : S.CTy} : RTm I Γ l p → Nat
  | .fst t | .snd t | .lam t | .app t _ | .let_ _ t | .letpair _ t => depth t + 1
  | .pair t u | .fix t u | .slet t u | .case _ t u => depth t + depth u + 1
  | _ => 0

theorem depth_ren (t : RTm I Γ l p) (ρ : Ren Γ Δ) : depth (t.ren ρ) = depth t := by
  induction t generalizing Δ <;> simp only [RTm.ren, depth, *]

theorem pure_ren {t : RTm I Γ l p} (h : Pure t) (ρ : Ren Γ Δ) : Pure (t.ren ρ) := by
  induction t generalizing Δ <;> simp_all only [RTm.ren, Pure, and_self]

theorem pure_wk {t : RTm I Γ l p} (h : Pure t) : Pure (t.wk (A := A)) := pure_ren h _

theorem pure_sub {t : RTm I Γ k p} {s : RTm I Γ l (.lab k)} (h : Pure t) (hs : Pure s) :
    Pure (t.ssubst s) := by
  induction t with
  | letpair _ _ ih => exact ih h (pure_wk (pure_wk hs))
  | _ => simp_all only [RTm.ssubst, Pure, pure_wk, and_self]

private theorem leaf_bind {Act X Y} {R : Act → Type} {t : Tree R X} {f : X → Tree R Y}
    (h : Leaf t) (hf : ∀ x, Leaf (f x)) : Leaf (t.bind f) := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact .inl (Tree.bot_bind ..)
  · rw [Tree.ret_bind]; exact hf x

theorem leaf_loop {Act X Y} {R : Act → Type} {f : X → Tree R (Y ⊕ X)}
    (h : ∀ x, Leaf (f x)) (x : X) : Leaf (Tree.dagger f x) := by
  by_cases b : Tree.dagger f x = ⊥
  · exact .inl b
  obtain ⟨z, _, stop, eq⟩ := Tree.dagger_ne_bot b
  rw [eq, Tree.dagger_fix]
  rcases h z with he | ⟨y | x', he⟩
  · rw [he, Tree.bot_bind]; exact .inl rfl
  · rw [he, Tree.ret_bind]; exact .inr ⟨y, rfl⟩
  · exact (stop _ he).elim

@[expose] def Leaves (I : Model N S W) (l : S.LTy) : (p : S.CTy) → Sem I l p → Prop
  | .lab _, t => ∀ x, Leaf (t x)
  | .reg, t => Leaf t

theorem leaves {t : RTm I Γ l p} (h : Pure t) (γ : I.env Γ) : Leaves I l p (t.den γ) := by
  induction t with
  | stoup => exact fun x => .inr ⟨x, rfl⟩
  | top => exact fun x => x.elim
  | fst _ ih => exact fun x => ih h γ (.inl x)
  | snd _ ih => exact fun x => ih h γ (.inr x)
  | pair _ _ ht hu =>
    rintro (x | y)
    · exact ht h.1 γ x
    · exact hu h.2 γ y
  | lam _ ih => exact fun x => ih h (γ, x)
  | fix _ _ hs ht => exact fun x => leaf_bind (leaf_loop (ht h.2 γ) x) (hs h.1 γ)
  | app _ v ih => exact ih h γ (I.val v γ)
  | let_ v _ ih => exact ih h (γ, I.val v γ)
  | letpair v _ ih => exact ih h ((γ, (I.val v γ).1), (I.val v γ).2)
  | case v _ _ hr hs =>
    simp only [RTm.den]
    cases I.val v γ with
    | inl a => exact hr h.1 (γ, a)
    | inr b => exact hs h.2 (γ, b)
  | abort v => exact (I.val v γ).elim
  | @slet _ _ _ c _ _ ht hu =>
    cases c with
    | lab _ => exact fun x => leaf_bind (hu h.2 γ x) (ht h.1 γ)
    | reg => exact leaf_bind (hu h.2 γ) (ht h.1 γ)
  | op | inhale | exhale | observe | new | par => exact False.elim h

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
