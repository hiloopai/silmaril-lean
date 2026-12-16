module

public import Silmaril.SSA.HeapTypicality.Defs
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms

/-! # Heap blocks for Neel Krishnaswami's C2, *ssa-v2*, notes/lab-assertions.md §6.4 -/

@[expose] public section

namespace SSA.HeapTypicality

open Nom Ref SSA.Std

variable (N : Type) [DecidableEq N] [Infinite N]

/-- Sequential part of the standard effect table. The sequential algebra
requires all three predicates to be false on the parallel generator. -/
noncomputable def effects : EffAlg (model N) where
  E _ := Fx
  one := Fx.one
  seq := Fx.both
  join := Fx.both
  star := id
  act f _ := actFx f
  inhale := Fx.none
  exhale := Fx.detNb
  observe := Fx.one
  new := Fx.detNb
  par := Fx.none
  wk := id
  le _ := Fx.le
  pred π ε := ε.has π
  pred_seq _ _ _ := Fx.has_both.mp
  pred_join _ _ _ := Fx.has_both.mp
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ h := h.has
  ro_act f v := (eff N).ro_act f v
  det_act f v := (eff N).det_act f v
  not_inhale π := Fx.not_has_none π
  not_ro_exhale := id
  not_ro_new := id
  not_par π := Fx.not_has_none π

variable {N} {Γ : Ctx sig} {A : sig.Ty}

/-- Strict exactness is per environment. The precondition need not be inhabited everywhere. -/
def Exact (P : Assn (model N) Γ) : Prop := ∀ γ, (P.sat γ).Subsingleton

/-- A single ghost from the pinned signature makes the owned heap unique. -/
def Named (P : Assn (model N) Γ) : Prop :=
  ∃ (B : sig.Ty) (Q : Assn (model N) (B :: Γ)), Exact Q ∧ Q.ex = P

/-- Each allocation binds at most one name on a path. -/
def cost : SEOp → ℕ
  | .alloc => 1
  | _ => 0

/-- Real single-exit control trees. The first index bounds nesting depth,
the second bounds allocations along any branch. Arguments are arbitrary
pure terms, including references to earlier results. -/
inductive Block (A : sig.Ty) : {Γ : Ctx sig} → ℕ → ℕ → RTm (model N) Γ (.arr A) .reg → Prop
  | jump {Γ d n} (v : Tm sig .pure Γ A) : Block A d n (.app .stoup v)
  | abort {Γ d n} (v : Tm sig .pure Γ .zero) : Block A d n (.abort v)
  | let_ {Γ d n B r} (v : Tm sig .pure Γ B) :
      Block A d n r → Block A (d + 1) n (.let_ v r)
  | letpair {Γ d n B C r} (v : Tm sig .pure Γ (.prod B C)) :
      Block A d n r → Block A (d + 1) n (.letpair v r)
  | case {Γ d n B C r s} (v : Tm sig .pure Γ (.sum B C)) :
      Block A d n r → Block A d n s → Block A (d + 1) n (.case v r s)
  | op {Γ d n} (f : SEOp) {r} (v : Tm sig .pure Γ (sig.esrc f)) :
      f ≠ .ch → Block A d n r → Block A (d + 1) (cost f + n) (.op f v r)

/-- Check safety on the owned heap alone and posts on unframed runs
with at most `n` generated names, chosen away from the environment. -/
def LocalPost (n : ℕ) (r : RTm (model N) Γ (.arr A) .reg) (P : Assn (model N) Γ)
    (U : Assn (model N) (A :: Γ)) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (r.den γ) w ∧
    ∀ B a u, (model N).M.Exits (r.den γ) w B a u → Disjoint B (supp γ) →
      B.card ≤ n → u ∈ U.sat (γ, a)

/-- Count only private names that actually occur in the result or final heap.
Names still stored as dangling pointers count, even if their cell was freed. -/
def OneLive (n : ℕ) (r : RTm (model N) Γ (.arr A) .reg) (P : Assn (model N) Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∀ B a u, (model N).M.Exits (r.den γ) w B a u →
    Disjoint B (supp γ) → B.card ≤ n → (B ∩ supp (a, u)).card ≤ 1

/-- The graph of the unframed exit outcomes in the one-name representation.
The final conjunct retains exactly the requested exit assertion. -/
def Graph (r : RTm (model N) Γ (.arr A) .reg) (P : Assn (model N) Γ)
    (U : Assn (model N) (A :: Γ)) (γ : (model N).env Γ) (y : N)
    (a : (model N).ty A) (u : Heap N) : Prop :=
  (∃ w ∈ P.sat γ, (model N).M.ExitsTo (r.den γ) w (Res.mk {y} (a, u))) ∧ u ∈ U.sat (γ, a)

end SSA.HeapTypicality
