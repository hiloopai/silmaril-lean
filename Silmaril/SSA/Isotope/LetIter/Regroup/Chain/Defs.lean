module

public import Silmaril.SSA.Isotope.LetIter.Regroup.Defs

/-! # Bounded chains of visible phases

A `Chain` lists the phases of one loop step. Each phase is a one-variable
term that reads only its input. The phase can exit to `B` (`inl`) or continue
(`inr`). Each continuation is the input of the next phase, and the last
phase continues to the loop state. `Chain.WT Γ B A R c` types the chain. Its
first phase reads `A` and its last continues to `R`. The intermediate types
are the explicit `M`s stored in `cons`, so they form an explicit family of
intermediate states.

- `batch c v`: the batched step. All phases run in order inside one
  iteration.
- `Chain.split c v`: the phase-split step. Each iteration runs one phase.
  For `c = p₀ → M₁ → … → M_k → S`, its state is
  `Chain.splitState S c = (((S + M₁) + M₂) + …) + M_k`. Each summand
  identifies the next phase. `Chain.entry c a` enters it at phase 0. Every
  phase reads only its own summand, so dispatch is pure `case`.

`splitWith r c` is the split step with an extra passive dispatcher
`r : C ⊢ B + (C + A)` that already handles `C`. The split step is built by
adding one phase to the passive part at a time. `inlLast c` post-composes
the last continuation with `inl`, which is needed when a new summand is
added.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Regroup

open Silmaril (coprod)

variable {τ ν Φ : Type}

section Templates

variable (r p q : Tm ν Φ 1)

/-- On `C + A`: `r` at `C`, the two phases `p` then `q` at `A`. -/
def bodyP {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m :=
  .case v (pl (.bv 0) r) (.case (pl (.bv 0) p) (.inl (.bv 0)) (pl (.bv 0) q))
/-- `r` in the split loop: continue into `C + A`. -/
def Rk {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v r) (.inl (.bv 0)) (.inr (.inl (.bv 0)))
/-- `p` in the split loop: continue to `M`. -/
def Pk {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v p) (.inl (.bv 0)) (.inr (.inr (.bv 0)))
/-- `q` in the split loop: continue into `C + A`. -/
def Qk {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v q) (.inl (.bv 0)) (.inr (.inl (.bv 0)))
/-- The split body on `(C + A) + M`. -/
def splitP {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m :=
  .case v (.case (.bv 0) (Rk r (.bv 0)) (Pk p (.bv 0))) (Qk q (.bv 0))

end Templates

/-- A nonempty chain of one-variable phases with explicit intermediate types. -/
inductive Chain (τ ν Φ : Type) where
  /-- The last phase; it continues to the loop state. -/
  | last (q : Tm ν Φ 1)
  /-- A phase `p` continuing to the intermediate type `M`, then the rest. -/
  | cons (p : Tm ν Φ 1) (M : τ) (c : Chain τ ν Φ)

namespace Chain

/-- The number of intermediate states: phases minus one. -/
def depth : Chain τ ν Φ → Nat
  | .last _ => 0
  | .cons _ _ c => c.depth + 1

/-- Post-compose the last continuation with `inl`. -/
def inlLast : Chain τ ν Φ → Chain τ ν Φ
  | .last q => .last (Qk q (.bv 0))
  | .cons p M c => .cons p M c.inlLast

/-- The batched step: all phases in order within one iteration. -/
def batch : Chain τ ν Φ → {m : Nat} → Tm ν Φ m → Tm ν Φ m
  | .last q, _, v => pl v q
  | .cons p _ c, _, v => .case (pl v p) (.inl (.bv 0)) (c.batch (.bv 0))

/-- `n` left injections. -/
def injl {m : Nat} : Nat → Tm ν Φ m → Tm ν Φ m
  | 0, v => v
  | n + 1, v => injl n (.inl v)

/-- Typing: from input `A`, each phase exits to `B` or continues to the next
intermediate type; the last phase continues to `R`. -/
inductive WT [TypeFormers τ] [DecidableEq ν] [HasTy Φ τ] (Γ : Isotope.Ctx ν τ) (B : τ) :
    τ → τ → Chain τ ν Φ → Prop where
  | last {A R : τ} {q : Tm ν Φ 1} :
      HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc A) q (coprod B R) → WT Γ B A R (.last q)
  | cons {A M R : τ} {p : Tm ν Φ 1} {c : Chain τ ν Φ} :
      HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc A) p (coprod B M) → WT Γ B M R c →
        WT Γ B A R (.cons p M c)

theorem depth_inlLast (c : Chain τ ν Φ) : c.inlLast.depth = c.depth := by
  induction c with
  | last => rfl
  | cons _ _ _ ih => simp [inlLast, depth, ih]

/-- The split step with a passive dispatcher `r` for the summand `C` of the
current state `C + A`: the first phase of `c` reads `A`, and each phase gets
its own summand. -/
def splitWith : Tm ν Φ 1 → Chain τ ν Φ → {m : Nat} → Tm ν Φ m → Tm ν Φ m
  | r, .last q, _, v => .case v (pl (.bv 0) r) (pl (.bv 0) q)
  | r, .cons p _ c, _, v => splitWith (.case (.bv 0) (Rk r (.bv 0)) (Pk p (.bv 0))) c.inlLast v
termination_by _ c => c.depth
decreasing_by simp [depth, depth_inlLast]

/-- **The phase-split step** of a chain. -/
def split : Chain τ ν Φ → {m : Nat} → Tm ν Φ m → Tm ν Φ m
  | .last q, _, v => pl v q
  | .cons p _ c, _, v => splitWith (Pk p (.bv 0)) c.inlLast v

/-- The phase state with a passive part `X`: `((X + M₁) + …) + M_k`. -/
def state [TypeFormers τ] : τ → Chain τ ν Φ → τ
  | X, .last _ => X
  | X, .cons _ M c => state (coprod X M) c

/-- **The phase state** of the split loop of a chain on `S`. -/
def splitState [TypeFormers τ] (S : τ) : Chain τ ν Φ → τ
  | .last _ => S
  | .cons _ M c => state (coprod S M) c

/-- The split loop's entry at phase 0. -/
def entry {m : Nat} : Chain τ ν Φ → Tm ν Φ m → Tm ν Φ m
  | .last _, a => a
  | .cons _ _ c, a => injl c.depth (.inl a)

end Chain

end Silmaril.Isotope.LetIter.LocallyNameless.Regroup
