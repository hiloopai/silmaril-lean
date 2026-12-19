module

public import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! # Handler chains indexed by their internal argument sorts

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

@[expose] public noncomputable section

namespace SSA.HandlerChains
open Ref SSA.Std
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A B : sig.Ty} {l : sig.LTy}
local notation "I" => model N

/-- Soundness conditions for action contracts and additional region equations. -/
structure SoundContracts (S : Specs I) : Prop where
  actions : ∀ f, (S.sp f).Valid (S.fresh f)
  equations : ∀ {Δ k} (L : LTyR I Δ k) (r s : RTm I Δ k .reg) P, S.ax L r s P → EqReg L r s P

/-- The original rules with the standard heap effects and the given specification table. -/
abbrev D (S : Specs I) := Der S (HeapTypicality.effects N)

/-- The partial typings presupposed by §4.1. Both are inferred from the
equation alone in the standard empty-table instance. -/
structure Block (S : Specs I) (L : LTyR I Γ l) (r s : RTm I Γ l .reg) (P : Assn I Γ) : Prop where
  first : D S (.reg .part L r P Fx.none)
  last : D S (.reg .part L s P Fx.none)
  eqn : D S (.eqReg L r s P)

/-- An arrow with no effect guarantees. -/
abbrev port (P : Assn I (A :: Γ)) := LTyR.arr A P Fx.none

/-- A nonempty sequence of regions. The list indexes the sorts passed at
the internal jumps. Each handler starts in the *original* data context. -/
def Chain (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (l : sig.LTy) :
    sig.Ty → List sig.Ty → Type
  | a, [] => RTm (model N) (a :: Γ) l .reg
  | a, b :: bs => RTm (model N) (a :: Γ) (.arr b) .reg × Chain N Γ l b bs

/-- Interpret the stages as ordinary lambdas and stoup lets. -/
def label : {A : sig.Ty} → {bs : List sig.Ty} → Chain N Γ l A bs → RTm I Γ l (.lab (.arr A))
  | _, [], p => .lam p
  | _, _ :: _, p => .slet (label p.2) (.lam p.1)

/-- Each edge may use a different interface and an independently cut
comparison of the remaining handlers. Even the number of edges may
differ between the two proofs. -/
def Walk (S : Specs I) (L : LTyR I Γ l) :
    {A : sig.Ty} → {bs : List sig.Ty} → Assn I (A :: Γ) → Chain N Γ l A bs → Chain N Γ l A bs → Prop
  | _, [], P, p, q => Block S L.wk p q P
  | _, B :: _, P, p, q => Relation.TransGen
      (fun x y => ∃ R : Assn I (B :: Γ), Block S (port R).wk x.1 y.1 P ∧ Walk S L R x.2 y.2) p q

/-- Intersection of every equivariant postcondition satisfied by the
sender in every caller frame, with no entry or exit effect promises. -/
def least (r : RTm I (A :: Γ) (.arr B) .reg) (P : Assn I (A :: Γ)) : Assn I (B :: Γ) where
  sat δ := {w | ∀ R : Assn I (B :: Γ), TypReg (port R).wk r P → w ∈ R.sat δ}
  smul_mem π δ w h R ht := R.smul_mem π δ w (h R ht)

end SSA.HandlerChains
