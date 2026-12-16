module

public import Silmaril.SSA.BaseStructure.Standard.Thms

/-!
# Base weakening and observable names

New results on Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md` §6.1
and `notes/lab-assertions-theory.md` §1.3 (S2). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.Escape

open Ref Nom SSA.Std BaseStructure BaseStructure.Standard
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

abbrev Addr : sig.Ty := .base .loc

/-- An admitted result or heap contains a name made visible only by the new context. -/
def Collision (Q : Assn (model N) (A :: Addr :: Γ)) (σ : Subst Γ Δ) : Prop :=
  ∃ (δ : (model N).env Δ) (x : (model N).ty A) (w : Heap N) (a : N),
    w ∈ (freshExit Q).sat ((model N).substEnv σ δ, x) ∧
    a ∈ supp (x, w) ∧ a ∈ supp δ ∧ a ∉ supp ((model N).substEnv σ δ)

/-- No private name escapes in a result or heap allowed by the fresh exit. -/
def Hidden (Q : Assn (model N) (A :: Addr :: Γ)) : Prop :=
  ∀ (γ : (model N).env Γ) (x : (model N).ty A) (w : Heap N),
    w ∈ (freshExit Q).sat (γ, x) → supp (x, w) ⊆ supp (𝔸 := N) γ

/-- The pinned rule has three typing premises. This record names its data,
leaving the premises to be supplied separately. -/
structure Site (N : Type) [DecidableEq N] [Infinite N] where
  Γ : Ctx sig
  A : sig.Ty
  l : sig.LTy
  L : LTyR (model N) Γ l
  P : Assn (model N) Γ
  F : Assn (model N) Γ
  Q : Assn (model N) (A :: Addr :: Γ)
  c : RTm (model N) Γ (.arr A) .reg
  r : RTm (model N) (A :: Γ) l .reg
  ε₀ : Fx
  ε₁ : Fx
  ε₂ : Fx
  nb : ε₀.nb
  exactPre : HeapTypicality.Exact P
  uniquePost : NoChoice Q

namespace Site

variable (s : Site N)

/-- Standard per-context effects. -/
abbrev J (N : Type) [DecidableEq N] [Infinite N] := Judg (model N) (HeapTypicality.effects N)

noncomputable def produce : J N := .reg .tot (.arr s.A (freshExit s.Q) .one) s.c s.P s.ε₀
noncomputable def left : J N := .reg .part s.L (.slet (.lam s.r) s.c) (s.P.star s.F) s.ε₁
noncomputable def right : J N := .reg .part s.L (statement s.P s.Q s.r) (s.P.star s.F) s.ε₂
noncomputable def equation : J N :=
  .eqReg s.L (.slet (.lam s.r) s.c) (statement s.P s.Q s.r) (s.P.star s.F)

/-- Replacement at the target asks for freshness relative to that entire environment. -/
noncomputable def target (σ : Subst s.Γ Δ) (ε : Fx) : J N :=
  .reg .tot (.arr s.A (freshExit (s.Q.substS σ.lift.lift)) .one) (s.c.subst σ) (s.P.substS σ) ε

end Site

/-- All four base judgments under the original five action contracts and empty axiom table. -/
abbrev Proven {N : Type} [DecidableEq N] [Infinite N] := Der (specs N) (HeapTypicality.effects N)

/-- A restricted derivation allowing arbitrary code when the replacement hides its witness.
The existing certificates also allow the witness to escape. -/
inductive Covered : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : b ≠ .replace →
      Step (specs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Covered i) → Covered j
  | localExit (s : Site N) : Hidden s.Q → Covered s.produce → Covered s.left → Covered s.right →
      Covered s.equation
  | certified (s : Site N) : Producer s.Q s.c s.P → Covered s.left → Covered s.right → Covered s.equation

/-- Data forced by *any* failure of weakening. The three premises still
admit every substitution. Only the changed fresh exit asks for a new proof. -/
structure Obstruction (N : Type) [DecidableEq N] [Infinite N] where
  site : Site N
  added : sig.Ty
  produce : ∀ {Δ} (σ : Subst site.Γ Δ), Proven (subst (heapSubst N) site.produce σ)
  left : ∀ {Δ} (σ : Subst site.Γ Δ), Proven (subst (heapSubst N) site.left σ)
  right : ∀ {Δ} (σ : Subst site.Γ Δ), Proven (subst (heapSubst N) site.right σ)
  before : Proven site.equation
  after : ¬ Proven (wk added site.equation)
  collision : Collision site.Q (Subst.ofRen (Ren.wk (A := added)))
  noTarget : ∀ ε : Fx, ε.nb → ¬ Proven (site.target (Subst.ofRen (Ren.wk (A := added))) ε)
  noCertificate : ¬ Producer site.Q site.c site.P

end SSA.BasePreservation.Escape
