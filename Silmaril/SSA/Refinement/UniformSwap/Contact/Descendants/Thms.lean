module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Descendants.Closure
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Descendants.Failure
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Descendants.Rank
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Descendants.Chain

/-!
# Single-round certificates and necessary tests for failure of uniformity

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Descendants

variable {v w : A × Part 𝔸 W Fml} {ctx : Trial M sem sd c v} {m : ℕ}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A pure check on return leaves. If this body is unchanged by
remapping its feedback with f, the returned input is fixed by f. -/
theorem Back.fixed (h : Back M sem sd c 1 v w) (f : A → A)
    (same : Tree.bind (c v.1) (Tree.rmap f) = c v.1) : f w.1 = w.1 :=
  Proofs.fixed h f same

/-- The recorded prefix itself is an execution from one thread. -/
theorem Trial.hit_back (h : ctx.hit τ m w) : Back M sem sd c m v w :=
  Proofs.hit_back h

/-- Even the original reservation lacks at least one input name
at this feedback, outside both the returned part and the image. -/
theorem Trial.hit_private (h : ctx.hit τ m w) : (privateNames ctx.names τ w.1 w.2).Nonempty :=
  Proofs.hit_private h

/-- Cofinal good batch lengths suffice, separately for each context. -/
theorem founded (h : ∀ a, After M sem sd c v a → ∀ (ctx : Trial M sem sd c a) n,
    ∃ m ≥ n, ∀ w, ctx.hit τ m w → Founded M sem sd c τ w) : Founded M sem sd c τ v :=
  Proofs.founded h

variable (H : RunSquare M sem J J' sd c c' τ)

include H in
/-- All batch returns follow ordinary edges. The contexts along this
path can change, but no permutation edges are needed. -/
theorem Back.path (h : Back M sem sd c m v w) (mem : v ∈ J) :
    w ∈ J ∧ Relation.ReflTransGen (Back M sem sd c 1) v w :=
  Proofs.back_path H h mem

include H in
theorem After.mem (h : After M sem sd c v w) (mem : v ∈ J) : w ∈ J :=
  Proofs.after_mem H h mem

universe r

variable {α : Type r} [Preorder α] {f : A × Part 𝔸 W Fml → α}
  {s : A × Part 𝔸 W Fml → Finset 𝔸} (rank : Rank M sem sd c τ J f s)

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
include rank in
theorem Rank.restrict {K : Set (A × Part 𝔸 W Fml)} (sub : K ⊆ J) : Rank M sem sd c τ K f s :=
  ⟨fun _ h => rank.private_mem _ (sub h), fun _ h => rank.bound _ (sub h),
    fun _ h => rank.rename _ (sub h), fun _ h => rank.step _ (sub h)⟩

include H rank in
/-- A contact spends rank regardless of the batch length. -/
theorem Rank.drops (mem : v ∈ J) (h : ctx.hit τ m w) : w ∈ J ∧ f w < f v :=
  Proofs.drops H rank mem h

include H rank in
/-- A well-founded rank at name introductions suffices. Ordinary
rounds may repeat without bound. -/
theorem Rank.founded [WellFoundedLT α] (mem : v ∈ J) : Founded M sem sd c τ v :=
  Proofs.ranked H rank mem

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}

include H in
/-- A separating swap and a blocked marked suffix occur at the *same*
return. The atoms singled out by the two tests may differ. -/
theorem step (bound : sd ∪ supp v.1 ⊆ D) (mem : v ∈ J)
    (st : Start E D T t v.2 o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c v.1) v.2 o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c v.1) v.2 o) q)
    (no : ¬ Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ v.1)) v.2 o) q) :
    ∃ a, After M sem sd c v a ∧ ∃ (ctx : Trial M sem sd c a) (n : ℕ),
      ∀ m ≥ n, ∃ w ∈ J, ctx.hit τ m w ∧ Separated M sem c τ ctx.names w :=
  Proofs.step H bound mem st fit yes no

variable {P : Finset 𝔸 → A × Part 𝔸 W Fml → Prop} (B : A × Part 𝔸 W Fml → Prop)
  (bad : B v)
  (more : ∀ x, B x → ∃ a, After M sem sd c x a ∧ ∃ (ctx : Trial M sem sd c a) (n : ℕ),
    ∀ m ≥ n, ∃ w, ctx.hit τ m w ∧ P ctx.names w ∧ B w)

include bad more in
/-- A repeatable separating test contradicts the induction criterion. -/
theorem not_founded : ¬ Founded M sem sd c τ v :=
  Proofs.not_founded B bad more

include bad more in
/-- Choose one return per stage, keeping all larger batch witnesses. -/
theorem chain : ∃ x a m ctx, Chain M sem sd c τ P v x a m ctx ∧ ∀ i, B (x i) :=
  Proofs.chain B bad more

end Descendants
end SSA.Pool.UniformSwap.Contact
