module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.RunCong.Holed.Thms
import Silmaril.Proofs.SSA.RARunContexts.Grammar

/-! Relating Neel Krishnaswami's unrestricted bind to Silmaril's growing intermediate posts. -/

public section

namespace SSA.RARunContexts

open Nom SepAlg Pool RunCong.Holed
open scoped ProdAlg
universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {X : Type u} [Nominal A X] {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q Q' : Finset A → Set (X × Part A W F)} {Sp Sp' : Finset A → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}

/-- Reuse the independent program at any growing upper bound on its exits.
No growth of the hole posts or of the principal stop post is needed. -/
theorem toAuthor (prog : HoledRuns M sem ty Φ Q Sp D p) (hq : Q ≤ Q') (grow : Monotone Q') :
    V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q' Sp D p :=
  Proofs.toAuthor prog hq grow

/-- At growing hole posts each author program admits the greatest growing
subpost of its exits. The stop post may be weakened to any growing upper bound. -/
theorem stable (w1 : NomSepAlg.W1 A W) (holes : ∀ k γ, Monotone (ty.post k γ))
    (prog : V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q Sp D p) (hs : Sp ≤ Sp') (grow : Monotone Sp') :
    HoledRuns M sem ty Φ (stablePost Q) Sp' D p :=
  Proofs.stable w1 holes prog hs grow

/-- Keep the exact return and stop posts. Only the stop and hole posts
need to grow in this direction. -/
theorem toIndependent (w1 : NomSepAlg.W1 A W) (holes : ∀ k γ, Monotone (ty.post k γ))
    (prog : V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q Sp D p) (grow : Monotone Sp) :
    HoledRuns M sem ty Φ Q Sp D p :=
  .conseq (stable w1 holes prog le_rfl grow)
    (fun K _ h => h K (Finset.Subset.refl K)) (fun _ => subset_rfl)

/-- The two typing judgments coincide at growing hole and program posts.
The intermediate posts used by the author's derivation are unrestricted. -/
theorem grammar_iff (w1 : NomSepAlg.W1 A W) (holes : ∀ k γ, Monotone (ty.post k γ))
    (hq : Monotone Q) (hs : Monotone Sp) :
    V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q Sp D p ↔ HoledRuns M sem ty Φ Q Sp D p :=
  ⟨fun a => toIndependent w1 holes a hs, fun b => toAuthor b le_rfl hq⟩

end SSA.RARunContexts
