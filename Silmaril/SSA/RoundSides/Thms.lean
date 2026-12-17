module

public import Silmaril.SSA.RoundSides.Exclusion.Thms
public import Silmaril.SSA.RoundSides.Standard.Thms
public import Silmaril.SSA.RoundSides.Transfer.Thms
public import Silmaril.SSA.RoundSides.Validity.Thms

/-! Independent proofs of Neel Krishnaswami's T0 and of (X-one) with a
condition on receipt of a fresh run token. See the [guide](../../../docs/ssa/ssa-v2/comparisons/round-sides.md)
and [authorship notice](../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

section Generic
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X} [MulAction (FinPerm A) E.Q]
  {D₀ : Finset A} {m : Sides A} {s t : State S E} {es : List (Event A W F X × State S E)}

/-- (T0, X-sym) Extend both exclusions along the given native run.
The only path restriction is that no selected thread puts a result in the outbox. -/
theorem symmetric (hW : NomSepAlg.W1 A W) (named : TokNamed sem)
    (h : Invariant sem E D₀ true m s) (path : Path M sem E s es t) (guard : Admissible sem true m s es) :
    Extends m (track m es) ∧ Invariant sem E D₀ true (track m es) t := by
  obtain ⟨ext, inv⟩ := along hW (named_of_tokens named) (by simp) ⟨h, by simp⟩ path guard
  exact ⟨ext, inv.toInvariant⟩

/-- (X-one) For equivariant interpretations (F⁺) suffices across guarded
receipts. Use `valid_round` to discharge the guard for a valid singleton. -/
theorem one_way (hW : NomSepAlg.W1 A W) (fixed : FixedKeys sem)
    (equiv : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : Maintained sem E D₀ false m s) (path : Path M sem E s es t) (guard : Admissible sem false m s es) :
    Extends m (track m es) ∧ Maintained sem E D₀ false (track m es) t :=
  along hW (named_of_fixed fixed equiv) (fun _ => fixed) h path guard

end Generic

section Standard
open Designated.SC.Std

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S (Heap A)}
  {E : Env A (Heap A) (Std.Fml A) X} [MulAction (FinPerm A) E.Q]
  {D₀ D : Finset A} {T : Tbl A (Heap A) (Std.Fml A)} {a : A} {q : E.Q}
  {c : Tree (thrSigF A (Std.Fml A) S).R X} {p : Part A (Heap A) (Std.Fml A)} {o : Option (Std.Fml A)}
  {Post : Finset A → Set (X × Part A (Heap A) (Std.Fml A))}
  {Sp : Finset A → Set (Part A (Heap A) (Std.Fml A))}

/-- Every fitting run of a valid standard round satisfies the one-way
exclusion, even after the observer takes the original result and its token. -/
theorem standard_round (valid : ValidRuns M (thr A).sem Post Sp D₀ c p)
    (sub : D₀ ⊆ D) (st : Start E D T a p o q) (stop : StopOk (thr A).sem Sp o)
    (fit : Fits (thr A).sem (Cfg.one T a c p o) (E.part q))
    {es t} (path : Path M (thr A).sem E (D, Cfg.one T a c p o, q) es t) :
    Maintained (thr A).sem E D false (track (Sides.start {a}) es) t :=
  valid_round Heap.w1 (named_of_tokens (Std.tokNamed A)) (standard_fixedKeys A) valid sub st stop fit path

end Standard

end SSA.Pool.RoundSides

namespace SSA.SC.Pool.RoundSides
export _root_.SSA.Pool.RoundSides (keys NamedKeys FixedKeys Sides State Event Tick Path Extends Invariant Maintained
  advance track track_append Guard Admissible SafeReceipt Retained PostSafe initial init tr_iff reach_iff step move advance_ok
  along symmetric one_way valid_round standard_round standard_fixedKeys tokens_equal named_of_fixed named_of_tokens
  old_results selected_keys other_keys observer_keys result_keys)
end SSA.SC.Pool.RoundSides
