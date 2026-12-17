module

public import Silmaril.SSA.RoundSides.Run.Thms
import Silmaril.Proofs.SSA.RoundSides.Exclusion

/-! Key exclusions in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {t : A} {p : Part A W F} {c : Tree (thrSigF A F S).R X} {x : X}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

/-- Selected threads carry no outside key, even in their separate run-token slot. -/
theorem selected_keys (h : Separated sem D₀ m sym σ g) (ht : t ∈ m.ids)
    (e : σ.pool.val t = some (c, p)) :
    Disjoint (keys p ∪ keys (σ.tokPart t)) m.outside :=
  Proofs.selected_keys h ht e

/-- In symmetric mode other threads carry no inside key. -/
theorem other_keys (h : Separated sem D₀ m true σ g) (ht : t ∉ m.ids)
    (e : σ.pool.val t = some (c, p)) :
    Disjoint (keys p ∪ keys (σ.tokPart t)) m.inside :=
  Proofs.other_keys h ht e

/-- In symmetric mode any result, including its run token, carries no inside key. -/
theorem result_keys (h : Separated sem D₀ m true σ g) (e : σ.out.val t = some (x, p)) :
    Disjoint (keys p ∪ keys (σ.tokPart t)) m.inside :=
  Proofs.result_keys h e

/-- In symmetric mode the observer holds no inside key. -/
theorem observer_keys (h : Separated sem D₀ m true σ g) : Disjoint (keys g) m.inside :=
  Finset.disjoint_left.mpr (fun a ha => h.observer a ha rfl)

variable {Q : F} {a : A}
omit [NomSepAlg A W]

/-- Applies both to stopped thread payloads and free lock payloads. -/
theorem Entry.no_outside (h : Entry D₀ m sym a Q p) (ha : a ∉ m.outside) :
    Disjoint (keys p) m.outside :=
  Finset.disjoint_left.mpr (h.stored true ha)

/-- Symmetric exclusion for an entry that was not made by the selected side. -/
theorem Entry.no_inside (h : Entry D₀ m true a Q p) (ha : a ∉ m.inside) :
    Disjoint (keys p) m.inside :=
  Finset.disjoint_left.mpr (fun b hb => h.stored false (fun _ => ha) b hb rfl)

end SSA.Pool.RoundSides
