module

public import Silmaril.SSA.QuotientIteration.Thms

/-!
# Open-pool computations with a bound on names in return values

These are new Silmaril restrictions of **Neel Krishnaswami**'s *SSA v2*
pool tests. See the [source notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Bounded

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Once the finite set `d` is given, this tree is safe and its
return value is supported by `d`. Intermediate resources, names
learned during execution and the length of a run have no bound. -/
def Returns (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F))
    (d : Finset 𝔸) (m : FsTree 𝔸 (thrSigF 𝔸 F S) X) : Prop :=
  ∀ (D : Finset 𝔸) (p : Part 𝔸 W F), d ⊆ D →
    M.SafeD sem (fun _ => {v | Supports (↑d : Set 𝔸) v.1}) (fun _ => ∅) D m.val p

/-- A single finite set supports the family and supplies all names
that can appear in results besides the input's own names. -/
def Bound (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F))
    (s : Finset 𝔸) (a : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y) : Prop :=
  FunSupports (↑s : Set 𝔸) (fun x => (a x).val) ∧
    ∀ (d : Finset 𝔸) (x : X), s ⊆ d → Supports (↑d : Set 𝔸) x → Returns M sem d (a x)

/-- A subtype of the original all-parts quotient. Only one bounded
representative is required. Equality still compares all four observations. -/
def Comp (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F)) (X : Type u) [Nominal 𝔸 X] :=
  {q : PoolClass M sem X // ∃ d m, Returns M sem d m ∧ toPool M sem m = q}

/-- The same lift works on every input. -/
def Represents (f : X → Comp M sem Y) (a : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y) : Prop :=
  (∃ s, Bound M sem s a) ∧ ∀ x, toPool M sem (a x) = (f x).val

def Adm (f : X → Comp M sem Y) : Prop := ∃ a, Represents f a

end Silmaril.SSA.QuotientIteration.Bounded
