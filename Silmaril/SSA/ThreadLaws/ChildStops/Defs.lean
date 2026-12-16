module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms

/-! Neel Krishnaswami, *SSA v2*, `lean/SSA/Thread/ChildStops.lean` at
`d313f96b7fd926454ca15d676f23000fc438d9ce`. Adapted to the pinned types.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

section Gen

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- The tree `c` has no leaf `ret`. -/
def NoRet (c : Tree R X) : Prop := ∀ (p : Path R) (x : X), Sum.inl x ∉ c.val p

/-- No leaf `ret` of `c` is below an edge in `B`. -/
def Stops (B : (Σ a, R a) → Prop) (c : Tree R X) : Prop :=
  ∀ (p : Path R) (x : X), Sum.inl x ∈ c.val p → ∀ e ∈ p, ¬ B e

end Gen

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X Y : Type u}

/-- The edge of a path that goes from a `fork` to its child. -/
def IsChild (e : Σ a, (thrSigF 𝔸 Fml S).R a) : Prop :=
  e.1.kind = Sum.inr ThrKind.fork ∧ HEq e.2 (Sum.inr PUnit.unit : 𝔸 ⊕ PUnit.{u + 1})

/-- **No leaf `ret` of `c` is below the child of a `fork`.** -/
def ChildStops (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop := Stops IsChild c

end Tree

end SSA
