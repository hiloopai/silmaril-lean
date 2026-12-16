module

public import Silmaril.SSA.BasePreservation.Escape.Thms

/-!
# Live names in one-name replacement

New results on Neel Krishnaswami's *ssa-v2*, base S2 and the rule of §4.10.
See `NOTICES/KrishnaswamiSSA` and the public comparison `base-live-names.md`.
-/

@[expose] public section

namespace SSA.BasePreservation.Live

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} (s : Site N)

/-- There is a successful unframed outcome with no surviving bound name.
The run itself may generate and discard names. -/
def Unbound (γ : (model N).env s.Γ) (p : Heap N) : Prop :=
  ∃ x : (model N).ty s.A, ∃ q : Heap N, (model N).M.ExitsTo (s.c.den γ) p (Res.mk ∅ (x, q))

/-- At least one such outcome at each admissible input. -/
def ReturnsUnbound : Prop := ∀ γ p, p ∈ s.P.sat γ → Unbound s γ p

/-- The target context knows a new name at an admitted input where the
producer has no unbound outcome. -/
def Exposes (σ : Subst s.Γ Δ) : Prop :=
  ∃ (δ : (model N).env Δ) (p : Heap N) (a : N),
    let γ := (model N).substEnv σ δ
    p ∈ s.P.sat γ ∧ a ∈ supp δ ∧ a ∉ supp γ ∧ ¬ Unbound s γ p

/-- Per-replacement criterion for arbitrary proofs. `safe` uses the producer's
actual behavior. `certified` permits an escaping name via a syntactic certificate. -/
inductive Tracked : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : b ≠ .replace →
      Step (specs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Tracked i) → Tracked j
  | safe (s : Site N) : ReturnsUnbound s → Tracked s.produce → Tracked s.left → Tracked s.right →
      Tracked s.equation
  | certified (s : Site N) : Producer s.Q s.c s.P → Tracked s.left → Tracked s.right → Tracked s.equation

/-! ## A collision on a disabled input -/

namespace Test
noncomputable section

abbrev flag : sig.Ty := .sum .unit .unit
abbrev params : Ctx sig := [flag, Addr]

/-- Keep the address for a left flag. Return the new witness for a right flag. -/
def choose : Tm sig .pure (Addr :: params) Addr :=
  .case (.var (.s .z)) (.var (.s (.s (.s .z)))) (.var (.s .z))

variable (N)

def input : Assn (model N) params := (Assn.eqTop (.inl .unit)).and .emp
def post : Assn (model N) (Addr :: Addr :: params) := (Assn.eqTop choose).and .emp

def keep : RTm (model N) params (.arr Addr) .reg := .app .stoup (.var (.s .z))

/-- The producer inhales a location on the empty heap and ignores it. -/
def site : Site N where
  Γ := params
  A := Addr
  l := .arr Addr
  L := .arr Addr .top .one
  P := input N
  F := .emp
  Q := post N
  c := .inhale Addr .emp (keep N).wk
  r := .app .stoup (.var .z)
  ε₀ := .one
  ε₁ := .one
  ε₂ := .none
  nb := trivial
  exactPre := fun _ _ h _ k => h.2.trans k.2.symm
  uniquePost := ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm,
    fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩

end
end Test

end SSA.BasePreservation.Live
