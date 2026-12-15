module

public import Silmaril.SSA.Krishnaswami.Ghost.Fam.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Step.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The steps of the ghost operations (lab-assertions-theory.md 3.1)

* `inhaleSet`, `exhaleSet`, `observeSet`, `newSet`: the outcomes of the four ghost steps from a
  state, as theory 3.1 defines them.
* `ghostSig 𝔸 S₀ El W`: the actions of `S₀` and the ghost operations.  An `inhale`, `exhale` or
  `observe` at the sort `s` has a family `Fam 𝔸 (El s) W` as its argument and returns an element
  of `El s`; `new` returns a name.
* `Machine.withGhost`: a machine for `S₀` extended by the ghost steps.  An `exhale` or `observe`
  with no outcome is a fault.
* `withGhost_equivariant`: the extended machine is equivariant if the given one is.
* `withGhost_noInvent`: (I8) for the extended machine.  Uses (W1), for `exhale`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- `⟦inhale(𝓟)⟧ w` -/
def inhaleSet (𝓟 : Fam 𝔸 A W) (w : W) : Set (Res 𝔸 (A × W)) :=
  {o | ∃ a p wp, p ∈ 𝓟.sat a ∧ SepAlg.Join w p wp ∧
    Disjoint (supp (𝔸 := 𝔸) (a, p) \ supp 𝓟) (supp w) ∧
    o = Res.mk (supp (𝔸 := 𝔸) (a, p) \ supp 𝓟) (a, wp)}

/-- `⟦exhale(𝓟)⟧ w`, before the fault is added -/
def exhaleSet (𝓟 : Fam 𝔸 A W) (w : W) : Set (Res 𝔸 (A × W)) :=
  {o | ∃ a w' p, SepAlg.Join w' p w ∧ p ∈ 𝓟.sat a ∧
    o = Res.mk (supp (𝔸 := 𝔸) a \ (supp 𝓟 ∪ supp w)) (a, w')}

/-- `⟦observe(𝓟)⟧ w`, before the fault is added -/
def observeSet (𝓟 : Fam 𝔸 A W) (w : W) : Set (Res 𝔸 (A × W)) :=
  {o | ∃ a w' p, SepAlg.Join w' p w ∧ p ∈ 𝓟.sat a ∧
    o = Res.mk (supp (𝔸 := 𝔸) a \ (supp 𝓟 ∪ supp w)) (a, w)}

/-- `⟦new⟧ w` -/
def newSet (w : W) : Set (Res 𝔸 (𝔸 × W)) :=
  {o | ∃ l : 𝔸, l ∉ supp (𝔸 := 𝔸) w ∧ o = Res.mk {l} (l, w)}

/-- A set of outcomes as a step: the empty set is a fault. -/
noncomputable def orFault {β : Type*} (O : Set β) : Option (Set β) :=
  open Classical in if O = ∅ then none else some O

end Sets

/-- The ghost operations.  `Srt` is a type of names of sorts. -/
inductive GKind (Srt : Type u) : Type u
  | inhale (s : Srt)
  | exhale (s : Srt)
  | observe (s : Srt)
  | new

section Sig

variable (𝔸 : Type u) [DecidableEq 𝔸] [Infinite 𝔸] (S₀ : ActSig.{u}) {Srt : Type u}
  (El : Srt → Type u) (W : Type u) [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)]

/-- The argument of a ghost operation. -/
def GKind.Arg : GKind Srt → Type u
  | .inhale s => Fam 𝔸 (El s) W
  | .exhale s => Fam 𝔸 (El s) W
  | .observe s => Fam 𝔸 (El s) W
  | .new => PUnit

/-- The result of a ghost operation. -/
def GKind.Ret : GKind Srt → Type u
  | .inhale s => El s
  | .exhale s => El s
  | .observe s => El s
  | .new => 𝔸

instance GKind.instArg (k : GKind Srt) : Nominal 𝔸 (GKind.Arg 𝔸 El W k) :=
  match k with
  | .inhale s => inferInstanceAs (Nominal 𝔸 (Fam 𝔸 (El s) W))
  | .exhale s => inferInstanceAs (Nominal 𝔸 (Fam 𝔸 (El s) W))
  | .observe s => inferInstanceAs (Nominal 𝔸 (Fam 𝔸 (El s) W))
  | .new => Nominal.discrete 𝔸 PUnit

instance GKind.instRet (k : GKind Srt) : Nominal 𝔸 (GKind.Ret 𝔸 El k) :=
  match k with
  | .inhale s => inferInstanceAs (Nominal 𝔸 (El s))
  | .exhale s => inferInstanceAs (Nominal 𝔸 (El s))
  | .observe s => inferInstanceAs (Nominal 𝔸 (El s))
  | .new => inferInstanceAs (Nominal 𝔸 𝔸)

/-- The actions of `S₀`, and the ghost operations. -/
def ghostSig : ActSig.{u} where
  Kind := S₀.Kind ⊕ GKind Srt
  Arg := Sum.elim S₀.Arg (GKind.Arg 𝔸 El W)
  Ret := Sum.elim S₀.Ret (GKind.Ret 𝔸 El)

instance ghostSig.instArg (k : (ghostSig 𝔸 S₀ El W).Kind) :
    Nominal 𝔸 ((ghostSig 𝔸 S₀ El W).Arg k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S₀.Arg k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (GKind.Arg 𝔸 El W k))

instance ghostSig.instRet (k : (ghostSig 𝔸 S₀ El W).Kind) :
    Nominal 𝔸 ((ghostSig 𝔸 S₀ El W).Ret k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S₀.Ret k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (GKind.Ret 𝔸 El k))

variable {𝔸 S₀ W}

/-- The step of each kind of action of `ghostSig`. -/
noncomputable def Machine.gstep (M₀ : Machine 𝔸 S₀ W) :
    (k : (ghostSig 𝔸 S₀ El W).Kind) → (ghostSig 𝔸 S₀ El W).Arg k → W →
      Option (Set (Res 𝔸 ((ghostSig 𝔸 S₀ El W).Ret k × W)))
  | .inl k, v, w => M₀.step ⟨k, v⟩ w
  | .inr (.inhale _), 𝓟, w => some (inhaleSet (A := El _) 𝓟 w)
  | .inr (.exhale _), 𝓟, w => orFault (exhaleSet (A := El _) 𝓟 w)
  | .inr (.observe _), 𝓟, w => orFault (observeSet (A := El _) 𝓟 w)
  | .inr .new, _, w => some (newSet w)

/-- A machine for `S₀`, extended by the ghost steps. -/
noncomputable def Machine.withGhost (M₀ : Machine 𝔸 S₀ W) : Machine 𝔸 (ghostSig 𝔸 S₀ El W) W where
  step a w := M₀.gstep El a.kind a.arg w

end Sig

end SSA
