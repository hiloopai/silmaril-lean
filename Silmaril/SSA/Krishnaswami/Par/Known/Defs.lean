module

public import Silmaril.SSA.Krishnaswami.Par.Take.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.Exclusive

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Known.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Known names: a `take` that invents no name (lab-assertions-par.md 8.8)

The `take` of par 8.7 gives a heap with any names, and none of them is bound.  So the machine
with `take` does not satisfy (I8), and agreement of outcomes is not a congruence there
([theory 3.5]).  Here the state has one more component: the finite set `K` of the names that
are known.  A `take` gives a heap whose names are known, or are names of the assertion, or are
new; the new ones are bound, and all become known.  A `give` makes known the names of the
heap that it gives.

* `Kn 𝔸`, `knownAlg`: the component, and the algebra of states with it.  It is a part that
  cannot be shared.
* `keepSet`, `takeKSet`, `giveKSet`: the steps.  `knownSig`, `Machine.withKnown`: the machine.
* `withKnown_equivariant`, `withKnown_noInvent`: the machine is equivariant and satisfies (I8),
  if the machine it extends does.  So the theory of runs holds of it as it stands:
  `agree_bind_known` is [theory 3.7] there.
* `triple_takeK`, `triple_giveK`, `Triple.withKnown`: the rules of `take` and `give`, and a triple of
  an action of the machine.
* `takeKSet_take`, `giveKSet_exhale`: a step of `take` here is a step of the `take` of par 8.7,
  and a step of `give` is a step of `exhale`.
* `knownAlg_W1`, `knownAlg_W2`: (W1) and (W2) for the states.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

/-- The names that are known: `some K`.  `none` is the component of a part that has none. -/
inductive Kn (𝔸 : Type u) : Type u
  | none : Kn 𝔸
  | some (K : Finset 𝔸) : Kn 𝔸

section Kn

variable {𝔸 : Type u}

instance Kn.instSMul : SMul (FinPerm 𝔸) (Kn 𝔸) where
  smul π k :=
    match k with
    | .none => .none
    | .some K => .some (K.map π.toEmbedding)

@[simp] theorem Kn.smul_none (π : FinPerm 𝔸) : π • (Kn.none : Kn 𝔸) = Kn.none := rfl

@[simp] theorem Kn.smul_some (π : FinPerm 𝔸) (K : Finset 𝔸) :
    π • Kn.some K = Kn.some (K.map π.toEmbedding) := rfl

instance Kn.instMulAction : MulAction (FinPerm 𝔸) (Kn 𝔸) where
  one_smul k := by
    cases k with
    | none => rfl
    | some K => exact congrArg Kn.some (FinPerm.map_eq_of_fixes fun _ _ => rfl)
  mul_smul π σ k := by
    cases k with
    | none => rfl
    | some K => exact congrArg Kn.some (Finset.map_map σ.toEmbedding π.toEmbedding K).symm

/-- A set of names is supported by itself. -/
theorem Kn.supports_some (K : Finset 𝔸) : Supports (↑K : Set 𝔸) (Kn.some K) :=
  fun _ h => congrArg Kn.some (FinPerm.map_eq_of_fixes fun a ha => h a (Finset.mem_coe.2 ha))

instance Kn.instNominal : Nominal 𝔸 (Kn 𝔸) where
  exists_supports k := by
    cases k with
    | none => exact ⟨∅, fun _ _ => rfl⟩
    | some K => exact ⟨K, Kn.supports_some K⟩

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {W : Type u} [NomSepAlg 𝔸 W]

/-- A state and the names that are known.  They are a part that cannot be shared. -/
instance knownAlg : NomSepAlg 𝔸 (W × Kn 𝔸) where
  toNominal := inferInstance
  Join x y z := Join x.1 y.1 z.1 ∧
    ((x.2 = (Kn.none : Kn 𝔸) ∧ z.2 = y.2) ∨ (y.2 = (Kn.none : Kn 𝔸) ∧ z.2 = x.2))
  emp := (emp, (Kn.none : Kn 𝔸))
  join_comm := fun ⟨h, hf⟩ => ⟨join_comm h, hf.symm⟩
  join_assoc := by exact Proofs.Exclusive.assoc (Kn.none : Kn 𝔸)
  join_emp := fun x => ⟨join_emp x.1, Or.inr ⟨rfl, rfl⟩⟩
  join_func := by exact Proofs.Exclusive.func (Kn.none : Kn 𝔸)
  join_cancel := by exact Proofs.Exclusive.cancel (Kn.none : Kn 𝔸)
  join_smul π := by exact Proofs.Exclusive.equivariant (Kn.none : Kn 𝔸) π rfl

end Kn

/-! ## The steps -/

section Sets

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type u} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- The outcomes of an action of the machine, with the known names as they were.  The names
that an outcome binds avoid them. -/
def keepSet (O : Set (Res 𝔸 (A × W))) (k : Kn 𝔸) : Set (Res 𝔸 (A × (W × Kn 𝔸))) :=
  {o | ∃ B b w', Res.mk B (b, w') ∈ O ∧ Disjoint B (supp k) ∧ o = Res.mk B (b, (w', k))}

/-- `⟦take(𝓟)⟧ (w, K)`: a heap of the family that fits.  Its names that are not known, and
are not names of the family, are new: they avoid the state, and are bound.  All its names are
known after. -/
def takeKSet (𝓟 : Fam 𝔸 A W) (w : W) (K : Finset 𝔸) : Set (Res 𝔸 (A × (W × Kn 𝔸))) :=
  {o | ∃ a p wp, p ∈ 𝓟.sat a ∧ Join w p wp ∧
    Disjoint (supp (𝔸 := 𝔸) (a, p) \ (K ∪ supp 𝓟)) (supp w) ∧
    o = Res.mk (supp (𝔸 := 𝔸) (a, p) \ (K ∪ supp 𝓟)) (a, (wp, Kn.some (K ∪ supp (a, p))))}

/-- `⟦give(𝓟)⟧ (w, K)`, before the fault is added: a heap of the family is taken off the state,
and its names are known after. -/
def giveKSet (𝓟 : Fam 𝔸 A W) (w : W) (K : Finset 𝔸) : Set (Res 𝔸 (A × (W × Kn 𝔸))) :=
  {o | ∃ a w' p, Join w' p w ∧ p ∈ 𝓟.sat a ∧
    o = Res.mk (supp (𝔸 := 𝔸) a \ (supp 𝓟 ∪ supp w ∪ K)) (a, (w', Kn.some (K ∪ supp p)))}

end Sets

/-! ## The machine -/

/-- The two operations on the known names.  `Srt` is a type of names of sorts. -/
inductive KKind (Srt : Type u) : Type u
  | take (s : Srt)
  | give (s : Srt)

section Sig

variable (𝔸 : Type u) [DecidableEq 𝔸] [Infinite 𝔸] (S : ActSig.{u}) {Srt : Type u}
  (El : Srt → Type u) (W : Type u) [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- The argument of `take` and of `give`: a family. -/
def KKind.Arg : KKind Srt → Type u
  | .take s => Fam 𝔸 (El s) W
  | .give s => Fam 𝔸 (El s) W

/-- The result of `take` and of `give`: the index of the heap. -/
def KKind.Ret : KKind Srt → Type u
  | .take s => El s
  | .give s => El s

instance KKind.instArg (k : KKind Srt) : Nominal 𝔸 (KKind.Arg 𝔸 El W k) :=
  match k with
  | .take s => inferInstanceAs (Nominal 𝔸 (Fam 𝔸 (El s) W))
  | .give s => inferInstanceAs (Nominal 𝔸 (Fam 𝔸 (El s) W))

instance KKind.instRet (k : KKind Srt) : Nominal 𝔸 (KKind.Ret El k) :=
  match k with
  | .take s => inferInstanceAs (Nominal 𝔸 (El s))
  | .give s => inferInstanceAs (Nominal 𝔸 (El s))

/-- The actions of `S`, and `take` and `give` at each sort. -/
def knownSig : ActSig.{u} where
  Kind := S.Kind ⊕ KKind Srt
  Arg := Sum.elim S.Arg (KKind.Arg 𝔸 El W)
  Ret := Sum.elim S.Ret (KKind.Ret El)

instance knownSig.instArg (k : (knownSig 𝔸 S El W).Kind) :
    Nominal 𝔸 ((knownSig 𝔸 S El W).Arg k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Arg k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (KKind.Arg 𝔸 El W k))

instance knownSig.instRet (k : (knownSig 𝔸 S El W).Kind) :
    Nominal 𝔸 ((knownSig 𝔸 S El W).Ret k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Ret k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (KKind.Ret El k))

variable {𝔸 S W}

/-- `take` and `give` from a state, by its known names: a fault if it has none. -/
noncomputable def knStep {A : Type u} [Nominal 𝔸 A]
    (F : Finset 𝔸 → Option (Set (Res 𝔸 (A × (W × Kn 𝔸))))) :
    Kn 𝔸 → Option (Set (Res 𝔸 (A × (W × Kn 𝔸))))
  | .none => none
  | .some K => F K

/-- The step of each kind of action of `knownSig`. -/
noncomputable def Machine.kstep (M : Machine 𝔸 S W) :
    (k : (knownSig 𝔸 S El W).Kind) → (knownSig 𝔸 S El W).Arg k → W × Kn 𝔸 →
      Option (Set (Res 𝔸 ((knownSig 𝔸 S El W).Ret k × (W × Kn 𝔸))))
  | .inl k, v, x => (M.step ⟨k, v⟩ x.1).map fun O => keepSet (A := S.Ret k) O x.2
  | .inr (.take s), 𝓟, x =>
      knStep (A := El s) (fun K => some (takeKSet (A := El s) 𝓟 x.1 K)) x.2
  | .inr (.give s), 𝓟, x =>
      knStep (A := El s) (fun K => orFault (giveKSet (A := El s) 𝓟 x.1 K)) x.2

/-- A machine extended by the known names, with `take` and `give`. -/
noncomputable def Machine.withKnown (M : Machine 𝔸 S W) :
    Machine 𝔸 (knownSig 𝔸 S El W) (W × Kn 𝔸) where
  step a x := M.kstep El a.kind a.arg x

end Sig

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

/-! ## Rules -/

section Rules

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The parts that have a heap of `F` and the known names. -/
def kn (F : Set W) : Set (W × Kn 𝔸) := {x | x.1 ∈ F ∧ ∃ K, x.2 = Kn.some K}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A postcondition, for parts that have the known names. -/
def knPost {X : Type u} (Q : Set (X × W)) : Set (X × (W × Kn 𝔸)) :=
  {q | (q.1, q.2.1) ∈ Q ∧ ∃ K, q.2.2 = Kn.some K}

end Rules

end Machine

end SSA
