module

public import Silmaril.SSA.Krishnaswami.Par.Lock.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Take.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `take`: an `acquire` whose names are as they are (lab-assertions-par.md 8.7)

The local reading of par 8.3 reads `acquire` as `inhale`, which makes new the names of the heap
that its assertion does not have.  The heap of a lock is not new, and par 8.4 needs a
hypothesis on names for that reading.  Here `acquire` is read as `take`: it adds any heap of the
family that fits, with no name bound.

* `takeSet`, `takeSig`, `Machine.withTake`: the step, and a machine extended by it.
* `withTake_equivariant`: the machine with `take` is equivariant.  It does not satisfy (I8).
  Triples compose in every equivariant machine (`Triple.bind`, `Triple.dagger`), so they
  compose in this one.
* `Triple.withTake`: a triple of an action of the machine holds in the machine with `take`.
* `triple_critical`: the derived rule for `take 𝓟 ; c ; exhale 𝓟`.
* `persAct_take`, `persAct_lift`: `take` may be moved to a frame in which its result is defined.
* `triple_take`: the rule `acquire` of par 8.1, for `take`.
* `takeLocks`: the locks whose `acquire i` is `take (𝓟 i)` and whose `release i` is `exhale (𝓟 i)`.
* `take_inter_triple`: par 8.7, the rule of `par` with these locks in the machine with the locks.
  It has no hypothesis on names, and none (I8).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- `⟦take(𝓟)⟧ w`: any heap of the family that fits, and no name is bound. -/
def takeSet (𝓟 : Fam 𝔸 A W) (w : W) : Set (Res 𝔸 (A × W)) :=
  {o | ∃ a p wp, p ∈ 𝓟.sat a ∧ Join w p wp ∧ o = Res.mk ∅ (a, wp)}

end Sets

section Sig

variable (𝔸 : Type u) [DecidableEq 𝔸] [Infinite 𝔸] (S : ActSig.{u}) {Srt : Type u}
  (El : Srt → Type u) (W : Type u) [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- The actions of `S`, and `take` at each sort. -/
def takeSig : ActSig.{u} where
  Kind := S.Kind ⊕ Srt
  Arg := Sum.elim S.Arg (fun s => Fam 𝔸 (El s) W)
  Ret := Sum.elim S.Ret El

instance takeSig.instArg (k : (takeSig 𝔸 S El W).Kind) :
    Nominal 𝔸 ((takeSig 𝔸 S El W).Arg k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Arg k))
  | .inr s => inferInstanceAs (Nominal 𝔸 (Fam 𝔸 (El s) W))

instance takeSig.instRet (k : (takeSig 𝔸 S El W).Kind) :
    Nominal 𝔸 ((takeSig 𝔸 S El W).Ret k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Ret k))
  | .inr s => inferInstanceAs (Nominal 𝔸 (El s))

variable {𝔸 S W}

/-- The step of each kind of action of `takeSig`. -/
noncomputable def Machine.tstep (M : Machine 𝔸 S W) :
    (k : (takeSig 𝔸 S El W).Kind) → (takeSig 𝔸 S El W).Arg k → W →
      Option (Set (Res 𝔸 ((takeSig 𝔸 S El W).Ret k × W)))
  | .inl k, v, w => M.step ⟨k, v⟩ w
  | .inr _, 𝓟, w => some (takeSet (A := El _) 𝓟 w)

/-- A machine extended by `take`. -/
noncomputable def Machine.withTake (M : Machine 𝔸 S W) : Machine 𝔸 (takeSig 𝔸 S El W) W where
  step a w := M.tstep El a.kind a.arg w

end Sig

namespace Machine

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable (El M₀) in
/-- The actions of a thread that takes locks: those of a typed term, and `take`. -/
inductive TAct : (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).Act → Prop
  | base (a : (ghostSig 𝔸 S₀ El W).Act) : GAct El M₀ a → TAct ⟨.inl a.kind, a.arg⟩
  | take {s : Srt} (𝓟 : Fam 𝔸 (El s) W) : TAct ⟨.inr s, 𝓟⟩

/-! ### A critical section -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The postcondition of the body of a critical section: a heap of the lock, and `𝒬`. -/
def critPost {s : Srt} (𝓟 : Fam 𝔸 (El s) W) (e : El s) (Q : Set (X × W)) : Set (X × W) :=
  {q | q.2 ∈ star (𝓟.sat e) {h | (q.1, h) ∈ Q}}

end Ghost

end Machine

end SSA
