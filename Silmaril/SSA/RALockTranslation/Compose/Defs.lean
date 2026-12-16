module

public import Silmaril.SSA.RALockTranslation.Section.Thms

/-! Sequencing, iteration and scheduled parallel composition for Neel Krishnaswami's
named RA locks. See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {R : Set (Y × Heap A)} {τ : A}

/-- The data of the pinned named-lock registry. -/
structure Registry (A L : Type) [DecidableEq A] [Infinite A] {Srt : Type}
    (El : Srt → Type) [∀ s, Nominal A (El s)] where
  inv : L → HInv A (Val A)
  key : L → A
  sort : L → Srt
  index : ∀ i, El (sort i)
  inj : Function.Injective fun i =>
    (⟨sort i, viewLock (inv i) (key i) (sort i) (index i)⟩ : Σ s, Fam A (El s) (WStore A (Val A)))

noncomputable abbrev Registry.family (g : Registry A L El) (i : L) :=
  viewLock (g.inv i) (g.key i) (g.sort i) (g.index i)

noncomputable abbrev Registry.locks [DecidableEq L] (g : Registry A L El) :=
  raLocks g.inv g.key g.sort g.index g.inj

noncomputable abbrev Registry.sched [DecidableEq L] (g : Registry A L El) :=
  raLockSched g.inv g.key g.sort g.index g.inj

/-- Every transfer is to a designated family. No bound on memory operands. -/
inductive Registered (g : Registry A L El) : (raLockSig A (Val A) El).Act → Prop
  | mem (a : (raSig A (Val A)).Act) : Registered g (baseAct A _ El a)
  | take (i : L) : Registered g ⟨.inr (g.sort i), g.family i⟩
  | give (i : L) : Registered g ⟨.inl (.inr (.exhale (g.sort i))), g.family i⟩

/-- A private block leaves the same view key live. -/
noncomputable def outside (El : Srt → Type) [∀ i, Nominal A (El i)]
    (c : Tree (heapSig A).R X) (τ : A) : Tree (raLockSig A (Val A) El).R (X × A) :=
  (body El τ c).bind fun x => Tree.ret (x, τ)

/-- Carry the returned key on both loop exits and back edges. -/
def route : (Y ⊕ X) × A → (Y × A) ⊕ (X × A)
  | (.inl y, a) => .inl (y, a)
  | (.inr x, a) => .inr (x, a)

/-- Iteration of a translated body. The loop state includes the changing key. -/
noncomputable def repeatBody (c : X × A → Tree (raLockSig A (Val A) El).R ((Y ⊕ X) × A))
    (x : X) (τ : A) : Tree (raLockSig A (Val A) El).R (Y × A) :=
  Tree.dagger (fun p => (c p).bind fun z => Tree.ret (route z)) (x, τ)

end SSA.RALockTranslation
