module

public import Silmaril.SSA.ExecGhost.Code.Defs
import Silmaril.Proofs.SSA.ExecGhost.Code

/-! # Decision 45 and S12 for guarded SSA graphs with ghost binders -/

public section

namespace SSA.ExecGhost

open Nom

variable {𝔸 W Sorts F C G H X : Type} {S : ActSig.{0}} {El : Sorts → Type}
  [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W] {exec : S.Kind → Prop}

theorem observe_attributes :
    Exec exec {.observe} ∧ ¬ Real ({.observe} : Set (Generator S)) := by
  simp [Exec, Real]

theorem flip_attributes :
    Real ({.action (flip S).kind} : Set (Generator (withFlip S))) ∧
      ¬ Exec (runnable exec) {.action (flip S).kind} :=
  ⟨by simp [Real], fun h => h _ rfl⟩

theorem thread_attributes (k : ThrKind) :
    Exec exec {.thread k} ∧ Real ({.thread k} : Set (Generator S)) := by
  simp [Exec, Real]

theorem forget_attach (k : ThrKind) (v : k.Arg 𝔸) (m : Marks F k) :
    ThrKind.forgetArg 𝔸 F k (attach k v m) = v :=
  Proofs.forget_attach k v m

/-- Erasure holds at every logical environment. The bound on consecutive
observations is derived from the block. Recursion uses the pinned dagger. -/
theorem graph_erases {r : Graph 𝔸 S El W F C G X} (he : Exec exec r.effect) (c : C) (g : G) :
    Erases (kinds exec) (Tree.forget (r.den (c, g))) (r.bare c) :=
  Proofs.graph_erases he c g

/-- Dropping the observation generator is the exact effect of erasure.
In particular no specification action is removed. -/
theorem erase_effect (b : Block 𝔸 S El W F C G X H) :
    b.erase.effect = b.effect \ {.observe} :=
  Proofs.erase_effect b

theorem erase_attributes (b : Block 𝔸 S El W F C G X H) :
    Real b.erase.effect ∧ (Exec exec b.erase.effect ↔ Exec exec b.effect) :=
  Proofs.erase_attributes b

variable [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 (ghostSig 𝔸 S El W) W} {r : Graph 𝔸 S El W F C G X} {c : C} {g : G} {w : W}

/-- No explicit structural relation or ranking assumption is needed
for graphs. The source and target must fit the nominal scheduler. -/
theorem graph_runs (hM : M.Equivariant) (he : Exec exec r.effect)
    (ht : HasSupp (Tree.forget (r.den (c, g)))) (hu : HasSupp (r.bare c))
    (hv : Valid (kinds exec) M (St.init (Tree.forget (r.den (c, g)))) w) :
    SameRuns M (St.init (Tree.forget (r.den (c, g)))) (St.init (r.bare c)) w :=
  same_runs hM (link_init ht hu (graph_erases he c g)) hv

end SSA.ExecGhost
