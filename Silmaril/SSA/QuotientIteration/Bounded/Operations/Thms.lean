module

public import Silmaril.SSA.QuotientIteration.Bounded.Operations.Defs
import Silmaril.Proofs.SSA.QuotientIteration.Bounded.Operations

/-! # Bounded operations compute by the original safe quotient operations -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Bounded

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s d : Finset 𝔸} {m : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    {a : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    {b : Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}

variable (H : Hypotheses M sem) {f : X → Comp M sem Y} {g : Y → Comp M sem Z}

open Classical in
noncomputable def bind (v : Comp M sem X) (k : X → Comp M sem Y) : Comp M sem Y :=
  if hk : Adm k then
    ⟨QuotientIteration.bind v.val v.eligible (arrow k hk), by exact Proofs.bind_mem H v hk⟩
  else bottom

open Classical in
noncomputable def dagger (k : X → Comp M sem (Y ⊕ X)) (x : X) : Comp M sem Y :=
  if hk : Adm k then
    ⟨(Arrow.dagger H (arrow k hk)).run x, by exact Proofs.dagger_mem H hk x⟩
  else bottom

theorem bind_val (v : Comp M sem X) (hf : Adm f) :
    (bind H v f).val = QuotientIteration.bind v.val v.eligible (arrow f hf) := by
  erw [bind, dite_eq_left hf]

theorem dagger_val {k : X → Comp M sem (Y ⊕ X)} (hk : Adm k) (x : X) :
    (dagger H k x).val = (Arrow.dagger H (arrow k hk)).run x := by
  erw [dagger, dite_eq_left hk]

theorem bind_eq {v : Comp M sem X} (hm : Safe M sem m) (eq : toPool M sem m = v.val)
    (hf : Represents f a) : (bind H v f).val = toPool M sem (FsTree.bind m a) :=
  (bind_val H v ⟨_, hf⟩).trans (QuotientIteration.bind_eq H v.eligible hm eq hf.lift)

theorem Represents.dagger {k : X → Comp M sem (Y ⊕ X)} {c} (hk : Represents k c) :
    Represents (dagger H k) (FsTree.dagger c) :=
  ⟨hk.1.imp fun _ h => h.dagger, fun x =>
    (((Lift.dagger H (f := arrow k ⟨_, hk⟩) hk.lift).2 x).2).trans (dagger_val H ⟨_, hk⟩ x).symm⟩

end Silmaril.SSA.QuotientIteration.Bounded
