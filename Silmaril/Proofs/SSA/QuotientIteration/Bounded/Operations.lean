module

public import Silmaril.SSA.QuotientIteration.Bounded.Operations.Defs

public section

namespace Silmaril.SSA.QuotientIteration.Bounded.Proofs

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

include H in
theorem bind_mem (v : Comp M sem X) (hf : Adm f) :
    ∃ d m, Returns M sem d m ∧ toPool M sem m = QuotientIteration.bind v.val v.eligible (arrow f hf) := by
  obtain ⟨s, n, hn, eq⟩ := v.property
  obtain ⟨k, hk⟩ := hf
  obtain ⟨d, hd⟩ := hk.1
  exact ⟨s ∪ d, FsTree.bind n k, (hn.mono Finset.subset_union_left).bind (hd.mono Finset.subset_union_right),
    (bind_eq H v.eligible hn.safe eq hk.lift).symm⟩

theorem dagger_mem {k : X → Comp M sem (Y ⊕ X)} (hk : Adm k) (x : X) :
    ∃ d m, Returns M sem d m ∧ toPool M sem m = (Arrow.dagger H (arrow k hk)).run x := by
  obtain ⟨a, ha⟩ := hk
  obtain ⟨s, hs⟩ := ha.1
  exact ⟨s ∪ supp x, FsTree.dagger a x, hs.dagger.returns x, ((Lift.dagger H ha.lift).2 x).2⟩

end Silmaril.SSA.QuotientIteration.Bounded.Proofs
