module

public import Silmaril.SSA.MixedSafety.Stage.Defs
public import Silmaril.SSA.MixedSafety.Laws.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable {𝔸 F L X I : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  [Nominal 𝔸 L] [Nominal 𝔸 X] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L} {app : F → Val 𝔸 → L}
  {Q : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L X} {Z : RPostS 𝔸 (Atomic.CMem 𝔸 F) L}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p g z : Atomic.APart 𝔸 F L}

variable {El} {σ : St 𝔸 (signature 𝔸 F El) X} {vs : Views 𝔸} {m m' : Mem 𝔸}
  {d : WData 𝔸 (signature 𝔸 F El) (Atomic.CMem 𝔸 F) L X}

/-- Initialize from one safe tree beside an arbitrary compatible frame,
with no previous protocol cells, handles or locks. -/
theorem initial [Nonempty L] {c : SSA.Tree (thrSigF 𝔸 L (signature 𝔸 F El)).R X}
    (hs : ASafeG El sem app Q Z D V c p) (hj : Join p g z)
    (ha : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty) (hl : z.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ∃ d, AGoodG El sem app Q Z g D (St.init (Tree.forget c)) (Views.init V) z.1.1 d z := by
  let qf : 𝔸 → L := fun _ => Classical.arbitrary L
  have hi : (stageWorld El sem app).Inv emp z.1 := Atomic.atInv_emp ha
  exact ⟨_, Good.init qf qf hs hi (join_comm (join_emp g)) hj hh hl hz⟩

end Silmaril.Proofs.SSA.MixedSafety
