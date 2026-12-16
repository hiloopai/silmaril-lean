module

public import Silmaril.SSA.SpawnLaws.Inhale.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Inhale.Finite
import Silmaril.Proofs.SSA.SpawnLaws.Inhale.Tests

/-! # Heap-test interference in Neel Krishnaswami’s parallel calculus -/

public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {c : Tree S.R X} {d : Tree S.R Y}

/-- Well-founded branches without bottom exclude divergence of the pool. -/
theorem returning_pool (t : Returning c) (t' : Returning d) (D : Finset 𝔸) (w : W) :
    ¬ M.PDiv D c d w :=
  Proofs.returning_pool t t' D w

/-- The scheduler cannot add divergence to such a pool. -/
theorem returning_inter (s : M.Sched) (e : M.Equivariant) (i : M.NoInvent)
    {D : Finset 𝔸} {w : W} (g : Known D c d w) (t : Returning c) (t' : Returning d) :
    ¬ M.Diverges (s.inter c d) w :=
  Proofs.returning_inter s e i g t t'

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws
namespace Inhale

open _root_.SSA Nom Machine SepAlg Heap GhostHeap InhalePar

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {l m : 𝔸} {u : Heap 𝔸}

/-- The joint test and the transfer cannot fault in any reachable configuration. -/
theorem no_fault_joint (hl : l ∉ u.dom) (D : Finset 𝔸) :
    ¬ PoolFault (HM 𝔸) false D (c1' l m) (c2 l m) (u.set l (.num 0)) :=
  Proofs.no_fault_joint hl D

/-- There is no infinite schedule or bottom thread. -/
theorem no_div_joint (l m : 𝔸) (w : Heap 𝔸) (D : Finset 𝔸) :
    ¬ (HM 𝔸).PDiv D (c1' l m) (c2 l m) w :=
  Proofs.no_div_joint l m w D

/-- The joint test beside the transfer blocks with exactly the empty outcome set. -/
theorem joint_out (hlm : l ≠ m) (hl : l ∉ u.dom) :
    (HM 𝔸).out ((sched 𝔸).inter (c1' l m) (c2 l m)) (u.set l (.num 0)) = some ∅ :=
  Proofs.joint_out hlm hl

/-- Separate tests admit a successful transfer without fault or divergence. -/
theorem separate_out (hlm : l ≠ m) (hl : l ∉ u.dom) (hm : m ∉ u.dom) :
    ∃ O, (HM 𝔸).out ((sched 𝔸).inter (c1 l m) (c2 l m)) (u.set l (.num 0)) = some O ∧
      some (Res.mk ∅ (((), ()), u.set m (.num 0))) ∈ O ∧ none ∉ O :=
  Proofs.separate_out hlm hl hm

/-- Agreement on every fixed heap is lost when the frame changes between the two tests. -/
theorem inter_out_ne (hlm : l ≠ m) (hl : l ∉ u.dom) (hm : m ∉ u.dom) :
    (HM 𝔸).out ((sched 𝔸).inter (c1 l m) (c2 l m)) (u.set l (.num 0)) ≠
      (HM 𝔸).out ((sched 𝔸).inter (c1' l m) (c2 l m)) (u.set l (.num 0)) := by
  obtain ⟨O, eq, mem, _⟩ := separate_out hlm hl hm
  rw [eq, joint_out hlm hl]
  exact fun e => by rw [Option.some.inj e] at mem; exact mem

end Inhale

end Silmaril.SSA.SpawnLaws
