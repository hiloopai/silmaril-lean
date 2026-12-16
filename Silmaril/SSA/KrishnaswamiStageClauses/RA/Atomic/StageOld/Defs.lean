module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Assn.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOld.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

open _root_.SSA.Std (SEOpD16)

/-! ## The standard specifications, read in RA -/

section Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}

variable (Fam Fml) in
/-- A set of heaps, read in RA: the parts with no cell and no token whose memory has its erasure
in the set, at a view that is current for the memory. -/
def stdA (S : Set (Heap 𝔸)) : VAssn 𝔸 Fam Fml :=
  fun V => {p | ∃ m : Mem 𝔸, p = ((m, emp), emp) ∧ erase m ∈ S ∧ Cur V m}

end Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

/-! ## The specifications over the states of the stage -/

variable (𝔸 Fam) in
/-- **The specification of an action of step 1, in the stage**: that of the standard model, about
the heap, with no cell. -/
def oldSpec (k : SEOpD16) : Ref.Spec (interp 𝔸 Fam) (.inl k : sig.EOp) where
  G := ((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).G
  pre a g := {w : StW 𝔸 Fam | w.1 ∈ ((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).pre a g ∧ w.2 = emp}
  post a g x := {w : StW 𝔸 Fam | w.1 ∈ ((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).post a g x ∧ w.2 = emp}
  pre_smul π a g w hw := by
    refine ⟨((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).pre_smul π a g w.1 hw.1, ?_⟩
    show π • w.2 = emp
    rw [hw.2]
    exact NomSepAlg.smul_emp π
  post_smul π a g x w hw := by
    refine ⟨((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).post_smul π a g x w.1 hw.1, ?_⟩
    show π • w.2 = emp
    rw [hw.2]
    exact NomSepAlg.smul_emp π

end RAV.Atomic

end SSA.Designated
