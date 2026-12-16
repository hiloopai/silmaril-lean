module

public import Silmaril.SSA.LocalOutcomes.Thms
public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
import Silmaril.Proofs.SSA.LocalOutcomes.Examples

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Heap GhostHeap InhalePar
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- No additional locality axiom is needed for Krishnaswami's standard model. -/
theorem standard_i9 {sg : Ref.Specs (Std.model 𝔸)}
    (hv : ∀ f, (sg.sp f).Valid (sg.fresh f)) : I9 sg :=
  Proofs.standard_i9 hv

/-- Two heap allocations commute even if the continuation uses both
fresh addresses. Results stay in their original slots. -/
theorem alloc_alloc (v v' : Val 𝔸) {Z : Type} [Nominal 𝔸 Z]
    (r : 𝔸 → 𝔸 → Tree (heapSig 𝔸).R Z) {s : Finset 𝔸}
    (hr : FunSupports (↑s : Set 𝔸) (fun p : 𝔸 × 𝔸 => r p.1 p.2)) :
    let alloc := fun a => Tree.op (ActSig.Act.mk (S := heapSig 𝔸) HKind.alloc a)
    (heapMachine 𝔸).Agree ((alloc v).bind fun x => (alloc v').bind fun y => r x y)
      ((alloc v').bind fun y => (alloc v).bind fun x => r x y) Set.univ :=
  Proofs.alloc_alloc v v' r hr

/-- Theory §6.4. Havoc can recreate a cell already held by the
frame. Even the universal compatibility clause fails. -/
theorem havoc_not_framed {k l : 𝔸} (hne : k ≠ l) :
    ¬ Framed (HM 𝔸) (havocT k l) (single k (Val.num 0)) :=
  Proofs.havoc_not_framed hne

/-- Theory §6.5. Both orders run. Freeing the frame cell first
enables a second, genuinely distinct nominal outcome. -/
theorem havoc_free {k l : 𝔸} (hne : k ≠ l) :
    let a := Res.mk (∅ : Finset 𝔸) ((), single k (Val.num 0))
    let b := Res.mk (∅ : Finset 𝔸) ((), hTwo k l)
    a ≠ b ∧
      (HM 𝔸).out ((havocT k l).bind fun _ => freeT l) (hStart k l) = some {some a} ∧
      (HM 𝔸).out ((freeT l).bind fun _ => havocT k l) (hStart k l) = some {some a, some b} :=
  Proofs.havoc_free hne

/-- Blocking and divergence do not commute, even with two local
prefixes. An invalid exhale instead faults. -/
theorem block_diverge (w : Heap 𝔸) :
    let b : Tree (GS 𝔸).R Unit := Tree.node (GhostHeap.inhA botFam) fun _ => Tree.ret ()
    let d : Tree (GS 𝔸).R Unit := ⊥
    Local (HM 𝔸) b Set.univ ∧ Local (HM 𝔸) d Set.univ ∧
      (HM 𝔸).out (b.bind fun _ => d) w = some ∅ ∧
      (HM 𝔸).out (d.bind fun _ => b) w = some {none} ∧
      (HM 𝔸).out (Tree.op faultA) w = none :=
  Proofs.block_diverge w

/-- A local nondeterministic computation may both exit and diverge.
Here the port's Boolean choice branches to a return and to bottom. -/
theorem choice_may_diverge (w : Heap 𝔸) :
    let a : (heapSig 𝔸).Act := ⟨HKind.ch, Tick.tick⟩
    let c := (Tree.op a).bind fun b : Bool => if b then Tree.ret () else ⊥
    Framed (heapMachine 𝔸) c w ∧ ∃ O, (heapMachine 𝔸).out c w = some O ∧
      none ∈ O ∧ some (Res.mk ∅ ((), w)) ∈ O :=
  Proofs.choice_may_diverge w

end SSA.LocalOutcomes
