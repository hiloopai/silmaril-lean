module

public import Silmaril.SSA.RALockTranslation.Flow.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Flow

/-! Composition of named transfers on Neel Krishnaswami's heap and
RA thread machines. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L X Y : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [Nominal A X] [Nominal A Y]
  {g : Registry A L El} {τ : A} {r : Bool} {K H : Finset L}
  {out : X → Finset L} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (sourceSig A).R X} {d : Tree (raLockSig A (Val A) El).R X}
  {s t : Finset A}

/-- Only the reservation predicate needs nominal support. Lock
identifiers need no action of the name permutations. -/
theorem supports_carried (hr : FunSupports (↑s : Set A) (fun x => reserves g (out x)))
    (hq : Supports (↑t : Set A) Q) :
    Supports (↑(s ∪ insert τ t) : Set A) (carried g τ r Q out) :=
  Proofs.supports_carried hr hq

/-- Strengthening the heap precondition leaves the reservations fixed. -/
theorem carry_mono {R : Set (Heap A)} (h : P ⊆ R) :
    carry g τ r P K ⊆ carry g τ r R K :=
  Proofs.carry_mono h

/-- The source meets the pinned action discipline on every branch. -/
theorem plan_source (plan : Plan g τ r K out c d) :
    Acts (TAct One (heapMachine A)) c ∧ ∃ u : Finset A, Supports (↑u : Set A) c :=
  Proofs.plan_source plan

omit [Nominal A X] [Nominal A Y] in
/-- Loop exits and back edges carry their corresponding resources. -/
theorem carried_sum (Q : Set (X × Heap A)) (T : Set (Y × Heap A))
    (out : X → Finset L) (next : Y → Finset L) :
    carried g τ r (sumPost Q T) (Sum.elim out next) =
      sumPost (carried g τ r Q out) (carried g τ r T next) :=
  Proofs.carried_sum Q T out next

/-- Transfer one whole semantic triple. No intermediate assertions,
loop invariants or support of the heap precondition are required. -/
theorem plan_thread (plan : Plan g τ r K out c d)
    (hr : FunSupports (↑s : Set A) (fun x => reserves g (out x))) (hq : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple c P Q) :
    (raLockM A (Val A) El).Thread (Registered g) d (carry g τ r P K) (carried g τ r Q out) :=
  Proofs.plan_thread plan hr hq tr

/-- A pure branch can choose a successor from a reply. Its held
locks must agree with those offered by its predecessor. -/
theorem plan_map {next : Y → Finset L} (plan : Plan g τ r K out c d)
    (f : X → Y) (hf : FunSupports (↑s : Set A) f)
    (hm : FunSupports (↑t : Set A) (fun x => reserves g (out x)))
    (edge : ∀ x, next (f x) = out x) :
    Plan g τ r K next (c.bind fun x => Tree.ret (f x)) (d.bind fun x => Tree.ret (f x)) :=
  Proofs.plan_map plan f hf hm edge

/-- From two local heap triples to a triple on the pinned named RA
scheduler. Neither heap precondition needs finite support. -/
theorem plan_parallel {B u v : Finset A} {ρ : A} {retire : Bool}
    {next : Y → Finset L} {b : Tree (sourceSig A).R Y} {e : Tree (raLockSig A (Val A) El).R Y}
    {R : Set (Heap A)} {T : Set (Y × Heap A)}
    (hB : ∀ i, supp (g.family i) ⊆ B) (he : ∀ i, determinesReply (g.family i) (g.index i))
    (p₁ : Plan g τ r K out c d) (p₂ : Plan g ρ retire H next b e)
    (h₁ : FunSupports (↑s : Set A) (fun x => reserves g (out x)))
    (h₂ : FunSupports (↑u : Set A) (fun y => reserves g (next y)))
    (hq₁ : Supports (↑t : Set A) Q) (hq₂ : Supports (↑v : Set A) T)
    (tr₁ : (heapThreads A).Triple c P Q) (tr₂ : (heapThreads A).Triple b R T) :
    (lockMachine g.locks).Triple (g.sched.inter d e)
      (star (up L (star (carry g τ r P K) (carry g ρ retire R H))) (LockInv g.locks))
      (starPost (upPost L (parPost A (carried g τ r Q out) (carried g ρ retire T next))) (LockInv g.locks)) :=
  Proofs.plan_parallel hB he p₁ p₂ h₁ h₂ hq₁ hq₂ tr₁ tr₂

/-- Any fixed set of exit reservations meets the uniform support
premise. In particular no keys occur when the set is empty. -/
theorem fixed_reserves (g : Registry A L El) (H : Finset L) :
    FunSupports (↑(H.image g.key) : Set A) (fun _ : X => reserves g H) :=
  Proofs.fixed_reserves g H

/-- Action discipline and code support do not depend on the
postcondition or even on support of the final reservation map. -/
theorem plan_target (plan : Plan g τ r K out c d) :
    Acts (Registered g) d ∧ ∃ u : Finset A, Supports (↑u : Set A) d :=
  Proofs.plan_target plan

end SSA.RALockTranslation
