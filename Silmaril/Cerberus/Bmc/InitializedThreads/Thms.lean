module

public import Silmaril.Cerberus.Bmc.InitializedThreads.Defs
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Proofs.Cerberus.Bmc.InitializedThreads.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedThreads

open Core Preexec PreexecCat CoreVariadic

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e}
  {env : InitializedPointers.Snapshot} {t : InitializedPointers.TargetInt}

/-- Every ordinary index has an actual layout-table entry. The allocator's
fallback is unreachable, including at inactive vertices. -/
theorem tag_lookup (p : InitializedCandidate.Profile σ param input keys e) (i : Vertex p.body.metadata.preexec) :
    ∃ raw, ((bodyPlan p).layout 0 1).tags.lookup (actionId p.body.metadata.preexec i) = some raw ∧
      ordinaryTag p i = raw + 1 :=
  Proofs.Cerberus.Bmc.InitializedThreads.tag_lookup p i

theorem tag_ne_initial (p : InitializedCandidate.Profile σ param input keys e) (i : Vertex p.body.metadata.preexec) :
    ordinaryTag p i ≠ (source p).initialThread := Nat.succ_ne_zero _

/-- The ordinary injection is exhaustive off the reserved initial vertex. -/
theorem exists_lift (p : InitializedCandidate.Profile σ param input keys e) (r : Vertex p.metadata.preexec)
    (h : r ≠ p.init) : ∃ i, p.lift i = r := by
  cases r using Fin.cases with
  | zero => exact (h rfl).elim
  | succ i => exact ⟨i, rfl⟩

/-- The ordinary and initial roles in the fixed candidate use disjoint
constructors, with the same shifted tags as the source filter. -/
theorem event_threads (c : InitializedPointers.Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (i : Vertex p.body.metadata.preexec) :
    let x := p.fixed v (observations c flags) loc
    (x.event p.init).thread = .initial ∧ (x.event (p.lift i)).thread = .ordinary (ordinaryTag p i) :=
  ⟨rfl, rfl⟩

theorem decoded_partition (c : InitializedPointers.Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) :
    (p.decodedMetadata v (observations c flags) loc values).checkPartition = true :=
  p.decoded_partition v (observations c flags) loc values

/-- These are the existing order filters on the combined carrier. Direct
parenthood is used in either direction, never ancestor closure or a join. -/
theorem edges (p : InitializedCandidate.Profile σ param input keys e) (i j : Vertex p.body.metadata.preexec) :
    let pair := (actionId p.metadata.preexec (p.lift i), actionId p.metadata.preexec (p.lift j))
    ((pair ∈ p.metadata.preexec.po) ↔ pair ∈ (source p).order ∧ ordinaryTag p i = ordinaryTag p j) ∧
    ((pair ∈ p.metadata.preexec.asw) ↔ pair ∈ (source p).order ∧
      ((source p).parent (ordinaryTag p i) = some (ordinaryTag p j) ∨
        (source p).parent (ordinaryTag p j) = some (ordinaryTag p i))) :=
  Proofs.Cerberus.Bmc.InitializedThreads.edges p i j

/-- Internal RF tests the very equality used by `po` (before any guard
mask). Cross-thread RF does not imply direct-parent `asw`. -/
theorem rf_masks (c : InitializedPointers.Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (i j : Vertex p.body.metadata.preexec) :
    let η := (p.fixed v (observations c flags) loc).env w
    let a := p.lift i
    let b := p.lift j
    η.baseRel .rfi a b = (η.baseRel .rf a b && (ordinaryTag p i == ordinaryTag p j)) ∧
    η.baseRel .rfe a b = (η.baseRel .rf a b && !(ordinaryTag p i == ordinaryTag p j)) :=
  Proofs.Cerberus.Bmc.InitializedThreads.rf_masks c flags v loc w i j

/-- If selected, initializer RF is external regardless of the ordinary
slot of the load. This lemma does not select or validate an RF source. -/
theorem init_rf_masks (c : InitializedPointers.Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (i : Vertex p.body.metadata.preexec) :
    let η := (p.fixed v (observations c flags) loc).env w
    η.baseRel .rfi p.init (p.lift i) = false ∧
      η.baseRel .rfe p.init (p.lift i) = η.baseRel .rf p.init (p.lift i) :=
  ⟨Bool.and_false _, Bool.and_true _⟩

/-- Same bounded contract as the initialized candidate, now with projected
pointers and the checked plan's thread tags. -/
theorem sat_iff (c : InitializedPointers.Projection p env t) (v : σ) (flags : Flags p)
    (s : Silmaril.Logic.Smt.Script) (hs : script c v flags = some s) :
    s.Sat ↔ ∃ loc, p.location (observations c flags) = some loc ∧ ∃ w values, p.Bounded v (observations c flags) loc w values :=
  p.sat_iff v (observations c flags) s hs

end Silmaril.Cerberus.Bmc.InitializedThreads
