module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Thms
public import Silmaril.SSA.HeapObservationCongruence.Thms

/-! # Weakening with recursive heap producers

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11
and S2. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.HeapWeakening
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence ObservationRelay

variable {N : Type} [DecidableEq N] [Infinite N]

/-- In the full five-action heap table, restrict only replacement.
Check the producer after passing observation witnesses to labels, or
allow any producer whose postcondition forgets the private name.
The finite path test still permits an unrestricted *original* producer typing. -/
inductive Checked : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : NoReplace b →
      Step (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Checked i) → Checked j
  | replace (s : Site N) : Ready (ProducerTest.code s) (relay true s.c) ∨ Hidden s.Q →
      Checked s.produce → Checked s.left → Checked s.right → Checked s.equation
  | finite (s : Site N) {d n} : HeapTypicality.Observed.Path s.A d n s.c →
      WithHeap s.produce → Checked s.left → Checked s.right → Checked s.equation

/-- Both syntactic endpoint typings and their equation, as required for entry records. -/
structure Entry {Γ : Ctx sig} {l k : sig.LTy} (L : LTyR (model N) Γ l)
    (t u : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) : Prop where
  left : Checked (.lab .part L t (M.set .none))
  right : Checked (.lab .part L u (M.set .none))
  equation : Checked (.eqLab L t u M)

/-! ## A recursive choice after a fresh-only observation -/

noncomputable section
namespace Example
open Ref SSA.Std BaseStructure.Standard BasePreservation Escape

variable (N : Type) [DecidableEq N] [Infinite N]

abbrev Return : sig.LTy := .arr .unit
abbrev Blocks : sig.LTy := .prod Return Return

/-- A singleton numbered cell at the witness. The old parameter is an address. -/
def cell : Assn (model N) [Addr, Addr] := ((specs N).sp .alloc).postAt (numT 0) .unit

/-- Check that the reply is fresh and that *some* key fresh for the old
parameter holds zero. The key need not equal the reply. -/
def offer : Assn (model N) [.unit, Addr, Addr] :=
  Assn.fresh.wk.and (((freshExit (cell N).wk).subst .unit).wk.wk)

/-- With both blocks available, choose between them after the observation. -/
def guard : RTm (model N) [Addr, Addr] Blocks .reg :=
  .observe .unit (offer N) (.op .ch .unit
    (.case (.var .z) (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit)))

/-- Allocate once and issue the guarded choice. -/
def allocate : RTm (model N) [Addr] Blocks .reg := .op .alloc (numT 0) (guard N)

/-- The first block chooses feedback to the second or direct return.
The second goes to the outer exit. Only the first allocates. -/
def body : RTm (model N) [Addr] (.prod Return Blocks) (.lab Blocks) :=
  .pair (.slet (.pair (.snd (.snd .stoup)) (.fst .stoup)) (.lam (allocate N).wk)) (.fst .stoup)

/-- Run the first block on the empty heap. The witness survives only as a heap key. -/
def code : Parameters.Code N [Addr] where
  A := .unit
  P := .emp
  Q := (cell N).wk
  c := .app (.fst (.fix .stoup (body N))) .unit
  ε := .nbOnly
  nb := trivial
  exactPre := fun _ _ a _ b => a.trans b.symm
  uniquePost := ⟨fun _ _ _ _ _ a b => a.trans b.symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

end Example
end
end SSA.HeapWeakening
