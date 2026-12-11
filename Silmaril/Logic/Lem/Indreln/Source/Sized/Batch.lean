module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Install
public import Silmaril.Logic.Lem.Numeric.Adapter.Declaration

/-! # Publication and source laws for a batch of sized predicates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Core Reconstruction.Expression
open Elaboration (World Scope Publication Namespace Key)

def publication (ms : List Surface.Relation) : Publication := {families := ms.map (·.name.val)}

/-- Claim only sized predicate groups. Run before the ordinary
relation planner, which proposes ordinary values even for these. -/
def plan (_ : Surface.Target) (_ : Scope) (d : Surface.Decl) :
    Option (Elaboration.Check Publication) := do
  let .relations _ ms _ := d.val | none
  let q ← (← ms.head?).scheme.quant
  guard (!(Numeric.Source.partition q.params).sizes.isEmpty && !generates ms)
  return .ok (publication ms)

variable {D : TypeModel} {w : World} {ns : Namespace} {ms : List Surface.Relation}

/-- Compare the two coordinates before any type transport. Different
length assignments may produce exactly the same erased scheme. -/
def Headers.symbolEq (b : Headers ns ms) : b.fragment.SymbolEq
  | _, ⟨v, x⟩, ⟨u, y⟩ =>
    if h : v = u ∧ Positive.index x = Positive.index y then
      some ⟨by cases h.1; rw [eq_of_heq (Positive.eq_index x y h.2)]⟩
    else none

theorem Headers.symbolEq_iff (b : Headers ns ms) {s} (x y : b.fragment.Const s) :
    (b.symbolEq s x y).isSome ↔ x = y := by
  constructor
  · exact fun h => ((b.symbolEq s x y).get h).down
  · rintro rfl; cases x; simp [Headers.symbolEq]

/-- Inactive local names and constructor spellings cannot become
new relations. Prior numeric promises must match symbolically. -/
def Fits (s : Scope) (x : String) (sig : Numeric.Source.Signature) : Prop :=
  x ∉ s.inactiveNames ∧ s.visible.constructorAt [x] = none ∧ Numeric.Adapter.agreesWithSpec s x sig

instance (s : Scope) (x : String) (sig : Numeric.Source.Signature) : Decidable (Fits s x sig) := by
  unfold Fits
  infer_instance

/-- Only expressions interpretable in the preceding model can
authorize a new family. Monotonicity covers the entire operator. -/
structure Batch (L : Dialect D) (t : Surface.Target) (w : World)
    (s : Scope) (d : Surface.Decl) (pub : Publication) where
  types : w.types = D
  targets : Surface.Targets
  ms : List Surface.Relation
  rs : List Surface.Rule
  original : d.val = .relations targets ms rs
  selected : Elaboration.selected t targets
  published : pub = publication ms
  valid : pub.valid s
  family : Family L w s.visible ms rs
  fits : ∀ i, Fits s (memberNames ms i)
    ⟨family.header.params, family.header.scheme i⟩
  fresh : ∀ i, w.lookup (s.key (memberNames ms i)) = none ∧ w.familyAt (s.key (memberNames ms i)) = none
  realizes : letI := w.types
    ∀ v δ, Realizes w.runtime δ (family.code v) (family.ok v) (family.value v types δ)
  mono : family.Admitted w.runtime

/-- Validate a proposed family against the current publication, including
all prior signatures and both kinds of symbol at every exported key. -/
def Family.check? {L : Dialect D} {s : Scope} {rs : List Surface.Rule}
    (f : Family L w s.visible ms rs) (t : Surface.Target) (ht : w.types = D)
    {d : Surface.Decl} {ts : Surface.Targets} (src : d.val = .relations ts ms rs)
    (pub : Publication)
    (law : letI := w.types; ∀ v δ, Realizes w.runtime δ (f.code v) (f.ok v) (f.value v ht δ))
    (mono : f.Admitted w.runtime) :
    Option (Batch L t w s d pub) := do
  if h : Elaboration.selected t ts ∧ pub = publication ms ∧ pub.valid s then
    if fits : ∀ i, Fits s (memberNames ms i) ⟨f.header.params, f.header.scheme i⟩ then
      if fresh : ∀ i, (w.lookup (s.key (memberNames ms i))).isNone ∧
          (w.familyAt (s.key (memberNames ms i))).isNone then
        return ⟨ht, ts, ms, rs, src, h.1, h.2.1, h.2.2, f, fits,
          fun i => ⟨Option.isNone_iff_eq_none.mp (fresh i).1, Option.isNone_iff_eq_none.mp (fresh i).2⟩,
          law, mono⟩
      else none
    else none
  else none

namespace Batch
variable {L : Dialect D} {t s d pub} (b : Batch L t w s d pub)

abbrev header := b.family.header

def key (i : Fin b.ms.length) : Key := s.key (memberNames b.ms i)

def families : Elaboration.FamilyTable b.header.fragment :=
  (List.finRange b.ms.length).map fun i => (b.key i, b.header.family i)

noncomputable def table : @Model w.types b.header.fragment := b.family.model w.runtime b.mono

/-- The specification refers to the original implications for every
local assignment. It can test a table independently of compilation. -/
def Specifies (Y : @Model w.types b.header.fragment) : Prop :=
  letI := w.types
  ∀ v δ i xs, Binders.applyPred (b.header.sig v i).types (b.header.observe Y v i δ) xs = true ↔
    ∀ Z, (b.family.group v).Closed w.runtime δ (b.family.value v b.types δ) Z → xs ∈ Z i

theorem agrees (on : w.rules.isSome) (v : b.header.Index) (δ : TyEnv b.header.params.types.length) :
    letI := w.types
    (b.family.group v).Agrees w.runtime δ (b.family.value v b.types δ) (b.family.ok v) :=
  ⟨w.dataLaw on, w.listsLaw on, b.realizes v δ, b.family.meets v⟩

theorem specifies (on : w.rules.isSome) : b.Specifies b.table :=
  fun v δ i xs => b.family.member w.runtime b.mono v δ _ (b.agrees on v δ) i xs

end Batch
end Silmaril.Logic.Lem.Indreln.Source.Sized
