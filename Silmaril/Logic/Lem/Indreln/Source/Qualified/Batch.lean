module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Sized.Install
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Install

/-! # Publishing the dictionary-taking predicates as qualified families -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified
open Core
open Elaboration (World Scope Publication Key Component Extension)
open Recursion.HigherOrder.Mutual.Sized (record recording record_notes)

def publication (ms : List Surface.Relation) : Publication :=
  let names := ms.map (·.name.val)
  {families := names, metadata := names.flatMap Numeric.Class.tags}

def plan (_ : Surface.Target) (_ : Scope) (d : Surface.Decl) : Option (Elaboration.Check Publication) := do
  let .relations _ ms _ := d.val | none
  guard (!(Classes.Source.predicates (← ms.head?).scheme).isEmpty && !generates ms)
  return .ok (publication ms)

/-- Do not reinterpret a prior promise from a different lexical scope. -/
def vacant (w : World) (s : Scope) (x : String) : Bool :=
  !(s.inactiveNames.contains x) && (s.visible.constructorAt [x]).isNone &&
    (s.pending.lookup x).isNone && (s.familySpecs.lookup x).isNone && (s.pendingFamilies.lookup x).isNone &&
    (w.lookup (s.key x)).isNone && (w.familyAt (s.key x)).isNone

structure Batch (t : Surface.Target) (w : World) (c : Context w) (s : Scope) (d : Surface.Decl) (pub : Publication) where
  targets : Surface.Targets
  ms : List Surface.Relation
  rs : List Surface.Rule
  original : d.val = .relations targets ms rs
  selected : Elaboration.selected t targets
  published : pub = publication ms
  valid : pub.valid s
  fresh : ∀ i, vacant w s (memberNames ms i)
  family : Family w c s.visible ms rs
  mono : family.Admitted w.runtime

variable {w : World} {c : Context w} {s : Scope} {d : Surface.Decl} {pub : Publication} {t : Surface.Target}

def Family.check? {ms rs ts} (f : Family w c s.visible ms rs) (t : Surface.Target)
    (src : d.val = .relations ts ms rs) (pub : Publication) (h : f.Admitted w.runtime) :
    Option (Batch t w c s d pub) :=
  if ok : Elaboration.selected t ts ∧ pub = publication ms ∧ pub.valid s ∧ ∀ i, vacant w s (memberNames ms i) then
    some ⟨ts, ms, rs, src, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, f, h⟩
  else none

namespace Batch
variable (b : Batch t w c s d pub)
abbrev header := b.family.header
def key (i : Fin b.ms.length) : Key := s.key (memberNames b.ms i)

noncomputable def package : Elaboration.Primitives w where
  frag := b.header.fragment
  symbolEq := b.header.symbolEq
  names _ := none
  fresh _ _ eq := nomatch eq
  unique _ _ _ eq := nomatch eq
  families := (List.finRange b.ms.length).map fun i => (b.key i, b.header.family i)
  reference := b.family.model w.runtime b.mono
  implementation := letI := w.types; b.family.definitions.model (Compile.model w.runtime)
  correct := b.family.compiled w.runtime b.mono
  abstractModel := fun [_] => b.family.definitions.model (Compile.model w.model)

def notes : List Numeric.Class.Note := (List.finRange b.ms.length).map fun i => .signature (b.key i) (b.header.spec i)

theorem members : (b.ms.map (·.name.val)).Nodup := b.family.populated.elim fun v => (b.family.group v).members

variable {r D} (inc : Component (Numeric.Class.rules t) r D) (on : w.rules = some r)

noncomputable def after := record inc (w.install b.package) on b.notes

noncomputable def extension : Extension w (b.after inc on) :=
  (Extension.install w b.package (by simp [on])).comp (recording inc (w.install b.package) on b.notes)

theorem found (i : Fin b.ms.length) :
    (b.after inc on).familyAt (b.key i) = some ((b.header.family i).map Hom.right) := by
  have fresh : (w.familyAt (b.key i)).isNone := (Bool.and_eq_true_iff.mp (b.fresh i)).2
  exact World.install_family b.package (Option.isNone_iff_eq_none.mp fresh) (Sized.member_lookup b.members s _ i)

private theorem notes_lookup (ns : List Numeric.Class.Note) (i : Fin b.ms.length) :
    (Numeric.Class.signatures (b.notes ++ ns)).lookup (b.key i) = some (b.header.spec i) := by
  simp [Numeric.Class.signatures, notes, key, List.filterMap_append, List.filterMap_map,
    List.lookup_append, Sized.member_lookup b.members s b.header.spec i]

theorem recorded (i : Fin b.ms.length) :
    (Numeric.Class.signatures (inc.readNotes (w := b.after inc on) on)).lookup (b.key i) = some (b.header.spec i) := by
  unfold after; erw [record_notes]
  exact notes_lookup b _ i

/-- Under reinterpretation at other carriers, standard data and lists
and local monotonicity suffice for this particular specialization. -/
theorem generic_least {T : TypeModel} (v : b.header.Index) (δ : TyEnv b.header.params.types.length)
    (ds : b.header.Dictionaries (T := T) v δ)
    (data : (@World.model w T).reduct w.data = Data.model)
    (lists : (@World.model w T).reduct w.lists = Lists.model)
    (mono : Monotone (Indreln.Positive.consequencesAt (@World.model w T) δ ds (b.family.group v).clauses)) :
    IsLeast {X | (b.family.group v).ClosedAt (@World.model w T) δ (b.header.value v (@World.model w T) δ) ds X}
      (relations (b.header.observe v δ ((@World.model (w.install b.package) T).reduct Hom.right) ds)) :=
  b.family.leastAt _ v δ ds data lists mono

theorem specifies (enabled : w.rules.isSome) :
    b.family.Specifies w.runtime b.package.reference :=
  b.family.specifies _ b.mono (w.dataLaw enabled) (w.listsLaw enabled)

end Batch
end Silmaril.Logic.Lem.Indreln.Source.Qualified
