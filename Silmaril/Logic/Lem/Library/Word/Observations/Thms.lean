module

public import Silmaril.Logic.Lem.Library.Word.Observations.Read
public import Silmaril.Logic.Lem.Library.Word.Observations.Machine
import Silmaril.Proofs.Logic.Lem.Library.Word.Observations.Values

/-! # Truth and cross-target agreement of closed word obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Observations
open Core CrossTarget Elaboration
open Numbers.Emitted (Closed)

variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

theorem run_eq (c : Claim (world d)) : eval d c.term = c.run :=
  Proofs.run_eq d c

def run (read : Reader d) (c : Claim (world d)) : {b : Bool // b = c.run} :=
  let x := compute d read c.term
  ⟨x.val, x.property.trans (run_eq d c)⟩

def imports? : Option (List (Entry d)) := do
  let atom ← prepare? d
  let v := visit d (fun r => machine? d r <|> atom r)
  return (d.development.obligations.filter selected).foldl (fun es q =>
    match q.concrete? with
    | some c => (ToHOL.refs c.term).foldl (fun xs r => v xs 40 r) es
    | none => es) []

def check (read : Reader d) : (qs : List (Obligation (world d))) → Check (PLift (∀ q ∈ qs, Checked d q))
  | [] => .ok ⟨by simp⟩
  | q :: qs => do
    let some c := q.concrete?.attach | reject default s!"open assertion {q.key}"
    let b := run d read c.val
    if ok : b.val = true then
      let more ← check read qs
      have yes : Checked d q := ⟨c.val, c.property, b.property.symm.trans ok⟩
      return ⟨List.forall_mem_cons.mpr ⟨yes,more.down⟩⟩
    else reject default s!"false assertion {q.key}"

theorem Checked.holds {q : Obligation (world d)} (h : Checked d q) :
    q.sentence.holds (Development.runtime (world d)) :=
  Proofs.holds d h

/-- Check every selected Word and Machine_word assertion. Schemas have
a separate comparison. A false result or open assertion fails the batch. -/
def verify : Check (PLift (Verified d)) := do
  let some es := imports? d | reject default "missing Word dependencies"
  check d (get d es) (d.development.obligations.filter selected)

theorem verified (ok : (verify d).toOption.isSome) : Verified d := ((verify d).toOption.get ok).down

theorem verified_at {k} (ok : (verify d).toOption.isSome)
    (q : Shallow.NamedObligation d.development k) (sel : selected q.claim) :
    Checked d q.claim :=
  verified d ok q.claim (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some q.found, sel⟩)

theorem holds {k} (ok : (verify d).toOption.isSome)
    (q : Shallow.NamedObligation d.development k) (sel : selected q.claim) : q.Holds :=
  (verified_at d ok q sel).holds

/-- Every selected original assertion has a true checked matrix in the
final world. The key need not be unique for this statement. -/
theorem atSource {path ts n e} (ok : (verify d).toOption.isSome)
    (src : InSources d.source.inputs path (.claim .assertion ts n e))
    (on : Elaboration.selected t (claimTargets .assertion ts))
    (owner : path = ["Word"] ∨ path = ["Machine_word"]) :
    ∃ q ∈ d.development.obligations, q.key = path ++ [n.val] ∧ q.kind = .assertion ∧
      q.source = e ∧ q.sentence.holds (Development.runtime (world d)) := by
  obtain ⟨q,mem,k,kind,body⟩ := d.development.claimed src on
  have sel : selected q := by cases owner <;> simp_all [selected]
  exact ⟨q,mem,k,kind,body,(verified d ok q (List.mem_filter.mpr ⟨mem,sel⟩)).holds⟩

theorem hol4 {h : Standard.Linked .hol ss} {k} (ok : (verify h).toOption.isSome)
    (q : Shallow.NamedObligation h.development k) (sel : selected q.claim) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj h.signature).Entails ∅ (HOL4.FromLem.Family.sentence V q.claim.sentence) :=
  (Development.obligation_target_iff q ((Development.toHOL4 V).ρ.app _) (Development.hol4_expansive V _)).mp
    (holds h ok q sel)

theorem isabelle {i : Standard.Linked .isabelle ss} {k} (ok : (verify i).toOption.isSome)
    (q : Shallow.NamedObligation i.development k) (sel : selected q.claim) :
    (Development.isabelle.I.obj i.signature).Entails ∅ (ToIsabelle.translate q.claim.sentence) :=
  (Development.obligation_target_iff q (Development.toIsabelle.ρ.app _) (Development.isabelle_expansive _)).mp
    (holds i ok q sel)

def field? (read : Reader d) (c : Claim (world d)) (z : BitVec 16) : Option (Field d c z) := do
  let e ← Numbers.Emitted.Source.equalAt? d (Directives.Linker.beta c.term) fieldTy
  if n : (P d).lookup "ty16" = some 16 then
    have w : val d fieldTy = BitVec 16 := (P d).word_width _ n Fin.elim0
    let x := compute d read e.args.lhs
    let y := compute d read e.args.rhs
    if h : cast w x.val = z ∧ cast w y.val = z then
      return ⟨e, w, x.property ▸ h.1, y.property ▸ h.2⟩
    else none
  else none

/-- The operand certificate suffices on its own. -/
theorem Field.run {c z} (p : Field d c z) : c.run = true :=
  Proofs.field_run d p

theorem Field.extract {c} (p : Field d c 1234#16) (b : Backend) :
    cast p.width (eval d p.equality.args.lhs) = reassemble b 1234#16 :=
  p.lhs.trans (reassemble_eq b _).symm

theorem Field.update {c} (p : Field d c 1106#16) (b : Backend) :
    cast p.width (eval d p.equality.args.lhs) = b.update 1234#16 1 8 41#8 :=
  p.lhs.trans (update_eq b).symm

/-- A semantic fallback for *closed assertions*. It cannot turn a
fitting field in one assertion into an unrestricted operator equation. -/
def matched (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (types : (world h).types = (world i).types)
    (ho : (verify h).toOption.isSome) (io : (verify i).toOption.isSome) {k}
    (a : Shallow.NamedObligation h.development k) (b : Shallow.NamedObligation i.development k)
    (x : selected a.claim) (y : selected b.claim) : Agreement.Selected.Match h i types k :=
  ⟨a, b, by exact Proofs.aligned types (verified_at h ho a x) (verified_at i io b y)⟩

end Silmaril.Logic.Lem.Library.Word.Observations
