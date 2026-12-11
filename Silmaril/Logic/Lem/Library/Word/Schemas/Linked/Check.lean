module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Integers
public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Resize
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Bindings
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Lists
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Sequences
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Resize

/-! # Certificates for the actual linked methods and quantified obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

def import? (o : Numbers.Op (rational d)) (ok : d.prepared.numbers.lookup o.key = some o)
    (x : val d o.ty) (h : HEq (o.run Fin.elim0) x) : Option (Known d o.ty x) := do
  let u ← lookup d o.key o.scheme
  if used : Numbers.Agreement.provided d o.key then
    return ⟨mono u, by exact Proofs.imported_value d o ok u used x h⟩
  else none

def digits? (e : Exports (world d)) (r : rev d) (targets : t = .hol ∨ t = .isabelle) :
    Option (Known d dig digitFn) := do
  let q ← import? d (div d) (imported d targets).1 Nat.div .rfl
  let p ← import? d (mod d) (imported d targets).2.1 Nat.mod .rfl
  let ⟨c, solution, found⟩ ← Agreement.Selected.Digits.digits? d
  let y := digitsStep d e r q p
  let ⟨h⟩ ← checked d [["List", "reverse"], ["Num", "naturalDiv"], ["Num", "naturalMod"]] solution.step y rfl
  letI := D d
  have fix : (M d) _ c Fin.elim0 = digitFn := ((solves (carriers d) solution digitFn).mp
    ((congrFun h digitFn).trans (by exact Proofs.digit_fixed d e r q p)).symm).symm
  return ⟨mono ⟨c, found⟩, fix⟩

variable (s : Representation.Shapes (D d)) (C : Ctors d s) (e : Exports (world d))

def lists? : Option (Lists d e) := do
  let ⟨l⟩ ← checked d [] (poly e.len .bool) (length d) (by exact Proofs.length_eq d)
  let ⟨r⟩ ← checked d [] (poly e.rev .bool) (reverse d) (by exact Proofs.reverse_eq d)
  let v : rev d := ⟨poly e.rev .bool, r⟩
  let ⟨s⟩ ← checked d [["List", "reverse"]] (poly e.skip .bool) (skip d v) (by exact Proofs.skip_eq d v)
  let z ← verify d ["List", "map_tr"] [["List", "reverse"]] (mapTail d v) (by exact Proofs.mapTail_eq d v)
  let m ← verify d ["List", "map"] [["List", "map_tr"]] (mapped d z) (by exact Proofs.mapped_eq d z)
  return ⟨l, r, s, m⟩

def integers? (l : Lists d e) (targets : t = .hol ∨ t = .isabelle) : Option (Integers d e) := do
  let r : rev d := ⟨poly e.rev .bool, l.reverse⟩
  let key := ["Word", "integerFromBoolListAux"]
  let a ← verify d key [] (accumulator d) (by exact Proofs.accumulator_eq d)
  let ⟨rd⟩ ← checked d [key, ["List", "reverse"], ["List", "map"]] (mono e.read)
    (reading d a l.map r) (by exact Proofs.reading_eq d a l.map r)
  let v ← import? d (mag d) (imported d targets).2.2 Int.natAbs .rfl
  let u ← digits? d e r targets
  let ⟨wr⟩ ← checked d [["List", "map"], ["Num", "naturalFromInteger"]] (mono e.write)
    (writing d u v l.map) (by exact Proofs.writing_eq d u v l.map)
  return ⟨rd, wr⟩

def pad? : Option (PLift ((fns d e).pad = toList d s)) := do
  let u ← Agreement.Selected.repeatAt? d repeatKey
  let k := ["Word", "boolListFrombitSeqAux"]
  let v ← verify d k [repeatKey] (padding d e u) (by exact Proofs.padding_eq d e u)
  checked d [k] (mono e.pad) (padded d s v) (by exact Proofs.padded_eq d s v)

def dest? (r : rev d) : Option (Dest d s) := do
  let k := ["List", "dest_init_aux"]
  let z ← verify d k [["List", "reverse"]] (initAux d r) (by exact Proofs.initAux_eq d r)
  verify d ["List", "dest_init"] [k] (dest d s C z) (by exact Proofs.dest_eq d s C z)

def packing? (ds : Dest d s) (l : Lists d e) : Option (Packing d s e) := do
  let v : len d := ⟨poly e.len .bool, l.length⟩
  let ⟨p⟩ ← checked d [["List", "dest_init"], ["List", "length"]] (mono e.pack)
    (packed d s C ds v) (by exact Proofs.packed_eq d s C ds v)
  let ⟨n⟩ ← checked d [] (poly e.null .bool) (null d) rfl
  let ⟨b⟩ ← checked d [] (poly e.empty seq) (absence d s) (by exact Proofs.absence_eq d s)
  let ⟨o⟩ ← checked d [] (poly e.none .nat) (no d s C .nat) rfl
  return ⟨p, n, b, o⟩

def sizes? (l : Lists d e) (ds : Dest d s) : Option (Sizes d s) := do
  let r : rev d := ⟨poly e.rev .bool, l.reverse⟩
  let w : While d := ⟨poly e.skip .bool, l.skip⟩
  let k ← verify d ["List", "take"] [["List", "reverse"]] (take d r) (by exact Proofs.take_eq d r)
  let ap ← verify d ["List", "++"] [] (append d) (by exact Proofs.append_eq d)
  let cs ← lookup d cleanKey ⟨0, seq.arr seq⟩
  let rs ← lookup d sizeKey ⟨0, sizeTy⟩
  let ⟨v⟩ ← checked d cleanDeps (mono cs) (clean d s C r w k) (by exact Proofs.clean_eq d s C r w k)
  let cl : Clean d s := ⟨mono cs, v⟩
  let ⟨u⟩ ← checked d sizeDeps (mono rs) (resize d s C cl k ap ds) (by exact Proofs.resize_eq d s C cl k ap ds)
  return ⟨cs, rs, v, u⟩

def target? : (t : Surface.Target) → Option (PLift (t = .hol ∨ t = .isabelle))
  | .hol => some ⟨.inl rfl⟩
  | .isabelle => some ⟨.inr rfl⟩
  | _ => none

/-- Follow dependencies from the list folds to the two sequence conversions.
Keeping a reference opaque requires its own certificate. -/
def methods? : Option { _rs : Sizes d s // readback e (carriers d) s = native } := do
  let ⟨target⟩ ← target? t
  let C ← ctors? d s
  let l ← lists? d e
  let z ← integers? d e l target
  let ds ← dest? d s C ⟨poly e.rev .bool, l.reverse⟩
  let p ← packing? d s C e ds l
  let ⟨a⟩ ← pad? d s e
  let rs ← sizes? d s C e l ds
  let rd : Read d := ⟨mono e.read, z.read⟩
  let wr : Write d := ⟨mono e.write, z.write⟩
  let ⟨b⟩ ← checked d (a := seq.arr int) (x := decodeV d s)
    [cleanKey, ["Word", "integerFromBoolList"]] (mono e.decode)
    (decode d s rd rs.cleaned) (by exact Proofs.decode_eq d s rd rs.cleaned)
  let ⟨c⟩ ← checked d (a := (opt .nat).arr (int.arr seq)) (x := encodeV d s)
    [sizeKey, ["Word", "boolListFromInteger"]] (mono e.encode)
    (encode d s C wr rs.resized) (by exact Proofs.encode_eq d s C wr rs.resized)
  return ⟨rs, by exact Proofs.identify d s e l z p a b c⟩

/-- Success of the body and matrix checks in the same final world. -/
structure Certificate where
  shapes : Representation.Shapes (D d)
  exports : Exports (world d)
  valid : (methods? d shapes exports).isSome
  covered : ∀ a, (match? d exports a).isSome

def verify? : Option (Certificate d) := do
  let sh ← Representation.discover? d.prepared.groups
  let s : Representation.Shapes (D d) :=
    cast (congrArg Representation.Shapes d.prepared.machine.eq_types.symm) sh.toShapes
  let e ← exports? d
  if good : (methods? d s e).isSome then
    if m : laws.all (fun a => (match? d e a).isSome) then
      return ⟨s, e, good, fun a => List.all_eq_true.mp m a (by cases a <;> simp [laws])⟩
    else none
  else none

def Certificate.matched (x : Certificate d) (a : Law) : Match d x.exports a :=
  (match? d x.exports a).get (x.covered a)

def Certificate.sizes (x : Certificate d) : Sizes d x.shapes :=
  ((methods? d x.shapes x.exports).get x.valid).val

theorem sameClaim {k} (unique : (d.development.obligations.map (·.key)).Nodup)
    (q : Shallow.NamedObligation d.development k) {p} (mem : p ∈ d.development.obligations)
    (name : p.key = k) : q.claim = p :=
  List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some q.found) mem (q.key_eq.trans name.symm)

/-- Reject any other open claim in either module. Closed assertions are
handled by the existing observation check. -/
def covers {w : World} (q : Obligation w) : Bool :=
  Observations.selected q || laws.any (fun a => q.key == ["Word", a.name])

def wordKey (k : Key) : Bool := k.head? == some "Word" || k.head? == some "Machine_word"

def complete : Bool :=
  let qs := d.development.obligations
  decide (qs.map (·.key)).Nodup && (qs.filter (fun q => wordKey q.key)).all covers

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
