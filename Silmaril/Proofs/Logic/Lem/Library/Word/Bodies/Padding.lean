module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Padding
public import Silmaril.Logic.Lem.Library.Word.SequenceOps
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Sequence
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.View
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Lists
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open scoped Shallow
set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  (f : Pad) (n : Nat) (b a : Bool) (l : List Bool)

private theorem pad_nil_code : padStep s t f n b [] = if eqNat s t n 0 then [] else replicateBits s t n b := by
  lem_rfl

private theorem pad_cons_code : padStep s t f n b (a :: l) =
    if eqNat s t n 0 then [] else a :: f (n-1) b l := by lem_rfl

private theorem pad_nil : padStep s t f n b [] = List.replicate n b := by
  rw [pad_nil_code, eqNat_eq, replicate_eq]
  cases n <;> rfl

private theorem pad_cons : padStep s t f n b (a :: l) =
    if n = 0 then [] else a :: f (n-1) b l := by
  rw [pad_cons_code, eqNat_eq]; simp

private theorem pad_code : pad s t n b l =
    (l.foldr (fun _ => padStep s t) (padStep s t fun _ _ xs => xs)) n b l := by lem_rfl

theorem pad_fixed : padStep s t (pad s t) = pad s t := by
  funext n b l
  cases l with
  | nil => rw [pad_nil, pad_code, List.foldr_nil, pad_nil]
  | cons a l => rw [pad_cons, pad_code, pad_code, List.foldr_cons, pad_cons]

theorem pad_iff : padStep s t f = f ↔ f = (fun n b l => BitSeq.boolList n ⟨none,b,l⟩) := by
  constructor
  · intro h; funext n b l
    induction l generalizing n with
    | nil => rw [← h, pad_nil]; simp [BitSeq.boolList]
    | cons a l ih =>
      rw [← h, pad_cons, ih]
      cases n <;> simp [BitSeq.boolList]
  · rintro rfl; funext n b l
    cases l with
    | nil => rw [pad_nil]; simp [BitSeq.boolList]
    | cons a l => rw [pad_cons]; cases n <;> simp [BitSeq.boolList]

variable (v : Den base seq) (x : BitSeq)

private theorem list_code : toList s t n v =
    let z := readFields s v
    let r := pad s t n z.2.1 z.2.2
    if hit s v then r else r := by lem_rfl

theorem toList_eq : toList s t n (iso s x) = BitSeq.boolList n x := by
  rw [list_code]; dsimp only
  rw [ite_self, read_iso, (pad_iff s t _).mp (pad_fixed s t)]
  rfl

private theorem left_code : shl s t v n =
    let z := readFields s v
    let r := Compiled.cleanBitSeq s t (make s z.1 z.2.1 (Dependencies.append s t (replicateBits s t n false) z.2.2))
    if (if hit s v then true else false) then r else r := by lem_rfl

theorem shl_eq : shl s t (iso s x) n = iso s (x.shiftLeft n) := by
  rw [left_code]; dsimp only
  rw [ite_self, read_iso, replicate_eq, Dependencies.Proofs.append_value]
  let z := { x with low := List.replicate n false ++ x.low }
  exact (congrArg (Compiled.cleanBitSeq s t) (make_iso s z)).trans (clean_eq s t z)

-- Keep the cleaner abstract while reading the three nested pattern matches.
-- Substituting its actual published value then gives right_code.
open Core
private abbrev CleanValue (base : TypeModel) := (δ : TyEnv 0) → @Val _ (Scalar.types base) δ (seq.arr seq)
private def cleanModel (g : CleanValue base) : @Model (Scalar.types base) (Elaboration.single ⟨0,seq.arr seq⟩)
  | _, .fresh => Site.specialize g

private def shifted (g : CleanValue base) : Den base seq → Nat → Den base seq :=
  letI := Scalar.types base
  let m := (Dependencies.withDest_init s t).runtime.sum (cleanModel g)
  let p := m.sum (replicateModel base (replicateBits s t))
  let q := p.sum ((withReplicate s t).closedModel (natEq s t))
  (shrBody s t).value q empty

private def rightRow (g : Den base seq → Den base seq) :=
  let r := readFields s (g v)
  let xs := Dependencies.drop s t n r.2.2
  let a := g (make s r.1 r.2.1 xs)
  let ys := replicateBits s t (get s .nat r.1) r.2.1
  let b := g (make s r.1 false (Dependencies.append s t xs ys))
  if test s .nat 0 r.1 then a else if test s .nat 1 r.1 then b else a

private theorem shifted_code (f : CleanValue base) : shifted s t f v n =
    let g := f empty
    if eqNat s t n 0 then g v
    else if hit s (g v) then rightRow s t n v g else rightRow s t n v g := by lem_rfl

private theorem right_code : shr s t v n =
    let g := Compiled.cleanBitSeq s t
    if eqNat s t n 0 then g v
    else if hit s (g v) then rightRow s t n v g else rightRow s t n v g := by
  refine Eq.trans ?_ (shifted_code s t n v (@Term.value _ (Scalar.types base) _ _ (Dependencies.withDest_init s t).runtime
    (Compiled.cleanBitSeqBody s t)))
  lem_rfl

theorem shr_eq : shr s t (iso s x) n = iso s (x.shiftLogical n) := by
  rw [right_code]; dsimp only
  rw [ite_self, eqNat_eq, BitSeq.shiftLogical]
  by_cases h : n = 0
  · simpa [h] using clean_eq s t x
  simp only [beq_iff_eq, h, ↓reduceIte]
  unfold rightRow; rw [clean_eq, read_iso]; dsimp only
  rw [Dependencies.Proofs.drop_value]
  obtain ⟨l,b,xs⟩ := x
  cases l with
  | none =>
    erw [test_eq]
    let z := BitSeq.mk none b ((BitSeq.mk none b xs).clean.low.drop n)
    exact (congrArg (Compiled.cleanBitSeq s t) (make_iso s z)).trans (clean_eq s t z)
  | some k =>
    erw [test_eq, test_eq, get_eq, replicate_eq, Dependencies.Proofs.append_value]
    let z := BitSeq.mk (some k) false ((BitSeq.mk (some k) b xs).clean.low.drop n ++ List.replicate k b)
    exact (congrArg (Compiled.cleanBitSeq s t) (make_iso s z)).trans (clean_eq s t z)

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
