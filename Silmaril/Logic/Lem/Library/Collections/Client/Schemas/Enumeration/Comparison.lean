module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Thms

/-! # Reading a named assertion about the selected comparison -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
open Core Elaboration Equations Literals Ordered

variable {w : World} {key} {T : Inputs w} (h : Carriers w.types) (q : Consumer.Checked w key)

def appliedSet (f : Selected q) (z : Closed w .bool) (D : Closed w (ord .nat)) (s t : SetTerm w) :
    Closed w Consumer.result :=
  lem_app% (Term.global ⟨_, f.sym, fun _ => .nat⟩) [z, D, s, t]

def label (T : Inputs w) (o : Ordering) : Closed w Consumer.result :=
  .global ⟨_, (T.ctor o).val, fun _ => .bool⟩

theorem equation_iff {a : Ty 0} (op : Closed w (Basic.cmpTy a)) (law : Recursion.Ranked.Equality w op)
    (x y : Closed w a) : (equation op x y).holds (Development.runtime w) ↔ value x = value y :=
  letI := w.types
  ⟨fun yes => (law _ _).mp (yes Fin.elim0 (Recursion.emptyEnv Fin.elim0)), valid op law x y⟩

theorem display_encode (L : LogicLib w) (k : Codec w) (xs : Items w) (ns : List Nat) (e : numbers xs = ns) :
    value (display L k xs) = h.encode nums Var {n | n ∈ ns} := by
  apply (h.pred nums Var).injective; apply (Sets.equal_iff _ _).mpr
  change h.elts nums Var _ = h.elts nums Var _; rw [h.elts_encode, ← e]
  exact Set.ext fun n => ((display_spec L k h xs).2 n).symm.trans (List.mem_dedup (α := Nat))

def tagAt (T : Inputs w) (s t : List Nat) (o : Ordering) : Prop :=
  q.consumer.value nums (fun x y => Lex.labels T (natCmp x y))
    (h.encode nums Var {n | n ∈ s}) (h.encode nums Var {n | n ∈ t}) = Lex.labels T o

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (part : Component p.rules r p.types) (g : Carriers b.world.types)
  (L : Inputs b.world) (v : Consumer.Checked b.world key) (f : Selected v)

def comparisonRule? (sentence : Sentence b.world.frag) (xs ys : List Nat) (res : Ordering) :
    Option (PLift (sentence.holds (Development.runtime b.world) ↔ tagAt g v L xs ys res)) := do
  let some (.app (.app op (.app (.app (.app (.app _ z) D) x) y)) _) := body? sentence | none
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let i := scalars p b part
  let op ← op.check Fin.elim0 (Basic.cmpTy Consumer.result)
  let ⟨eq⟩ ← Recursion.Ranked.equality b.world on 6 op
  let z ← z.check Fin.elim0 .bool
  let D ← D.check Fin.elim0 (ord .nat)
  let ⟨method⟩ ← naturalOrder? on i L D
  let s ← display? x
  let t ← display? y
  let m ← numbers? on i xs s
  let n ← numbers? on i ys t
  if ok : m.val = xs ∧ n.val = ys then
    let d := display (logic p b) (codec p b part)
    let x := appliedSet v f z D (d s) (d t)
    let y := label L res
    let ⟨yes⟩ ← matches? b.world sentence (equation op x y)
    have left := display_encode g (logic p b) (codec p b part) s xs (m.property.trans ok.1)
    have right := display_encode g (logic p b) (codec p b part) t ys (n.property.trans ok.2)
    have named : value y = Lex.labels L res := Lex.named res ⟨(L.ctor res).val, (L.ctor res).property⟩
    have iff : value x = value y ↔ tagAt g v L xs ys res := by
      change b.world.runtime _ f.sym nums (value z) (value D) (value (d s)) (value (d t)) = value y ↔ _
      erw [named, selected on v f, method.compare, left, right]; rfl
    return ⟨(yes _).trans ((equation_iff op eq x y).trans iff)⟩
  else none

/-- Read the actual operands, equality and order dictionary. The equivalence
retains the supplied interpretation, allowing both proofs and refutations. -/
def comparisonSite? (k : Key) (xs ys : List Nat) (res : Ordering) :
    Option {a : Shallow.NamedObligation b k // a.Holds ↔ tagAt g v L xs ys res} := do
  if hit : (b.obligation? k).isSome then
    let a := Shallow.namedObligation b k hit
    let some iff := comparisonRule? b part g L v f a.claim.sentence xs ys res | none
    return ⟨a, iff.down⟩
  else none

def canonical (xs : List Nat) : List Nat :=
  Lists.Sorting.insertSortBy (Ordered.weak natCmp) xs.dedup

theorem dedup_enumerates (xs : List Nat) : Sets.Enumerates {n | n ∈ xs} xs.dedup :=
  ⟨List.nodup_dedup _, fun _ => List.mem_dedup⟩

theorem canonical_eq (xs : List Nat) :
    finite (nums 0) (Ordered.strict natCmp) (Sets.char {n | n ∈ xs}) = canonical xs := by
  have fin := Sets.enumerates_iff.mp ⟨_, dedup_enumerates xs⟩
  have law := (ordinary fin (strict_weak natCmp) (dedup_enumerates xs)).2
  simp [finite, fin, ← law, canonical]

variable (xs ys : List Nat) (res : Ordering)

theorem tagAt_hol {p : Standard.Prepared .hol} {arb fs}
    (b : DevelopmentWith (policy p arb) p.types fs) (job : b.files.jobs.any (installs .ordered))
    (g : Carriers b.world.types) {L : Inputs b.world} (a : Lex.Checked L) (v : Consumer.Checked b.world key) :
    tagAt g v L xs ys res ↔ setCompareBy (arb (nums 0)) natCmp (Sets.char {n | n ∈ xs}) (Sets.char {n | n ∈ ys}) = res := by
  erw [tagAt, Lex.Checked.hol nums natCmp b job a v g, (Lex.labels L).injective.eq_iff]
  simp only [Carriers.encode, Equiv.apply_symm_apply]; rfl

theorem canonical_compare :
    setCompareBy (finite (nums 0)) natCmp (Sets.char {n | n ∈ xs}) (Sets.char {n | n ∈ ys}) =
      List.compareLex natCmp (canonical xs) (canonical ys) := by
  erw [setCompareBy, canonical_eq, canonical_eq]

private theorem finite_operand (xs : List Nat) :
    (h.elts nums Var (h.encode nums Var {n | n ∈ xs})).Finite := by
  erw [h.elts_encode]
  exact Sets.enumerates_iff.mp ⟨_, dedup_enumerates xs⟩

theorem tagAt_isabelle {ss} (d : Standard.Linked .isabelle ss)
    (job : d.development.files.jobs.any (installs .ordered)) (g : Carriers d.development.world.types)
    {L : Inputs d.development.world} (a : Lex.Checked L) (v : Consumer.Checked d.development.world key) :
    tagAt g v L xs ys res ↔ List.compareLex natCmp (canonical xs) (canonical ys) = res := by
  erw [tagAt, Lex.Checked.isabelle nums natCmp d job a v g _ _ (finite_operand g xs) (finite_operand g ys),
    (Lex.labels L).injective.eq_iff]
  simp only [Carriers.encode, Equiv.apply_symm_apply]; erw [canonical_compare]

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
