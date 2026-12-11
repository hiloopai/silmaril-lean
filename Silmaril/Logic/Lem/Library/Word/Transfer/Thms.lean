module

public import Silmaril.Logic.Lem.Library.Word.Transfer.Defs
public import Silmaril.Logic.Lem.Library.Word.StandardValues
import Silmaril.Proofs.Logic.Lem.Library.Word.Transfer.Sequence
import Silmaril.Proofs.Logic.Lem.Library.Word.Transfer.Compiled

/-! # Exact round trips and comparison with the installed machine primitives -/

public section
namespace Silmaril.Logic.Lem.Library.Word

theorem BitSeq.resize_clean (l : Option Nat) (x : BitSeq) : (x.resize l).clean = x.resize l :=
  Proofs.resize_clean l x

namespace Transfer
open Core Bodies Elaboration

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  {n m : Nat} (x : BitVec n)

/-- The two algorithms realize the public equivalence on canonical sequences. -/
theorem project_canonical (hn : 0 < n) (y : BitSeq.Canonical (some n)) :
    project s t n (iso s y.val) = BitSeq.machineEquiv hn y := by
  rw [project, readSeq_eq]; rfl

theorem represent_canonical (hn : 0 < n) :
    represent s t x = iso s ((BitSeq.machineEquiv hn).symm x).val :=
  Proofs.repr_canonical s t x hn

/-- Crossing back resizes even an unbounded, zero-length or unnormalized input. -/
theorem represent_project (hn : 0 < n) (v : Den base seq) :
    represent s t (project s t n v) = Compiled.resizeBitSeq s t (option s .nat (some n)) v :=
  Proofs.represent_project s t hn v

theorem exact_iff (hn : 0 < n) (y : BitSeq) :
    represent s t (project s t n (iso s y)) = iso s y ↔ y.len = some n ∧ y.clean = y :=
  Proofs.exact_iff s t hn y

/-- At width zero the two signs survive cleaning while the bit vector has one value. -/
theorem no_zero_equivalence : ¬ Nonempty (BitSeq.Canonical (some 0) ≃ BitVec 0) :=
  Proofs.no_zero_equivalence

theorem read_represent (hn : 0 < n) : readSeq s t (represent s t x) = x.toInt :=
  Proofs.read_represent s t x hn

theorem project_represent (hn : 0 < n) : project s t n (represent s t x) = x := by
  rw [project, read_represent s t x hn, BitVec.ofInt_toInt]

theorem recast_signed (hn : 0 < n) (hm : 0 < m) :
    recast s t m x = x.signExtend m :=
  Proofs.recast_eq s t x hn hm

theorem recast_unsigned_iff (hn : 0 < n) (hm : 0 < m) :
    recast s t m x = x.setWidth m ↔ m ≤ n ∨ x.msb = false := by
  rw [recast_signed s t x hn hm, Word.Proofs.casts_iff]

/-- Any positive index interpretation, including HOL4 dimindex.
The Word allocation can be independent of the machine type table. -/
theorem Conversion.comparison (a : Conversion) (P : Profile) (D : TypeModel) (b : Backend)
    (δ : TyEnv a.symbol.scheme.arity) :
    a.Compares s t P D δ (a.symbol.meaning b P D δ) :=
  Proofs.comparison s t a P D b δ

/-- Compare the two model readings directly, even when the input and
output have different dimensions. No Standard preparation is needed. -/
theorem Conversion.targets (a : Conversion) (P : Profile) (D : TypeModel) (b : Backend)
    (V : HOL4.FromLem.Family.Vocabulary a.symbol.scheme.arity) (δ : TyEnv a.symbol.scheme.arity) :
    letI := P.types D
    let e := a.symbol
    let hol := HOL4.FromLem.Family.read V e.body e.name (model b P D) δ
    let isa := ToIsabelle.value (ToIsabelle.encodeTable (model b P D)) e.body δ
    a.Compares s t P D δ hol ∧
      a.Compares s t P D δ ((ToIsabelle.nativeEquiv (P.types D) δ _).symm isa) := by
  dsimp only
  erw [HOL4.FromLem.Family.read_eq, ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable,
    Equiv.symm_apply_apply, Symbol.eval]
  exact ⟨comparison s t a P D b δ, comparison s t a P D b δ⟩

/-- Recover the installed symbol and compare both target interpretations
with the checked Word bodies at every type assignment. -/
theorem Conversion.standard {u inputs sc span name ty} (a : Conversion) (d : Standard.Linked u inputs)
    (job : Job.install sc ⟨span, .spec name none ty⟩ a.symbol.publication ∈ d.development.files.jobs)
    (found : find? u (sc.key name.val) = some a.symbol) :
    let P := Standard.wordProfile d.prepared.size
    let D := d.prepared.types
    let v := d.development.world.frame
    let e := a.symbol
    ∃ (hd : v.types = P.types D) (c : v.frag.Const e.scheme),
      v.lookup e.key = some ⟨_, c⟩ ∧
      ∀ δ : TyEnv e.scheme.arity, ∃ f : @Val _ (P.types D) δ e.scheme.body,
        a.Compares s t P D δ f ∧
        (∀ V, HEq (HOL4.FromLem.Family.read V (.global ⟨_,c,Ty.param⟩) e.name (v.runtimeAt hd) δ) f) ∧
        HEq ((ToIsabelle.nativeEquiv (P.types D) δ _).symm
          (ToIsabelle.value (ToIsabelle.encodeTable (v.runtimeAt hd)) (.global ⟨_,c,Ty.param⟩) δ)) f :=
  Proofs.standard s t a d job found

end Transfer
end Silmaril.Logic.Lem.Library.Word
