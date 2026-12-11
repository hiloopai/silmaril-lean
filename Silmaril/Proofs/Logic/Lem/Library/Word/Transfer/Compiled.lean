module

public import Silmaril.Logic.Lem.Library.Word.Transfer.Defs
public import Silmaril.Logic.Lem.Library.Word.StandardValues
import Silmaril.Logic.Lem.Library.Word.Bodies.DivisionLaws
import Silmaril.Logic.Lem.Library.Word.Bodies.CombineLaws
import Silmaril.Proofs.Logic.Lem.Library.Word.Transfer.Sequence

public section
namespace Silmaril.Logic.Lem.Library.Word.Transfer.Proofs
open Core Bodies Elaboration

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  {n m : Nat} (hn : 0 < n) (x : BitVec n)

theorem represent_project (hn : 0 < n) (v : Den base seq) :
    represent s t (project s t n v) = Compiled.resizeBitSeq s t (option s .nat (some n)) v := by
  obtain ⟨y, rfl⟩ := (iso s).surjective v
  erw [represent, project, readSeq_eq, writeSeq_eq, resize_eq, Word.Proofs.resize_eq_write y hn]
  rfl

theorem repr_canonical (hn : 0 < n) :
    represent s t x = iso s ((BitSeq.machineEquiv hn).symm x).val := by
  erw [represent, writeSeq_eq]
  change _ = iso s (BitSeq.fromInteger (some n) x.toInt).clean
  simp only [BitSeq.fromInteger, Word.Proofs.resize_clean]
  rfl

theorem exact_iff (hn : 0 < n) (y : BitSeq) :
    represent s t (project s t n (iso s y)) = iso s y ↔ y.len = some n ∧ y.clean = y := by
  rw [repr_canonical _ _ _ hn, (iso s).injective.eq_iff]
  constructor
  · intro e
    rw [← e]
    exact ((BitSeq.machineEquiv hn).symm _).property
  · intro h
    rw [project, readSeq_eq]
    let u : BitSeq.Canonical (some n) := ⟨y,h⟩
    exact congrArg Subtype.val ((BitSeq.machineEquiv hn).symm_apply_apply u)

theorem no_zero_equivalence : ¬ Nonempty (BitSeq.Canonical (some 0) ≃ BitVec 0) := by
  rintro ⟨e⟩
  let f := BitSeq.zeroEquiv.symm.trans e
  have eq : f true = f false := BitVec.eq_of_getLsbD_eq (by omega)
  cases f.injective eq

theorem read_represent (hn : 0 < n) : readSeq s t (represent s t x) = x.toInt := by
  erw [represent, read_write_finite s t _ hn, BitVec.ofInt_toInt]

theorem project_resize (hn : 0 < n) (v : Den base seq) :
    project s t n (Compiled.resizeBitSeq s t (option s .nat (some n)) v) = project s t n v := by
  rw [← represent_project s t hn]
  unfold project
  rw [read_represent _ _ _ hn, BitVec.ofInt_toInt]

theorem recast_eq (hn : 0 < n) (hm : 0 < m) : recast s t m x = x.signExtend m := by
  rw [recast, project_resize s t hm, project, read_represent _ _ _ hn]
  rfl

theorem from_bits (hn : 0 < n) :
    (toList s t n (represent s t x)).reverse = toBl x := by
  let y := BitSeq.fromInteger (some n) x.toInt
  have h : y.clean = y := Word.Proofs.resize_clean ..
  have r := toList_machine s t y (BitSeq.fromInteger_finite x.toInt hn).1
  rw [h, BitSeq.machine, BitSeq.machine_roundtrip hn x] at r
  erw [represent, writeSeq_eq]; exact r

theorem comparison (a : Conversion) (P : Profile) (D : TypeModel) (b : Backend)
    (δ : TyEnv a.symbol.scheme.arity) :
    a.Compares s t P D δ (a.symbol.meaning b P D δ) := by
  cases a
  case readSigned => exact fun x => read_represent s t x (P.positive _)
  case readUnsigned =>
    intro x
    rw [read_represent s t x (P.positive _)]
    exact Word.Proofs.unsigned_iff x
  case inject =>
    intro i n
    erw [project, read_write_finite s t i (P.positive _), BitVec.ofInt_toInt]
    rfl
  case bits => exact fun x => from_bits s t x (P.positive _)
  case castSigned => exact fun _ x => recast_eq s t x (P.positive _) (P.positive _)
  case castUnsigned =>
    intro dict x
    rw [recast_eq s t x (P.positive _) (P.positive _)]
    exact Word.Proofs.casts_iff x _
  case bitwise op =>
    cases op with
    | logic o => exact fun x y => Bitwise.project_eq s t o _ x y
    | neg =>
      intro x n
      obtain ⟨y,rfl⟩ := (iso s).surjective x
      simp only [invert_eq, project, readSeq_eq]
      exact BitSeq.complement_machine y n
    | shift k =>
      intro x i n v hx
      cases k <;> dsimp only [v] <;> simp only [shl_eq, shr_eq, shift_eq, project, readSeq_eq]
      case left => exact BitSeq.shiftLeft_iff x i hx (P.positive _)
      case right => exact BitSeq.shiftLogical_iff x i hx
      case arithmetic => exact BitSeq.shiftArithmetic_machine x i hx
  case signedDivision =>
    intro p x y n
    by_cases h : y.toInt = 0
    · rw [ite_eq_left h]
      have e : y = 0 := BitVec.toInt_inj.mp (h.trans BitVec.toInt_zero.symm)
      subst y
      exact Division.machine_zero_iff s p (P.positive _) x
    · rw [ite_eq_right h]
      exact Division.machine_iff s p (P.positive _) x y h

theorem standard {u inputs sc span name ty} (a : Conversion) (d : Standard.Linked u inputs)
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
          (ToIsabelle.value (ToIsabelle.encodeTable (v.runtimeAt hd)) (.global ⟨_,c,Ty.param⟩) δ)) f := by
  obtain ⟨hd,c,hc,law⟩ := standard_values d job found
  refine ⟨hd,c,hc,fun δ => ⟨_,comparison s t a _ _ d.prepared.backend δ,?_,?_⟩⟩
  · intro V
    erw [(law Ty.param δ).1 V]; exact cast_heq _ _
  · erw [(law Ty.param δ).2, Equiv.symm_apply_apply]; exact cast_heq _ _

end Silmaril.Logic.Lem.Library.Word.Transfer.Proofs
