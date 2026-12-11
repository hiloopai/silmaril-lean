module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Defs
import Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.Repr

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Coordinates.Proofs
open scoped Shallow

private theorem unique {n : Int} {b : Nat} {x : Rat} (nz : b ≠ 0) (cp : n.natAbs.Coprime b)
    (e : Rat.divInt n b = x) : n = x.num ∧ b = x.den := by
  have h : (⟨n,b,nz,cp⟩ : Rat) = x := Rat.mk_eq_divInt.trans e
  exact ⟨congrArg Rat.num h,congrArg Rat.den h⟩

public theorem hol_iff (z : Rat) (n : Rat → Int) (b : Rat → Nat) :
    hol z n b ↔ n = Rat.num ∧ b = Rat.den := by
  constructor
  · intro h
    have coord (x : Rat) : n x = x.num ∧ b x = x.den := by
      obtain ⟨nz,cp,e⟩ := h x
      apply unique nz cp
      rw [Rat.divInt_eq_div]
      exact (Rational.divide_nonzero Standard.holNumbers z _ _
        (show (b x : Rat) ≠ 0 from Nat.cast_ne_zero.mpr nz)).symm.trans e
    exact ⟨funext fun x => (coord x).1,funext fun x => (coord x).2⟩
  · rintro ⟨rfl,rfl⟩ x
    exact ⟨x.den_nz,x.reduced,Rational.reconstruct Standard.holNumbers z x⟩

public theorem isabelle_iff (p : Rat → Int × Int) :
    isabelle p ↔ p = fun x => (x.num,denominator x) := by
  constructor
  · intro h
    funext x
    obtain ⟨pos,cp,e⟩ := h x
    have abs : Int.ofNat (p x).2.natAbs = (p x).2 := Int.natAbs_of_nonneg (by omega)
    obtain ⟨a,b⟩ := unique (show (p x).2.natAbs ≠ 0 by omega) cp (abs.symm ▸ e)
    exact Prod.ext a (abs.symm.trans (congrArg Int.ofNat b))
  · rintro rfl x
    exact ⟨(show (0 : Int) < ↑x.den by have := x.den_nz; omega),x.reduced,Rat.num_divInt_den x⟩

set_option maxRecDepth 8192
public theorem numerator_eq : run false num = Rat.num := by lem_rfl
public theorem denominator_eq : run false den = Rat.den := by lem_rfl
public theorem pair_eq : run true pair = (fun (x : Rat) => (x.num,denominator x)) := by lem_rfl

public theorem ratN_visible : (Hol.declaration? num (.arr .rat .int)).isSome := by lem_rfl
public theorem ratD_visible : (Hol.declaration? den (.arr .rat .nat)).isSome := by lem_rfl

open Core Standard.VerifiedTargets.Emitted

private theorem term {t ss c xs} {d : Standard.Linked t ss} (o : Paired d c xs) :
    (Row.mk .projection xs).term? (t == .isabelle) .bool =
      some ((Native.closed (t == .isabelle) c).map (projection (t == .isabelle))) := by
  have e := o.read
  rw [Subject.decode, ((Subject.claim o.named).fields e).1, Option.bind_some] at e
  have hd := (read_exact e).1
  unfold Row.term?
  erw [hd,e]; rfl

public theorem projections {ss c xs} {d : Standard.Linked .hol ss} (o : Paired d c xs)
    (x : Hol.Resolved ⟨.projection,xs⟩ .bool) :
    num ∈ Lem.ToHOL.refs x.term ∧ den ∈ Lem.ToHOL.refs x.term := by
  rw [Option.some.inj (x.decoded.symm.trans (term o)),Lem.ToHOL.refs_map]
  constructor <;> apply List.mem_map_of_mem
  all_goals change _ ∈ Lem.ToHOL.refs (Native.closed false c)
  all_goals simp only [Native.closed,Native.body,Native.castInt,Native.g,Bool.false_eq_true,↓reduceIte,
    Lem.ToHOL.refs,List.mem_append,List.mem_singleton,or_true,true_or]

public theorem quotient {ss c xs rows} {d : Standard.Linked .isabelle ss} (o : Paired d c xs)
    (h : Row.mk .projection xs ∈ rows) : pair ∈ (Slots.used rows).instances := by
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_filterMap.mpr ⟨_,h,term o⟩,?_⟩
  rw [Lem.ToHOL.refs_map]
  apply List.mem_map_of_mem
  change _ ∈ Lem.ToHOL.refs (Native.closed true c)
  simp only [Native.closed,Native.body,Native.castInt,Native.g,↓reduceIte,
    Lem.ToHOL.refs,List.mem_append,List.mem_singleton,or_true,true_or]

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Coordinates.Proofs
