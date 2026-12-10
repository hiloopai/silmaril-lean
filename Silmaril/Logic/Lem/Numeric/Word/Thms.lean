module

public import Silmaril.Logic.Lem.Numeric.Word.Defs
public import Silmaril.Logic.Lem.Numeric.Vector.Thms

/-! # Correspondence with LSB numbering and inclusive extraction -/

public section
namespace Silmaril.Logic.Lem.Numeric.Word

open Core (TypeModel Fragment Model TyEnv Env)

variable {w : Nat}

theorem bits_injective {x y : BitVec w} (h : bits x = bits y) : x = y :=
  BitVec.eq_of_getLsbD_eq fun i lt => congrFun h ⟨i, lt⟩

variable {T : TypeModel} {F : Fragment} {M : @Model (Vector.types T) F} {n d : Nat}
  {Γ : Core.Ctx n d} (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
  (δ : TyEnv n) (ρ : @Env _ _ (Vector.types T) δ Γ)

theorem eval_get (x : BitVec w) (i : Fin w) :
    letI := Vector.types T
    ((Vector.get Vector.bit w i).map V.hom).eval M δ ρ (bits x) = x.getLsbD i.val :=
  congrFun (Vector.eval_get V δ ρ Vector.bit w i) (bits x)

theorem eval_extract (x : BitVec w) (lo hi : Nat) (ordered : lo ≤ hi) (inside : hi < w) :
    letI := Vector.types T
    ((extract lo hi ordered inside).map V.hom).eval M δ ρ (bits x) = bits (x.extractLsb hi lo) := by
  simp only [extract, Vector.eval_sub]
  funext i
  simp [bits, Pattern.sliceIndex, i.isLt]

/-- The split and concatenation order of the library's `extract_concat_test`,
for every 16-bit input. The first argument of append supplies the high bits. -/
theorem extract_concat (x : BitVec 16) :
    x.extractLsb 15 11 ++ (x.extractLsb 10 4 ++ x.extractLsb 3 0) = x := by
  change x.extractLsb' 11 5 ++ (x.extractLsb' 4 7 ++ x.extractLsb' 0 4) = x
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₁ := 0) (len₁ := 4) rfl]
  exact BitVec.extractLsb'_append_extractLsb' (w := 5) (len := 11)

end Silmaril.Logic.Lem.Numeric.Word
