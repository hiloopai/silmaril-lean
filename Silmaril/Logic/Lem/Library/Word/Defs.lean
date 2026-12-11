module

public import Silmaril.Logic.Lem.Library.Numbers.FixedTypes
public import Silmaril.Logic.Lem.Numeric.Word.Thms

@[expose] public section

/-! # Type parameters of the pinned Lem Machine_word library -/

namespace Silmaril.Logic.Lem.Library.Word

open Core

/-- Both `mword 'a` and `itself 'a` quantify over a type, not a numeric slot. -/
abbrev wordHead : TypeCtor := ⟨["Machine_word"], "mword", 1, 0⟩
abbrev itselfHead : TypeCtor := ⟨["Machine_word"], "itself", 1, 0⟩

abbrev mword {n} (a : Ty n) := Ty.named wordHead Fin.elim0 (fun _ => a)
abbrev itself {n} (a : Ty n) := Ty.named itselfHead Fin.elim0 (fun _ => a)
abbrev indexTy {n} (name : String) : Ty n := Scalar.atom ["Machine_word"] name

/-- The release declares ty1 through ty257 and these additional sizes. -/
def extraWidths : List Nat :=
  [288, 320, 352, 384, 416, 448, 480, 512, 640, 768, 896, 1024, 1152, 1280, 1408, 1536,
   1664, 1792, 1920, 2048, 2304, 2560, 2816, 3072, 3328, 3584, 3840, 4096, 4608, 6400,
   8192, 9216, 12800, 12544, 16384, 18432, 20736, 25088, 25600, 30976, 32768, 36864,
   41472, 43264, 50176, 51200, 57600, 61952, 65536, 73728, 86528, 100352, 115200, 131072, 262144]

def widths := List.range' 1 257 ++ extraWidths

/-- Phantom carriers in the shared source model. -/
def index (n : Nat) : HOL.Pointed := ⟨Fin (max 1 n), ⟨0, by omega⟩⟩

/-- A positive length interpretation and the nominal widths it can realize. -/
structure Profile where
  width : HOL.Pointed → Nat
  positive : ∀ a, 0 < width a
  admits : Nat → Bool
  size : ∀ n, 0 < n → admits n = true → width (index n) = n

/-- Executable at one fixed size. Only the corresponding width name is admitted. -/
def fixed (n : Nat) (pos : 0 < n) : Profile :=
  ⟨fun _ => n, fun _ => pos, (· == n), fun _ _ h => (beq_iff_eq.mp h).symm⟩

/-- Compute a candidate structurally so kernel replay can reduce a
nominal application. Six digits suffice for the release. Acceptance
still requires the full canonical name. -/
def widthCandidate (name : String) :=
  ((name.toList.drop 2).take 6).foldl (fun n c => 10*n + (c.toNat - '0'.toNat)) 0

def Profile.lookup (P : Profile) (name : String) : Option Nat := do
  let n := widthCandidate name
  guard (name == "ty" ++ toString n && n > 0 && (n ≤ 257 || extraWidths.contains n) && P.admits n)
  return n

/-- Leave other operators untouched. In particular this does not allocate a
datatype or declare any source name. -/
@[instance_reducible] def Profile.extend (P : Profile) (base : TypeModel) : TypeModel where
  interpret c := match c with
    | ⟨["Machine_word"], name, 0, 0⟩ =>
      match P.lookup name with
      | some n => fun _ _ => index n
      | none => base.interpret ⟨["Machine_word"], name, 0, 0⟩
    | ⟨["Machine_word"], "mword", 1, 0⟩ => fun _ a => ⟨BitVec (P.width (a (0 : Fin 1))), 0⟩
    | ⟨["Machine_word"], "itself", 1, 0⟩ => fun _ _ => ⟨Unit, ()⟩
    | d => base.interpret d

abbrev Profile.types (P : Profile) (base : TypeModel) := Numbers.FixedTypes.types (P.extend base)

theorem Profile.index_operator (P : Profile) (D : TypeModel) (name : String) (n : Nat)
    (h : P.lookup name = some n) :
    (P.types D).interpret (Scalar.head ["Machine_word"] name) = fun _ _ => index n := by
  change (match P.lookup name with
    | some k => fun _ _ => index k | none => D.interpret ⟨["Machine_word"], name, 0, 0⟩) = _
  rw [h]

end Silmaril.Logic.Lem.Library.Word
