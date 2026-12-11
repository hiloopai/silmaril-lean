module

public import Silmaril.Logic.HOL4.FromLem.Word.Thms

@[expose] public section

/-! # The imported signed word conversion and its two Num clients -/

namespace Silmaril.Logic.HOL4.FromLem.Word.Signed

variable {O : TypeOps} (H : Families O)

/-- Use the source sign bit above its width. -/
def select (k l : Nat) (i : Fin (2 ^ l)) : Fin (2 ^ k) :=
  if lo : i.val < 2 ^ k then ⟨i.val, lo⟩ else msbIndex k

/-- The bounded coordinate law from wordsTheory.sw2sw. -/
def Law (k l : Nat) (f : Vector H k → Vector H l) : Prop :=
  ∀ x i, get H l (f x) i = get H k x (select k l i)

def resize (k l : Nat) (x : Vector H k) : Vector H l :=
  (Equiv.cast (word_carrier H l).symm)
    (fun i => get H k x (select k l (ord H l i)))

theorem resize_law (k l : Nat) : Law H k l (resize H k l) := by
  intro x i
  simp only [get, resize, Equiv.cast_apply, cast_cast, cast_eq, Equiv.apply_symm_apply]

/-- One imported declaration. Its arguments are the two index types. -/
def key : QName := ⟨"words", "sw2sw"⟩

def scheme (O : TypeOps) : Scheme (ops O) :=
  ⟨2, .arr (cartTy (.var 0)) (cartTy (.var 1)), by change ∀ i : Fin 2, i ∈ [0, 1]; decide⟩

def args (O : TypeOps) (k l : Nat) : Fin 2 → Ty (ops O) 0 :=
  ![indexTy O k, indexTy O l]

def ref {S : Signature (ops O)} (h : S.lookup key = some (scheme O)) (k l : Nat) :
    Term S [] (.arr (wordTy O k) (wordTy O l)) :=
  .const ⟨key, scheme O, args O k l⟩ h

variable (m : @HOL.TermModel _ _ (families H).toHOL)
  {S : Signature (ops O)} (decl : S.lookup key = some (scheme O)) (k l : Nat)

noncomputable def native : Vector H k → Vector H l :=
  (ref decl k l).closed ((KernelModel.mk (families H) m).restrict S)

def Matches (g : BitVec (2 ^ k) → BitVec (2 ^ l)) : Prop :=
  letI := (families H).toHOL
  letI := m
  ∀ ν : HOL.FreeEnv (Symbol (ops O)),
    ∃ f, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (ref decl k l).lower.tm
      (Fam.arr (wordTy O k) (wordTy O l)).lower f ∧ ∀ x, f (bits H k x) = bits H l (g x)

/-- A fresh import over any existing parent interpretation. -/
def name (free : S.lookup key = none) : FreshName S := ⟨key, by decide, free⟩

def wrapper (f : FreshName S) : Definition S :=
  ⟨f.key, f.external, f.fresh, .ground (.arr (wordTy O k) (wordTy O l)), ref decl k l⟩

def fresh (O : TypeOps) : FreshName (Signature.empty (ops O)) := name rfl
def sig (O : TypeOps) := (fresh O).declare (scheme O)
theorem visible (O : TypeOps) : (sig O).lookup key = some (scheme O) := (fresh O).declared _

/-- The result width indexes the two opposite directions. -/
def input : Width → Width
  | .w32 => .w64
  | .w64 => .w32

def clientKey : Width → QName
  | .w32 => ⟨"casts", "narrow"⟩
  | .w64 => ⟨"casts", "widen"⟩

def clientName (O : TypeOps) (w : Width) : FreshName (sig O) :=
  ⟨clientKey w, by cases w <;> decide, by cases w <;> rfl⟩

def client (O : TypeOps) (w : Width) : Definition (sig O) :=
  wrapper (visible O) (input w).level w.level (clientName O w)

def keys := [key, clientKey .w32, clientKey .w64]

end Silmaril.Logic.HOL4.FromLem.Word.Signed
