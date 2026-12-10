module

public import Silmaril.Logic.Lem.Core

/-! # A polymorphic declaration, failed applications and a kernel certificate -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core.Examples

def base := Data.fragment.sum Lists.fragment

local instance : TypeModel := TypeModel.unit

def model : Model base := Data.model.sum Lists.model

abbrev lengthScheme : Scheme := ⟨1, .arr (.list (.param 0)) .nat⟩

/-- The element is ignored. The accumulator changes by one per constructor. -/
def lengthBody : Term base Fin.elim0 lengthScheme.body :=
  lem_app% ((Lists.foldr (.param 0) .nat).map Hom.right)
    [.lam (Data.succ.map Hom.left), (Data.numeral 0).map Hom.left]

def length (A : HOL.Pointed) : List A.carrier → Nat :=
  lem_value% model [A] lengthBody

theorem length_eq (A : HOL.Pointed) (xs : List A.carrier) :
    length A xs = xs.length := by
  change xs.foldr (fun _ k => Nat.succ k) 0 = xs.length
  induction xs <;> simp_all

inductive Extra : Scheme → Type where
  | length : Extra lengthScheme

def extra : Fragment := ⟨Extra⟩

def defs : Definitions base extra
  | _, .length => lengthBody

def lengthAt {n d : Nat} {Γ : Ctx n d} (a : Ty n) :
    Term (base.sum extra) Γ (.arr (.list a) .nat) :=
  .global ⟨lengthScheme, Sum.inr Extra.length, fun _ => a⟩

/-- An alternative implementation using Lean's library. -/
def target : Model extra
  | _, .length, _ => List.length

theorem target_eq : target = defs.model model := by
  funext s c δ
  cases c
  exact funext fun xs => (length_eq (δ 0) xs).symm

/-- Two instances of the same declaration under two nested binders. -/
def both : Term (base.sum extra) (Fin.elim0 : Ctx 0 0)
    (.arr (.list .bool) (.arr (.list .nat) (.prod .nat .nat))) :=
  .lam (.lam (lem_app% (((Data.pair .nat .nat).map Hom.left).map Hom.left)
    [.app (lengthAt .bool) (.var 1), .app (lengthAt .nat) (.var 0)]))

def lengths : List Bool → List Nat → Nat × Nat :=
  lem_value% (defs.extend model) [] both

example : lengths [true, false] [42] = (2, 1) := rfl

theorem lengths_eq (xs : List Bool) (ys : List Nat) :
    lengths xs ys = (xs.length, ys.length) := by
  unfold lengths Definitions.extend
  rw [← target_eq]
  rfl

example : lengthBody.erase.check Fin.elim0 .bool = none := rfl

example : both.erase.infer Fin.elim0 = some ⟨_, both⟩ := both.infer_erase

-- Reject a non-function and an argument of the wrong list type.
example : (Linked.app (.bool true) (.bool false) : Linked base 0 0).infer Fin.elim0 = none :=
  rfl

def wrongInstance : Linked (base.sum extra) 0 0 :=
  let f := lengthAt (Γ := Fin.elim0) .bool
  let xs := ((Lists.nil (Γ := Fin.elim0) .nat).map Hom.right).map Hom.left
  .app f.erase xs.erase

example : wrongInstance.infer Fin.elim0 = none := rfl

example (a : Ty 0) : ¬ HasType _ Fin.elim0 wrongInstance a := by
  intro h
  obtain ⟨_, e⟩ := hasType_iff_infer.mp h
  cases e

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d}

/-- Convert an arbitrary Boolean hypothesis by a kernel beta step. -/
def letProof (p : Term F Γ .bool) :
    HOL.Proves (ToHOL.ctx F Γ) [ToHOL.term p.erase]
      (ToHOL.term (p.letIn (.var 0)).erase) :=
  let hp := ToHOL.typed p.erase_typed
  let hs : HOL.TypedHyps (ToHOL.ctx F Γ) [ToHOL.term p.erase] := by
    simpa [HOL.TypedHyps, ToHOL.ty] using hp
  let eq : HOL.openBound (.bv 0) (ToHOL.term p.erase) = ToHOL.term p.erase := by
    simp [HOL.openBound, HOL.instantiate]
  .convert hs (.symm (.beta (.bv 0) _ .boolTy (.bv .boolTy rfl) hp (eq.symm ▸ hp)))
    (.hyp hs (by simp [eq]))

theorem letEntails (p : Term F Γ .bool) :
    Silmaril.Inst.Institution.Entails institution (S := F) ({p.close} : Set (Sentence F))
      (p.letIn (.var 0)).close := by
  have e : {q : Sentence F | q ∈ [p.close]} = {p.close} := by ext; simp
  rw [← e]
  exact ToHOL.entails_of_proves (ps := [p]) (q := p.letIn (.var 0)) (letProof p)

end Silmaril.Logic.Lem.Core.Examples
