module

public import Silmaril.Logic.Isabelle.HOL.Native.Thms
public import Silmaril.Logic.Isabelle.Logics.HOLCF.Rules

@[expose] public section

/-! # A pointed-domain instance of Isabelle/HOLCF

HOLCF is a definitional development in HOL. We separate the signature,
class assumptions and definitions from the derived theorems exported as rules. -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open CategoryTheory Institution HOLLight
open Institution.Metatheory (HolSig)

universe u

def Law.sentence (l : Law) : Pure.Sentence signature := l.quote.{0}.sentence
def Rule.sentence (r : Rule) : Pure.Sentence signature := r.quote.{0}.sentence

/-- A declaration block takes effect only at signatures extending the entire instance. -/
def atInstance {α : Type} (sentence : α → Pure.Sentence signature) : Isabelle.Axioms where
  obj S := {p | ∃ (h : signature ≤ S) (i : α), p = (sentence i).map h}
  map f _ hp := by
    obtain ⟨h, i, rfl⟩ := hp
    exact ⟨h.trans f.le, i, rfl⟩

def definitions : Isabelle.Axioms := Isabelle.HOL.Native.theory ⊔ atInstance Law.sentence

/-- The object of the syntactic axiom category. -/
def axioms : Isabelle.Axioms := definitions ⊔ atInstance Rule.sentence

/-- Unfolding at any model universe. -/
abbrev inst := Isabelle.family.{u}.obj axioms

theorem definitions_le : definitions ≤ axioms := le_sup_left
theorem nativeHOL_le : Isabelle.HOL.Native.theory ≤ axioms := le_sup_left.trans definitions_le
theorem hol_le : Isabelle.HOL.axioms ≤ axioms := HOL.Native.includes.trans nativeHOL_le

def fromNativeHOL : family.{u}.obj HOL.Native.theory ⟶ inst.{u} :=
  family.map (homOfLE nativeHOL_le)

def fromHOL : Isabelle.HOL.inst.{u} ⟶ inst.{u} := family.map (homOfLE hol_le)

/-- Native model condition. It refers only to the chosen HOL symbol values
and the native domain operations. Other symbols of the signature are free. -/
def Interprets {S : HolSig} (M : HOLLight.Model.{u} S.sig) : Prop :=
  ∀ h : signature ≤ S, Nonempty (Representation (read (Metatheory.HOL.Model.reduct h M)))

def NativeModel (S : HolSig) := {M : HOLLight.Model.{u} S.sig // Interprets M}

/-- Use standard HOL sequent satisfaction in full-function domain models. -/
def nativeRoom (S : HolSig) : Room.{0, u + 1, u + 1} where
  Sen := Metatheory.HOL.Seq S
  Mod := Cat.of (Discrete (NativeModel.{u} S))
  Sat M s := HOLLight.Entails M.as.val s.hyps s.concl

def NativeModel.reduct {S T : HolSig} (h : S ≤ T) (M : NativeModel.{u} T) : NativeModel S :=
  ⟨Metatheory.HOL.Model.reduct h M.val, fun k => M.property (k.trans h)⟩

def nativeCorridor {S T : HolSig} (h : S ≤ T) : nativeRoom.{u} S ⟶ nativeRoom T where
  sen := Metatheory.HOL.Seq.map h
  mod := Discrete.functor fun M => Discrete.mk (NativeModel.reduct h M)
  sat M s := Metatheory.HOL.entails_reduct_iff h M.as.val s

/-- Signature extension and reduct in the native HOL sequent interpretation. -/
abbrev native : CoIns.{0, 0, 0, u + 1, u + 1} where
  Sign := HolSig
  I := {
    obj := nativeRoom
    map := fun f => nativeCorridor f.le
    map_id _ := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)
    map_comp _ _ := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _) }

end Silmaril.Logic.Isabelle.Logics.HOLCF
