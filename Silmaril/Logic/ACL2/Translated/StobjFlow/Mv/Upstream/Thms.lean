module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Thms
public import Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream.Source
public import Silmaril.Logic.ACL2.Translated.StobjFlow.Upstream.Thms

@[expose] public section

/-!
`(mv datum sil-toy)` returns over the existing SIL-TOY stobj, in ACL2's logical representation:
the proper list `(datum sil-toy)`, with the stobj in the position ACL2's `stobjs-out` records.
The signature, interpretation, guards, flow table and model law are those of
`StobjFlow.Upstream`.
-/

namespace Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream

open Standard Guards Source
open Silmaril.Logic.ACL2.Standard.FixedLayout
open StobjFlow.Upstream (signature interpretation guards flows stobjs recognizer tableLaw lowered
  stobjName readScalar_integer add_integers ofBool_ne_nil)

def peekBumpG := lowered peekBumpFormals peekBumpGuard rfl
def peekBumpB := lowered peekBumpFormals peekBumpBody rfl
def resetG := lowered resetFormals resetGuard rfl
def resetB := lowered resetFormals resetBody rfl

/-- ACL2's recorded output signature: an ordinary datum, then SIL-TOY. -/
theorem signatures : peekBumpStobjsOut = [none, some stobjName] ∧ resetStobjsOut = [none, some stobjName] ∧
    ValidMv [none, some stobjName] = true :=
  ⟨rfl, rfl, rfl⟩

theorem peekBump_flow : flowMv stobjs flows peekBumpStobjsOut peekBumpB = true := rfl

theorem reset_flow : flowMv stobjs flows resetStobjsOut resetB = true := rfl

theorem peekBump_verified : Verified interpretation guards peekBumpG peekBumpB := by
  intro env
  have body : obligation interpretation guards env peekBumpB =
      ((Toy.recognizes (env ⟨0, by decide⟩) && true) &&
        (((((((Object.integer 1).numberp && (Toy.readScalar (env ⟨0, by decide⟩)).numberp)) && true) &&
          (((Object.integer 1).binaryAdd (Toy.readScalar (env ⟨0, by decide⟩))).integerp &&
            Toy.recognizes (env ⟨0, by decide⟩))) && true) && true)) := rfl
  have guard : peekBumpG.eval interpretation env =
      Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [guard, ofBool_ne_nil] at h
  obtain ⟨k, hk⟩ := readScalar_integer h
  rw [body, h, hk, add_integers]
  rfl

theorem reset_verified : Verified interpretation guards resetG resetB := by
  intro env
  have body : obligation interpretation guards env resetB =
      (((Toy.recognizes (env ⟨0, by decide⟩) && true) && true) &&
        if (Toy.readScalar (env ⟨0, by decide⟩)).equal (Object.integer 0) = Object.nil then
          ((((Object.integer 0).integerp && Toy.recognizes (env ⟨0, by decide⟩)) && true) && true)
        else true) := rfl
  have guard : resetG.eval interpretation env = Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [guard, ofBool_ne_nil] at h
  rw [body, h]
  split <;> rfl

theorem recognized_of {formals : List Name} (single : formals = [stobjName])
    (env : Fin formals.length → Object) (h : Toy.recognizes (env ⟨0, by simp [single]⟩) = true) :
    Recognized stobjs recognizer env := by
  subst single
  intro i _
  have : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (by simp))
  subst this
  exact h

/-- The multiple-value contract: from a recognized SIL-TOY, guarded execution succeeds with the
logical value `(old-scalar new-stobj)`, whose `(mv-nth 1 ...)` is a recognized SIL-TOY. -/
theorem peekBump_contract (env : Fin peekBumpFormals.length → Object)
    (h : Toy.recognizes (env ⟨0, by decide⟩) = true) :
    guarded interpretation guards env peekBumpB = some (peekBumpB.eval interpretation env) ∧
      MvResult recognizer peekBumpStobjsOut (peekBumpB.eval interpretation env) ∧
      Toy.recognizes ((Object.integer 1).mvNth (peekBumpB.eval interpretation env)) = true ∧
      peekBumpB.eval interpretation env =
        Object.ofList [Toy.readScalar (env ⟨0, by decide⟩),
          Toy.writeScalar ((Object.integer 1).binaryAdd (Toy.readScalar (env ⟨0, by decide⟩)))
            (env ⟨0, by decide⟩)] := by
  have obligations := (peekBump_verified env).2 (by
    show Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) ≠ Object.nil
    rw [h]; decide)
  have := mv_contract interpretation guards flows stobjs recognizer tableLaw peekBumpStobjsOut
    peekBump_flow (recognized_of rfl env h) obligations
  exact ⟨this.1, this.2, mvNth_recognized recognizer this.2 1 rfl, rfl⟩

theorem reset_contract (env : Fin resetFormals.length → Object)
    (h : Toy.recognizes (env ⟨0, by decide⟩) = true) :
    guarded interpretation guards env resetB = some (resetB.eval interpretation env) ∧
      MvResult recognizer resetStobjsOut (resetB.eval interpretation env) ∧
      Toy.recognizes ((Object.integer 1).mvNth (resetB.eval interpretation env)) = true := by
  have obligations := (reset_verified env).2 (by
    show Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) ≠ Object.nil
    rw [h]; decide)
  have := mv_contract interpretation guards flows stobjs recognizer tableLaw resetStobjsOut
    reset_flow (recognized_of rfl env h) obligations
  exact ⟨this.1, this.2, mvNth_recognized recognizer this.2 1 rfl⟩

/-! Rejections. -/

/-- The four candidate signatures of two values over SIL-TOY. -/
def candidates : List (List (Option Name)) :=
  [[none, none], [none, some stobjName], [some stobjName, none], [some stobjName, some stobjName]]

def twiceB := lowered twiceFormals twiceBody rfl
def mixedB := lowered mixedFormals mixedBody rfl
def listedB := lowered listedFormals listedBody rfl

/-- The three MV misuses ACL2's translator rejected match no two-value signature: the stobj
returned twice, the stobj in different positions in the two IF branches, and the stobj inside a
CONS. -/
theorem misuses_rejected :
    candidates.all (fun outs => !(ValidMv outs && flowMv stobjs flows outs twiceB)) = true ∧
      twiceAdmitted = false ∧
    candidates.all (fun outs => !(ValidMv outs && flowMv stobjs flows outs mixedB)) = true ∧
      mixedAdmitted = false ∧
    candidates.all (fun outs => !(ValidMv outs && flowMv stobjs flows outs listedB)) = true ∧
      listedAdmitted = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An admitted body checked against the wrong signature, with the stobj and the datum swapped,
is rejected. -/
theorem wrong_position :
    flowMv stobjs flows [some stobjName, none] peekBumpB = false ∧
      flowMv stobjs flows [some stobjName, none] resetB = false :=
  ⟨rfl, rfl⟩

end Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream
