module

public import Silmaril.Logic.Lem.Datatype.Simple.Thms

@[expose] public section

/-! Compare computed constructor layouts by their finite tables. -/

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype

open Silmaril.Logic Silmaril.Logic.Lem
open Lem.Datatype

def entries {H} (l : Layout H) := List.ofFn l.field

private theorem layout_inj {H} : Function.Injective (entries (H := H)) := by
  rintro ⟨n, f⟩ ⟨m, h⟩ eq
  have e : n = m := by simpa [entries] using congrArg List.length eq
  subst m
  cases List.ofFn_inj.mp eq
  rfl

def shape {H} : Body H → Option (List String × List (List (Field H)))
  | .variant ns bs => some (ns, List.ofFn (fun i => entries (bs i)))
  | .record .. => none

theorem same_group (decl : Core.Datatype.Decl) (g : Group (Lem.Datatype.Simple.header decl))
    (eq : shape (g.body (Lem.Datatype.Simple.root decl)) =
      shape ((Simple.group decl).body (Lem.Datatype.Simple.root decl))) : g = Simple.group decl := by
  cases g with
  | mk body =>
    apply congrArg Lem.Datatype.Group.mk
    funext i
    have : i = Lem.Datatype.Simple.root decl := Fin.eq_zero i
    subst i
    change shape (body _) = _ at eq
    cases h : body (Lem.Datatype.Simple.root decl) with
    | record => rw [h] at eq; cases eq
    | variant ns bs =>
      rw [h] at eq
      have ⟨names, fields⟩ := Prod.mk.inj (Option.some.inj eq)
      subst ns
      apply congrArg (Body.variant _)
      exact funext fun j => layout_inj (congrFun (List.ofFn_inj.mp fields) j)

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype
