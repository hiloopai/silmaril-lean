module

import Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs
meta import Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs

/-! # A supply protects qualified operators without publishing any spelling -/

namespace Silmaril.Logic.Lem.Standard.Opaque
open Core Elaboration
open Elaboration.Opaque (Client)
open BasicTypedefs (carrier)

private def atom := carrier "t24" ⟨Nat, 0⟩

private def accepts (t : Surface.Target) (text : String) (cs : List Client := [atom]) : Bool :=
  let src := [("basic_typedefs.lem", text)]
  (parseSources src).toOption.any fun fs =>
    (Standard.Opaque.prepare t fs cs).toOption.any fun p =>
      (linkFilesWith _ _ (hooks p.val cs p.property p.val.hooks) fs).toOption.any fun b =>
        published cs b.exports && b.separated

private def wrap : Client :=
  ⟨{ atom.head with arity := 1 }, fun _ δ => δ 0, fun _ => none⟩

private def protectedHead (c : TypeCtor) : Client :=
  ⟨c, fun _ _ => ⟨Bool, false⟩, fun _ => none⟩

#guard [Surface.Target.hol, .isabelle].all fun t =>
  accepts t "type t24 and box = Box of t24" &&
  accepts t "type t24 'a and box = Box of t24 bool" [wrap] &&
  !(Standard.linkSources t [("basic_typedefs.lem", "type t24")]).isOk &&
  !accepts t "type t24" [] &&
  !accepts t "type t24" [atom, atom] &&
  !accepts t "type t24" [atom, wrap] &&
  !accepts t "type t24 'a" &&
  !accepts t "type t24 = bool" &&
  !accepts t "type x = bool" &&
  !accepts t "type t24 and missing" &&
  !accepts t "type t24 type t24" &&
  !accepts t "module N = struct type t24 end" &&
  !accepts t "type t24 val f : t24 -> nat let f x = x"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  !(Standard.Opaque.prepare t [] [protectedHead Library.Collections.mapHead]).isOk &&
  !(Standard.Opaque.prepare t [] [protectedHead { atom.head with numArity := 1 }]).isOk &&
  !(Standard.Opaque.prepare t [] [{ atom with token := fun _ => some "nat" }]).isOk

private def printer := "type t24 declare hol target_rep type t24 = `num`"

#guard !accepts .hol printer && accepts .isabelle printer

end Silmaril.Logic.Lem.Standard.Opaque
