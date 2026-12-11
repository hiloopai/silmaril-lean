module

import Silmaril.Logic.Lem.Sugar.Examples.PPC.Thms
import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Kernel replay of the unsigned PPC filter with reduced imports -/

namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Tests
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

-- The function is machineDefUtils.lem:63–67 at rems-project/lem
-- 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. Copyright 2010, 2011 INRIA,
-- Susmit Sarkar, Peter Sewell and Jade Alglave. See NOTICES/Lem/LICENSE.
private def libs := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "set.lem" => "open import Basic_classes
val insert : forall 'a. SetType 'a => 'a -> set 'a -> set 'a",
  "set_helpers.lem" => "val fold : forall 'a 'b. ('a -> 'b -> 'b) -> set 'a -> 'b -> 'b",
  "pervasives_extra.lem" => "include import Set_helpers Set Basic_classes"]

private def files := libs.append (lem_files% [
  "machineDefUtils.lem" => "open import Pervasives_extra
let set_filter f xs =
  Set_helpers.fold
    (fun x k ->
      if f x then Set.insert x k else k)
    xs {}"])

-- Compare the same saved body against a template with the branches
-- exchanged. The public subject, primitive lookups and types are fixed.
private def reversed {D : TypeModel} {F : Fragment} {M : @Model D F} (i : Inputs M) :
    Body F signature :=
  let wrong : Term F ctx stepTy := .lam (.lam (Pattern.branch i.logic.data
    (.app (a := elt) (.var 3) (.var 1)) (.var 0) (lem_app% (insertOp i) [.var 4, .var 1, .var 0])))
  .lam (.lam (.lam (lem_app% (foldOp i)
    [wrong, .var 0, .app (i.codec.write (a := elt)) (.lam (.bool false))])))

private structure Replay (t : Surface.Target) (ss : Sources) where
  linked : Standard.Linked t ss
  cert : Verified linked.prepared (.refl _) linked.development
  mismatch : (Pattern.Partial.Linked.check? linked.development key
    (reversed (inputs linked.prepared (.refl _) linked.development cert.fold cert.insert))).isNone

private noncomputable def replay (t : Surface.Target) {ss : Sources} (fs : Shallow.Parsed ss) :
    Option (Replay t ss) :=
  match Standard.linkFiles t fs.val (profile := Standard.mathematical t) with
  | .error _ => none
  | .ok ⟨p, b⟩ =>
    match verify? p (.refl _) b with
    | none => none
    | some c =>
      if h : (Pattern.Partial.Linked.check? b key (reversed (inputs p (.refl _) b c.fold c.insert))).isNone then
        some ⟨⟨p, fs.val, fs.property, b⟩, c, h⟩
      else none

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

private noncomputable def checked :=
  (replay t files).get (by rcases on with rfl | rfl <;> lem_rfl)

example (δ : TyEnv 1) (d : Bool) (f : (δ 0).carrier → Bool)
    (xs : @Val _ (checked t on).linked.prepared.types δ xsTy)
    (fin : ((checked t on).linked.prepared.carriers.elts δ elt xs).Finite) (y : (δ 0).carrier) :
    y ∈ (checked t on).linked.prepared.carriers.elts δ elt ((checked t on).cert.code.ref.apply δ d f xs) ↔
      y ∈ (checked t on).linked.prepared.carriers.elts δ elt xs ∧ f y = true :=
  (checked t on).cert.mem (Library.Collections.Client.Schemas.standard _) δ d f xs fin y

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Tests
