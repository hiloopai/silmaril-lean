module

import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Sugar.Adapter.Standard
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Sugar.Adapter.Standard

/-! The pinned collection examples use a single ground numeral interpretation.
This fixture admits a numeral only at an independently determined nat type. -/

open Silmaril.Logic.Lem Core Elaboration

private abbrev carriers := TypeModel.unit.bind Sugar.Sets.head Sugar.Sets.meaning

private inductive Natural (f : Frame) {n d : Nat} (Γ : Ctx n d) :
    Surface.ExprNode → (a : Ty n) → Term f.frag Γ a → Prop where
  | numeral {raw k t} : (∀ δ ρ, @Term.eval _ f.types _ f.runtime δ _ _ _ t ρ = k) →
      Natural f Γ (.lit (.num raw k)) .nat t

private def literals (target : Surface.Target) : Rules where
  target
  expression f _ _ _ Γ := Natural f Γ

private def numbers {D : TypeModel} (target : Surface.Target) : Elaboration.Adapter (literals target) D :=
  fun _ c => {
    expression w hr _ ns ps _ ls Γ src hint :=
      match src, hint with
      | ⟨_, .lit (.num raw k)⟩, some .nat =>
        let _ := w.types
        let i := w.dataIncludes hr rfl
        let t : Term _ Γ .nat := (Data.numeral k).map i.hom
        have h : Natural w.frame Γ (.lit (.num raw k)) .nat t :=
          .numeral fun δ ρ => (i.eval δ (Data.numeral k) ρ).trans rfl
        some (.ok ⟨.nat, Checked.adapt t hr (c.rules.2.1 _ ns ps ls _ _ _ _ h)⟩)
      | _, _ => none }

private def probes {r inputs} (d : DevelopmentWith r carriers inputs) : Check (List (List Bool)) := do
  let name := fun s => ({span := default, val := s} : Surface.Name)
  let _ := carriers
  let M : Model d.world.frag := d.world.runtimeAt d.files.extension.types_eq
  [52,54,55,56].mapM fun (n : Nat) => do
    let e ← d.exported ⟨name "Sample", [name ("test" ++ toString n)]⟩ (Sugar.Sets.ty .nat)
    let p : Nat → Bool := cast (Sugar.Sets.carrier (Sugar.Sets.realizes_bind TypeModel.unit) Fin.elim0 .nat)
      (e.term.value M Fin.elim0)
    return [0,1,2,3].map p

-- The second unrestricted binder in test58 has no use that fixes its type.
private def profile : Sugar.Adapter.Profile where
  hints _ _ src x :=
    match src.val with
    | .quant false [.name _, .name unused] _ => if x == unused then some .bool else none
    | _ => none

private def check (target : Surface.Target) (source : String) : Bool :=
  let c := Sugar.Adapter.standard target (Sugar.Sets.realizes_bind TypeModel.unit) profile
  let hooks := ((numbers target).combine c rfl).hooks
  let results := (linkSourcesWith _ _ hooks [("sample.lem", source)]).bind fun d =>
    (probes d.development).map fun sets => (d.development.claims.map Claim.run, sets)
  let one := [false,true,false,false]
  let both := [false,true,true,false]
  results.toOption == some ([true,true,true,false,true,false,false,true,true,true,true,true], [both,one,one,both])

-- No custom hooks for the Maybe blocks. The standard linker installs the
-- instances and interprets the two scalar declarations at their exact keys.
private def imports : Sources := [
  ("pervasives_extra.lem", "type maybe 'a = Nothing | Just of 'a"),
  ("num.lem", "
    class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
    val natFromNumeral : numeral -> nat
    instance (Numeral nat) let fromNumeral n = natFromNumeral n end
    val natAdd : nat -> nat -> nat
    class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
    instance (NumAdd nat) let (+) = natAdd end")]

private def blocks (target : Surface.Target) (source : String) (keys : List String) :
    Check (List (List Nat)) :=
  (Standard.linkSources target (("blocks.lem", source) :: imports)).bind fun linked => do
    let d := linked.development
    let _ := d.world.types
    let name := fun s => ({span := default, val := s} : Surface.Name)
    keys.mapM fun key => do
      let e ← d.exported ⟨name "Blocks", [name key]⟩ (.list .nat)
      return e.term.value d.world.runtime Fin.elim0

private def rejection (target : Surface.Target) (source : String) : Option String :=
  match Standard.linkSources target (("blocks.lem", source) :: imports) with
  | .error e => if e.span.start.file == "blocks.lem" then some e.message else none
  | .ok _ => none

-- The pattern scheme constrains the initially empty or polymorphic
-- domain. Only the shared resolver may interpret the constructor.
private def imported (target : Surface.Target) : Check (List Bool) :=
  let client := "open import Pervasives_extra module X = Pervasives_extra
    assert empty : exists (X.Just b MEM []). b
    assert skip : forall (Just b IN {Nothing}). b
    assert hit : exists (Just b IN {Nothing;Just true}). b"
  (Standard.linkSources target imports).bind fun base =>
    (Standard.linkAfter base [("client.lem", client)]).map fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t => (imported t).toOption == some [false, true, true]

-- A later use can fix the type of an overloaded numeral in an earlier
-- tuple even when the second name is subsequently shadowed.
private def numbered := "open import Num
  module L = struct
    type t 'a = list 'a
    val return : forall 'a. 'a -> list 'a
    let return x = [x]
    val bind : forall 'a 'b. list 'a -> ('a -> list 'b) -> list 'b
    let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]
  end
  val values : list nat
  let values = do L (x,y) <- [(1,true);(2,false)]; z <- [x];
    y <- [if y then 3 else z]; in [x;y;z] end"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (blocks t numbered ["values"]).toOption == some [[1,3,1,2,2,2]]

-- A rigid result fixes the argument of a polymorphic head. A constant
-- result supplies no evidence for an otherwise ambiguous numeral.
private def boxed := "open import Num
  val box : forall 'a. 'a -> list 'a
  let box x = [x]
  val pairs : list (nat * bool)
  let pairs = box (1,true)
  val values : list nat
  let values = [n | forall ((n,b) MEM pairs) | b]"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (blocks t boxed ["values"]).toOption == some [[1]] &&
  (rejection t (boxed.replace "(1,true)" "(true,1)")).isSome &&
  (rejection t "open import Num let ignore x = true assert bad : ignore 1").isSome

-- String_extra.lem:138. The selected inline body returns EQ even for
-- different strings. Its declared type constrains both outer parameters.
private def comparison : Sources := [
  ("basic_classes.lem", "
    type ordering = LT | EQ | GT
    let orderingIsLess r = (match r with LT -> true | _ -> false end)"),
  ("string_extra.lem", "open import Basic_classes
    val stringCompare : string -> string -> ordering
    let inline stringCompare x y = EQ
    let stringLess x y = orderingIsLess (stringCompare x y)
    assert less : stringLess \"a\" \"b\"")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((Standard.linkSources t comparison).map fun d => d.development.claims.map Claim.run).toOption ==
    some [false]
