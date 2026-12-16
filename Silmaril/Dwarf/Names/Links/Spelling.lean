module

public import Silmaril.Dwarf.Names.Links.Units

/-! # Names inherited through DW_AT_specification and DW_AT_abstract_origin -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Links
open Info

def origins (d : Die) : List Attribute :=
  d.attrs.filter fun a => a.name == 0x47 || a.name == 0x31

/-- Local attributes take precedence. A missing attribute can be inherited
along an unambiguous finite chain. Interpret strings at their source. -/
inductive Effective (ctx : Info.Context) (attr : Nat) : Target → Option (List UInt8) → Prop
  | direct {t a bs} (localAttr : t.die.attribute attr = some a)
      (value : StringValue ctx t.owner a bs) : Effective ctx attr t (some bs)
  | absent {t} (missing : t.die.attribute attr = none)
      (last : origins t.die = []) : Effective ctx attr t none
  | via {t a r u bs} (missing : t.die.attribute attr = none)
      (edge : origins t.die = [a]) (ref : a.reference? = some r)
      (dest : Resolved ctx.catalog t.owner.header.id r u)
      (inherited : Effective ctx attr u bs) : Effective ctx attr t bs

def effective (ctx : Info.Context) (attr : Nat) (t : Target) :
    Nat → Result (Option (List UInt8))
  | 0 => .error (.invalid "name inheritance limit")
  | k + 1 =>
    match t.die.attribute attr with
    | some a => do return some (← ctx.string t.owner a)
    | none => match origins t.die with
      | [] => .ok none
      | [a] => match a.reference? with
        | none => .error (.invalid "name origin")
        | some r => do
          let u ← ctx.catalog.resolve t.owner.header.id r
          effective ctx attr u k
      | _ => .error (.ambiguous "name origin")

def anonymous : List UInt8 := "(anonymous namespace)".toUTF8.data.toList

/-- Only v5 subprograms and inlined subroutines have a linkage-name alias. -/
def spellings (v : Version) (tag : Nat) (name linkage : Option (List UInt8)) : List (List UInt8) :=
  match name with
  | none => if v == .v5 && tag == 0x39 then [anonymous] else []
  | some n =>
    if v == .v5 && (tag == 0x2e || tag == 0x1d) then n :: linkage.toList else [n]

def Spells (ctx : Info.Context) (v : Version) (t : Target) (bs : List UInt8) : Prop :=
  ∃ n l, Effective ctx 0x03 t n ∧ Effective ctx 0x6e t l ∧ bs ∈ spellings v t.die.tag n l

def checkName (ctx : Info.Context) (v : Version) (t : Target) (bs : List UInt8)
    (fuel : Nat) : Result Unit := do
  let n ← effective ctx 0x03 t fuel
  let l ← effective ctx 0x6e t fuel
  if bs ∈ spellings v t.die.tag n l then return ()
  throw (.mismatch "indexed spelling")

end Silmaril.Dwarf.Names.Links
