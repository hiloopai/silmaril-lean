module

public import Silmaril.SSA.Krishnaswami.Ord.Dominance.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Example.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Ordinary SSA: the example of ssa.md §3.4

The program of [SSA] Figure 3b, its block interfaces, and the dominance tree
`main{loop{body{}}}` with its derivation `Σ | ·; ret(nat) ⊢ D` (`Example.der`, `Example.derives`).
The tree `main{loop{}, body{}}` is not a derivation: it fails at `body`, which uses `i`
(`Example.not_derives_flat`).
-/

@[expose] public section

namespace SSA.Ord.Example

open Flow

/-- The instructions `ten, one : 1 → nat`, `lt : nat ⊗ nat → 1 + 1`, `add, mul : nat ⊗ nat → nat`. -/
inductive Op : Type
  | ten | one | lt | add | mul

/-- The signature of the example: one base type `nat` and the instructions `Op`, all pure. -/
def sig : Sig where
  Base := Unit
  POp := Op
  EOp := Empty
  psrc
    | .ten => .unit
    | .one => .unit
    | .lt => .prod (.base ()) (.base ())
    | .add => .prod (.base ()) (.base ())
    | .mul => .prod (.base ()) (.base ())
  ptrg
    | .ten => .base ()
    | .one => .base ()
    | .lt => .sum .unit .unit
    | .add => .base ()
    | .mul => .base ()
  esrc := nofun
  etrg := nofun

/-- `nat` -/
abbrev nat : sig.Ty := .base ()

/-- `nat ⊗ nat` -/
abbrev nn : sig.Ty := .prod nat nat

/-- `1 + 1` -/
abbrev bool : sig.Ty := .sum .unit .unit

/-- The blocks `loop(s : nat ⊗ nat)` and `body(u : 1)`. -/
abbrev N : Ctx sig := [nn, .unit]

/-- The exit `ret(nat)`. -/
abbrev L : Ctx sig := [nat]

/-- `loop` -/
abbrev loop : Lab N := ⟨nn, .z⟩

/-- `body` -/
abbrev body : Lab N := ⟨.unit, .s .z⟩

/-- `Γ'`: nothing for `main`, `n` for `loop`, and `o, i, a` for `body`. -/
def use : Option (Lab N) → Ctx sig
  | none => []
  | some ⟨_, .z⟩ => [nat]
  | some ⟨_, .s .z⟩ => [nat, nat, nat]

/-- `Δ`: `n, o` for `main`, `i, a, c` for `loop`, and `t, a'` for `body`. -/
def bnd : Option (Lab N) → Ctx sig
  | none => [nat, nat]
  | some ⟨_, .z⟩ => [nat, nat, bool]
  | some ⟨_, .s .z⟩ => [nat, nat]

/-- `J`: `loop` for `main`, `body, ret` for `loop`, and `loop` for `body`. -/
def jmp : Option (Lab N) → Ctx sig
  | none => [nn]
  | some ⟨_, .z⟩ => [.unit, nat]
  | some ⟨_, .s .z⟩ => [nn]

/-- The interfaces
```
main :  (·                                ⊣ n : nat, o : nat          ▷ loop(nat ⊗ nat))
loop :  (n : nat; s : nat ⊗ nat           ⊣ i : nat, a : nat, c : 1+1 ▷ body(1), ret(nat))
body :  (o : nat, i : nat, a : nat; u : 1 ⊣ t : nat, a' : nat         ▷ loop(nat ⊗ nat))
```
The scope of `body` is listed newest first: `a`, `i`, `o`. -/
def iface : Iface sig [] L where
  N := N
  use := use
  bnd := bnd
  jmp := jmp
  useName
    | some ⟨_, .z⟩, _, .z => .bnd none .z
    | some ⟨_, .s .z⟩, _, .z => .bnd (some loop) (.s .z)
    | some ⟨_, .s .z⟩, _, .s .z => .bnd (some loop) .z
    | some ⟨_, .s .z⟩, _, .s (.s .z) => .bnd none (.s .z)
  jmpName
    | none, _, .z => .blk .z
    | some ⟨_, .z⟩, _, .z => .blk (.s .z)
    | some ⟨_, .z⟩, _, .s .z => .exit .z
    | some ⟨_, .s .z⟩, _, .z => .blk .z

/-- The program
```
        let n = ten ();  let o = one ();
        br loop (o, o)
loop(s : nat ⊗ nat) :
        let (i, a) = s;  let c = lt (i, n);
        case c {ιl _. br body (); ιr _. br ret a}
body(u : 1) :
        let t = add (i, o);  let a' = mul (a, t);
        br loop (t, a')
```
-/
def prog : Prog iface where
  blk
    | none =>
        .pop (S := sig) Op.ten .unit (.pop (S := sig) Op.one .unit (.end_ (.br .z (.pair (.var .z) (.var .z)))))
    | some ⟨_, .z⟩ =>
        .letpair (.var .z)
          (.pop (S := sig) Op.lt (.pair (.var (.s .z)) (.var (.s (.s (.s .z)))))
            (.end_ (.case (.var .z) (.br .z .unit) (.br (.s .z) (.var (.s (.s .z)))))))
    | some ⟨_, .s .z⟩ =>
        .pop (S := sig) Op.add (.pair (.var (.s (.s .z))) (.var (.s (.s (.s .z)))))
          (.pop (S := sig) Op.mul (.pair (.var (.s (.s .z))) (.var .z))
            (.end_ (.br .z (.pair (.var (.s .z)) (.var .z)))))

/-- All the blocks. -/
abbrev all : Lab N → Prop := fun _ => True

/-- `D = main{loop{body{}}}`. -/
def par : iface.KLab all → Option (iface.KLab all)
  | ⟨⟨_, .z⟩, _⟩ => none
  | ⟨⟨_, .s .z⟩, _⟩ => some ⟨loop, trivial⟩

/-- The instance of dom at `body`: `o`, `i`, `a` are bound by `main` and `loop`; `loop` is a child of
the ancestor `main`. -/
def derBody {Γs : Ctx sig} {νΓ : ∀ ⦃A : sig.Ty⦄, Var Γs A → iface.VarName A} {Ks : Ctx sig}
    {νK : ∀ ⦃A : sig.Ty⦄, Var Ks A → iface.LabName A}
    (ρ : Ren [nat, nat, nat] Γs)
    (hρ : ∀ ⦃A : sig.Ty⦄ (x : Var [nat, nat, nat] A), νΓ (ρ x) = iface.useName (some body) x)
    (κ : Ren [nn] Ks)
    (hκ : ∀ ⦃A : sig.Ty⦄ (x : Var [nn] A), νK (κ x) = iface.jmpName (some body) x) :
    iface.Der all par Γs νΓ Ks νK (some ⟨body, trivial⟩) :=
  .dom (P := iface) (keep := all) (par := par) (some ⟨body, trivial⟩) [] (fun _ c => nomatch c) (fun _ c => nomatch c)
    (fun _ c => nomatch c) (fun _ c => nomatch c)
    (by
      rintro ⟨⟨_, x⟩, _⟩ h
      match x with | .z => cases h | .s .z => cases h)
    ρ hρ κ hκ (fun _ c => nomatch c)

/-- The instance of dom at `loop`: `n` is bound by `main`; `body` is a child and `ret` an exit. -/
def derLoop : iface.Der all par (ext [] [nat, nat]) (iface.scopeName none iface.inpName)
    ([nn] ++ L) (iface.labName [nn] (fun _ c => match c with | .z => .z) iface.exitName)
    (some ⟨loop, trivial⟩) :=
  .dom (P := iface) (keep := all) (par := par) (some ⟨loop, trivial⟩) [.unit] (fun _ c => match c with | .z => .s .z)
    (fun _ _ => trivial)
    (fun _ c => match c with | .z => rfl)
    (fun _ c c' _ => match c, c' with | .z, .z => rfl)
    (by
      rintro ⟨⟨_, x⟩, _⟩ h
      match x with | .z => cases h | .s .z => exact ⟨.z, rfl⟩)
    (fun _ x => match x with | .z => .s .z)
    (fun _ x => match x with | .z => rfl)
    (fun _ x => match x with
      | .z => .z
      | .s .z => .s (.s .z))
    (fun _ x => match x with
      | .z => rfl
      | .s .z => rfl)
    (fun _ c => match c with
      | .z => derBody
          (fun _ x => match x with
            | .z => .s .z
            | .s .z => .s (.s .z)
            | .s (.s .z) => .s (.s (.s (.s .z))))
          (fun _ x => match x with
            | .z => rfl
            | .s .z => rfl
            | .s (.s .z) => rfl)
          (fun _ x => match x with | .z => .s .z)
          (fun _ x => match x with | .z => rfl))

/-- The derivation `Σ | ·; ret(nat) ⊢ D`.  At `main`: `loop` is a child. -/
def der : iface.Der all par [] iface.inpName L iface.exitName none :=
  .dom (P := iface) (keep := all) (par := par) none [nn] (fun _ c => match c with | .z => .z)
    (fun _ _ => trivial)
    (fun _ c => match c with | .z => rfl)
    (fun _ c c' _ => match c, c' with | .z, .z => rfl)
    (by
      rintro ⟨⟨_, x⟩, _⟩ h
      match x with | .z => exact ⟨.z, rfl⟩ | .s .z => cases h)
    (fun _ x => nomatch x)
    (fun _ x => nomatch x)
    (fun _ x => match x with | .z => .z)
    (fun _ x => match x with | .z => rfl)
    (fun _ c => match c with | .z => derLoop)

/-- The tree `main{loop{}, body{}}`. -/
def flat : iface.KLab all → Option (iface.KLab all) := fun _ => none

end SSA.Ord.Example
