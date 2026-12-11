module

import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Claims
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! A checked specialization followed by a dependent declaration.
The initial set of required instances is empty. -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Example

open Lem
open Lem.Datatype.Indexed.Ground.Client (Types Program Context)
open Lem.Standard.VerifiedTargets.Emitted (Equation)
open scoped Lem.Shallow
set_option maxRecDepth 30000

def src := lem_files% ["iterate.lem" =>
"val twice : forall 'a. ('a -> 'a) -> 'a -> 'a
let twice f x = f (f x)
val bits : (bool -> bool) -> bool -> bool
let bits f x = f (f x)
val four : (bool -> bool) -> bool -> bool
let four f x = bits (bits f) x
"]
def d := src.standard .hol (by lem_rfl)
abbrev w := d.development.world
attribute [local irreducible] d

abbrev op {n} (a : Core.Ty n) : Core.Ty n := .arr (.arr a a) (.arr a a)
abbrev sc : Core.Scheme := ⟨0, op .bool⟩
def source := lem_export% d.development ["Iterate", "twice"] ⟨1, op (.param 0)⟩
def bits := lem_export% d.development ["Iterate", "bits"] sc
def four := lem_export% d.development ["Iterate", "four"] sc

def name (i : Fin 2) : QName := ⟨"iterate", if i = 0 then "bits" else "four"⟩
def names : Names 2 := ⟨name, by unfold Function.Injective; decide, by decide⟩
def frag : Core.Fragment := ⟨fun s => {_i : Fin 2 // sc = s}⟩
noncomputable def erase : Core.Hom frag w.frag := fun _ i => i.property ▸ if i.val = 0 then bits.symbol else four.symbol
def eq : frag.SymbolEq := fun _ i j => if h : i.val = j.val then some ⟨Subtype.ext h⟩ else none

variable {O : TypeOps} (B : Library O)
def sig := names.signature fun _ => scheme B sc (fun i => i.elim0)
def link : Link B frag (sig B) where
  key _ i := name i.val
  covers _ i := by cases i.property; exact fun x => x.elim0
  declared _ i := by rcases i with ⟨i,rfl⟩; exact names.declared _ i

abbrev ref (i : Fin 2) : Core.Ref frag 0 := ⟨sc, ⟨i,rfl⟩, Fin.elim0⟩
noncomputable def first : Client.Row d (link B) erase :=
  ⟨ref 0, ["Iterate","bits"], by lem_rfl, .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))), by lem_rfl⟩

noncomputable def later : Client.Row d (link B) erase :=
  ⟨ref 1, ["Iterate","four"], by lem_rfl,
    .lam (.lam (.app (.app (.global (ref 0)) (.app (.global (ref 0)) (.var 1))) (.var 0))), by lem_rfl⟩

variable (K : KernelModel O) (std : @FromLem.Standard O w.types B K.families)
noncomputable def ordered := [first B, later B]
theorem order_matters : Equation.check eq [] ((ordered B).map (Client.Row.step std)) [ref 1] ∧
    Equation.check eq [] ((ordered B).reverse.map (Client.Row.step std)) [ref 1] = false :=
  ⟨by lem_rfl, by lem_rfl⟩

include std in
theorem chained (laws : ∀ u ∈ ordered B, (kernelRoom O).Sat (.mk K) u.equation.lower) :
    Client.Required d (link B) erase K (ref 1) :=
  ((Client.equations_iff std (order_matters B K std).1 (by simp)).mp laws).2 _ (.head _)

noncomputable def atBit : Core.Ref w.frag 0 := ⟨_, source.symbol, fun _ => .bool⟩
abbrev A : Types w.types w.types := (.bool : Types _ _).arr .bool
def body : Program w.runtime w.runtime .empty (A.arr A) :=
  .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))

include std in
theorem rebound : (kernelRoom O).Sat (.mk K) (first B).equation.lower ↔
    HEq (((link B).globals [] (ref 0)).closed (K.restrict (sig B)))
      ((A.arr A).back.symm (@Core.Ref.eval _ w.types _ w.runtime Fin.elim0 atBit)) :=
  Client.Row.rebound_iff std (first B) atBit body (k := ["Iterate","twice"])
    (by lem_rfl) rfl (by intro _ h; cases h)

namespace Instance

open Lem.Datatype.Indexed.Ground.Client (Shape checkInstance? translate? run)

/-- Check the original rank-one definition at the very same key
as the monomorphic export in the destination. -/
def poly := lem_files% ["iterate.lem" =>
"val bits : forall 'a. ('a -> 'a) -> 'a -> 'a
let bits f x = f (f x)
"]
def original := poly.standard .hol (by lem_rfl)
abbrev sw := original.development.world
def ids : Lem.Datatype.Indexed.Ground.Client.Names sw.types w.types 0 :=
  ⟨Fin.elim0, Fin.elim0, .mk fun i => i.elim0⟩

def shape : Shape 0 := .arr (.arr .bool .bool) (.arr .bool .bool)

def specialize? (args : List (Core.Ty 0)) :=
  checkInstance? ids (translate? ids [] Fin.elim0) ["Iterate", "bits"] args shape

theorem accepted : (specialize? [.bool]).isSome := by lem_rfl
theorem rejected : (specialize? []).isNone ∧ (specialize? [.nat]).isNone := ⟨by lem_rfl, by lem_rfl⟩

def cert := (specialize? [.bool]).get accepted
attribute [local irreducible] original cert

include std in
theorem implementation : (kernelRoom O).Sat (.mk K) (first B).equation.lower ↔
    HEq (((link B).globals [] (ref 0)).closed (K.restrict (sig B)))
      ((shape.types ids.maps).back.symm (run sw.runtime (cert.src.ref.term (Γ := Fin.elim0) cert.fits) (fun i => i.elim0))) :=
  ((Client.Row.step std (first B)).local_iff (by intro _ h; cases h)).trans
    (Client.instance_iff std cert (r := ref 0) (f := erase) (by lem_rfl)).symm

end Instance

run_elab do
  for n in [``order_matters, ``chained, ``rebound, ``Instance.rejected, ``Instance.implementation] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Example
