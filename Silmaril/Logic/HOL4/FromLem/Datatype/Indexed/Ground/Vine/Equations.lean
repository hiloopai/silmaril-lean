module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Table
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Proposed equations for the three specialized Vine clients -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Table

open Lem
open scoped Lem.Shallow
open Lem.Standard.VerifiedTargets.Emitted (Equation)
attribute [local irreducible] specialized after entry erase
set_option maxRecDepth 30000

abbrev Tree (n : Nat) := Core.Linked frag 0 n

def call {n} (op : Core.Ref frag 0) (x : Tree n) : Tree n := .app (.global op) x

def budBody (flag := false) : Tree 0 :=
  .lam .bool (call (ref 1 ground) (.app (call (pair kType) (.bool flag))
    (call (ref 2 ground) (.app (call (pair .bool) (.bool true)) (.var 0)))))

def fallenBody : Tree 0 :=
  call (ref 1 ground) (.app (call (pair kType) (.bool true))
    (call (ref 3 ground) (.app (call cons (call (ref 0 ground) (.bool true))) (.global nil))))

def branch (p x y : Tree 1) : Tree 1 := .app (.app (call cond p) x) y

/-- Keep the redundant guards and unreachable fallback of the linked
pattern compiler so comparison needs only the shared beta pass. -/
def readBody : Tree 0 :=
  let yes := Core.Linked.bool true
  let no := Core.Linked.bool false
  let both := fun x y => branch x y no
  let tag := fun t p => both t (both (both yes yes) (both yes p))
  let child := call (snd kType) (call riseArg (.var 0))
  let value := call (snd .bool) (call loadArg child)
  .lam vType (branch (tag (call isRise (.var 0)) (tag (call isLoad child) yes)) value (branch yes no value))

variable {O : TypeOps} (L : Library O)

noncomputable def propose (r : Core.Ref frag 0) (body : Tree 0) :=
  Client.check? specialized (link L) erase r ["Client", (keys r.sym.val).name] body

noncomputable def budRow := (propose L bud (budBody false)).get (by lem_rfl)
noncomputable def readRow := (propose L read readBody).get (by lem_rfl)
noncomputable def fallenRow := (propose L fallen fallenBody).get (by lem_rfl)

noncomputable def rows := [budRow L, readRow L, fallenRow L]

theorem wrong_flag : (propose L bud (budBody true)).isSome = false := by lem_rfl

theorem declared : (rows L).map Client.Row.ref = clients := by lem_rfl

variable (K : KernelModel O) (std : @FromLem.Standard O Named.world.types L K.families)

abbrev ok := Client.Required specialized (link L) erase K

def Laws : Prop := ∀ u ∈ rows L, (kernelRoom O).Sat (.mk K) u.equation.lower

/-- These definitions are independent. Check fallen first, before adding the
other constant of type bool → vine to the known table. -/
theorem schedule : Equation.check eq imports ((rows L).reverse.map (Client.Row.step std)) clients := by lem_rfl

theorem missing : Equation.check eq (imports.drop 1) ((rows L).reverse.map (Client.Row.step std)) clients = false ∧
    Equation.check eq imports ([budRow L, readRow L].map (Client.Row.step std)) clients = false :=
  ⟨by lem_rfl, by lem_rfl⟩

attribute [local irreducible] rows clients imports

include std in
theorem laws_iff (base : ∀ r ∈ imports, ok L K r) :
    Laws L K ↔ ∀ r ∈ clients, ok L K r := by
  have h := Client.equations_iff std (schedule L K std) base
  simp only [List.mem_reverse] at h
  simpa only [Laws, ok, ← declared L, List.forall_mem_map, and_self] using h

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Table
