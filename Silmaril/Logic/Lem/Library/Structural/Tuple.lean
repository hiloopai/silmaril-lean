module

public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

/-! # Equations for the pinned Tuple and Function bodies

Each check selects a declaration pair independently. It uses the common
pattern and inline components, without introducing foreign constants.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Tuple
open Core Shallow

def hooks (t : Surface.Target) :=
  ((Pattern.Linker.adapter t TypeModel.unit).combine (Directives.Linker.adapter t TypeModel.unit) rfl).hooks

local notation "α₀" => Ty.param 0
local notation "α₁" => Ty.param 1
local notation "α₂" => Ty.param 2

def fstFiles := lem_files% ["tuple.lem" => "val fst : forall 'a 'b. 'a * 'b -> 'a
let fst (v1, v2) = v1"]

def fstLink := lem_link% fstFiles with _ TypeModel.unit (hooks .hol)

def fstRef := lem_export% fstLink.development ["Tuple", "fst"]
  ⟨2, .arr (.prod α₀ α₁) α₀⟩

def fst (A B : HOL.Pointed) :
    A.carrier × B.carrier → A.carrier :=
  lem_at% fstRef [A, B]

theorem fst_eq (A B : HOL.Pointed) : fst A B = Prod.fst := by lem_rfl

def sndFiles := lem_files% ["tuple.lem" => "val snd : forall 'a 'b. 'a * 'b -> 'b
let snd (v1, v2) = v2"]

def sndLink := lem_link% sndFiles with _ TypeModel.unit (hooks .hol)

def sndRef := lem_export% sndLink.development ["Tuple", "snd"]
  ⟨2, .arr (.prod α₀ α₁) α₁⟩

def snd (A B : HOL.Pointed) :
    A.carrier × B.carrier → B.carrier :=
  lem_at% sndRef [A, B]

theorem snd_eq (A B : HOL.Pointed) : snd A B = Prod.snd := by lem_rfl

def curryFiles := lem_files% ["tuple.lem" => "val curry : forall 'a 'b 'c. ('a * 'b -> 'c) -> ('a -> 'b -> 'c)
let inline curry f v1 v2 = f (v1, v2)"]

def curryLink := lem_link% curryFiles with _ TypeModel.unit (hooks .hol)

def curryRef := lem_export% curryLink.development ["Tuple", "curry"]
  ⟨3, .arr (.arr (.prod α₀ α₁) α₂) (.arr α₀ (.arr α₁ α₂))⟩

def curry (A B C : HOL.Pointed) :
    (A.carrier × B.carrier → C.carrier) → A.carrier → B.carrier → C.carrier :=
  lem_at% curryRef [A, B, C]

theorem curry_eq (A B C : HOL.Pointed) : curry A B C = Function.curry := by lem_rfl

def functionCurryFiles := lem_files% ["function.lem" => "val curry : forall 'a 'b 'c. (('a * 'b) -> 'c) -> 'a -> 'b -> 'c
let curry f = (fun a b -> f (a, b))"]

def functionCurryLink := lem_link% functionCurryFiles with _ TypeModel.unit (hooks .hol)

def functionCurryRef := lem_export% functionCurryLink.development ["Function", "curry"]
  ⟨3, .arr (.arr (.prod α₀ α₁) α₂) (.arr α₀ (.arr α₁ α₂))⟩

def functionCurry (A B C : HOL.Pointed) :
    (A.carrier × B.carrier → C.carrier) → A.carrier → B.carrier → C.carrier :=
  lem_at% functionCurryRef [A, B, C]

theorem functionCurry_eq (A B C : HOL.Pointed) : functionCurry A B C = Function.curry := by lem_rfl

def uncurryFiles := lem_files% ["tuple.lem" => "val uncurry : forall 'a 'b 'c. ('a -> 'b -> 'c) -> ('a * 'b -> 'c)\x20
let inline uncurry f = (fun (v1, v2) -> f v1 v2)"]

def uncurryLink := lem_link% uncurryFiles with _ TypeModel.unit (hooks .hol)

def uncurryRef := lem_export% uncurryLink.development ["Tuple", "uncurry"]
  ⟨3, .arr (.arr α₀ (.arr α₁ α₂)) (.arr (.prod α₀ α₁) α₂)⟩

def uncurry (A B C : HOL.Pointed) :
    (A.carrier → B.carrier → C.carrier) → A.carrier × B.carrier → C.carrier :=
  lem_at% uncurryRef [A, B, C]

theorem uncurry_eq (A B C : HOL.Pointed) : uncurry A B C = Function.uncurry := by lem_rfl

def functionUncurryFiles := lem_files% ["function.lem" => "val uncurry : forall 'a 'b 'c. ('a -> 'b -> 'c) -> ('a * 'b -> 'c)
let uncurry f (a,b) = f a b"]

def functionUncurryLink := lem_link% functionUncurryFiles with _ TypeModel.unit (hooks .hol)

def functionUncurryRef := lem_export% functionUncurryLink.development ["Function", "uncurry"]
  ⟨3, .arr (.arr α₀ (.arr α₁ α₂)) (.arr (.prod α₀ α₁) α₂)⟩

def functionUncurry (A B C : HOL.Pointed) :
    (A.carrier → B.carrier → C.carrier) → A.carrier × B.carrier → C.carrier :=
  lem_at% functionUncurryRef [A, B, C]

theorem functionUncurry_eq (A B C : HOL.Pointed) : functionUncurry A B C = Function.uncurry := by lem_rfl

def swapFiles := lem_files% ["tuple.lem" => "val swap : forall 'a 'b. ('a * 'b) -> ('b * 'a)\x20
let swap (v1, v2) = (v2, v1)"]

def swapLink := lem_link% swapFiles with _ TypeModel.unit (hooks .hol)

def swapRef := lem_export% swapLink.development ["Tuple", "swap"]
  ⟨2, .arr (.prod α₀ α₁) (.prod α₁ α₀)⟩

def swap (A B : HOL.Pointed) :
    A.carrier × B.carrier → B.carrier × A.carrier :=
  lem_at% swapRef [A, B]

theorem swap_eq (A B : HOL.Pointed) : swap A B = Prod.swap := by lem_rfl

def isaSwapFiles := lem_files% ["tuple.lem" => "val swap : forall 'a 'b. ('a * 'b) -> ('b * 'a)\x20
let inline {isabelle; coq} swap = (fun (v1, v2) -> (v2, v1))"]

def isaSwapLink := lem_link% isaSwapFiles with _ TypeModel.unit (hooks .isabelle)

def isaSwapRef := lem_export% isaSwapLink.development ["Tuple", "swap"]
  ⟨2, .arr (.prod α₀ α₁) (.prod α₁ α₀)⟩

def isaSwap (A B : HOL.Pointed) :
    A.carrier × B.carrier → B.carrier × A.carrier :=
  lem_at% isaSwapRef [A, B]

theorem isaSwap_eq (A B : HOL.Pointed) : isaSwap A B = Prod.swap := by lem_rfl

variable (A B C : HOL.Pointed)

theorem swap_agrees : isaSwap A B = swap A B := (isaSwap_eq ..).trans (swap_eq ..).symm

theorem curry_agrees : functionCurry A B C = curry A B C := (functionCurry_eq ..).trans (curry_eq ..).symm

theorem uncurry_agrees : functionUncurry A B C = uncurry A B C :=
  (functionUncurry_eq ..).trans (uncurry_eq ..).symm

theorem fst_snd (v : A.carrier × B.carrier) : v = (fst A B v, snd A B v) := by
  rw [fst_eq, snd_eq]

theorem curry_uncurry (f : A.carrier × B.carrier → C.carrier) :
    uncurry A B C (curry A B C f) = f := by rw [curry_eq, uncurry_eq]; rfl

theorem uncurry_curry (f : A.carrier → B.carrier → C.carrier) :
    curry A B C (uncurry A B C f) = f := by rw [curry_eq, uncurry_eq]; rfl

end Silmaril.Logic.Lem.Library.Structural.Tuple
