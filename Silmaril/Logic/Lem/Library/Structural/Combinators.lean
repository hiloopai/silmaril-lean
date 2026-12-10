module

public import Silmaril.Logic.Lem.Directives.Linker.Combinators
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Source equations for the Function combinators -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Combinators
open Core Shallow

def hooks := (Directives.Linker.adapter .hol TypeModel.unit).hooks

local notation "α₀" => Ty.param 0
local notation "α₁" => Ty.param 1
local notation "α₂" => Ty.param 2

def identityFiles := lem_files% ["function.lem" => "val id : forall 'a. 'a -> 'a
let id x = x"]

def identityLink := lem_link% identityFiles with _ TypeModel.unit hooks

def identityRef := lem_export% identityLink.development ["Function", "id"] ⟨1, .arr α₀ α₀⟩

theorem identity_eq (δ : TyEnv 1) : identityRef.apply δ = (fun x => x) := by lem_rfl

def constFiles := lem_files% ["function.lem" => "val const : forall 'a 'b. 'a -> 'b -> 'a
let inline const x y = x"]

def constLink := lem_link% constFiles with _ TypeModel.unit hooks

def constRef := lem_export% constLink.development ["Function", "const"]
  ⟨2, .arr α₀ (.arr α₁ α₀)⟩

theorem const_eq (δ : TyEnv 2) : constRef.apply δ = (fun x _ => x) := by lem_rfl

def combFiles := lem_files% ["function.lem" => "val comb : forall 'a 'b 'c. ('b -> 'c) -> ('a -> 'b) -> ('a -> 'c)
let comb f g = (fun x -> f (g x))"]

def combLink := lem_link% combFiles with _ TypeModel.unit hooks

def combRef := lem_export% combLink.development ["Function", "comb"]
  ⟨3, .arr (.arr α₁ α₂) (.arr (.arr α₀ α₁) (.arr α₀ α₂))⟩

theorem comb_eq (δ : TyEnv 3) : combRef.apply δ = (fun f g x => f (g x)) := by lem_rfl

def applyFiles := lem_files% ["function.lem" => "val ($) [`apply`] : forall 'a 'b. ('a -> 'b) -> ('a -> 'b)
let apply f = (fun x -> f x)"]

def applyLink := lem_link% applyFiles with _ TypeModel.unit hooks

def applyRef := lem_export% applyLink.development ["Function", "apply"]
  ⟨2, .arr (.arr α₀ α₁) (.arr α₀ α₁)⟩

theorem apply_eq (δ : TyEnv 2) : applyRef.apply δ = (fun f x => f x) := by lem_rfl

def revApplyFiles := lem_files% ["function.lem" => "val ($>) [`rev_apply`] : forall 'a 'b. 'a -> ('a -> 'b) -> 'b
let rev_apply x f = f x"]

def revApplyLink := lem_link% revApplyFiles with _ TypeModel.unit hooks

def revApplyRef := lem_export% revApplyLink.development ["Function", "rev_apply"]
  ⟨2, .arr α₀ (.arr (.arr α₀ α₁) α₁)⟩

theorem revApply_eq (δ : TyEnv 2) : revApplyRef.apply δ = (fun x f => f x) := by lem_rfl

def flipFiles := lem_files% ["function.lem" => "val flip : forall 'a 'b 'c. ('a -> 'b -> 'c) -> ('b -> 'a -> 'c)
let flip f = (fun x y -> f y x)"]

def flipLink := lem_link% flipFiles with _ TypeModel.unit hooks

def flipRef := lem_export% flipLink.development ["Function", "flip"]
  ⟨3, .arr (.arr α₀ (.arr α₁ α₂)) (.arr α₁ (.arr α₀ α₂))⟩

theorem flip_eq (δ : TyEnv 3) : flipRef.apply δ = (fun f y x => f x y) := by lem_rfl

open Directives.Linker.Examples in
/-- The source call order agrees with the supplied meaning of the infix token. -/
theorem comb_token {D : TypeModel} {F : Fragment} (δ : TyEnv 3) (M : Model F) :
    combRef.apply δ = (comp (F := F) α₀ α₁ α₂).value M δ := by rw [comb_eq]; rfl

open Directives.Linker.Examples in
theorem flip_token {D : TypeModel} {F : Fragment} (δ : TyEnv 3) (M : Model F) :
    flipRef.apply δ = (flip (F := F) α₀ α₁ α₂).value M δ := by rw [flip_eq]; rfl

end Silmaril.Logic.Lem.Library.Structural.Combinators
