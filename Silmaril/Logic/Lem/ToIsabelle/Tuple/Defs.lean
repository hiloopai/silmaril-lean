module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Adapter

/-! # Qualified Isabelle constants for Lem's Tuple operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Tuple

open Core

local notation "α₀" => Ty.param 0
local notation "α₁" => Ty.param 1
local notation "α₂" => Ty.param 2

/-- The first two constants serve the equality override and tuple syntax.
The other four replace definitions with the indicated rank-one schemes. -/
inductive Op : Scheme → Type where
  | eq : Op Library.Basic.Op.structural.scheme
  | pair : Op ⟨2, .arr α₀ (.arr α₁ (.prod α₀ α₁))⟩
  | fst : Op ⟨2, .arr (.prod α₀ α₁) α₀⟩
  | snd : Op ⟨2, .arr (.prod α₀ α₁) α₁⟩
  | curry : Op ⟨3, .arr (.arr (.prod α₀ α₁) α₂) (.arr α₀ (.arr α₁ α₂))⟩
  | uncurry : Op ⟨3, .arr (.arr α₀ (.arr α₁ α₂)) (.arr (.prod α₀ α₁) α₂)⟩

def fragment : Fragment := ⟨Op⟩

/-- The theory and the remaining kernel name. The short printer token
alone does not identify a projection or a case combinator. -/
def Op.name {s} : Op s → Elaboration.Key
  | .eq => ["HOL", "eq"]
  | .pair => ["Product_Type", "Pair"]
  | .fst => ["Product_Type", "prod.fst"]
  | .snd => ["Product_Type", "prod.snd"]
  | .curry => ["Product_Type", "curry"]
  | .uncurry => ["Product_Type", "prod.case_prod"]

/-- A product in coordinates. No source value, type countability or
decision procedure for higher-order equality enters the import table. -/
noncomputable def native (T : TypeModel) : Table T fragment
  | _, .eq, δ => HOLLight.Carrier.eq ⟨(δ (0 : Fin 1)).carrier, ⟨(δ (0 : Fin 1)).point⟩⟩
  | _, .pair, _ => Prod.mk
  | _, .fst, _ => Prod.fst
  | _, .snd, _ => Prod.snd
  | _, .curry, _ => Function.curry
  | _, .uncurry, _ => Function.uncurry

/-- Restrict the native table along the established Isabelle comorphism. -/
noncomputable def operations (T : TypeModel) : @Model T fragment := decodeTable (native T)

variable {s : Scheme}

/-- A name on the Lem side is absent precisely for the intrinsic constructor. -/
def Op.source : Op s → Option Elaboration.Key
  | .eq => some Library.Basic.Op.structural.key
  | .pair => none
  | .fst => some ["Tuple", "fst"]
  | .snd => some ["Tuple", "snd"]
  | .curry => some ["Tuple", "curry"]
  | .uncurry => some ["Tuple", "uncurry"]

/-- Route only the exact resolved symbol. This is a syntactic condition.
For declarations of the right name and type the body must still be justified. -/
def Op.Resolved (w : Elaboration.World) (o : Op s) (x : w.frag.Const s) : Prop :=
  match o.source with
  | some k => w.lookup k = some ⟨s, x⟩
  | none => (⟨s, x⟩ : Σ t, w.frag.Const t) = ⟨_, w.data _ .pair⟩

/-- An import at its whole declared scheme. Instances can share this
proof even if their carriers vary independently with the assignment. -/
def Op.Agrees (w : Elaboration.World) (o : Op s) (x : w.frag.Const s) : Prop :=
  o.Resolved w x ∧ ∀ δ, w.runtime s x δ = operations w.types s o δ

end Silmaril.Logic.Lem.ToIsabelle.Tuple
