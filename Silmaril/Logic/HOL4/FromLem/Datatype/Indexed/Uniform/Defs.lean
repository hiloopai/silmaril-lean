module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Equivalence
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The two HOL selections of the shared polymorphic Graft client -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform

open Lem
open Lem.ToIsabelle.Variant.Indexed.Uniform (Graft A growTy fetchTy)
open scoped Lem.Shallow
set_option maxRecDepth 30000

open ToIsabelle.Variant.Indexed in
def before := Uniform.original.standard .hol (by lem_rfl)
open ToIsabelle.Variant.Indexed in
def after := Uniform.regular.standard .hol (by lem_rfl)

theorem linked : Lem.Standard.linkSources .hol _ = .ok before ∧
    Lem.Standard.linkSources .hol _ = .ok after :=
  ⟨Shallow.Parsed.standard_ok _ _, Shallow.Parsed.standard_ok _ _⟩

abbrev sw := before.development.world
abbrev tw := after.development.world

attribute [local irreducible] before after ToIsabelle.Variant.Indexed.Uniform.before ToIsabelle.Variant.Indexed.Uniform.after

/-- Resolve the public keys at the same two schemes as the shared representation. -/
def atScheme? {ss} (d : Lem.Standard.Linked .hol ss) (t : Core.Ty 1) : Option (Graft d.development.world) := do
  let p ← Shallow.value? d.development ["Graft", "grow"] ⟨1, growTy t⟩
  let r ← Shallow.value? d.development ["Graft", "fetch"] ⟨1, fetchTy t⟩
  if h : p.key = ["Graft", "grow"] ∧ r.key = ["Graft", "fetch"] then
    return ⟨t, p.symbol, r.symbol, (congrArg _ h.1.symm).trans p.found, (congrArg _ h.2.symm).trans r.found⟩
  else none

def src : Graft sw := (atScheme? before ToIsabelle.Variant.Indexed.Uniform.src.tree).get (by lem_rfl)
def dst : Graft tw := (atScheme? after ToIsabelle.Variant.Indexed.Uniform.dst.tree).get (by lem_rfl)

attribute [local irreducible] src dst ToIsabelle.Variant.Indexed.Uniform.src ToIsabelle.Variant.Indexed.Uniform.dst

theorem src_type (δ : Core.TyEnv 1) : src.Tree δ = ToIsabelle.Variant.Indexed.Uniform.src.Tree δ := by lem_rfl
theorem dst_type (θ : Core.TyEnv 1) : dst.Tree θ = ToIsabelle.Variant.Indexed.Uniform.dst.Tree θ := by lem_rfl

/-- Reuse the closed cycle and the two layer equivalences. -/
noncomputable def transport (δ θ : Core.TyEnv 1) (p : A δ ≃ A θ) : src.Tree δ ≃ dst.Tree θ :=
  (Equiv.cast (src_type δ)).trans
    ((ToIsabelle.Variant.Indexed.Uniform.transport δ θ p).trans (Equiv.cast (dst_type θ).symm))

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform
