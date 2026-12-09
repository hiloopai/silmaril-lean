module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI
variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]
variable {tags publicCalls : GName}
local bi (IProp GF)

/-- Erasing the resource yields scalar equality or source poison. -/
theorem observe {target source : Sparse.Scalar} :
    Related (GF := GF) tags publicCalls target source ⊢ ⌜Observation target source⌝ := by
  cases target <;> cases source <;> dsimp only [Related, withCalls, Observation]
  all_goals first
    | exact pure_intro (.inr rfl)
    | (iintro %same; exact pure_intro (.inl (by cases same; rfl)))
    | (iintro ⟨%same, _⟩; exact pure_intro (.inl (by cases same; rfl)))
    | (iintro ⟨%same, _⟩; exact pure_intro (.inl (by obtain ⟨rfl, rfl⟩ := same; rfl)))
    | (iintro %impossible; exact impossible.elim)

/-- A non-poison source pointer fixes the actual target address and numeric
tag, and provides the persistent public-kind fragment. -/
theorem pointer_source {target : Sparse.Scalar} {loc : Location} {tag : Sparse.NumericTag} :
    Related (GF := GF) tags publicCalls target (.pointer loc tag) ⊢
      ⌜target = .pointer loc tag⌝ ∗ TagView.Fragment tags tag .publicTag := by
  cases target <;> simp only [Related, withCalls]
  all_goals first
    | (iintro %impossible; exact impossible.elim)
    | (iintro ⟨%same, fragment⟩; obtain ⟨rfl, rfl⟩ := same; iframe fragment; exact pure_intro rfl)

/-- A related call-ID scalar supplies the public token for the exact ID. -/
theorem call_source {target : Sparse.Scalar} {c : CallId} :
    Related (GF := GF) tags publicCalls target (.callId c) ⊢
      ⌜target = .callId c⌝ ∗ CallResource.Public.Token publicCalls c := by
  cases target <;> simp only [Related, withCalls]
  all_goals first
    | (iintro %impossible; exact impossible.elim)
    | (iintro ⟨%same, token⟩; cases same; iframe token; exact pure_intro rfl)

/-- Authoritative physical lookups and a related scalar establish the public
byte clause. -/
theorem at_of_lookup {target source : Sparse.Scalar} {t s : Sparse.State} {loc : Location}
    (targetAt : t.heap loc = some target) (sourceAt : s.heap loc = some source) :
    Related (GF := GF) tags publicCalls target source ⊢ At tags publicCalls t s loc := by
  iintro #related
  iunfold At
  imodintro
  iintro %actual %found
  have same : target = actual := Option.some.inj (targetAt.symm.trans found)
  subst actual
  iexists source
  iframe related %sourceAt

/-- Open the public byte clause at an actual target heap observation. -/
theorem read_at {target : Sparse.Scalar} {t s : Sparse.State} {loc : Location}
    (read : t.heap loc = some target) :
    At (GF := GF) tags publicCalls t s loc ⊢
      ∃ source : Sparse.Scalar, ⌜s.heap loc = some source ∧ Observation target source⌝ ∗
        Related tags publicCalls target source := by
  iunfold At
  iintro #address
  ihave ⟨%source, %sourceAt, #related⟩ := address $$ %target %read
  ihave %observation := observe $$ related
  iexists source
  iframe related
  exact pure_intro ⟨sourceAt, observation⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar
