module

public import Silmaril.Logic.Lem.ToIsabelle.Indreln
public import Silmaril.Logic.Lem.Indreln.Source.Thms

public section

/-! # Checked witnesses and Isabelle/HOL queries of linked inductive relations -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core Indreln
open Indreln.Source (Linked)

variable {E : Indreln.Source.Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked E w s rs rules) {T : TypeModel} (M : Model w.frag) (δ : TyEnv b.ps.length)
  (eqs : Generation.EqualArgs T b.sig δ) {d : Nat} {Γ : Ctx b.ps.length d}
  (q : Atom w.frag b.sig Γ)

/-- At every related valuation, the inlined Trueprop holds exactly
when some finite witness checks at the actual argument tuple. -/
theorem check_query_iff {L : Frame (Compile.language w.frag) b.ps.length} {k : Nat}
    (h : L.Fits k (Compile.query b.block q)) (ρ : HOLLight.TypeValuation.{0})
    (ν : HOLLight.FreeEnv (L.model (Compile.model M) δ) ρ) (π : Nat → Prop)
    {η : HOLLight.BoundEnv (L.model (Compile.model M) δ) ρ (ctx L.types Γ)}
    {xs : Env δ Γ} (he : L.Related (Compile.model M) δ ρ η xs) :
    Isabelle.Pure.Holds (Isabelle.HOL.expand (L.model (Compile.model M) δ)) ρ ν π η
      (.trueprop h.checked.term) ↔ ∃ v, b.check M eqs q.rel v = some (q.fact M δ xs).2 :=
  (query_iff b.block M δ q h ρ ν π he).trans (b.check_iff M δ eqs q.rel _).symm

universe u

/-- The same witness criterion works for an independent, possibly
larger model representing the primitives of the inlined body. -/
theorem check_represented_iff :
    let t := Compile.query b.block q
    ∀ (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (frame t).sig).Mod)
      (_ : Lem.ToHOL.Representation (frame t).binding (Compile.model M) δ N.obj.as.object),
      Isabelle.Pure.Valid N.obj.as (fits t).sentence ↔
        ∀ xs, ∃ v, b.check M eqs q.rel v = some (q.fact M δ xs).2 :=
  fun N R => (represented_valid (Compile.query b.block q).close _ _ N R).trans
    (forall_congr' fun xs => (Compile.eval_query M δ b.block q xs).trans
      (b.check_iff M δ eqs q.rel _).symm)

/-- Validity of the explicit closure requires a witness at every
assignment of its displayed locals. -/
theorem check_valid_iff :
    let t := Compile.query b.block q
    Isabelle.Pure.Valid (Isabelle.HOL.expand ((frame t).model (Compile.model M) δ)) (fits t).sentence ↔
      ∀ xs, ∃ v, b.check M eqs q.rel v = some (q.fact M δ xs).2 :=
  check_represented_iff b M δ eqs q (Isabelle.HOL.model _)
    ((frame (Compile.query b.block q)).binding.representation _ _)

end Silmaril.Logic.Lem.ToIsabelle
