module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Targets

/-! # Scheduling the native equations of rewritten definitions

The rewrite lemmas are about the source runtime. The induction premises
are about the native interpretation and come from the original decoded
RHS, including occurrences removed by beta contraction.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core
open Directives.Inline (Templates)

variable {reg fs} {w : Elaboration.World} {P : Development.InstallPolicy}
  {C : Development.Contract w.frag} {F : Fragment} {keep : Selection} {xs : Fields}
  {k : Elaboration.Key} {sig : Scheme} {args : Fin sig.arity → Ty 0}
  {u : Term F Fin.elim0 (sig.body.subst args)}

section HOL4
open HOL4.FromLem Basic.Lowering

variable {b : Elaboration.Build .hol reg w fs} {v : Shallow.Value b k sig}
  {job : v.key ∈ b.files.jobs.filterMap definitionKey}
  {O : HOL4.TypeOps} {p : Mapping.Plan} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
  {rs : List (Ref (fragment p b.world B S) 0)}
  {l : Templates F b.world.frag 0} {r : Templates F (fragment p b.world B S) 0}
  {N : HOL4.Model S}

/-- Close the actual decoded RHS against the name and type arguments in
the selected header. The only native equation is the definition itself. -/
def Expanded.mixedStep
    (adm : Development.runtime b.world ∈ (Development.linked b P C).contract.admitted)
    (std : @HOL4.FromLem.Standard _ b.world.types B N.families)
    (z : Mapping.Visible p b.world B S sig) (key : z.route.source = v.key)
    (c : Expanded (.specialize v job args) keep (mixedTable rs)
      (["hol", "def", z.route.target.thy, z.route.target.name] ++ xs) l r u)
    (same : letI := b.world.types
      ∀ x ∈ Lem.ToHOL.refs u, realizes l b.world.runtime r (b.world.runtime.reduct (forget p b.world B S)) x) :
    Equation (F := fragment p b.world B S) (Required N Fin.elim0) where
  lhs := ⟨sig, .named z, args⟩
  uses := Lem.ToHOL.refs c.term
  holds := (((Mapping.link p b.world B S).globals [] ⟨sig, z, args⟩).eq (closed c.mixed)).closed N = true
  local_iff h := named_equation_iff std z key _
    ((groundValue_eq_iff std _ _).mp (c.hol4_mixed adm std same h))

end HOL4

section Isabelle
open ToIsabelle.Basic

variable {b : Elaboration.Build .isabelle reg w fs} {v : Shallow.Value b k sig}
  {job : v.key ∈ b.files.jobs.filterMap definitionKey}
  {I : ImportsTable b.world.frag} {l r : Templates F b.world.frag 0} {A : Ty 0}
  {K : @Model b.world.types b.world.frag}

/-- Schedule the residual slots after the selected HOL equality is
inlined. The native interpretation K need only agree on those slots. -/
def Expanded.inlineStep
    (adm : Development.runtime b.world ∈ (Development.linked b P C).contract.admitted)
    (e : EqualityAt b.world I A)
    (c : Expanded (.specialize v job args) keep I xs l r u)
    (same : ∀ x ∈ Lem.ToHOL.refs u, realizes l b.world.runtime r b.world.runtime x)
    {N : HOLLight.Model (Inline.layout b.world.symbolEq e.val A c.term).sig}
    (R : Lem.ToHOL.Representation (Inline.binding b.world.symbolEq e.val A c.term) K Fin.elim0 N)
    (found : I.find ((xs.take 4).drop 2) (sig.body.subst args) = some ⟨sig, v.symbol, args⟩) :
    Equation (slotAgrees b.world K) where
  lhs := ⟨sig, v.symbol, args⟩
  uses := (Inline.binding b.world.symbolEq e.val A c.term).refs
  holds := letI := b.world.types
    I.find ((xs.take 4).drop 2) (sig.body.subst args) = some ⟨sig, v.symbol, args⟩ ∧
    ∀ ρ ν, R.encode ρ (Inline.covers _ _ _ _) ((Ref.mk sig v.symbol args).eval K Fin.elim0) =
      (Inline.checked b.world.symbolEq e.val A c.term).denote N ρ ν .empty
  local_iff h := (and_iff_right found).trans ((inline_equation_iff e c.term R h _).trans
    (iff_of_eq (congrArg (_ = ·) (c.value adm same))))

end Isabelle
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
