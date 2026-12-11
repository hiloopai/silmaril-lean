module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Defs

/-! # Direct source meanings in the common carriers of a linked build -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed
open Core Elaboration Numeric.Source.Meaning

variable {ps : List String} {A D : TypeModel} {X : Forms ps} {δ : TyEnv ps.length}

/-- Move a source interpretation to definitionally different presentations
of the same carriers, leaving its tags and child scopes unchanged. -/
def onTypes (h : A = D) (m : Handler X (@Site.Value ps A δ)) : Handler X (@Site.Value ps D δ) :=
  match D, h with
  | _, rfl => m

theorem realizes_onTypes {w : World} {c : Handler X (Site.Code w.frag)} {p : Condition X w.frag}
    {m : Handler X (@Site.Value ps A δ)} (a : w.types = A) (d : w.types = D)
    (h : @Realizes ps X A _ (w.runtimeAt a) δ c p m) :
    @Realizes ps X D _ (w.runtimeAt d) δ c p (onTypes (a.symm.trans d) m) := by
  cases a; cases d; exact h

variable {r : Rules} {T : TypeModel}

section Local
variable {b : WorldAt r D} (i : InputsAt b T) (ns : Namespace)

/-- Least matching arm in the actual lexical context, and direct vector
positions. Neither handler inspects the emitted Core body. -/
noncomputable def meaning (δ : TyEnv ps.length) : Handler (forms i ps ns) (@Site.Value ps D δ) :=
  let h := b.types_eq
  Handler.sum (Handler.sum (Pattern.Source.meaningAt (resolver i ps ns) h δ)
    (Pattern.Source.Guard.Unary.meaningAt (resolver i ps ns) h δ))
    (onTypes (i.vectors.types.symm.trans h) (Vectors.value T δ))

theorem licensed : Licensed b.world ns (code i ps ns) (ready i ps ns) :=
  Licensed.sum (Licensed.sum (Pattern.Source.Guard.licensed (b.world.listsIncludes b.rules_eq rfl)
    i.included b.rules_eq i.imports i.views) (Pattern.Source.Guard.Unary.licensed i.included b.rules_eq i.imports i.views))
    (Vectors.licensed i.vectors Vectors.ready)

theorem realizes (δ : TyEnv ps.length) :
    letI := D
    Realizes (b.world.runtimeAt b.types_eq) δ (code i ps ns) (ready i ps ns) (meaning i ns δ) :=
  let hd := b.types_eq
  letI := D
  Realizes.sum (Realizes.sum (Pattern.Source.Guard.realizesAt (resolver i ps ns) (b.world.listsIncludes b.rules_eq rfl) hd δ)
    (Pattern.Source.Guard.Unary.realizesAt (resolver i ps ns) hd δ))
    (realizes_onTypes i.vectors.types hd (Vectors.realizes i.vectors.vec δ Vectors.ready))

end Local

variable {fs : List Surface.File} {b : DevelopmentWith r D fs} {i : Inputs b T}
variable {path : Key} {sig : Elaboration.Signature}

noncomputable def denote (u : Certificate i path sig) (δ : TyEnv sig.params.length) : @Val _ D δ sig.result :=
  letI := D
  u.result.tree.denote (b.world.runtimeAt b.files.extension.types_eq) δ (meaning i u.ns δ) (fun j => j.elim0)

theorem lowers (u : Certificate i path sig) :
    Lowers b.world u.ns sig.params [] Fin.elim0 u.rhs.val sig.result (u.value.saved u.available).erase :=
  u.result.lowers (licensed i u.ns)

theorem constructorsAt (w : World) (h : w.types = D) (hr : w.rules = some r) :
    letI := D
    (w.runtimeAt h).reduct w.data = Data.model ∧ (w.runtimeAt h).reduct w.lists = Lists.model := by
  cases h
  exact ⟨w.dataLaw (by simp [hr]), w.listsLaw (by simp [hr])⟩

/-- No assumption on the saved term's correctness. Its equality to
the emitted tree and the source side conditions are part of the certificate. -/
theorem denotes (u : Certificate i path sig) (δ : TyEnv sig.params.length) :
    u.value.apply δ = denote u δ :=
  let laws := constructorsAt b.world b.files.extension.types_eq b.files.extension.rules_eq
  u.denotes δ (meaning i u.ns δ) laws.1 laws.2 (realizes i u.ns δ)

theorem hol4 (u : Certificate i path sig) (V : HOL4.FromLem.Family.Vocabulary sig.params.length)
    (stem : String) (δ : TyEnv sig.params.length) :
    u.value.readHOL4 u.available V stem δ = denote u δ :=
  (u.value.readHOL4_eq u.available V stem δ).trans (denotes u δ)

theorem isabelle (u : Certificate i path sig) (δ : TyEnv sig.params.length) :
    u.value.readIsabelle u.available δ = denote u δ :=
  (u.value.readIsabelle_eq u.available δ).trans (denotes u δ)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed
