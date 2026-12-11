module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations

/-! # Composition through higher-order and instance-specific replacements -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core Directives.Inline

variable {F G H : Fragment} {D : TypeModel} {a : Ty 0} {d} {Γ : Ctx 0 d}
  {l : Templates F G 0} {M : Model G} {r : Templates F H 0} {N : Model H}

/-- Agreement only at occurrences in the witness suffices, including
under lambda binders and when the result is itself a function. -/
theorem eval_expansions (u : Term F Γ a) (same : ∀ x ∈ Lem.ToHOL.refs u, realizes l M r N x)
    (ρ : Env Fin.elim0 Γ) :
    (expand l u).eval M Fin.elim0 ρ = (expand r u).eval N Fin.elim0 ρ :=
  Proofs.eval_expansions l M r N u same ρ

/-- A recursive or case-defined operation can be determined by several
equations. Prove existence at the source and uniqueness among all
candidates. Only dependencies in the parameter expression are scheduled.
Self-calls in the equations belong to the candidate function. -/
def Equation.ofUnique (x : Ref F 0) (dep : Term F Fin.elim0 a)
    (law : Val Fin.elim0 a → Val Fin.elim0 x.type → Prop)
    (solves : law ((expand l dep).value M Fin.elim0) ((l x).value M Fin.elim0))
    (unique : ∀ f g, law ((expand l dep).value M Fin.elim0) f →
      law ((expand l dep).value M Fin.elim0) g → f = g) :
    Equation (realizes l M r N) where
  lhs := x
  uses := Lem.ToHOL.refs dep
  holds := law ((expand r dep).value N Fin.elim0) ((r x).value N Fin.elim0)
  local_iff same := by
    have h : (expand l dep).value M Fin.elim0 = (expand r dep).value N Fin.elim0 := eval_expansions dep same _
    rw [← h]; exact ⟨unique _ _ solves, fun eq => eq ▸ solves⟩

variable {t : Surface.Target} {reg w fs} {b : Elaboration.Build t reg w fs}
  {s : Subject b a} {I : ImportsTable H} {keep xs} {left : Templates F b.world.frag 0}
  {u : Term F Fin.elim0 a} (c : Expanded s keep I xs left r u)
  {P : Development.InstallPolicy} {C : Development.Contract w.frag} {A : Model b.world.frag}
  (adm : Interpretation.mk D A ∈ (Development.linked b P C).contract.admitted)

theorem Expanded.fields :
    s.header = some (xs.take 4) ∧ xs = xs.take 4 ++ typeFields a ++ bodyFields I c.term.erase :=
  s.fields c.decoded

include adm in
/-- No equation on the enclosing expression is required. The source
model may be any model of the linked history. -/
theorem Expanded.value (same : ∀ x ∈ Lem.ToHOL.refs u, realizes left A r N x) :
    c.term.value N Fin.elim0 = s.term.value A Fin.elim0 :=
  Proofs.expanded_value c adm same

include adm in
theorem Expanded.ordered {eq : F.SymbolEq} {base} {ds : List (Equation (realizes left A r N))}
    (checked : Equation.check eq base ds (Lem.ToHOL.refs u))
    (imports : ∀ x ∈ base, realizes left A r N x) (laws : ∀ row ∈ ds, row.holds) :
    c.term.value N Fin.elim0 = s.term.value A Fin.elim0 :=
  c.value adm (Equation.discharge checked imports laws)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
