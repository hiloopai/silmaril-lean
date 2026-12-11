module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Defs

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs

open Core Directives.Inline Indreln.Binders

variable {F G H : Fragment} {D : TypeModel} {a : Ty 0} {d} {Γ : Ctx 0 d}
  (l : Templates F G 0) (M : Model G) (r : Templates F H 0) (N : Model H)

theorem eval_expansions (u : Term F Γ a) (same : ∀ x ∈ Lem.ToHOL.refs u, realizes l M r N x)
    (ρ : Env Fin.elim0 Γ) :
    (expand l u).eval M Fin.elim0 ρ = (expand r u).eval N Fin.elim0 ρ := by
  induction u with
  | var _ | bool _ => rfl
  | global x =>
    rw [expand, expand, eval_rename, eval_rename]
    have e : Ren.pull (fun i => i.elim0 : Ren Fin.elim0 _) ρ = (fun i => i.elim0) :=
      funext fun i => i.elim0
    rw [e]
    exact same x (List.mem_singleton_self _)
  | lam _ ih => exact funext fun y => ih same (ρ.push y)
  | app _ _ ih₁ ih₂ =>
    rw [expand, expand, eval_apply, eval_apply, ih₁ (fun x h => same x (List.mem_append_left _ h)),
      ih₂ (fun x h => same x (List.mem_append_right _ h))]

variable {r N} {t : Surface.Target} {reg w fs} {b : Elaboration.Build t reg w fs}
  {s : Subject b a} {I : ImportsTable H} {keep xs} {left : Templates F b.world.frag 0}
  {u : Term F Fin.elim0 a} {P : Development.InstallPolicy} {C : Development.Contract w.frag}
  {A : Model b.world.frag}

theorem expanded_value (c : Expanded s keep I xs left r u)
    (adm : Interpretation.mk D A ∈ (Development.linked b P C).contract.admitted)
    (same : ∀ x ∈ Lem.ToHOL.refs u, realizes left A r N x) :
    c.term.value N Fin.elim0 = s.term.value A Fin.elim0 := by
  have src := congrArg (fun v => v.value A Fin.elim0) c.source
  simp only [Term.value, Directives.Linker.eval_beta] at src
  have dst := congrArg (fun v => v.value N Fin.elim0) c.output
  have eq := eval_expansions left A r N u same (fun i => i.elim0)
  exact (Directives.Linker.eval_beta N _ _ _).symm.trans (dst.symm.trans
    ((Directives.Linker.eval_beta N _ _ _).trans (eq.symm.trans
      ((unfold_eval _ adm _ _ _ _).symm.trans (src.trans (unfold_eval _ adm _ _ _ _))))))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs
