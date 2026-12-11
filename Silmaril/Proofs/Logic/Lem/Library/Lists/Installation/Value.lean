module

public import Silmaril.Logic.Lem.Library.Lists.Installation.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms

public section
namespace Silmaril.Logic.Lem.Library.Lists.Installation.Proofs
open Core Elaboration Recursion.Spine Standard.Denotation Development
variable {w v z : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

private theorem value (w : World) {D : TypeModel} (M : @Model D w.frag) :
    letI := D
    (Cons.body w).value M = M Cons.scheme (w.lists _ .cons) := by
  let _ := D
  funext δ
  change M Cons.scheme (w.lists _ .cons) (fun _ => δ 0) = _
  have h : (fun _ : Fin 1 => δ 0) = δ := funext fun i => congrArg δ (Fin.eq_zero i).symm
  exact eq_of_heq (congr_arg_heq (M Cons.scheme (w.lists _ .cons)) h)

theorem agrees (h : Binding f s d pub) (I : InstallPolicy) (C : Development.Contract w.frag)
    (N : Interpretation v.frag) (ok : N ∈ (follow I f C).admitted) : Agrees f N := by
  let _ := N.types
  cases h.2 with
  | add fresh =>
    have hit : (w.extend Cons.key Cons.scheme (Cons.body w)).lookup Cons.key = some ⟨_, .inr .fresh⟩ := rfl
    refine ⟨.inr .fresh, hit, ?_⟩
    exact (stored I _ C fresh hit (World.saves _ _ _ _) ok).trans
      ((funext fun δ => Term.eval_map _ _ δ (Cons.body w) _).trans (value _ _))

theorem constructor_iff (f : Extension w v) (N : Interpretation v.frag) (ok : Agrees f N) :
    (∃ c, v.lookup Cons.key = some ⟨Cons.scheme, c⟩ ∧ @Ordered.Constructor _ N.types c N.terms) ↔
      @Ordered.Constructor _ N.types (w.lists _ .cons) (N.reduct f.hom).terms := by
  obtain ⟨c, hit, eq⟩ := ok
  refine ⟨?_, fun h => ⟨c, hit, fun δ => (congrFun eq δ).trans (h δ)⟩⟩
  rintro ⟨k, found, h⟩
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans hit))).2
  exact fun δ => (congrFun eq.symm δ).trans (h δ)

theorem incoming {t reg fs} (b : Build t reg w fs) (z : CrossTarget.Scheduled.Site b.world)
    (on : w.rules.isSome) :
    @Ordered.Constructor _ b.world.types (z.before.lists _ .cons) ((runtime b.world).reduct z.through.hom).terms := by
  let cond := fun M : Interpretation z.before.frag => @Ordered.Constructor _ M.types (z.before.lists _ .cons) M.terms
  change cond ((runtime b.world).reduct z.through.hom)
  rw [runtime_reduct]
  have active : z.before.rules.isSome := by rw [← z.through.rules_eq, b.files.extension.rules_eq]; exact on
  exact fun δ => congrFun (congrFun (congrFun (z.before.listsLaw active) Cons.scheme) .cons) δ

end Silmaril.Logic.Lem.Library.Lists.Installation.Proofs
