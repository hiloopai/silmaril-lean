module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Views
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Search.Written.Completion

/-! # Defined inputs and completions of the original source body -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Reading
open Core Elaboration
open Recursion.Clauses.Written (Meanings Assumptions designated)
variable {t : Surface.Target} {w v : World} {s : Scope} {b : Source.Binding} {e : Extension w v}
  (g : Reading t e s b) {I : TypeModel} {M : @Model I w.frag} {m : Meanings g.lex s [] I}
  (δ : TyEnv 0) (h : Views g.origin.plan M) (ok : Assumptions g.lex s [] M m)

include ok h

theorem rows_iff (miss : Val δ g.origin.k → Val δ g.origin.v) (f : Val δ g.oracle) :
    g.Equation δ miss M m f ↔ f [] = miss ∧ h.plan.Equations δ f :=
  Proofs.rows_iff g δ h miss f ok

theorem completion (miss : Val δ g.origin.k → Val δ g.origin.v) (f : Val δ g.oracle) :
    g.Equation δ miss M m f ↔ ∀ xs q, f xs q = (h.plan.scan δ xs q).getD (miss q) := by
  rw [g.rows_iff δ h ok, h.plan.completion]
  exact ⟨fun ⟨nil, eq⟩ => nil ▸ eq, fun eq => ⟨funext (eq []), (show f [] = miss from funext (eq [])).symm ▸ eq⟩⟩

theorem hit {miss f} (eq : g.Equation δ miss M m f) {xs q y} (found : h.plan.Finds δ q xs y) :
    f xs q = y := by
  erw [(g.completion δ h ok miss f).mp eq xs q, (h.plan.scan_iff δ q xs y).mpr found]
  rfl

/-- Every result is possible on exhaustion, even while satisfying all
nonempty clauses and using one fallback consistently at all queries. -/
theorem exhausted {xs q} (noneFound : ¬ ∃ y, h.plan.Finds δ q xs y) (y : Val δ g.origin.v) :
    ∃ f, g.Equation δ (fun _ => y) M m f ∧ f xs q = y := by
  refine ⟨fun zs r => (h.plan.scan δ zs r).getD y, (g.completion δ h ok _ _).mpr (fun _ _ => rfl), ?_⟩
  have no := Option.eq_none_iff_forall_ne_some.mpr (fun z hz => noneFound ⟨z, (h.plan.scan_iff δ q xs z).mp hz⟩)
  exact congrArg (fun a => a.getD y) no

/-- Every completion satisfies the two nonempty source rows. Conversely
their solutions all arise in this way, with the empty result left open. -/
theorem partial_iff (f : Val δ g.oracle) :
    h.plan.Equations δ f ↔ ∃ miss, g.Equation δ miss M m f := by
  exact ⟨fun a => ⟨f [], (g.rows_iff δ h ok _ _).mpr ⟨rfl, a⟩⟩,
    fun ⟨_, a⟩ => ((g.rows_iff δ h ok _ _).mp a).2⟩

theorem point_iff (f : Val δ g.oracle) :
    g.Equation δ (fun _ => (g.origin.v.denote δ).point) M m f ↔ f = g.origin.plan.body.value M δ :=
  (g.completion δ h ok _ f).trans
    ⟨fun k => funext fun xs => funext fun q => (k xs q).trans (h.plan.value δ q xs).symm,
     fun k xs q => (congrFun (congrFun k xs) q).trans (h.plan.value δ q xs)⟩

omit ok h

theorem runtime (f : @Val 0 w.types δ g.oracle) :
    letI := w.types
    g.Equation δ (fun _ => (g.origin.v.denote δ).point) w.runtime (g.lex.meaning s []) f ↔
      f = v.runtimeAt e.types_eq _ g.exported.symbol δ :=
  (g.point_iff δ (reference g.origin.plan) (designated g.lex []) f).trans
    (Iff.of_eq (congrArg (f = ·) (congrFun g.exported.designated.symm δ)))

end Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Reading
