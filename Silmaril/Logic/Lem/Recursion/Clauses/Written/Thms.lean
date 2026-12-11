module

public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Contract
import Silmaril.Proofs.Logic.Lem.Recursion.Clauses.Written.Equations

/-! # Unique solutions and primitive inputs for the written clauses -/

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Written
open Core Elaboration
open Standard.Denotation.Whole (inputLaw input_iff)
variable {w v : World} {t : Surface.Target} {s : Scope} {b : Source.Binding} {e : Extension w v}
  {I : TypeModel} {M : @Model I w.frag} {loc : Surface.Span} {ts : Surface.Targets}

theorem Single.unique (g : Single t e s b) {m} (ok : Assumptions g.lex s [] M m) (δ : TyEnv 0) (f : Val δ g.type) :
    g.Equation M m δ f ↔ f = g.code.value M δ :=
  Proofs.single g ok δ f

theorem Three.equations_iff (g : Three t e s) {m} (ok : Assumptions g.lex s [] M m) (δ : TyEnv 0)
    (f : Val δ (fn g.a g.b)) (h : Val δ g.peer) :
    g.Equations M m δ f h ↔ g.group.Equations M δ f h :=
  Proofs.three g ok δ f h

theorem Three.unique (g : Three t e s) {m} (ok : Assumptions g.lex s [] M m)
    (F : Model (Spine.decl (fn g.a g.b))) (H : Model (Spine.decl g.peer)) :
    (∀ δ, g.Equations M m δ (F _ .fresh δ) (H _ .fresh δ)) ↔
      F = (Elaboration.define (g.compiled.body w.data w.lists)).model M ∧
      H = (Elaboration.define (s := ⟨0, g.peer⟩) g.group.peer).model M :=
  (forall_congr' fun δ => g.equations_iff ok δ _ _).trans
    (g.group.implements g.compiled _ _ _ M ok.1 ok.2.1 F H)

theorem Single.runtime (g : Single t e s b) (δ : TyEnv 0) (f : @Val 0 w.types δ g.type) :
    g.Equation w.runtime (g.lex.meaning s []) δ f ↔ f = v.runtimeAt e.types_eq _ g.exported.symbol δ :=
  (g.unique (designated g.lex []) δ f).trans
    (Iff.of_eq (congrArg (f = ·) (congrFun g.exported.designated.symm δ)))

theorem Three.runtime (g : Three t e s) :
    ∀ δ, g.Equations w.runtime (g.lex.meaning s []) δ (v.runtimeAt e.types_eq _ g.first.symbol δ)
      (v.runtimeAt e.types_eq _ g.second.symbol δ) := by
  rw [g.first.designated, g.second.designated]
  exact (g.unique (designated g.lex []) _ _).mpr ⟨rfl, rfl⟩

theorem Single.valid (g : Single t e s b) (sel : selected t ts) (A : Development.InstallPolicy) :
    inputLaw A (meaning t) (g.installation (loc := loc) sel) :=
  (input_iff _).mpr fun _ _ ok => .single g sel ⟨g.exported.equation ok,
    fun _ h δ f => (g.unique h δ f).trans (Iff.of_eq (congrArg (f = ·) (congrFun (g.exported.equation ok).symm δ)))⟩

theorem Three.valid (g : Three t e s) (sel : selected t ts) (A : Development.InstallPolicy) :
    inputLaw A (meaning t) (g.installation (loc := loc) sel) :=
  (input_iff _).mpr fun _ _ ok => .three g sel (Proofs.solves g ok)

end Silmaril.Logic.Lem.Recursion.Clauses.Written
