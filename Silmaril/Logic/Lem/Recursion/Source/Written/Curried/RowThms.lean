module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Rows
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Curried.Rows

/-! # The original row terms and independently interpreted child trees -/

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core Reconstruction.Expression
open Elaboration (World Scope)
variable {w : World} {s : Scope} {ps : List String} {t : Ty ps.length} {d : Dispatch w ps t}

/-- Reconstruction from the actual lowering judgments always has a
model. The fallback interpretation of an adapter boundary is its
issued term in the original world. -/
theorem parts (h : ∀ c ∈ d.premises s, c.Lowered (w := w)) :
    ∃ r : Parts s d, ∀ {I : TypeModel} (M : @Model I w.frag) (δ : TyEnv ps.length),
      ∃ m : Handler r.forms (Site.Value δ), Realizes M δ r.code r.ok m :=
  Proofs.parts h

theorem Parts.checked (r : Parts s d) : ∀ c ∈ d.premises s, c.Lowered (w := w) := by
  intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact (r.part i).lowers r.licensed

variable {I : TypeModel} {b : Source.Binding} {pre : List String} (q : Parameters (ps := ps) b pre t)
  (r : Parts s d) (M : Model w.frag)
  (hd : M.reduct w.data = Data.model) (hl : M.reduct w.lists = Lists.model)

include hd hl in
theorem Parts.unfold_eq (δ : TyEnv ps.length) (m : Handler r.forms (Site.Value δ))
    (ok : Realizes M δ r.code r.ok m) (f : Val δ t) :
    (r.tree q).denote M δ (Handler.sum (Branch.meaning d q δ f) m) =
      Arguments.apply q.args (d.unfold δ M f) :=
  Proofs.unfold_eq q r M δ m hd hl ok f

include hd hl in
theorem Parts.equation_iff (m : ∀ δ, Handler r.forms (Site.Value δ))
    (ok : ∀ δ, Realizes M δ r.code r.ok (m δ)) (T : Model (Spine.decl t)) :
    r.Equation q M m T ↔ d.Equations M T :=
  forall_congr' fun δ => let h := r.unfold_eq q M hd hl δ _ (ok δ) (T _ .fresh δ)
    ⟨fun e => Arguments.injective q.args (e.trans h), fun e => (congrArg _ e).trans h.symm⟩

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
