module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Rows

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
open Core Reconstruction.Expression
open Elaboration (World Scope)
variable {w : World} {s : Scope} {ps : List String} {t : Ty ps.length} {d : Dispatch w ps t}

theorem parts (h : ∀ c ∈ d.premises s, c.Lowered (w := w)) :
    ∃ r : Parts s d, ∀ {I : TypeModel} (M : @Model I w.frag) (δ : TyEnv ps.length),
      ∃ m : Handler r.forms (Site.Value δ), Realizes M δ r.code r.ok m := by
  have checked (c : Elaboration.Premise w.frag ps) (hc : c ∈ d.rows) :
      Nonempty (Read.Result (X := Installed w s.visible ps) w s.visible Installed.code Installed.matches
        c.locals c.ctx c.node c.term) := by
    have low := h _ (List.mem_map_of_mem hc)
    obtain ⟨z, hm, he⟩ := checked_tree (w := w) ⟨c.term, low⟩
    exact ⟨z, he, hm⟩
  refine ⟨⟨Installed w s.visible ps, Installed.code, Installed.matches, Installed.licensed,
    fun i => Classical.choice (checked _ (List.get_mem _ i))⟩, ?_⟩
  exact fun M δ => ⟨Installed.interpret M δ, Installed.realizes M δ⟩

variable {I : TypeModel} {b : Source.Binding} {pre : List String} (q : Parameters (ps := ps) b pre t)
  (r : Parts s d) (M : Model w.frag) (δ : TyEnv ps.length) (m : Handler r.forms (Site.Value δ))
  (hd : M.reduct w.data = Data.model) (hl : M.reduct w.lists = Lists.model)
  (ok : Realizes M δ r.code r.ok m)

include hd hl ok in
theorem unfold_eq (f : Val δ t) :
    (r.tree q).denote M δ (Handler.sum (Branch.meaning d q δ f) m) =
      Arguments.apply q.args (d.unfold δ M f) := by
  have eq (i : Fin d.rows.length) :
      ((r.part i).tree.mapForms (Forms.right (X := Branch q d))).denote M δ
        (Handler.sum (Branch.meaning d q δ f) m) = (d.rows.get i).term.eval M δ :=
    ((r.part i).tree.denote_mapForms M δ Forms.right _).trans ((r.part i).eval hd hl ok).symm
  exact congrArg (Branch.meaning d q δ f .rows) (funext eq)

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
