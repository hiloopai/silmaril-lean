module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed
import Silmaril.Logic.Lem.Core.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
open Core Elaboration

variable {ps ls : List String} {w : World} {ns : Namespace}

theorem licensed : Licensed w ns (X := Installed w ns ps) Installed.code Installed.matches := by
  intro q n qs op children ok sub
  cases op with
  | atom u f r b hr hb => exact .adapter u f r b hr hb
  | step u f r b cs hr hb =>
    apply Lowers.step u f r b cs hr hb
    intro c hc
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    have h := sub i
    rw [ok i] at h
    exact h

theorem realizes [TypeModel] (M : Model w.frag) (δ : TyEnv ps.length) :
    Realizes (X := Installed w ns ps) M δ Installed.code Installed.matches (Installed.interpret M δ) := by
  intro q n qs op children _
  cases op with
  | atom u f r b | step u f r b => exact funext fun ρ => Term.eval_map f.hom M δ b ρ

variable {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
    {l : Linked w.frag ps.length ls.length}

theorem represents (h : Lowers w ns ps ls Γ e a l) : Represents w ns ps ls Γ e a l := by
  induction h with
  | adapter u f r b hr hb =>
    exact ⟨.form (.atom u f r b hr hb) (fun i => i.elim0), ⟨trivial, fun i => i.elim0⟩, rfl⟩
  | step u f r b cs hr hb _ ih =>
    let witness (i : Fin cs.length) := ih (cs.get i) (cs.get_mem i)
    refine ⟨.form (.step u f r b cs hr hb) (fun i => (witness i).choose), ⟨?_, ?_⟩, rfl⟩
    · exact fun i => Term.erase_injective (witness i).choose_spec.2
    · exact fun i => (witness i).choose_spec.1
  | var h k => exact ⟨.var h k, trivial, rfl⟩
  | global r h k l => exact ⟨.global r h k l, trivial, rfl⟩
  | bool => exact ⟨.bool, trivial, rfl⟩
  | nil => exact ⟨.nil, trivial, rfl⟩
  | paren _ ix =>
    obtain ⟨x, vx, rfl⟩ := ix
    exact ⟨.paren x, vx, rfl⟩
  | block _ ix =>
    obtain ⟨x, vx, rfl⟩ := ix
    exact ⟨.block x, vx, rfl⟩
  | typed h _ ix =>
    obtain ⟨x, vx, rfl⟩ := ix
    exact ⟨.typed h x, vx, rfl⟩
  | binop _ ix =>
    obtain ⟨x, vx, rfl⟩ := ix
    exact ⟨.binop x, vx, rfl⟩
  | cons _ ix =>
    obtain ⟨x, vx, rfl⟩ := ix
    exact ⟨.cons x, vx, rfl⟩
  | lam d h _ ix =>
    obtain ⟨x, vx, rfl⟩ := ix
    exact ⟨.lam d h x, vx, rfl⟩
  | letIn h _ _ ix iy =>
    obtain ⟨x, vx, rfl⟩ := ix
    obtain ⟨y, vy, rfl⟩ := iy
    exact ⟨.letIn h x y, ⟨vx, vy⟩, rfl⟩
  | app _ _ ix iy =>
    obtain ⟨x, vx, rfl⟩ := ix
    obtain ⟨y, vy, rfl⟩ := iy
    exact ⟨.app x y, ⟨vx, vy⟩, rfl⟩
  | pair _ _ ix iy =>
    obtain ⟨x, vx, rfl⟩ := ix
    obtain ⟨y, vy, rfl⟩ := iy
    exact ⟨.pair x y, ⟨vx, vy⟩, rfl⟩
  | tuple _ _ ix iy =>
    obtain ⟨x, vx, rfl⟩ := ix
    obtain ⟨y, vy, rfl⟩ := iy
    exact ⟨.tuple x y, ⟨vx, vy⟩, rfl⟩
  | list _ _ ix iy =>
    obtain ⟨x, vx, rfl⟩ := ix
    obtain ⟨y, vy, rfl⟩ := iy
    exact ⟨.list x y, ⟨vx, vy⟩, rfl⟩
  | ite _ _ _ ix iy iz =>
    obtain ⟨x, vx, rfl⟩ := ix
    obtain ⟨y, vy, rfl⟩ := iy
    obtain ⟨z, vz, rfl⟩ := iz
    exact ⟨.ite x y z, ⟨vx, vy, vz⟩, rfl⟩

theorem no_adapter (off : w.rules = none) {q : Site ps} {n} {qs : Fin n → Site ps}
    (op : Installed w ns ps q qs) : False := by
  cases op with
  | atom _ f _ _ h | step _ f _ _ _ h => cases off.symm.trans (f.rules_eq.trans h)

theorem no_decoder (w : World) (ns : Namespace) :
    ¬ ∃ decode : Linked w.frag 0 0 → Surface.ExprNode,
      ∀ e l, Lowers w ns [] [] Fin.elim0 e .bool l → decode l = e := by
  rintro ⟨decode, h⟩
  let atom : Surface.Expr := ⟨default, .lit (.bool true)⟩
  have a := h atom.val (.bool true) .bool
  have b := h (.paren atom) (.bool true) (.paren .bool)
  cases a.symm.trans b

end Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
