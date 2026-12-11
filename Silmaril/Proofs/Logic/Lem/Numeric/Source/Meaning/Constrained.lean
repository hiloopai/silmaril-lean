module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Defs
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Proofs
open Reconstruction.Expression
open Elaboration (World Namespace)
open Core (Term Ctx)
open Classes.Adapter (Spine Applied)

variable {w : World} {i : Adapter.Constrained.Site w} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {b : Core.Ty ps.length}

open Elaboration (Premise)

private def Checked (w : World) (ns : Namespace) {ps} (cs : List (Premise w.frag ps)) :=
  ∀ c ∈ cs, Elaboration.Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase

private theorem assemble {p xs} (h : Spine e p xs) {a} {u : Term w.frag Γ a}
    (name : Elaboration.Lowers w ns ps ls Γ (.ident p) a u.erase)
    {t : Term w.frag Γ b} {ys cs} (terms : Applied ls Γ u (xs ++ ys) t cs) (ok : Checked w ns cs) :
    ∃ k, ∃ v : Term w.frag Γ k, ∃ ds, Elaboration.Lowers w ns ps ls Γ e k v.erase ∧ Applied ls Γ v ys t ds ∧ Checked w ns ds := by
  induction h generalizing ys with
  | name => exact ⟨_, u, cs, name, terms, ok⟩
  | paren _ ih =>
    obtain ⟨_, v, ds, head, after, ready⟩ := ih name terms
    exact ⟨_, v, ds, .paren head, after, ready⟩
  | block _ ih =>
    obtain ⟨_, v, ds, head, after, ready⟩ := ih name terms
    exact ⟨_, v, ds, .block head, after, ready⟩
  | app _ ih =>
    rw [List.append_assoc] at terms
    obtain ⟨_, v, ds, head, after, ready⟩ := ih name terms
    cases after with
    | cons rest =>
      exact ⟨_, _, _, .app head (ready _ List.mem_cons_self), rest, fun c h => ready c (List.mem_cons_of_mem _ h)⟩

theorem licensed {target D} (inc : (Adapter.Constrained.rules target D).Included i.policy) :
    Licensed w ns (X := Form i ns ps) code ready := by
  rintro _ _ _ ⟨c⟩ us _ sub
  let ds := c.selection
  let t := c.dicts.code w.data
  have valid : Adapter.Constrained.Admitted c.use t := ⟨c.free, .inr ⟨_, _, _, c.origin, ds, rfl⟩⟩
  have head := (Adapter.Constrained.admit inc c.use valid).lowers
  have chk : Checked w ns (c.operands.premises us) := by
    rintro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact sub j
  have all := c.operands.applied (ls := _) t us
  obtain ⟨_, v, _, done, last, _⟩ := assemble c.origin head (ys := []) (by rwa [List.append_nil]) chk
  cases last
  exact done

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Proofs
