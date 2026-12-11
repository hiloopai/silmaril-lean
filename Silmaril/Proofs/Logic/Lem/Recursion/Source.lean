module

public import Silmaril.Logic.Lem.Recursion.Source.Defs

import Silmaril.Logic.Lem.Recursion.Source.Match.Thms

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Proofs

open Core

variable {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Binding} {ps : List String}

/-- Resolution and expression formation do not inspect the table of values. -/
private theorem revalue (q : Accepted w s bs ps) {ns qs ls Γ e a l}
    (h : Elaboration.Lowers q.header.declarations ns qs ls Γ e a l) :
    Elaboration.Lowers q.world ns qs ls Γ e a l := by
  induction h with
  | adapter _ f _ _ active rule | step _ f _ _ _ active rule _ _ =>
    rw [← f.rules_eq] at active
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp active
    exact rule.elim
  | global r x y z =>
    have same : q.world.lookup = q.header.declarations.lookup := by
      funext k
      dsimp only [Accepted.world, Elaboration.World.batch, Header.declarations, Header.provisional]
      split <;> simp_all
    exact .global (w := q.world) r x y (by rw [same]; exact z)
  | _ => constructor <;> assumption

variable (h : Header w s bs ps)

private def which : Elaboration.Entry h.sig.fragment → Fin h.names.length
  | ⟨_, .fn i⟩ => i

private theorem key_eq {k c} (hc : h.lookup k = some c) :
    k = s.key (h.names.get (which h c)) := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hc
  have found := List.find?_some hi
  exact (eq_of_beq found).symm

theorem fresh (k c) (hc : h.lookup k = some c) : w.lookup k = none := by
  rw [key_eq h hc]
  exact (h.member _).fresh

theorem unique_key (k l c) (hc : h.lookup k = some c) (hd : h.lookup l = some c) : k = l :=
  (key_eq h hc).trans (key_eq h hd).symm

theorem equation {I : TypeModel} {h : Header w s bs ps} {g : Group w.frag h.sig}
    {M : Model (w.frag.sum h.sig.fragment)} {i : Fin h.names.length} {src : Binding}
    {p : Pattern (h.sig.dom i)} (r : Row h src p (h.sig.cod i))
    (std : (M.reduct Hom.left).reduct w.data = Data.model) (valid : g.Valid M)
    (hc : r.clause ∈ (g.rules i).clauses) (δ : TyEnv ps.length) (ρ : Env δ p.ctx) :
    M _ (.inr (.fn i)) δ (p.term.eval builtinModel δ ρ) = r.rhs.term.eval M δ ρ := by
  let f := h.sig.table (M.reduct Hom.right) δ
  let x : Key h.sig δ := ⟨i, r.clause.pattern.eval builtinModel δ ρ⟩
  have sol := (g.valid_iff M).mp valid δ
  have eq : g.step (M.reduct Hom.left) f x = f x := congrFun sol x
  dsimp only [Group.step, Group.frame, x] at eq
  rw [(g.rules i).select_pattern δ r.clause hc ρ] at eq
  exact eq.symm.trans (r.demand.eval M std δ ρ).symm

variable (q : Accepted w s bs ps)

theorem lookup (i : Fin q.header.names.length) :
    q.world.lookup (s.key (q.header.names.get i)) = some (q.header.entry i) := by
  simp only [Accepted.world, Elaboration.World.batch, Header.lookup, (q.header.member i).slot,
    Option.map_some, Header.entry]

private theorem mem_right {α β : Type} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys)
    {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  have hi : i.val < ys.length := lt_of_lt_of_eq i.isLt h.length_eq
  exact ⟨_, List.get_mem _ _, h.get i.isLt hi⟩

theorem defines {src : Binding} (hs : src ∈ bs) : q.Defines src := by
  obtain ⟨i, hi⟩ := List.get_of_mem (q.header.covers src hs)
  have hb : src ∈ q.header.bindings i := List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr hi.symm⟩
  have lk : q.world.lookup (s.key (name src)) = some (q.header.entry i) := by
    rw [← hi]; exact lookup q i
  rcases q.source i with rows | ⟨t, a, e, c, single, hr⟩
  · obtain ⟨_, hc, p, r, rfl⟩ := rows.elim (fun h => mem_right h hb)
      (fun h => mem_right h (List.mem_reverse.mpr hb))
    refine .inl ⟨i, p, r, hi.symm, lk, hc, revalue q r.rhs.lowers, ?_⟩
    intro I δ old std ρ
    let _ := I
    exact equation (M := q.expand old) r std
      (q.expand_valid old) hc δ ρ
  · rw [single, List.mem_singleton] at hb
    subst t
    refine .inr ⟨i, a, e, c, hi.symm, lk, hr,
      revalue q c.nil.rhs.lowers, revalue q c.cons.rhs.lowers, ?_⟩
    intro I δ old std li xs
    let _ := I
    exact c.equation (M := q.expand old) std li
      (q.expand_valid old) hr δ xs

end Silmaril.Logic.Lem.Recursion.Source.Proofs
