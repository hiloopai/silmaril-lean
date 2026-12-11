module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Proofs

open Core Elaboration

variable {w : World} {ns : Namespace} {ps : List String} {l : Locals ps.length}
  {a r : Ty ps.length} (go : Recur w ns ps)

private theorem expect_checked {rhs : Surface.Expr} {t : Term w.frag l.ctx r}
    (h : Expression.expect (lower go) r l rhs = .ok t) :
    Justified w ns (child (ps := ps) l rhs t) := by
  unfold Expression.expect lower at h
  cases hr : recur go l rhs (some r) with
  | error => rw [hr] at h; cases h
  | ok v =>
    obtain ⟨⟨b, u⟩, hu⟩ := v
    rw [hr] at h
    change (if h : b = r then Except.ok (h ▸ u) else Elaboration.reject _ _) = Except.ok t at h
    split at h
    · subst b; cases h; exact hu
    · cases h

theorem resolved_checkedWith (choose : Surface.Pattern → Recur w ns ps) {O : @Observations w.types} {R : @Resolver w.types O _ w.runtime ps.length}
    {rows : Expression.Rows} {cs : List (@Clause w.types O _ _ w.runtime l a r)}
    (hr : letI := w.types; letI := O; R.armsWith l a r (fun p => Expression.expect (lower (choose p)) r) rows = .ok cs) :
    ∀ c ∈ bodies rows cs, Justified w ns c := by
  let _ := w.types
  intro b hb
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
  rw [bodies, List.getElem?_zipWith] at hi
  cases hc : cs[i]? with
  | none => simp [hc] at hi
  | some c =>
    obtain ⟨src, rhs, he, _, ht⟩ := (Resolver.armsWith_spec hr).2 i c hc
    rw [he, hc] at hi; cases hi
    exact expect_checked (choose src) ht

end Silmaril.Logic.Lem.Pattern.Linker.Proofs
