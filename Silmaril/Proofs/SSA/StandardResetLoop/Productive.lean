module

public import Silmaril.Proofs.SSA.StandardResetLoop.Scan

/-! Renewal and decomposition across a finite or nonreturning prefix. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {X Y : Type} {w : W} {i : Bool} {c : I.T X}

theorem scan_or {P Q} (h : Scan true (fun j d v => P j d v ∨ Q j d v) i c w) :
    Scan true P i c w ∨ Scan true Q i c w := by
  induction h with
  | now h => exact h.imp Scan.now Scan.now
  | node ok s _ ih => exact (move_or (move_mono s ih)).imp (scan_one ok) (scan_one ok)

theorem renew (h : Productive c w) :
    Scan true (fun j d v => j = true ∧ Productive d v) false c w := by
  obtain ⟨R,h,k⟩ := h
  exact scan_cut (k c w h) fun _ _ _ ⟨e,p⟩ => .now ⟨e,R,p,k⟩

theorem renew_from (h : Productive c w) (i : Bool) :
    Scan true (fun j d v => j = true ∧ Productive d v) i c w := by
  cases i
  · exact renew h
  · exact .now ⟨rfl,h⟩

theorem productive_of_scan (h : Scan true (fun _ d v => Productive d v) i c w) : Productive c w := by
  refine ⟨fun d v => ∃ i, Scan true (fun _ t u => Productive t u) i d v,⟨i,h⟩,?_⟩
  rintro d v ⟨j,h⟩
  refine scan_cut (scan_unbit h false) fun l _ _ ⟨_,k⟩ => ?_
  exact scan_cut (renew_from k l) fun _ _ _ ⟨e,p⟩ => .now ⟨e,false,.now p⟩

theorem not_ret (x : X) : ¬ Productive (Tree.ret x) w :=
  fun h => Bool.false_ne_true (scan_ret (renew h)).1

theorem productive_node {a : A} {k : I.sig.R a → I.T X} :
    Productive (.node a k) w ↔ ¬ Banned a ∧ Move a w fun y v => Productive (k y) v := by
  constructor
  · intro h
    obtain ⟨ok,s⟩ := (scan_node (renew h)).resolve_left fun p => Bool.false_ne_true p.1
    exact ⟨ok,move_mono s fun _ _ h =>
      productive_of_scan (scan_cut h fun _ _ _ p => .now p.2)⟩
  · rintro ⟨ok,s⟩
    exact productive_of_scan (i := false) (.node ok s fun _ _ h => .now h)

theorem not_op (a : A) : ¬ Productive (Tree.op a) w := by
  rw [←Tree.bind_ret (Tree.op a),←Tree.node_eq_bind,productive_node]
  rintro ⟨_,h⟩
  obtain ⟨_,x,_,_,_,_,_,_,p⟩ := h ∅
  exact not_ret x p

theorem productive_left {f : X → I.T Y} (h : Productive c w) : Productive (c.bind f) w := by
  refine ⟨fun t u => ∃ d, t = d.bind f ∧ Productive d u,⟨c,rfl,h⟩,?_⟩
  rintro _ _ ⟨d,rfl,p⟩
  exact scan_bind (renew p) fun _ t _ ⟨e,k⟩ => .now ⟨e,t,rfl,k⟩

theorem productive_right {f : X → I.T Y}
    (h : May true c w i fun _ x u => Productive (f x) u) : Productive (c.bind f) w :=
  productive_of_scan (may_then (may_mono h fun _ _ _ p => Scan.now p))

theorem productive_bind {f : X → I.T Y} :
    Productive (c.bind f) w ↔ Productive c w ∨ May true c w false (fun _ x u => Productive (f x) u) := by
  refine ⟨fun h => ?_,fun h => h.elim productive_left productive_right⟩
  let Q := fun (_ : Bool) x u => Productive (f x) u
  by_cases e : May true c w false Q
  · exact .inr e
  left
  let R := fun (d : I.T X) v => Productive (d.bind f) v ∧ ¬ May true d v false Q
  refine ⟨R,⟨h,e⟩,?_⟩
  rintro t v ⟨h,e⟩
  rcases scan_split (renew h) with k|k
  · have cut : Scan true (fun j d u => (j = true ∧ R d u) ∨ May true d u j Q) false t v := by
      refine scan_cut k fun j d u ⟨b,p⟩ => ?_
      by_cases m : May true d u false Q
      · exact .now (.inr (scan_cut (scan_unbit m j) fun _ _ _ ⟨_,h⟩ => .now h))
      · exact .now (.inl ⟨b,p,m⟩)
    exact (scan_or cut).resolve_right fun h => e (scan_cut h fun _ _ _ p => p)
  · exact (e (may_mono k fun _ _ _ h =>
      productive_of_scan (scan_cut h fun _ _ _ p => .now p.2))).elim

end SSA.StandardResetLoop.Proofs
