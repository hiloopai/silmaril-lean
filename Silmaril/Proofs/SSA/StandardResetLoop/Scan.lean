module

public import Silmaril.SSA.StandardResetLoop.Observation.Defs

/-! Finite scans and composition on the original trees. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {z : Bool} {X Y : Type} {a : A} {w : W} {i : Bool} {c : I.T X}

theorem move_mono {P Q} (h : Move a w P) (f : ∀ x u, P x u → Q x u) : Move a w Q := by
  intro D
  obtain ⟨B,x,u,O,s,e,b,d,p⟩ := h D
  exact ⟨B,x,u,O,s,e,b,d,f x u p⟩

theorem move_or {P Q} (h : Move a w fun x u => P x u ∨ Q x u) :
    Move a w P ∨ Move a w Q := by
  by_cases hp : Move a w P
  · exact .inl hp
  obtain ⟨D,hd⟩ := not_forall.mp hp
  right
  intro F
  obtain ⟨B,x,u,O,s,e,b,d,p⟩ := h (D ∪ F)
  obtain ⟨l,r⟩ := Finset.disjoint_union_right.mp d
  exact ⟨B,x,u,O,s,e,b,r,p.resolve_left fun t => hd ⟨B,x,u,O,s,e,b,l,t⟩⟩

theorem scan_cut {P Q} (h : Scan z P i c w) (f : ∀ j d v, P j d v → Scan z Q j d v) :
    Scan z Q i c w := by
  induction h with
  | now h => exact f _ _ _ h
  | node ok s _ ih => exact .node ok s ih

theorem scan_bot {P} (h : Scan z P i (⊥ : I.T X) w) : P i ⊥ w := by
  generalize e : (⊥ : I.T X) = d at h
  cases h with
  | now h => exact h
  | node => exact (Tree.bot_ne_node _ _ e).elim

theorem scan_ret {P} {x : X} (h : Scan z P i (Tree.ret x) w) : P i (Tree.ret x) w := by
  generalize e : (Tree.ret x : I.T X) = d at h
  cases h with
  | now h => exact h
  | node => exact (Tree.ret_ne_node _ _ _ e).elim

theorem scan_node {P} {k : I.sig.R a → I.T X} (h : Scan z P i (.node a k) w) :
    P i (.node a k) w ∨ (¬ ban z a ∧ Move a w fun y u => Scan z P (flag z a i) (k y) u) := by
  generalize e : Tree.node a k = d at h
  cases h with
  | now h => exact .inl (e.symm ▸ h)
  | node ok s m =>
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact .inr ⟨ok,move_mono s m⟩

theorem scan_one {P} {k : I.sig.R a → I.T X} (ok : ¬ ban z a)
    (s : Move a w fun y u => Scan z P (flag z a i) (k y) u) : Scan z P i (.node a k) w :=
  .node ok s fun _ _ h => h

theorem may_ret {P} {x : X} : May z (.ret x) w i P ↔ P i x w := by
  refine ⟨fun h => ?_,fun h => .now ⟨x,rfl,h⟩⟩
  obtain ⟨y,e,p⟩ := scan_ret h
  rwa [Tree.ret_inj e]

theorem may_node {P} {k : I.sig.R a → I.T X} :
    May z (.node a k) w i P ↔ ¬ ban z a ∧ Move a w fun y u => May z (k y) u (flag z a i) P := by
  refine ⟨fun h => ?_,fun h => scan_one h.1 h.2⟩
  exact (scan_node h).resolve_left fun ⟨_,e,_⟩ => Tree.ret_ne_node _ _ _ e.symm

theorem may_mono {P Q} (h : May z c w i P) (f : ∀ j x v, P j x v → Q j x v) : May z c w i Q :=
  scan_cut h fun j _ v ⟨x,e,h⟩ => .now ⟨x,e,f j x v h⟩

theorem scan_exists {P} (h : Scan z P i c w) : ∃ j d v, P j d v := by
  induction h with
  | now h => exact ⟨_,_,_,h⟩
  | node _ s _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,p⟩ := s ∅
    exact ih _ _ p

theorem scan_bind {P Q} {f : X → I.T Y} (h : Scan z P i c w)
    (m : ∀ j d v, P j d v → Scan z Q j (d.bind f) v) : Scan z Q i (c.bind f) w := by
  induction h with
  | now h => exact m _ _ _ h
  | node ok s _ ih => rw [Tree.bind_node]; exact .node ok s ih

theorem may_then {P} {f : X → I.T Y} (h : May z c w i fun j x v => Scan z P j (f x) v) :
    Scan z P i (c.bind f) w := by
  refine scan_bind h ?_
  rintro _ _ _ ⟨x,rfl,h⟩
  rwa [Tree.ret_bind]

/-- Stop inside the prefix or cross its return boundary. -/
theorem scan_split {P} {f : X → I.T Y} (h : Scan z P i (c.bind f) w) :
    Scan z (fun j d v => P j (d.bind f) v) i c w ∨
    May z c w i (fun j x v => Scan z P j (f x) v) := by
  generalize e : c.bind f = t at h
  induction h generalizing c with
  | now h => exact .inl (.now (e ▸ h))
  | node ok s m ih =>
    rcases Tree.cases c with rfl|⟨x,rfl⟩|⟨b,k,rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_node _ _ e).elim
    · rw [Tree.ret_bind] at e
      exact .inr (may_ret.mpr (e.symm ▸ Scan.node ok s m))
    rw [Tree.bind_node] at e
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    rcases move_or (move_mono s (fun y v h => ih y v h (c := k y) rfl)) with l|r
    · exact .inl (scan_one ok l)
    · exact .inr (may_node.mpr ⟨ok,r⟩)

theorem may_bind {P} {f : X → I.T Y} :
    May z (c.bind f) w i P ↔ May z c w i (fun j x v => May z (f x) v j P) := by
  refine ⟨fun h => ?_,may_then⟩
  rcases scan_split h with p|p
  · refine scan_cut p ?_
    rintro j d v ⟨y,e,h⟩
    rcases Tree.cases d with rfl|⟨x,rfl⟩|⟨a,k,rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_ret _ e).elim
    · rw [Tree.ret_bind] at e
      exact .now ⟨x,rfl,.now ⟨y,e,h⟩⟩
    · rw [Tree.bind_node] at e
      exact (Tree.ret_ne_node _ _ _ e.symm).elim
  · exact p

theorem scan_bit {P} (h : Scan z P i c w) (b : Bool) :
    Scan z (fun j d v => ∃ l, j = (b || l) ∧ P l d v) (b || i) c w := by
  induction h with
  | now h => exact .now ⟨_,rfl,h⟩
  | @node i a _ _ _ ok s _ ih =>
    have e : flag z a (b || i) = (b || flag z a i) := by
      cases z
      · rfl
      · change next a (b || i) = (b || next a i)
        unfold next
        split <;> simp
    exact .node ok s fun y v h => e.symm ▸ ih y v h

theorem scan_unbit {P} (h : Scan z P i c w) (b : Bool) :
    Scan z (fun _ d v => ∃ l, P l d v) b c w := by
  induction h generalizing b with
  | now h => exact .now ⟨_,h⟩
  | node ok s _ ih => exact .node ok s fun y v h => ih y v h _

end SSA.StandardResetLoop.Proofs
