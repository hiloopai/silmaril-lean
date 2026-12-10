module

public import Silmaril.Calculi.ForspCBPV.Defs

/-! Positive prefixes for the generated words and ordinary closure calls. -/

public section
namespace Silmaril.Calculi.ForspCBPV

variable {D P W : Type} {M : Model D P W}

theorem Allocations.trans {w u v : W} (h : Allocations M w u) (g : Allocations M u v) :
    Allocations M w v := by
  induction h with
  | refl => exact g
  | step _ ih => exact .step (ih g)

theorem Advances.trans {a b c} (h : Advances M a b) (g : Advances M b c) : Advances M a c := by
  obtain ⟨n, hn, h, h'⟩ := h
  obtain ⟨m, hm, g, g'⟩ := g
  exact ⟨n + m, by omega, h.append g, h'.trans g'⟩

namespace Proofs

theorem key_injective {x y : Ident} (h : x.key = y.key) : x = y := by
  have eq := congrArg String.toList h
  cases x <;> cases y <;> simp [Ident.key, String.toList_inj] at eq ⊢
  exact eq

private theorem different {name : String} (h : name.toList.head? ≠ some '#') (x : Ident) :
    name ≠ x.key := by
  intro eq
  subst name
  exact h (by simp [Ident.key])

theorem find {ρ e x a} (he : Matches M ρ e) (h : ρ.find x = some a) :
    ∃ o, Forsp.lookup x.key e = some o ∧ Represents M a o := by
  match he with
  | .nil _ => cases h
  | .bind y hv he =>
    by_cases eq : x = y
    · simp [Env.find, eq] at h
      subst a
      exact ⟨_, by simp [Forsp.lookup, eq], hv⟩
    · simp [Env.find, eq] at h
      have ne : x.key ≠ y.key := fun hh => eq (key_injective hh)
      simpa [Forsp.lookup, ne] using find he h
termination_by structural he

theorem baseWord {ρ e name} (he : Matches M ρ e) (hf : name ≠ "force")
    (hn : name.toList.head? ≠ some '#') : Forsp.lookup name e = Forsp.lookup name M.base := by
  match he with
  | .nil _ => simp [Model.initial, Forsp.lookup, hf]
  | .bind x _ h => simpa [Forsp.lookup, different hn x] using baseWord h hf hn
termination_by structural he

theorem findForce {ρ e} (he : Matches M ρ e) :
    ∃ i, Forsp.lookup "force" e = some (.closure Code.forceBody M.base i) := by
  match he with
  | .nil i => exact ⟨i, by simp [Model.initial, Forsp.lookup]⟩
  | .bind x _ h =>
    simpa [Forsp.lookup, different (name := "force") (by decide) x] using findForce h
termination_by structural he

theorem findPop {ρ e} (he : Matches M ρ e) : Forsp.lookup "pop" e = some (.prim M.popOp) :=
  (baseWord he (by decide) (by decide)).trans M.findPop

theorem findPush {ρ e} (he : Matches M ρ e) : Forsp.lookup "push" e = some (.prim M.pushOp) :=
  (baseWord he (by decide) (by decide)).trans M.findPush

theorem single {a b} (h : Forsp.Step M.rules M.rel a (.more b))
    (hw : Allocations M a.store.world b.store.world := by exact .refl _) :
    Advances M a b :=
  ⟨1, Nat.zero_lt_succ _, h.single, hw⟩

theorem thunk {body rest e s w k} (h : body.isSpine = true) :
    Advances M (cfg (.pair body rest) e s w k)
      (cfg rest e (.closure body e (M.alloc w).1 :: s) (M.alloc w).2 k) :=
  single (.thunk h) (.step (.refl _))

theorem prim {op p rest e s w k e' s'} (hq : op ≠ "quote")
    (hp : Forsp.lookup op e = some (.prim p))
    (hr : M.rel p ⟨e, s, w⟩ (.next, ⟨e', s', w⟩)) :
    Advances M (cfg (Code.word op rest) e s w k) (cfg rest e' s' w k) :=
  ⟨2, by decide, .step (.resolve hq hp) (.step (.next hr) .zero), .refl _⟩

theorem push {x v rest e s w k} (hp : Forsp.lookup "push" e = some (.prim M.pushOp))
    (hv : Forsp.lookup x e = some v) :
    Advances M (cfg (Code.push x rest) e s w k) (cfg rest e (v :: s) w k) :=
  (single .quote).trans (prim (by decide) hp (M.push s w hv))

theorem pop {x v rest e s w k} (hp : Forsp.lookup "pop" e = some (.prim M.popOp)) :
    Advances M (cfg (Code.pop x rest) e (v :: s) w k) (cfg rest ((x, v) :: e) s w k) :=
  (single .quote).trans (prim (by decide) hp (M.pop x e v s w))

theorem call {x body env i rest e s w k} (hq : x ≠ "quote")
    (hv : Forsp.lookup x e = some (.closure body env i)) :
    Advances M (cfg (Code.word x rest) e s w k) (cfg body env s w ((rest, e) :: k)) :=
  ⟨2, by decide, .step (.resolve hq hv) (.step .call .zero), .refl _⟩

theorem restores {rest e k} : Restores M ((rest, e) :: k) rest e k :=
  fun _ _ _ => single .ret

theorem restoreThrough {ks k' k e' rest e} (h : Restores M ks .nil e' k')
    (g : Restores M k' rest e k) : Restores M ks rest e k :=
  fun _ _ _ => (h _ _ _).trans (g _ _ _)

theorem force {body env i rest e s w k}
    (hf : ∃ j, Forsp.lookup "force" e = some (.closure Code.forceBody M.base j)) :
    ∃ ks, Advances M (cfg (Code.word "force" rest) e (.closure body env i :: s) w k)
      (cfg body env s w ks) ∧ Restores M ks rest e k := by
  obtain ⟨j, hj⟩ := hf
  refine ⟨_, (call (by decide) hj).trans ((pop M.findPop).trans (call (i := i) (by decide) ?_)),
    restoreThrough restores restores⟩
  simp [Forsp.lookup]

end Proofs
end Silmaril.Calculi.ForspCBPV
