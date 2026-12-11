module

public import Silmaril.Proofs.Calculi.ForspCBPV.Machine

/-! Both entry paths reach the same half of Y with itself on the stack. -/

public section
namespace Silmaril.Calculi.ForspCBPV.Proofs

variable {D P W : Type} {M : Model D P W}

private theorem half {ρ e} (he : Matches M ρ e) (body : Object D P) (closed : Bindings D P)
    (i j : Nat) (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    let f := Forsp.Obj.closure body closed i
    let outer := ("f", f) :: e
    ∃ ks, Advances M (cfg Code.half outer (.closure Code.half outer j :: s) w k)
      (cfg body closed (recursiveThunk f e j (M.alloc w).1 :: s) (M.alloc w).2 ks) ∧
      ∃ localEnv, Restores M ks .nil localEnv k := by
  dsimp only
  have hp : Forsp.lookup "pop" (("f", .closure body closed i) :: e) = some (.prim M.popOp) := by
    simpa [Forsp.lookup] using findPop he
  refine ⟨_, (pop hp).trans ((thunk rfl).trans (call (i := i) (by decide) ?_)), _, restores⟩
  simp [Forsp.lookup]

theorem y_unfold {ρ e} (he : Matches M ρ e) (body : Object D P) (closed : Bindings D P)
    (i : Nat) (rest : Object D P) (s : List (Object D P)) (w : W)
    (k : List (Object D P × Bindings D P)) :
    let f := Forsp.Obj.closure body closed i
    ∃ j l u ks, Advances M (cfg (.pair Code.y (Code.word "force" rest)) e (f :: s) w k)
      (cfg body closed (recursiveThunk f e j l :: s) u ks) ∧ Restores M ks rest e k := by
  let f := Forsp.Obj.closure body closed i
  let outer := ("f", f) :: e
  let a := M.alloc w
  let b := M.alloc a.2
  let c := M.alloc b.2
  obtain ⟨ky, hy, ry⟩ := force (body := Code.y) (env := e) (i := a.1)
    (rest := rest) (s := f :: s) (w := a.2) (k := k) (findForce he)
  have hf : ∃ j, Forsp.lookup "force" outer = some (.closure Code.forceBody M.base j) := by
    simpa [outer, Forsp.lookup] using findForce he
  obtain ⟨kh, hh, rh⟩ := force (body := Code.half) (env := outer) (i := c.1)
    (rest := .nil) (s := .closure Code.half outer b.1 :: s) (w := c.2) (k := ky) hf
  obtain ⟨ks, hs, _, rs⟩ := half he body closed i b.1 s c.2 kh
  refine ⟨b.1, (M.alloc c.2).1, (M.alloc c.2).2, ks, ?_, restoreThrough rs (restoreThrough rh ry)⟩
  exact (thunk rfl).trans (hy.trans ((pop (findPop he)).trans
    ((thunk rfl).trans ((thunk rfl).trans (hh.trans hs)))))

theorem self_unfold {ρ e σ caller} (he : Matches M ρ e) (hc : Matches M σ caller)
    (body : Object D P) (closed : Bindings D P) (i j l : Nat) (rest : Object D P)
    (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    let f := Forsp.Obj.closure body closed i
    ∃ ks, Advances M (cfg (Code.word "force" rest) caller (recursiveThunk f e j l :: s) w k)
      (cfg body closed (recursiveThunk f e j (M.alloc w).1 :: s) (M.alloc w).2 ks) ∧
      Restores M ks rest caller k := by
  let outer := ("f", .closure body closed i) :: e
  let d := Forsp.Obj.closure Code.half outer j
  let inner := ("x", d) :: outer
  have hp : Forsp.lookup "push" inner = some (.prim M.pushOp) := by
    simpa [inner, outer, Forsp.lookup] using findPush he
  have hd : Forsp.lookup "x" inner = some d := by simp [inner, Forsp.lookup]
  obtain ⟨ka, ha, ra⟩ := force (body := Code.again) (env := inner) (i := l)
    (rest := rest) (s := s) (w := w) (k := k) (findForce hc)
  obtain ⟨ks, hs, _, rs⟩ := half he body closed i j s w ((.nil, inner) :: ka)
  exact ⟨ks, ha.trans ((push hp hd).trans ((call (by decide) hd).trans hs)),
    restoreThrough rs (restoreThrough restores ra)⟩

end Silmaril.Calculi.ForspCBPV.Proofs
