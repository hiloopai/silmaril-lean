module

public import Silmaril.Proofs.Calculi.ForspCBPV.Recursion

/-! Local call boundaries and preservation of terminal evaluations. -/

public section
namespace Silmaril.Calculi.ForspCBPV.Proofs

variable {D P W : Type} {M : Model D P W}

private theorem valueSpine (v : Value D) (r : Object D P) :
    (Code.value v r).isSpine = true := by
  cases v <;> rfl

private theorem compSpine (m : Comp D) (r : Object D P) :
    (Code.comp m r).isSpine = true := by
  cases m <;> first | rfl | exact valueSpine _ _

theorem value {ρ v a e} (he : Matches M ρ e) (hv : Value.eval ρ v = some a)
    (r : Object D P) (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    ∃ o u, Represents M a o ∧ Advances M (cfg (Code.value v r) e s w k) (cfg r e (o :: s) u k) := by
  cases v with
  | lit d =>
    cases hv
    exact ⟨_, _, .lit _, single (.literal rfl)⟩
  | var x =>
    obtain ⟨o, ho, hr⟩ := find he hv
    exact ⟨o, w, hr, push (findPush he) ho⟩
  | thunk m =>
    cases hv
    exact ⟨_, _, .thunk _ _ he, thunk (compSpine m .nil)⟩

@[expose] def Executes (M : Model D P W) (ρ : Env D) (m : Comp D) (t : Terminal D) : Prop :=
  ∀ {e}, Matches M ρ e → ∀ r s w k,
    ∃ o u, Encodes M t o ∧ Advances M (cfg (Code.comp m r) e s w k) (cfg r e (o :: s) u k)

/-- A proper subcomputation starts in a related environment and returns to
the original caller. This boundary also works for nonreturning bodies. -/
@[expose] def Calls (M : Model D P W) (ρ : Env D) (m : Comp D) (σ : Env D) (n : Comp D) : Prop :=
  ∀ {e}, Matches M ρ e → ∀ r s w k, ∃ e' u ks, Matches M σ e' ∧
    Advances M (cfg (Code.comp m r) e s w k) (cfg (Code.comp n .nil) e' s u ks) ∧
    Restores M ks r e k

private theorem resume {ρ m σ n t} (h : Calls M ρ m σ n) (g : Executes M σ n t) :
    Executes M ρ m t := by
  intro e he r s w k
  obtain ⟨e', u, ks, he', entry, exit⟩ := h he r s w k
  obtain ⟨o, u', ho, run⟩ := g he' .nil s u ks
  exact ⟨o, u', ho, entry.trans (run.trans (exit _ _ _))⟩

theorem bindStart {ρ e} (he : Matches M ρ e) (m : Comp D) (x : Ident) (n : Comp D)
    (r : Object D P) (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    ∃ ks, Advances M (cfg (Code.comp (.bind m x n) r) e s w k)
      (cfg (Code.comp m (Code.pop x.key (Code.comp n .nil))) e s (M.alloc w).2 ks) ∧
      Restores M ks r e k := by
  obtain ⟨ks, h, g⟩ := force (body := Code.comp m (Code.pop x.key (Code.comp n .nil)))
    (env := e) (i := (M.alloc w).1) (rest := r) (s := s) (w := (M.alloc w).2) (k := k)
    (findForce he)
  exact ⟨ks, (thunk (compSpine m _)).trans h, g⟩

theorem bindBody {ρ m x n a} (hm : Executes M ρ m (.ret a)) :
    Calls M ρ (.bind m x n) (.bind x a ρ) n := by
  intro e he r s w k
  obtain ⟨ks, entry, exit⟩ := bindStart he m x n r s w k
  obtain ⟨o, u, ho, run⟩ := hm he (Code.pop x.key (Code.comp n .nil)) s (M.alloc w).2 ks
  cases ho with
  | ret hv => exact ⟨_, u, ks, .bind x hv he, entry.trans (run.trans (pop (findPop he))), exit⟩

theorem forceBody {ρ v m σ} (hv : Value.eval ρ v = some (.thunk m σ)) :
    Calls M ρ (.force v) σ m := by
  intro e he r s w k
  obtain ⟨o, u, ho, run⟩ := value he hv (Code.word "force" r) s w k
  cases ho with
  | @thunk _ e' _ i he' =>
    obtain ⟨ks, entry, exit⟩ := force (body := Code.comp m .nil) (env := e') (i := i)
      (rest := r) (s := s) (w := u) (k := k) (findForce he)
    exact ⟨e', u, ks, he', run.trans entry, exit⟩

theorem appBody {ρ m v a x n σ} (hv : Value.eval ρ v = some a)
    (hm : Executes M ρ m (.lam x n σ)) :
    Calls M ρ (.app m v) (.bind x a σ) n := by
  intro e he r s w k
  obtain ⟨o, u, ha, run⟩ := value he hv (Code.comp m (Code.word "force" r)) s w k
  obtain ⟨f, u', hf, run'⟩ := hm he (Code.word "force" r) (o :: s) u k
  cases hf with
  | @lam _ e' _ _ i he' =>
    obtain ⟨ks, entry, exit⟩ := force (body := Code.pop x.key (Code.comp n .nil)) (env := e')
      (i := i) (rest := r) (s := o :: s) (w := u') (k := k) (findForce he)
    exact ⟨_, u', ks, .bind x ha he', run.trans (run'.trans (entry.trans (pop (findPop he')))), exit⟩

theorem fixBody {ρ x m} : Calls M ρ (.fix x m) (ρ.unfold x m) m := by
  intro e he r s w k
  let f := Code.pop x.key (Code.comp (P := P) m .nil)
  obtain ⟨j, l, u, ks, entry, exit⟩ := y_unfold he f e (M.alloc w).1 r s (M.alloc w).2 k
  exact ⟨_, u, ks, .bind x (.self x m _ j l he) he,
    (thunk rfl).trans (entry.trans (pop (findPop he))), exit⟩

theorem recurBody {ρ v x m σ} (hv : Value.eval ρ v = some (.self x m σ)) :
    Calls M ρ (.force v) (σ.unfold x m) m := by
  intro e he r s w k
  obtain ⟨o, u, ho, run⟩ := value he hv (Code.word "force" r) s w k
  cases ho with
  | @self _ e' _ _ i j l he' =>
    let f := Code.pop x.key (Code.comp (P := P) m .nil)
    obtain ⟨ks, entry, exit⟩ := self_unfold he' he f e' i j l r s u k
    exact ⟨_, _, ks, .bind x (.self x m i j _ he') he',
      run.trans (entry.trans (pop (findPop he'))), exit⟩

theorem executes {ρ m t} (h : Eval M.ops ρ m t) : Executes M ρ m t := by
  induction h with
  | ret hv =>
    intro e he r s w k
    obtain ⟨o, u, ho, run⟩ := value he hv r s w k
    exact ⟨o, u, .ret ho, run⟩
  | lam =>
    intro e he r s w k
    exact ⟨_, _, .lam _ _ _ he, thunk rfl⟩
  | bind _ _ ihm ihn => exact resume (bindBody ihm) ihn
  | force hv _ ih => exact resume (forceBody hv) ih
  | app hv _ _ ihm ihn => exact resume (appBody hv ihm) ihn
  | fix _ ih => exact resume fixBody ih
  | recur hv _ ih => exact resume (recurBody hv) ih
  | @prim ρ op l right a b c hl hr hab =>
    intro e he r s w k
    obtain ⟨_, u, ha, run⟩ := value he hl (Code.value right (Code.word op r)) s w k
    cases ha
    obtain ⟨_, u', hb, run'⟩ := value he hr (Code.word op r) (.data a :: s) u k
    cases hb
    obtain ⟨hq, hf, hn, p, hp, hp'⟩ := M.binary hab
    exact ⟨_, u', .ret (.lit c), run.trans (run'.trans
      (prim hq ((baseWord he hf hn).trans hp) (hp' e s u')))⟩

theorem install (m : Comp D) (s : List (Object D P)) (w : W) :
    Advances M (.start (compile m) M.base s w)
      (cfg (Code.comp m .nil) (M.initial (M.alloc w).1) s (M.alloc w).2 []) :=
  (thunk rfl).trans (pop M.findPop)

theorem sound {m t} (h : Eval M.ops .nil m t) (s : List (Object D P)) (w : W) :
    ∃ o, Encodes M t o ∧ Returns M (compile m) s w o := by
  obtain ⟨o, u, ho, run⟩ := executes h (.nil (M.alloc w).1) .nil s (M.alloc w).2 []
  obtain ⟨n, _, steps, hw⟩ := (install m s w).trans run
  exact ⟨o, ho, n + 1, u, steps.append (.done .done), hw⟩

end Silmaril.Calculi.ForspCBPV.Proofs
