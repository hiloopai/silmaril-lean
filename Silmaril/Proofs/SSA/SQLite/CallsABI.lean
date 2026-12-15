module

public import Silmaril.SSA.SQLite.CallsABI.Fragment

public section
namespace Silmaril.Proofs.SSA.SQLite.CallsABI

open Silmaril.SSA.SQLite.CallsABI
variable {W E R S T : Type} {env : Env}

theorem bind_assoc (c : Rel W E R) (f : R → Rel W E S) (g : S → Rel W E T) :
    (c.bind f).bind g = c.bind (fun x => (f x).bind g) := by
  funext w tr r w'
  apply propext
  constructor
  · rintro ⟨_, m, y, ts, ⟨xs, n, x, ys, hc, hf, rfl⟩, hg, rfl⟩
    exact ⟨xs, n, x, ys ++ ts, hc, ⟨ys, m, y, ts, hf, hg, rfl⟩, List.append_assoc ..⟩
  · rintro ⟨xs, n, x, _, hc, ⟨ys, m, y, ts, hf, hg, rfl⟩, rfl⟩
    exact ⟨xs ++ ys, m, y, ts, ⟨xs, n, x, ys, hc, hf, rfl⟩, hg, (List.append_assoc ..).symm⟩

theorem frames_bind {L B : Type} {c : Rel W E R} {k : R → Rel W E S}
    {read : W → L → B} {p q : L → Prop}
    (hc : c.frames read p) (hk : ∀ x, (k x).frames read q) :
    (c.bind k).frames read (fun l => p l ∨ q l) := by
  rintro w tr r w' ⟨first, mid, x, last, h, h', _⟩ l outside
  exact (hk x mid last r w' h' l (fun hq => outside (.inr hq))).trans
    (hc w first x mid h l (fun hp => outside (.inl hp)))

theorem inline_call (site : Site env) (m : Model W E) (a : site.decl.sig.Args)
    (f : Summary site.decl.sig W E) (k : site.decl.sig.Ret → Rel W E R)
    (exactSummary : m site.decl = Contract.ofSummary f) :
    (site.call m a).bind k = inlineSummary f a k := by
  funext w tr r w'
  unfold Site.call
  rw [exactSummary]
  cases h : f a w with
  | none => simp [Rel.bind, inlineSummary, Contract.ofSummary, Contract.run, h]
  | some result =>
    obtain ⟨first, x, mid⟩ := result
    simp [Rel.bind, inlineSummary, Contract.ofSummary, Contract.run, h]
    constructor
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, tail⟩
      exact tail
    · exact fun tail => ⟨first, mid, x, ⟨rfl, rfl, rfl⟩, tail⟩

/-- Refinement on the old domain under a possibly nondeterministic continuation.
The existence witness must survive composition. -/
theorem refine_bind (c d : Rel W E R) (k : R → Rel W E S) (w : W)
    (cover : ∀ tr x m, d w tr x m → c w tr x m)
    (available : d.returns w) (next : ∀ tr x m, c w tr x m → (k x).returns m) :
    (d.bind k).returns w ∧ ∀ tr r w', (d.bind k) w tr r w' → (c.bind k) w tr r w' := by
  constructor
  · obtain ⟨tr, x, m, hd⟩ := available
    obtain ⟨ts, y, w', hk⟩ := next tr x m (cover _ _ _ hd)
    exact ⟨tr ++ ts, y, w', tr, m, x, ts, hd, hk, rfl⟩
  · rintro tr r w' ⟨first, mid, x, last, hd, hk, ht⟩
    exact ⟨first, mid, x, last, cover _ _ _ hd, hk, ht⟩

theorem ret_bind (r : R) (k : R → Rel W E S) : (Rel.ret r).bind k = k r := by
  funext w tr v w'
  apply propext
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, h, rfl⟩
    exact h
  · exact fun h => ⟨[], w, r, tr, ⟨rfl, rfl, rfl⟩, h, rfl⟩

theorem lower_let_inline (m : Model W E) (site : Site env)
    {Γ : _root_.SSA.Ctx (iterSig env)} {t : (iterSig env).Ty}
    {a : _root_.SSA.Tm (iterSig env) .imp Γ (argTy site.decl.sig.params)}
    {b : _root_.SSA.Tm (iterSig env) .imp (retTy site.decl.sig.result :: Γ) t}
    {f : Locals Γ → Rel W E (Value (argTy site.decl.sig.params))}
    {g : Locals (retTy site.decl.sig.result :: Γ) → Rel W E (Value t)}
    (ha : lower? m a = some f) (hb : lower? m b = some g)
    (impl : Summary site.decl.sig W E) (exactSummary : m site.decl = Contract.ofSummary impl) :
    lower? m (.let_ (site.app a) b) = some (fun xs =>
      (f xs).bind fun x => inlineSummary impl (arguments site.decl.sig.params x)
        (fun y => g (reply site.decl.sig.result y, xs))) := by
  unfold Site.app
  simp only [lower?]
  rw [ha, hb]
  simp only [bind, Option.bind, pure]
  apply congrArg some
  funext xs
  rw [bind_assoc]
  congr 1
  funext x
  rw [bind_assoc]
  simp only [ret_bind]
  exact inline_call _ _ _ _ _ exactSummary

theorem lower_enter (m : Model W E) :
    lower? m enterTerm = some (fun xs => pthreadMutexEnter m xs.1) := by
  simp only [enterTerm, lower?, Site.app, bind, Option.bind, pure]
  apply congrArg some
  funext xs
  erw [ret_bind, ret_bind, ret_bind, bind_assoc]
  simp only [ret_bind]
  rfl

theorem enter_iff (m : Model W E) (p : BitVec 64) (w : W) (tr : List E) (w' : W) :
    pthreadMutexEnter m p w tr () w' ↔ ∃ rc, lockSite.call m (p, ()) w tr rc w' := by
  constructor
  · rintro ⟨_, _, x, _, call, ⟨rfl, _, rfl⟩, rfl⟩
    exact ⟨x, by simpa only [List.append_nil] using call⟩
  · rintro ⟨rc, h⟩
    exact ⟨tr, w', rc, [], h, ⟨rfl, rfl, rfl⟩, (List.append_nil tr).symm⟩

end Silmaril.Proofs.SSA.SQLite.CallsABI
