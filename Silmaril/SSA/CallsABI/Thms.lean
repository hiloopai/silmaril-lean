module

public import Silmaril.SSA.CallsABI.Fragment
import Silmaril.Proofs.SSA.CallsABI

/-! Validation rules for finite returning calls. -/

public section
namespace Silmaril.SSA.CallsABI

variable {W E R S T : Type} {env : Env}

/-- The checker neither changes a declaration nor silently admits another prototype. -/
theorem check_spec (d : Decl) (site : Site env) :
    check? env d = some site ↔ d = site.decl := by
  cases site with | mk e h =>
    by_cases eq : d = e <;> simp [check?, eq, h]

theorem admits_unique {d e : Decl} (hd : Admits env d) (he : Admits env e)
    (same : d.target = e.target) : d = e := by
  obtain ⟨_, hd⟩ := hd
  rw [same, he.2] at hd
  exact List.cons.inj hd.symm |>.1

@[simp] theorem ofSummary_run {s : Sig} (f : Summary s W E) (a : s.Args)
    (w : W) (tr : List E) (r : s.Ret) (w' : W) :
    (Contract.ofSummary f).run a w tr r w' ↔ f a w = some (tr, r, w') := by
  exact ⟨And.right, fun h => ⟨by simp [Contract.ofSummary, h], h⟩⟩

/-- Regroup nested let-bindings without changing the order of effects. -/
theorem bind_assoc (c : Rel W E R) (f : R → Rel W E S) (g : S → Rel W E T) :
    (c.bind f).bind g = c.bind (fun x => (f x).bind g) :=
  Proofs.SSA.CallsABI.bind_assoc c f g

/-- Compose final-state frames by union. No disjointness is required. -/
theorem frames_bind {L B : Type} {c : Rel W E R} {k : R → Rel W E S}
    {read : W → L → B} {p q : L → Prop}
    (hc : c.frames read p) (hk : ∀ x, (k x).frames read q) :
    (c.bind k).frames read (fun l => p l ∨ q l) :=
  Proofs.SSA.CallsABI.frames_bind hc hk

/-- Inline an exact summary without dropping its domain or trace. -/
theorem inline_call (site : Site env) (m : Model W E) (a : site.decl.sig.Args)
    (f : Summary site.decl.sig W E) (k : site.decl.sig.Ret → Rel W E R)
    (exactSummary : m site.decl = Contract.ofSummary f) :
    (site.call m a).bind k = inlineSummary f a k :=
  Proofs.SSA.CallsABI.inline_call site m a f k exactSummary

/-- Lift one-way inclusion and a return witness through a continuation defined on every old outcome. -/
theorem refine_bind (c d : Rel W E R) (k : R → Rel W E S) (w : W)
    (cover : ∀ tr x m, d w tr x m → c w tr x m)
    (available : d.returns w) (next : ∀ tr x m, c w tr x m → (k x).returns m) :
    (d.bind k).returns w ∧ ∀ tr r w', (d.bind k) w tr r w' → (c.bind k) w tr r w' :=
  Proofs.SSA.CallsABI.refine_bind c d k w cover available next

/-- Eliminate a silent return immediately followed by a let-binding. -/
theorem ret_bind (r : R) (k : R → Rel W E S) : (Rel.ret r).bind k = k r :=
  Proofs.SSA.CallsABI.ret_bind r k

/-- Inline under an actual λ_iter let, including any effects of argument evaluation. -/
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
        (fun y => g (reply site.decl.sig.result y, xs))) :=
  Proofs.SSA.CallsABI.lower_let_inline m site ha hb impl exactSummary

end Silmaril.SSA.CallsABI
