module

public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Meaning

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Capture.Proofs

variable {s : Signature} {F : Core.Fragment} {T : Core.TypeModel}
  {M : @Core.Model (Vector.types T) F} {a b : s.params.Ty}
  (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)
  (δ : Core.TyEnv s.params.types.length)

theorem feed_eq {d} {Γ : Context s.params.types.length s.params.sizes.length d}
    (γ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) (p : Capture s a)
    (u : Expr F s.scheme.ranges Γ a) (f : Expr F s.scheme.ranges Γ (p.arrows b))
    (ls : Locals s) (ρ : Values T ν δ ls) (e : Expr F s.scheme.ranges (ctx (p.scope ls)) b)
    (eq : f.eval M ν ok δ γ = (p.close ls e).eval M ν ok δ ρ) :
    (p.feed u f).eval M ν ok δ γ = e.eval M ν ok δ (p.extend ν ok δ (u.eval M ν ok δ γ) ls ρ) := by
  induction p generalizing b ls with
  | wild => exact eq
  | bind => exact congrFun eq _
  | both p q hp hq => exact hq u (p.feed u f) _ _ e (hp u f ls ρ (q.close _ e) eq)
  | item i lt p ih => exact ih (.index u i lt) f ls ρ e eq
  | part lo k h p ih => exact ih (.slice u lo (.add lo k) k (fun _ _ => rfl) h) f ls ρ e eq

theorem lambda_eq (p : Capture s a) (ls : Locals s) (ρ : Values T ν δ ls)
    (e : Expr F s.scheme.ranges (ctx (p.scope ls)) b) (x : Value T ν δ a) :
    (p.lambda ls e).eval M ν ok δ ρ x = e.eval M ν ok δ (p.extend ν ok δ x ls ρ) := by
  letI := Vector.types T
  let γ := (ρ.push ((p.close ls e).eval M ν ok δ ρ)).push x
  exact feed_eq (Γ := ((ctx ls).push (p.arrows b)).push a) ν ok δ γ p
    (.leaf fun _ _ => .var 0) (.leaf fun _ _ => .var (Fin.succ 0)) ls ρ e rfl

theorem exists_agree (ls : Locals s) (ρ : Values T ν δ ls) :
    ∃ (l : Pattern.Locals s.params.types.length) (σ : @Core.Env _ _ (Vector.types T) δ l.ctx),
      Agrees ν δ ρ σ := by
  letI := Vector.types T
  induction ls with
  | nil =>
    have : ρ = fun i => i.elim0 := funext fun i => i.elim0
    rw [this]
    exact ⟨[], _, .nil⟩
  | cons z ls ih =>
    obtain ⟨x, a⟩ := z
    let tail : Values T ν δ ls := fun i => ρ i.succ
    obtain ⟨l, σ, env⟩ := ih tail
    have : ρ = tail.push (ρ 0) := funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [this]
    exact ⟨_, _, .push x _ env⟩

variable [@Pattern.Observations (Vector.types T)]
  (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))

theorem matches_extend (p : Capture s a) (x : Value T ν δ a)
    {ls : Locals s} {l : Pattern.Locals s.params.types.length}
    {ρ : Values T ν δ ls} {σ : @Core.Env _ _ (Vector.types T) δ l.ctx}
    (env : Agrees ν δ ρ σ) :
    letI := Vector.types T
    ∃ τ, (p.specialize ν ok V).Matches δ x l σ τ ∧ Agrees ν δ (p.extend ν ok δ x ls ρ) τ := by
  letI := Vector.types T
  induction p generalizing ls l with
  | wild => exact ⟨σ, rfl, env⟩
  | bind name => exact ⟨σ.push x, rfl, .push name x env⟩
  | both p q hp hq =>
    obtain ⟨τ, matched, agree⟩ := hp x env
    obtain ⟨υ, next, done⟩ := hq x agree
    exact ⟨υ, ⟨τ, matched, next⟩, done⟩
  | @item a w i lt p ih =>
    let j : Fin (w.eval ν) := ⟨i.eval ν, lt ν ok⟩
    obtain ⟨τ, matched, agree⟩ := ih (x j) env
    refine ⟨τ, ⟨x j, ?_, matched⟩, agree⟩
    exact congrFun (Vector.eval_get V δ _ (a.erase ν) (w.eval ν) j) x
  | @part a w lo k fits p ih =>
    let y := fun i => x (Pattern.sliceIndex (lo.eval ν) (k.eval ν) (fits ν ok) i)
    obtain ⟨τ, matched, agree⟩ := ih y env
    refine ⟨τ, ⟨y, ?_, matched⟩, agree⟩
    exact congrFun (Vector.eval_sub V δ _ (a.erase ν) (w.eval ν) (lo.eval ν) (k.eval ν) (fits ν ok)) x

end Silmaril.Logic.Lem.Numeric.Source.Capture.Proofs
