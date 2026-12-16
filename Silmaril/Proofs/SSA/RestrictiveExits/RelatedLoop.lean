module

public import Silmaril.Proofs.SSA.RestrictiveExits.RelatedReturns

/-! Pull the return guarantee back through the precondition. The loop
invariant existentially binds the current correspondence and machine input. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs.Allocation

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}

variable {X : Type} [Nominal 𝔸 X] {start : Owned (thr 𝔸)} {B : sig.Ty} {p : sig.CTy}

def After (start : Owned (thr 𝔸)) (w : World 𝔸) (k : (model 𝔸).lab l → (thr 𝔸).Tr X)
    (Q : Family (thr 𝔸) ((model 𝔸).lab l)) : Family (thr 𝔸) ((model 𝔸).lab l) :=
  fun y => {g | g ∈ Q y ∧ ∃ u x, w ≤ u ∧ u.lab l x y ∧ Tracks start u (k x) g}

private theorem earlier {w u : World 𝔸} (m : w ≤ u)
    {k : (model 𝔸).lab l → (thr 𝔸).Tr X} {Q} :
    After start u k Q ≤ After start w k Q := by
  rintro y g ⟨h, z, x, n, e, t⟩
  exact ⟨h, z, x, World.trans m n, e, t⟩

theorem pull (t : CTm (thr 𝔸) Γ l p) {w : World 𝔸} {γ δ} (env : w.env Γ γ δ)
    (k : (model 𝔸).lab l → (thr 𝔸).Tr X) (Q : Family (thr 𝔸) ((model 𝔸).lab l))
    {x y} (lab : w.lab (shape p) x y) {g}
    (run : Tracks start w (Tree.bind (tree t γ x) k) g)
    (pre : g ∈ wp (specs 𝔸) B t δ Q y) :
    g ∈ wp (specs 𝔸) B t δ (After start w k Q) y := by
  induction t generalizing w g with
  | stoup =>
    simp only [tree, CTm.den, Tree.ret_bind] at run
    exact ⟨pre, w, x, w.refl, lab, run⟩
  | fst _ ih => exact ih env k Q (x := .inl x) (y := .inl y) lab run pre
  | snd _ ih => exact ih env k Q (x := .inr x) (y := .inr y) lab run pre
  | top => exact x.elim
  | pair _ _ ih ik =>
    cases x <;> cases y <;> first | exact lab.elim | exact ih env k Q lab run pre | exact ik env k Q lab run pre
  | app _ v ih => exact ih env k Q (World.pure_rel v env) run pre
  | lam _ ih => exact ih (γ := (γ, x)) (δ := (δ, y)) ⟨env, lab⟩ k Q (x := ()) (y := ()) trivial run pre
  | let_ v _ ih => exact ih ⟨env, World.pure_rel v env⟩ k Q lab run pre
  | letpair v _ ih =>
    have r := World.pure_rel v env
    exact ih ⟨⟨env, r.1⟩, r.2⟩ k Q lab run pre
  | case v r s ih ik =>
    have h := World.pure_rel v env
    simp only [tree, CTm.den] at run
    simp only [wp] at pre ⊢
    cases e : (model 𝔸).val v γ <;> cases f : (model 𝔸).val v δ <;>
      rw [e, f] at h <;> rw [e] at run <;> rw [f] at pre <;>
      first | exact h.elim | exact ih ⟨env, h⟩ k Q lab run pre | exact ik ⟨env, h⟩ k Q lab run pre
  | abort v => exact ((model 𝔸).val v γ).elim
  | op f v r ih =>
    obtain ⟨a, z, q, d, hq, hd, j⟩ := pre
    refine ⟨a, z, q, d, hq, ?_, j⟩
    intro b hb q' hq' g' j'
    simp only [tree, CTm.den, Tree.bind_assoc] at run
    obtain ⟨u, c, m, h, s⟩ := run.step (World.pure_rel v env) hq hq' j j'
    exact mono r _ (earlier m) () (ih ⟨World.env_mono m env, h⟩ k Q (x := ()) trivial s (hd b hb q' hq' g' j'))
  | @slet _ _ _ p t r ih ik =>
    let next := fun a => Tree.bind (t.den γ a) k
    have s : Tracks start w (Tree.bind (tree r γ x) next) g := by
      cases p <;> simpa only [next, tree, CTm.den, Tree.bind_assoc] using run
    refine mono r δ ?_ y (ik env next _ lab s pre)
    rintro b g' ⟨h, u, a, m, e, s⟩
    exact mono t δ (earlier m) b (ih (World.env_mono m env) k Q e s h)
  | fix s t ih ik =>
    obtain ⟨M, hM, hm⟩ := pre
    let exit := fun a => Tree.bind (s.den γ a) k
    let loop := fun a => Tree.bind (Tree.dagger (t.den γ) a) exit
    refine ⟨After start w loop M, ?_, hm, w, x, w.refl, lab, ?_⟩
    · rintro b g' ⟨hb, u, a, m, e, hr⟩
      have eq : loop a = Tree.bind (t.den γ a) (Sum.elim exit loop) := by
        dsimp only [loop]
        rw [Tree.dagger_fix, Tree.bind_assoc]
        congr 1
        funext x
        cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, Tree.ret_bind]
      rw [eq] at hr
      refine mono t δ ?_ b (ik (World.env_mono m env) (Sum.elim exit loop) _ e hr (hM b hb))
      rintro (b|b) v ⟨h, z, (a|a), n, f, ht⟩
      · exact mono s δ (earlier (World.trans m n)) b
          (ih (World.env_mono (World.trans m n) env) k Q f ht h)
      · exact f.elim
      · exact f.elim
      · exact ⟨h, z, a, World.trans m n, f, ht⟩
    · simpa only [tree, CTm.den, Tree.bind_assoc] using run
  | _ => exact trivial

end Silmaril.SSA.RestrictiveExits.Proofs.Allocation
