module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Returns

/-! Carry the finite correspondence around sequential loops and recover roInv. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.Std
open RestrictiveExits.Proofs.Allocation (World)
variable {Γ : Ctx sig} {l : sig.LTy}
variable {X : Type} [Nominal 𝔸 X] {start : Heap 𝔸} {B : sig.Ty} {p : sig.CTy}

def After (start : Heap 𝔸) (w : World 𝔸) (k : (model 𝔸).lab l → (model 𝔸).T X)
    (Q : Family (Heap 𝔸) ((model 𝔸).lab l)) : Family (Heap 𝔸) ((model 𝔸).lab l) :=
  fun y => {g | g ∈ Q y ∧ ∃ u x, w ≤ u ∧ u.lab l x y ∧ Tracks start u (k x) g}

private theorem earlier {w u : World 𝔸} (m : w ≤ u)
    {k : (model 𝔸).lab l → (model 𝔸).T X} {Q} :
    After start u k Q ≤ After start w k Q := by
  rintro y g ⟨h, z, x, n, e, t⟩
  exact ⟨h, z, x, World.trans m n, e, t⟩

set_option maxHeartbeats 1200000 in
theorem pull (t : RTm (model 𝔸) Γ l p) {w : World 𝔸} {γ δ} (env : w.env Γ γ δ)
    (k : (model 𝔸).lab l → (model 𝔸).T X) (Q : Family (Heap 𝔸) ((model 𝔸).lab l))
    {x y} (lab : w.lab (shape p) x y) {g}
    (run : Tracks start w (Tree.bind (tree t γ x) k) g)
    (pre : g ∈ wp (specs 𝔸) B t δ Q y) :
    g ∈ wp (specs 𝔸) B t δ (After start w k Q) y := by
  induction t generalizing w g with
  | stoup =>
    simp only [tree, RTm.den, Tree.ret_bind] at run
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
    simp only [tree, RTm.den] at run
    simp only [wp] at pre ⊢
    cases e : (model 𝔸).val v γ <;> cases f : (model 𝔸).val v δ <;>
      rw [e, f] at h <;> rw [e] at run <;> rw [f] at pre <;>
      first | exact h.elim | exact ih ⟨env, h⟩ k Q lab run pre | exact ik ⟨env, h⟩ k Q lab run pre
  | abort v => exact ((model 𝔸).val v γ).elim
  | op f v r ih =>
    obtain ⟨a, z, q, d, hq, hd, j⟩ := pre
    refine ⟨a, z, q, d, hq, ?_, j⟩
    intro b hb q' hq' g' j'
    simp only [tree, RTm.den, Tree.bind_assoc] at run
    obtain ⟨u, c, m, h, s⟩ := run.step (World.pure_rel v env) hq hq' j j'
    exact mono r _ (earlier m) () (ih ⟨World.env_mono m env, h⟩ k Q (x := ()) trivial s (hd b hb q' hq' g' j'))
  | @slet _ _ _ p t r ih ik =>
    let next := fun a => Tree.bind (t.den γ a) k
    have s : Tracks start w (Tree.bind (tree r γ x) next) g := by
      cases p <;> simpa only [next, tree, RTm.den, Tree.bind_assoc] using run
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
    · simpa only [tree, RTm.den, Tree.bind_assoc] using run
  | _ => exact trivial

theorem read_only {r : RTm (model 𝔸) Γ l .reg} {P : Assn (model 𝔸) Γ}
    {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ l} {μ : Mode}
    {ε : E.E Γ} {γ : (model 𝔸).env Γ} {g : Heap 𝔸}
    {Q : Family (Heap 𝔸) ((model 𝔸).lab l)}
    (h : Der (specs 𝔸) E (.reg μ L r P ε))
    (ro : E.pred .ro ε) (hp : g ∈ P.sat γ)
    (hw : g ∈ wp (specs 𝔸) B r γ Q ()) :
    g ∈ wp (specs 𝔸) B r γ (fun x => Q x ∩ {g}) () := by
  have valid := Der.sound equivariant noInvent Heap.w1 w2 specs_valid
    (fun _ _ _ _ bad => bad.elim) h
  have hr := ((valid γ).2 .ro ro).1 g hp emp g (join_emp _)
  obtain ⟨D, hD⟩ := World.env_self Γ γ
  let w := World.initial (D ∪ supp (𝔸 := 𝔸) g)
  have init : w.Cells g g := (World.Cells.self _).mono (World.initial_le Finset.subset_union_right)
  have env : w.env Γ γ γ := World.env_mono (World.initial_le Finset.subset_union_left) hD
  have run : Tracks g w (Tree.bind (tree r γ ()) Tree.ret) g := by
    rw [Tree.bind_ret]
    refine ⟨g, init, ⟨_, r.supports_den γ⟩, hr.1, ?_⟩
    intro F x h' ex
    have out : (model 𝔸).M.ExitsTo (r.den γ) g (Res.mk F (x, h')) := ⟨_, _, _, ex, rfl⟩
    rcases hr.2 with ⟨_, never⟩ | ⟨y, _, _, same⟩
    · exact (never _ out).elim
    · exact congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty (same _ out)).1
  refine mono r γ ?_ () (pull r env Tree.ret _ (x := ()) trivial run hw)
  rintro e v ⟨hq, u, x, m, _, rt⟩
  exact ⟨hq, rt.ret (init.mono m)⟩

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
