module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Transform
public import Silmaril.Proofs.SSA.RestrictiveExits.RelatedLoop
public import Silmaril.Proofs.SSA.RestrictiveExits.Precise

/-! # Recover the exact initial heap at read-only exits -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open RestrictiveExits.Proofs.Allocation (World Tracks After)
open RestrictiveExits.Proofs (tree)
variable {X : Type} [Nominal 𝔸 X] {start : Owned (thr 𝔸)} {B : sig.Ty}

-- Reuse the same two-heap simulation as the partial calculation.
-- The loop case propagates it through induction over pre-fixed points.
private theorem earlier {w u : World 𝔸} (m : w ≤ u)
    {k : (model 𝔸).lab l → (thr 𝔸).Tr X} {Q} :
    After start u k Q ≤ After start w k Q := by
  rintro y g ⟨h, z, x, n, e, t⟩
  exact ⟨h, z, x, World.trans m n, e, t⟩

theorem pull (t : CTm (thr 𝔸) Γ l p) {w : World 𝔸} {γ δ} (env : w.env Γ γ δ)
    (k : (model 𝔸).lab l → (thr 𝔸).Tr X) (Q : Family (thr 𝔸) ((model 𝔸).lab l))
    {x y} (lab : w.lab (shape p) x y) {g}
    (run : Tracks start w (Tree.bind (tree t γ x) k) g)
    (pre : g ∈ twp (specs 𝔸) B t δ Q y) :
    g ∈ twp (specs 𝔸) B t δ (After start w k Q) y := by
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
    simp only [twp] at pre ⊢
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
    let exit := fun a => Tree.bind (s.den γ a) k
    let loop := fun a => Tree.bind (Tree.dagger (t.den γ) a) exit
    intro M pref
    let N := fun b => {v | ∀ u a, w ≤ u → u.lab _ a b → Tracks start u (loop a) v → v ∈ M b}
    refine pre N ?_ w x w.refl lab ?_
    · intro b g' hb u a m e hr
      have eq : loop a = Tree.bind (t.den γ a) (Sum.elim exit loop) := by
        dsimp only [loop]
        rw [Tree.dagger_fix, Tree.bind_assoc]
        congr 1
        funext x
        cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, Tree.ret_bind]
      rw [eq] at hr
      refine pref b (mono t δ ?_ b (ik (World.env_mono m env) (Sum.elim exit loop) _ e hr hb))
      rintro (b|b) v ⟨h, z, (a|a), n, f, ht⟩
      · exact mono s δ (earlier (World.trans m n)) b
          (ih (World.env_mono (World.trans m n) env) k Q f ht h)
      · exact f.elim
      · exact f.elim
      · exact h z a (World.trans m n) f ht
    · simpa only [tree, CTm.den, Tree.bind_assoc] using run
  | _ => exact trivial

variable {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l}
theorem twp_read_only {r : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} {B : sig.Ty} {γ : (model 𝔸).env Γ} {g : Owned (thr 𝔸)}
    {Q : Family (thr 𝔸) ((model 𝔸).lab l)}
    (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r P ε))
    (ro : (eff 𝔸).pred .ro ε) (hp : g ∈ P.sat γ)
    (hw : g ∈ twp (specs 𝔸) B r γ Q ()) :
    g ∈ twp (specs 𝔸) B r γ (fun x => Q x ∩ {g}) () := by
  have valid := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
    (teqEq 𝔸) sat_teqEq_inner keepsEff_teqEq h
  have safe : CValidReg L r P := by
    cases μ
    · exact valid.1
    · exact CValidRegT.forget valid.1
  let D := supp (𝔸 := 𝔸) γ ∪ supp g.1
  have hs := safe γ g hp D Finset.subset_union_left Finset.subset_union_right
  have hr := valid.2 .ro ro γ g hp D Finset.subset_union_left Finset.subset_union_right
  obtain ⟨E, hE⟩ := World.env_self Γ γ
  let w := World.initial (E ∪ supp (𝔸 := 𝔸) g.1.1)
  have init : w.Cells g.1.1 g.1.1 :=
    (World.Cells.self _).mono (World.initial_le Finset.subset_union_right)
  have env : w.env Γ γ γ := World.env_mono (World.initial_le Finset.subset_union_left) hE
  have run : Tracks g w (Tree.bind (tree r γ ()) Tree.ret) g := by
    rw [Tree.bind_ret]
    refine ⟨rfl, rfl, _, D, init, hs.conseq (fun _ => Set.subset_univ _) (fun _ => le_rfl), ?_⟩
    intro D' e v he
    obtain ⟨x, eq, _, hv⟩ := hr.ro_ends Finset.subset_union_right D' e v he
    exact ⟨x, eq, hv⟩
  refine mono r γ ?_ () (pull r env Tree.ret _ (x := ()) trivial run hw)
  rintro e v ⟨hq, u, x, m, _, rt⟩
  exact ⟨hq, rt.ret (init.mono m)⟩

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
