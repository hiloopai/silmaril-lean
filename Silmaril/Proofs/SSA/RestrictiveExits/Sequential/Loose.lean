module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.LooseAction
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Represent

/-! Forget freshness only after forgetting exit assertions. The comparison
is closed under extension of the concrete-to-abstract name map. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open RestrictiveExits.Proofs.Allocation (World)
open _root_.SSA.Conservativity.Sequential (embed)
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {B : sig.Ty}

private def image (w : World 𝔸) {l : sig.LTy} (P : Family (Heap 𝔸) ((model 𝔸).lab l)) :
    Family (Heap 𝔸) ((model 𝔸).lab l) :=
  fun y => {g | ∃ u x h, w ≤ u ∧ u.lab l x y ∧ u.Cells h g ∧ h ∈ P x}

private theorem earlierImage {w u : World 𝔸} (m : w ≤ u) {P : Family (Heap 𝔸) ((model 𝔸).lab l)} :
    image u P ≤ image w P := by
  rintro y g ⟨z, x, h, n, e, c, pre⟩
  exact ⟨z, x, h, World.trans m n, e, c, pre⟩

private theorem loosen (t : RTm (model 𝔸) Γ l p) {w : World 𝔸} {γ δ} (env : w.env Γ γ δ)
    (Q : Family (Heap 𝔸) ((model 𝔸).lab l)) {x y} (lab : w.lab (shape p) x y)
    {h g} (cells : w.Cells h g) (pre : h ∈ wp (specs 𝔸) B t γ Q x) :
    g ∈ wp (specs 𝔸) .unit t δ (image w Q) y := by
  induction t generalizing w h g with
  | stoup => exact ⟨w, x, h, w.refl, lab, cells, pre⟩
  | fst _ ih => exact ih env Q (x := .inl x) (y := .inl y) lab cells pre
  | snd _ ih => exact ih env Q (x := .inr x) (y := .inr y) lab cells pre
  | top => exact x.elim
  | pair _ _ ih ik =>
    cases x <;> cases y <;> first | exact lab.elim | exact ih env Q lab cells pre | exact ik env Q lab cells pre
  | app _ v ih => exact ih env Q (World.pure_rel v env) cells pre
  | lam _ ih => exact ih (γ := (γ, x)) (δ := (δ, y)) ⟨env, lab⟩ Q (x := ()) (y := ()) trivial cells pre
  | let_ v _ ih => exact ih ⟨env, World.pure_rel v env⟩ Q lab cells pre
  | letpair v _ ih =>
    have r := World.pure_rel v env
    exact ih ⟨⟨env, r.1⟩, r.2⟩ Q lab cells pre
  | case v r s ih ik =>
    have rel := World.pure_rel v env
    simp only [wp] at pre ⊢
    cases e : (model 𝔸).val v γ <;> cases f : (model 𝔸).val v δ <;>
      rw [e, f] at rel <;> rw [e] at pre <;>
      first | exact rel.elim | exact ih ⟨env, rel⟩ Q lab cells pre | exact ik ⟨env, rel⟩ Q lab cells pre
  | abort v => exact ((model 𝔸).val v γ).elim
  | op f v r ih =>
    refine looseAction f cells (World.pure_rel v env) ?_ pre
    intro u a b h' g' m e c hp
    exact mono r _ (earlierImage m) () (ih ⟨World.env_mono m env, e⟩ Q (x := ()) trivial c hp)
  | slet t r ih ik =>
    refine mono r δ ?_ y (ik env _ lab cells pre)
    rintro b g' ⟨u, a, _, m, e, c, hp⟩
    exact mono t δ (earlierImage m) b (ih (World.env_mono m env) Q e c hp)
  | fix s t ih ik =>
    obtain ⟨M, hM, hm⟩ := pre
    refine ⟨image w M, ?_, w, x, h, w.refl, lab, cells, hm⟩
    rintro b g' ⟨u, a, _, m, e, c, hp⟩
    refine mono t δ ?_ b (ik (World.env_mono m env) _ e c (hM a hp))
    rintro (b|b) v ⟨z, (a|a), h', n, f, c', ht⟩
    · exact mono s δ (earlierImage (World.trans m n)) b
        (ih (World.env_mono (World.trans m n) env) Q f c' ht)
    · exact f.elim
    · exact f.elim
    · exact ⟨z, a, h', World.trans m n, f, c', ht⟩
  | _ => exact trivial

private theorem labSelf (k : sig.LTy) (x : (model 𝔸).lab k) :
    ∃ D, ∀ w : World 𝔸, World.initial D ≤ w → w.lab k x x := by
  induction k with
  | top => exact x.elim
  | arr A =>
    obtain ⟨D, h⟩ := World.ty_self A x
    exact ⟨D, fun _ m => World.ty_mono m h⟩
  | prod _ _ ih ik => cases x <;> first | exact ih _ | exact ik _

def loose (Γ : Ctx sig) (l : sig.LTy) : LTyR (model 𝔸) Γ l :=
  represent l (fun _ _ => Set.univ) (fun _ _ _ _ _ => trivial)

theorem loose_unit {t : LTm sig Γ l p} {L : LTyR (model 𝔸) Γ l} {N : Entry (model 𝔸) Γ p}
    (d : Admits (specs 𝔸) B L (embed (model 𝔸) t) N) :
    Admits (specs 𝔸) .unit (loose Γ l) (embed (model 𝔸) t) N := by
  intro γ x h hp
  obtain ⟨D, hd⟩ := World.env_self Γ γ
  obtain ⟨F, hf⟩ := labSelf (shape p) x
  let w := World.initial (D ∪ F ∪ supp (𝔸 := 𝔸) h)
  have env : w.env Γ γ γ := World.env_mono
    (World.initial_le (Finset.subset_union_left.trans Finset.subset_union_left)) hd
  have lab := hf w (World.initial_le (Finset.subset_union_right.trans Finset.subset_union_left))
  have cells : w.Cells h h := (World.Cells.self _).mono (World.initial_le Finset.subset_union_right)
  refine mono _ γ ?_ x (loosen _ env _ lab cells (d γ x hp))
  erw [loose, represent_at]
  exact fun _ _ _ => trivial

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
