module

public import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Programs.Simulation

/-! Howe's method for the closed program syntax. Each compatible step may finish
with simulation on the right. The key lemma tests functions on *related* arguments. -/

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL

open Silmaril.Logic.Isabelle.Logics.CCL
variable {s t u : Term} {v w z : Value}

private inductive H : Term → Term → Prop where
  | bit {b t} : Below (.bit b) t → H (.bit b) t
  | pair {x y x' y' t} : H x x' → H y y' → Below (.pair x' y') t → H (.pair x y) t
  | lam {b c c' t} : H c c' → Below (.lam b c') t → H (.lam b c) t
  | app {x y x' y' t} : H x x' → H y y' → Below (.app x' y') t → H (.app x y) t
  | cases {x d e p l c x' d' e' c' t} : H x x' → H d d' → H e e' → H c c' →
      Below (.cases x' d' e' p l c') t → H (.cases x d e p l c) t

  -- The recursive call is compared with a pre-fixed point. In the key lemma,
  -- beta reduction exposes a strictly smaller evaluation to which induction applies.
  | loop {b e u t} : Below (b.call e u) u → Below u t → H (.fix b e) t

private theorem H.tail (a : H s t) (b : Below t u) : H s u := by
  cases a with
  | bit h => exact .bit (trans h b)
  | pair x y h => exact .pair x y (trans h b)
  | lam c h => exact .lam c (trans h b)
  | app x y h => exact .app x y (trans h b)
  | cases x d e c h => exact .cases x d e c (trans h b)
  | loop k h => exact .loop k (trans h b)

private theorem self (t : Term) : H t t := by
  induction t with
  | bit => exact .bit (refl _)
  | pair _ _ x y => exact .pair x y (refl _)
  | lam _ _ c => exact .lam c (refl _)
  | app _ _ x y => exact .app x y (refl _)
  | cases _ _ _ _ _ _ x d e c => exact .cases x d e c (refl _)

private theorem run (b : Body) {c c' x x' y y' : Term} (hc : H c c') (hx : H x x') (hy : H y y') :
    H (b.run c x y) (b.run c' x' y') := by
  induction b generalizing c c' x x' y y' with
  | env => exact hc
  | x => exact hx
  | y => exact hy
  | bit => exact self _
  | pair _ _ a b => exact .pair (a hc hx hy) (b hc hx hy) (refl _)
  | lam _ _ _ e => exact .lam (e hc hx hy) (refl _)
  | app _ _ a b => exact .app (a hc hx hy) (b hc hx hy) (refl _)
  | cases _ _ _ _ _ _ t d e _ _ k =>
    exact .cases (t hc hx hy) (d hc hx hy) (e hc hx hy) (k hc hx hy) (refl _)
  | subst _ _ _ _ b e a a' => exact b (e hc hx hy) (a hc hx hy) (a' hc hx hy)

private inductive Strong : Value → Value → Prop where
  | bit (b) : Strong (.bit b) (.bit b)
  | pair {x y x' y'} : H x x' → H y y' → Strong (.pair x y) (.pair x' y')
  | lam {b c b' c'} : H (.lam b c) (.lam b' c') →
      (∀ x x', H x x' → H (b.call c x) (b'.call c' x')) → Strong (.lam b c) (.lam b' c')

theorem values_below (m : Matches Below v w) : Below v.term w.term :=
  fold_po fun _ e => deterministic (value_eval v) e ▸ ⟨w, value_eval w, m⟩

private theorem Strong.tail (a : Strong v w) (b : Matches Below w z) : Strong v z := by
  have h := values_below b
  cases a <;> cases z <;> simp only [Matches] at b
  case bit.bit => cases b; exact .bit _
  case pair.pair x y _ _ => exact .pair (x.tail b.1) (y.tail b.2)
  case lam.lam f k _ _ => exact .lam (f.tail h) fun x y a => (k x y a).tail (b y)

private theorem Strong.select (a : Strong v w) {d d' e e' c c' : Term} (p l : Body)
    (hd : H d d') (he : H e e') (hc : H c c') :
    H (v.select d e p l c) (w.select d' e' p l c') := by
  cases a with
  | bit b => cases b <;> assumption
  | pair x y => exact run p hc x y
  | lam f _ => exact run l hc f f

private theorem follow (k : Below t u) (f : Eval t w) (m : Strong v w) :
    ∃ z, Eval u z ∧ Strong v z := by
  obtain ⟨z, e, a⟩ := unfold_po k w f
  exact ⟨z, e, m.tail a⟩

private theorem key (e : Eval s v) (h : H s t) : ∃ w, Eval t w ∧ Strong v w := by
  induction e generalizing t with
  | bit => cases h with
    | bit k => exact follow k (.bit _) (.bit _)
  | pair => cases h with
    | pair x y k => exact follow k (.pair _ _) (.pair x y)
  | lam => cases h with
    | lam c k => exact follow k (.lam _ _) (.lam (.lam c (refl _)) (fun _ _ a => run _ c a a))
  | app e _ ih ih' => cases h with
    | @loop b c u t k l =>
      cases e
      have recCall := H.loop k (refl u)
      obtain ⟨w, ev, m⟩ := ih' (run b (self _) recCall recCall)
      exact follow (trans k l) ev m
    | app f x k =>
      obtain ⟨w, e, a⟩ := ih f
      cases a with
      | lam _ g =>
        obtain ⟨z, e', m⟩ := ih' (g _ _ x)
        exact follow k (.app e e') m
  | cases _ _ ih ih' => cases h with
    | cases x d e c k =>
      obtain ⟨w, f, a⟩ := ih x
      obtain ⟨z, f', m⟩ := ih' (a.select _ _ d e c)
      exact follow k (.cases f f') m

private theorem H.sim (h : H s t) : Below s t := by
  refine ⟨H, ?_, h⟩
  intro x y k v e
  obtain ⟨w, f, a⟩ := key e k
  refine ⟨w, f, ?_⟩
  cases a with
  | bit => rfl
  | pair a b => exact ⟨a, b⟩
  | lam _ g => exact fun x => g x x (self x)

theorem fix_le (b : Body) (c u : Term) (k : Below (b.call c u) u) : Below (.fix b c) u :=
  (H.loop k (refl u)).sim

theorem compatible (b : Body) {c c' x x' y y' : Term}
    (hc : Below c c') (hx : Below x x') (hy : Below y y') :
    Below (b.run c x y) (b.run c' x' y') :=
  (run b ((self _).tail hc) ((self _).tail hx) ((self _).tail hy)).sim

theorem cases_compatible (d e : Term) (p l : Body) {c c' : Term}
    (hx : Below s t) (hc : Below c c') :
    Below (.cases s d e p l c) (.cases t d e p l c') :=
  (H.cases ((self _).tail hx) (self d) (self e) ((self _).tail hc) (refl _)).sim

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL
