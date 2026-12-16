module

public import Silmaril.Proofs.SSA.MorphismCompleteness.CounterRuns

/-! Rigidity of label promises in Neel Krishnaswami's full typing calculus. -/

public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

variable {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR model Γ l} {K : LTyR model Γ k}
    {M : LTyR model Γ j} {t : RTm model Γ l (.lab k)}
    {s : RTm model Γ (.prod k j) (.lab j)}

/-- Carry the predicate and the admission condition along with size.
This lets a fix compose an arbitrary finite number of rounds. -/
@[expose] def Carries (L : LTyR model Γ l) (t : RTm model Γ l (.lab k)) (K : LTyR model Γ k) : Prop :=
  ∀ γ x π, PUnit.unit ∈ K.at γ x → (K.fx x).has π → ∀ y, Returns (t.den γ x) y →
    PUnit.unit ∈ L.at γ y ∧ (L.fx y).has π ∧ size l.erase y = size k.erase x

private theorem iterate (ht : Carries L t K) (hs : Carries (.prod K M) s M) :
    Carries L (.fix t s) M := by
  intro γ x π hx hg y h
  obtain ⟨z, p, q⟩ := (bind ((label_sup s γ).dagger.apply x) (label_sup t γ) y).mp h
  obtain ⟨a, steps, r⟩ := (rounds (label_sup s γ)).mp p
  have inv : PUnit.unit ∈ M.at γ a ∧ (M.fx a).has π ∧ size j.erase a = size j.erase x := by
    clear r
    induction steps with
    | refl => exact ⟨hx, hg, rfl⟩
    | tail _ e ih =>
      obtain ⟨u, v, w⟩ := hs γ _ π ih.1 ih.2.1 _ e
      exact ⟨u, v, w.trans ih.2.2⟩
  obtain ⟨u, v, w⟩ := hs γ _ π inv.1 inv.2.1 _ r
  obtain ⟨u', v', w'⟩ := ht γ z π u v y q
  exact ⟨u', v', w'.trans (w.trans inv.2.2)⟩

private theorem total_step {O : sig.Ty} {V : LTyR model (O :: Γ) j}
    {ρ : model.ty O → model.ty O → Prop}
    {hρ : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n)}
    (h : Carries (.prod K.wk (V.lower ρ hρ)) s.wk V) : Carries (.prod K V.ex) s V.ex := by
  intro γ x π hx hg y p
  rw [LTyR.at_ex] at hx
  rw [LTyR.fx_ex] at hg
  obtain ⟨n, hn⟩ := hx
  have e := h (γ,n) x π hn hg y
  rw [RTm.den_wk] at e
  obtain ⟨u, v, w⟩ := e p
  cases y with
  | inl y =>
    change PUnit.unit ∈ K.wk.at (γ,n) y at u
    change (K.wk.fx y).has π at v
    rw [LTyR.at_wk] at u
    rw [LTyR.fx_wk] at v
    exact ⟨u, v, w⟩
  | inr y =>
    change PUnit.unit ∈ (V.lower ρ hρ).at (γ,n) y at u
    change ((V.lower ρ hρ).fx y).has π at v
    rw [LTyR.at_lower] at u
    rw [LTyR.fx_lower] at v
    obtain ⟨m, _, hm⟩ := u
    have a : PUnit.unit ∈ V.ex.at γ y := by rw [LTyR.at_ex]; exact ⟨m, hm⟩
    have b : (V.ex.fx y).has π := by rw [LTyR.fx_ex]; exact v
    exact ⟨a,b,w⟩

/-- All other judgements are unrestricted, including equations used
to change an effect. -/
@[expose] def Rigid : Judg model (Grades.blind model) → Prop
  | .lab _ L t K => Carries L t K
  | _ => True

theorem rigid {q : Judg model (Grades.blind model)} (d : Der specs (Grades.blind model) q) :
    Rigid q := by
  induction d with
  | stoup =>
    intro γ x π hx hg y h
    obtain rfl := (ret x y).mp h
    exact ⟨hx, hg, rfl⟩
  | fst _ ih => exact fun γ x => ih γ (.inl x)
  | snd _ ih => exact fun γ x => ih γ (.inr x)
  | pair _ _ a b =>
    rintro γ (x | x)
    · exact a γ x
    · exact b γ x
  | top => exact fun _ x => x.elim
  | lam =>
    intro _ _ π _ h
    exact (Fx.not_has_none π h).elim
  | fix _ _ a b => exact iterate a b
  | fixTotal _ _ _ _ _ a b => exact iterate a (total_step b)
  | @sletLab _ _ _ _ _ _ _ _ t s _ _ a b =>
    intro γ x π hx hg y h
    obtain ⟨z, p, q⟩ := (bind ((label_sup s γ).apply x) (label_sup t γ) y).mp h
    obtain ⟨u,v,w⟩ := b γ x π hx hg z p
    obtain ⟨u',v',w'⟩ := a γ z π u v y q
    exact ⟨u',v',w'.trans w⟩
  | subLab _ sub ih =>
    exact fun γ x π hx hg => ih γ x π (sub.sound.1 γ x hx) ((sub.sound.2 x).has hg)
  | narrowLab _ sub ih =>
    intro γ x π hx hg y h
    obtain ⟨u,v,w⟩ := ih γ x π hx hg y h
    exact ⟨sub.sound.1 γ y u, (sub.sound.2 y).has v,w⟩
  | meet _ _ a b =>
    intro γ x π hx hg
    rw [LTyR.at_meet] at hx
    rw [LTyR.fx_meet, Fx.has_both] at hg
    exact hx.elim (fun u => a γ x π u hg.1) (fun u => b γ x π u hg.2)
  | exLab _ ih =>
    intro γ x π hx hg y h
    rw [LTyR.at_ex] at hx
    rw [LTyR.fx_ex] at hg
    obtain ⟨z,hz⟩ := hx
    have p := ih (γ,z) x π hz hg y
    rw [RTm.den_wk, LTyR.at_wk, LTyR.fx_wk] at p
    exact p h
  | frameLab _ _ ih =>
    intro γ x π hx hg y h
    rw [LTyR.at_star] at hx ⊢
    rw [LTyR.fx_star] at hg ⊢
    obtain ⟨_, _, u, f, _⟩ := hx
    obtain ⟨p,v,w⟩ := ih γ x π u hg y h
    exact ⟨⟨.unit,.unit,p,f,trivial⟩,v,w⟩
  | eqEffectLab _ _ eq _ _ _ ih =>
    intro γ x π hx hg y h
    have e := eqLab_iff.mp (sound eq)
    exact ih γ x π hx hg y (transfer (e.1 γ x) (e.2.2 γ x) hx h)
  | thenLab _ _ ih =>
    intro γ x π hx hg y h
    rw [LTyR.at_seq] at hx ⊢
    rw [LTyR.fx_seq_apply, Fx.has_both] at hg ⊢
    obtain ⟨u,v,w⟩ := ih γ x π hx hg.1 y h
    exact ⟨u, ⟨v,hg.2⟩, w⟩
  | forgetLab _ ih => exact ih
  | _ => trivial

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
