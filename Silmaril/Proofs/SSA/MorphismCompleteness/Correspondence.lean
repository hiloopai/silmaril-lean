module

public import Silmaril.Proofs.SSA.MorphismCompleteness.ObservedTerms

/-! Connecting the observations with Neel Krishnaswami's iteration rules. -/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

variable {A B : sig.Ty} {X : Type} [Nominal ℕ X]

structure Tracks (o : Obs X) (c : model.T X) : Prop where
  exits : ∀ x, o.out x ↔ Returns c x
  diverges : o.marked → model.M.Diverges c .unit

theorem tracks_atom (c : model.T X) : Tracks (atom c) c := ⟨fun _ => Iff.rfl, False.elim⟩

theorem Tracks.bind {p : Obs X} {c : model.T X} {d : X → model.T (model.ty A)}
    {f : X → Obs (model.ty A)} {s : Finset ℕ}
    (hp : Tracks p c) (hf : ∀ x, Tracks (f x) (d x))
    (hc : Supports (↑s : Set ℕ) c) (hd : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) d) :
    Tracks (p.bind f) (c.bind d) := by
  constructor
  · intro y
    rw [Proofs.bind hc hd]
    exact exists_congr fun x => and_congr (hp.exits x) ((hf x).exits y)
  · rintro (h | ⟨x, q, r⟩)
    · exact (hp.diverges h).bind_left equiv hd
    · obtain ⟨_, p⟩ := (hp.exits x).mp q
      exact Machine.Diverges.bind_right hd p (Finset.disjoint_empty_right _) ((hf x).diverges r)

theorem tracks_iter {p : model.ty A → Obs (model.ty B ⊕ model.ty A)}
    {f : model.ty A → model.T (model.ty B ⊕ model.ty A)}
    (hp : ∀ x, Tracks (p x) (f x)) (hf : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) f) (x : model.ty A) :
    Tracks (Obs.iter p x) (Tree.dagger f x) := by
  constructor
  · intro y
    have eq : Obs.back p = fun x a => Returns (f x) (.inr a) :=
      funext fun x => funext fun a => propext ((hp x).exits _)
    rw [rounds hf]
    simp only [Obs.iter, eq]
    exact exists_congr fun a => and_congr Iff.rfl ((hp a).exits _)
  · rintro ⟨U, _, hx, h⟩
    apply Machine.LoopDiverges.diverges equiv hf (Finset.Subset.refl ∅)
    refine ⟨fun a _ => a ∈ U, hx, fun a _ ha => ?_⟩
    rcases h a ha with q | ⟨b, hb, q⟩
    · exact .inl ((hp a).diverges q)
    · obtain ⟨_, r⟩ := ((hp a).exits _).mp q
      exact .inr ⟨_, b, .unit, r, Finset.disjoint_empty_right _, hb⟩

variable {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}

def Correct (l : sig.LTy) : (q : sig.CTy) → Seen l q → Sem model l q → Prop
  | .reg, a, c => Tracks a c
  | .lab _, f, g => ∀ x, Tracks (f x) (g x)

private theorem continuation (r : RTm model (A :: Γ) l .reg) (γ : model.env Γ) :
    FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (fun a : model.ty A => r.den (γ, a)) := by
  intro π h x
  rw [discrete π A x]
  exact reg_sup r _ π h

private theorem fam (P : Assn model (A :: Γ)) (γ : model.env Γ) (π : FinPerm ℕ) :
    π • P.fam γ = P.fam γ := by
  rw [P.fam_smul, smul_eq_of_fixes_supp (by rw [empty_env Γ γ]; simp)]

theorem correct (t : RTm model Γ l p) (γ : model.env Γ) : Correct l p (see t γ) (t.den γ) := by
  induction t with
  | stoup => exact fun x => ⟨fun y => (ret x y).symm, False.elim⟩
  | fst _ ih => exact fun x => ih γ (.inl x)
  | snd _ ih => exact fun x => ih γ (.inr x)
  | pair _ _ a b =>
    rintro (x | y)
    · exact a γ x
    · exact b γ y
  | top => exact fun x => x.elim
  | lam _ ih => exact fun x => ih (γ, x)
  | fix s t a b =>
    exact fun x => (tracks_iter (b γ) (label_sup t γ) x).bind (a γ)
      ((label_sup t γ).dagger.apply x) (label_sup s γ)
  | app t v ih => exact ih γ (model.val v γ)
  | let_ v _ ih => exact ih (γ, model.val v γ)
  | letpair v _ ih => exact ih ((γ, (model.val v γ).1), (model.val v γ).2)
  | case v _ _ a b =>
    simp only [see, RTm.den]
    cases model.val v γ with
    | inl x => exact a (γ, x)
    | inr x => exact b (γ, x)
  | abort v => exact (model.val v γ).elim
  | slet s t a b =>
    cases ‹sig.CTy› with
    | reg => exact (b γ).bind (a γ) (reg_sup t γ) (label_sup s γ)
    | lab _ => exact fun x => (b γ x).bind (a γ) ((label_sup t γ).apply x) (label_sup s γ)
  | op f v r ih =>
    have hc : Supports (↑(∅ : Finset ℕ) : Set ℕ) (model.act f (model.val v γ)) := by
      intro π _
      rw [Model.smul_act, discrete]
    exact (tracks_atom _).bind (fun a => ih (γ, a)) hc (continuation r γ)
  | inhale A P r ih =>
    have hc : Supports (↑(∅ : Finset ℕ) : Set ℕ) (model.inhale A (P.fam γ)) := by intro π _; rw [Model.smul_inhale, fam]
    exact (tracks_atom _).bind (fun a => ih (γ, a)) hc (continuation r γ)
  | exhale A P r ih =>
    have hc : Supports (↑(∅ : Finset ℕ) : Set ℕ) (model.exhale A (P.fam γ)) := by intro π _; rw [Model.smul_exhale, fam]
    exact (tracks_atom _).bind (fun a => ih (γ, a)) hc (continuation r γ)
  | observe A P r ih =>
    have hc : Supports (↑(∅ : Finset ℕ) : Set ℕ) (model.observe A (P.fam γ)) := by intro π _; rw [Model.smul_observe, fam]
    exact (tracks_atom _).bind (fun a => ih (γ, a)) hc (continuation r γ)
  | new r ih =>
    have hc : Supports (↑(∅ : Finset ℕ) : Set ℕ) model.new := fun π _ => model.smul_new π
    have hd : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (fun a : ℕ => r.den (γ, model.ofName a)) :=
      fun π h a => reg_sup r _ π h
    exact (tracks_atom _).bind (fun a => ih (γ, model.ofName a)) hc hd
  | @par _ _ A B r s u _ _ ih =>
    have hc : Supports (↑(∅ : Finset ℕ) : Set ℕ) (model.sch.inter (r.den γ) (s.den γ)) := by
      intro π h
      rw [model.sch.smul_inter, reg_sup r γ π h, reg_sup s γ π h]
    have hd : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (fun x : model.ty (.prod A B) => u.den ((γ, x.1), x.2)) := by
      intro π h x
      rw [discrete π (.prod A B) x]
      exact reg_sup u _ π h
    exact (tracks_atom _).bind (fun x => ih ((γ, x.1), x.2)) hc hd

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
