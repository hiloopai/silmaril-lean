module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Focus

/-!
# Literal replay up to the first resumption

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Proofs

variable {E : Env 𝔸 W Fml Y} {F : E.Q → Prop}

abbrev pad (R : Finset 𝔸) {P : Type u} (v : Finset 𝔸 × P) := (v.1 ∪ R, v.2)

omit [Infinite 𝔸] in
private theorem pad_names (D N Z R : Finset 𝔸) : D ∪ N ∪ Z ∪ R = D ∪ R ∪ N ∪ Z := by ac_rfl

omit [Infinite 𝔸] in
private theorem pad_disjoint {D N Z R B : Finset 𝔸} (h : Disjoint B (D ∪ Z))
    (sub : B ⊆ N) (avoid : Disjoint R (D ∪ N ∪ Z)) : Disjoint B (D ∪ R ∪ Z) := by
  have b := avoid.symm.mono_left (sub.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  simp only [Finset.disjoint_union_right] at h ⊢
  exact ⟨⟨h.1, b⟩, h.2⟩

-- Only the finite prefix has to be replayed literally.
omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem pad_reach [MulAction (FinPerm 𝔸) E.Q] {G R : Finset 𝔸} (en : E.Named G)
    {v w} (r : (sys M sem E).Reach v w) (avoid : Disjoint R w.1) :
    (sys M sem E).Reach (pad R v) (pad R w) := by
  induction r with
  | refl => exact .refl _
  | @tail u z r tr ih =>
    refine (ih (avoid.mono_right (reach_names (Relation.ReflTransGen.single tr)))).tail ?_
    rcases tr with st | ⟨b, mv⟩
    · cases st with
      | @mk D σ σ' q t B N z hf hs hd =>
        left
        change EStep M sem E.part (D ∪ R, σ, q) (D ∪ N ∪ supp z.1 ∪ R, σ', q)
        rw [pad_names]
        exact .mk hf hs (pad_disjoint hd hs.made_subset avoid)
    · cases mv with
      | @mk D σ σ' q q' B N l z hf m hm hf' hd =>
        refine .inr ⟨b, ?_⟩
        change (sys M sem E).move (D ∪ R, σ, q) b (D ∪ N ∪ supp z.1 ∪ R, σ', q')
        rw [pad_names]
        exact EMove.mk hf m hm hf' (pad_disjoint hd (en.known _ _ _ _ _ _ m) avoid)

/-- The original result type, but a resumption may change the entry
at the same part and image. With an empty set it cannot take a backedge. -/
noncomputable abbrev Choose (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (J : Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') (F : E.Q → Prop) :=
  E.loopRD16 M sem J c τ τ F

abbrev next (v : GState S E A) (D : Finset 𝔸) (acc : Bool) (t : 𝔸) (r g : Part 𝔸 W Fml)
    (w : Tree (thrSigF 𝔸 Fml S).R Y) : GState S E A :=
  (D, (v.2.1.dropOut t).dropTok t,
    (((v.2.2.1.1.setThr t w r).putTok t (v.2.1.tok.val t), g, v.2.2.1.2.2), v.2.2.2 || acc))

/-- The source takes a backedge. The resumption can be replayed with
a padded name set and another entry without changing the peer part. -/
@[expose] def Cut (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (τ : A → A') (F : E.Q → Prop) (v : GState S E A) (b : Bool) (z : GState S E A) : Prop :=
  ∃ t x r g, v.2.1.out.val t = some (Sum.inr x, r) ∧
    (v.2.2.2 = true ∨ AtEnd F v.2.2.1) ∧ z = next v z.1 b t r g (Tree.dagger c x) ∧
    (∀ w, let σ := (v.2.2.1.1.setThr t w r).putTok t (v.2.1.tok.val t)
      BigJoin (σ.part (E.part v.2.2.1.2.2)) σ.slots g) ∧
    ∀ R J y, (y, r) ∈ J → τ y = τ x → (sys M sem (Choose M sem E J c τ F)).move
      (pad R v) b (next v (z.1 ∪ R) b t r g (Tree.dagger c y))

section Pause

omit [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A']

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem same_side {σ : Cfg 𝔸 S W Fml Y} {t} {r g e : Part 𝔸 W Fml} {o w}
    (h : BigJoin (((σ.setThr t w r).putTok t o).part e) ((σ.setThr t w r).putTok t o).slots g)
    (w' : Tree (thrSigF 𝔸 Fml S).R Y) :
    BigJoin (((σ.setThr t w' r).putTok t o).part e) ((σ.setThr t w' r).putTok t o).slots g := by
  have comm (a : Tree (thrSigF 𝔸 Fml S).R Y) : (σ.setThr t a r).putTok t o = (σ.putTok t o).setThr t a r := by
    cases o <;> rfl
  simpa only [comm, Cfg.slots_setThr, Cfg.part_setThr] using h

-- Reverse the direction of Krishnaswami's guess_agree while retaining
-- the resumption edge, including its mark and both fitting conditions.
theorem pause : Sys.AgreeM (sys M sem (E.loop M sem c F))
    (sys M sem (Choose M sem E J c τ F)) (Cut M sem E c τ F) where
  step := fun _ _ h => h
  bot := fun _ h => h
  move := by
    rintro u b u' h
    cases h with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
      obtain ⟨⟨σ₂, g₁, q₀⟩, fl⟩ := q
      obtain ⟨x₂, fl'⟩ := q'
      obtain ⟨hm₀, hfl, hgate⟩ := hm
      by_cases hl : ∃ s a r o, l = MvLbl.cont s (Sum.inr a) r o
      · obtain ⟨s, a, r, o, rfl⟩ := hl
        right
        rcases hm₀ with ⟨th, mark⟩ | ⟨_, no, _⟩
        · cases th with
          | thr no _ => exact no.not_cont.elim
          | @resume _ _ g' _ _ _ _ _ hp ho side =>
            cases hmv with
            | cont out jt jg =>
              have efl : fl' = (fl || b) := hfl
              subst fl'
              refine ⟨s, a, r, g', out, hgate s a r _ rfl, rfl, same_side side, ?_⟩
              intro R K y hy eq
              dsimp only [pad, next]
              rw [pad_names]
              refine EMove.mk (B := ∅) hF ?_ (.cont out jt jg) hfit (Finset.disjoint_empty_left _)
              exact ⟨.inl ⟨.resume hp ho ⟨y, eq, hy, rfl⟩ (same_side side _), mark⟩, rfl, hgate⟩
        · exact no.not_cont.elim
      · left
        refine EMove.mk (part := (Choose M sem E J c τ F).part) hF ?_ hmv hfit hd
        refine ⟨resume_guess hm₀ ?_, hfl, hgate⟩
        rintro s (y | a) r o e
        · rfl
        · exact (hl ⟨s, a, r, o, e⟩).elim

theorem unpause {u v : GState S E A} (r : (sys M sem (Choose M sem E ∅ c τ F)).Reach u v) :
    (sys M sem (E.loop M sem c F)).Reach u v := by
  rcases (guess_agree (M := M) (sem := sem) (E := E) (d := Tree.go c)
    (Rs := fun z => GoesD16 ∅ c τ (Sum.map id τ z)) (fun _ _ _ h => h) F (AtEnd F)).reach r with
    h | ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, ⟨_, _, no, _⟩, _⟩, _⟩
  · exact h
  · exact no.elim

theorem include_paused :
    Sys.Sim (sys M sem (Choose M sem E ∅ c τ F)) (sys M sem (Choose M sem E J c τ F)) Eq where
  step := by rintro u v w rfl h; exact ⟨_, h, rfl⟩
  bot := by rintro u v rfl h; exact h
  move := by
    rintro u v b w rfl h
    cases h with
    | @mk D σ σ' q q' B N l z hf m t hf' hd =>
      refine ⟨_, _, EMove.mk (part := (Choose M sem E J c τ F).part)
        (q := q) (q' := q') hf ?_ t hf' hd, id, rfl⟩
      refine ⟨guess_map m.1 (show LRel Eq l l by cases l <;> constructor; rfl) ?_, m.2⟩
      rintro s (y | a) _ r o w _ rfl he
      · exact he
      · obtain ⟨_, _, no, _⟩ := he
        exact no.elim

end Pause

omit [Nominal 𝔸 A'] in
theorem choose_gone {v : GState S E A} {t : 𝔸}
    (gone : KeptRev M sem t (fun _ => ∅) v.1 v.2.1 v.2.2.1.2.1) :
    Goal F (sys M sem (E.loop M sem c F)) v → Goal F (sys M sem (Choose M sem E J c τ F)) v := by
  have sim := (pause (M := M) (sem := sem) (E := E) (F := F) (J := J) (c := c) (τ := τ)).sim_of_inv
    (I := fun u => KeptRev M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.1.2.1)
    (fun _ _ h st => KeptRev.sys_step (E := E.loop M sem c F) (fun _ _ _ => subset_rfl) h st)
    (fun _ _ _ h mv => KeptRev.sys_move (E := E.loop M sem c F) (fun _ _ _ => subset_rfl) h mv)
    (fun _ _ _ h ⟨s, _, _, _, out, _⟩ => (h.out s _ _ out).2)
  exact goal_transfer (Sys.XLe.of_sim sim (fun _ _ h => congrArg (·.2.2) h.1) ⟨rfl, gone⟩)

end Proofs

end SSA.Pool.UniformSwap
