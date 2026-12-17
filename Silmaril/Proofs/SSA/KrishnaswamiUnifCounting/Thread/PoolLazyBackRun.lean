module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackRun.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
private theorem bk_tr_step {M : Machine 𝔸 S W} {L : SSA.Pool.Env 𝔸 W Fml Z}
    (v s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) (gh : BkGh 𝔸) (h : (sys M sem L).tr v s') :
    ∃ gh', (bkSys M sem L).tr (v, gh) (s', gh') ∧
      ((sys M sem L).move v true s' → (bkSys M sem L).move (v, gh) true (s', gh')) := by
  by_cases hm : ∃ acc, (sys M sem L).move v acc s'
  · obtain ⟨acc, hm⟩ := hm
    exact ⟨gh, Or.inr ⟨acc, hm, rfl⟩, fun h' => ⟨h', rfl⟩⟩
  · rcases h with hs | hm'
    · obtain ⟨D, σ, q⟩ := v
      cases hs with
      | mk hf hst hd =>
        exact ⟨_, Or.inl (BkStep.mk (gh := gh) hf hst hd), fun h' => absurd ⟨true, h'⟩ hm⟩
    · exact absurd hm' hm

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Nominal 𝔸 Z] in
theorem LzBackT.proof_env_eq {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h : LzBackT M sem E F fz bs gh D σ g x D' σ' x') : x'.env = x.env.env := by
  obtain ⟨_, _, _, _, _, hLib, _⟩ := h
  exact hLib.env

private theorem back_step_one (hS : BackStepOk M sem E fz own G Rs F bs)
    (v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸)
    (hs : (bkSys M sem (Env.lazyOf M sem E G Rs F)).step v v')
    (hout : v.1.2.1.out = FMap.empty) (hout' : v'.1.2.1.out = FMap.empty)
    (hsafe : SafeActs M v.1.2.1) (hpr : PrAt bs (lzOf v'.1.2.2))
    (hK : Known (Env.lazyOf M sem E G Rs F) v.1.1 v.1.2.1 v.1.2.2)
    (hsh : ShownAt M sem E G Rs F v.1.2.2)
    (hI : BackInvAt M sem E own G Rs F v) (hI' : BackInvAt M sem E own G Rs F v')
    (t : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (hB : LzBackT M sem E F fz bs v.2 v.1.1 v.1.2.1
      ((Env.lazyOf M sem E G Rs F).part v.1.2.2) (lzOf v.1.2.2) t.1 t.2.1 t.2.2) :
    ∃ t' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q,
      LzBackT M sem E F fz bs v'.2 v'.1.1 v'.1.2.1
        ((Env.lazyOf M sem E G Rs F).part v'.1.2.2) (lzOf v'.1.2.2) t'.1 t'.2.1 t'.2.2 ∧
      ∀ acc : Bool, (acc = true → F (lzOf v.1.2.2).env.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move t acc t' := by
  obtain ⟨⟨D, σ, q⟩, gh⟩ := v
  obtain ⟨D₀, σ₀, x₀⟩ := t
  have he : x₀.env = (lzOf q).env.env := hB.proof_env_eq
  obtain ⟨D'', σ'', x'', hB', hmv⟩ :=
    hS D σ q gh v' D₀ σ₀ x₀ hB hI hK hsh hs hsafe hout hout' hpr hI'
  exact ⟨(D'', σ'', x''), hB', fun acc hacc => hmv acc fun h => by rw [he]; exact hacc h⟩

private theorem back_move_one (hM : BackMoveOk M sem E fz own G Rs F bs)
    (v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸) {acc : Bool}
    (hm : (bkSys M sem (Env.lazyOf M sem E G Rs F)).move v acc v')
    (hout : v.1.2.1.out = FMap.empty) (hout' : v'.1.2.1.out = FMap.empty)
    (hpr : PrAt bs (lzOf v'.1.2.2))
    (hK : Known (Env.lazyOf M sem E G Rs F) v.1.1 v.1.2.1 v.1.2.2)
    (hsh' : ShownAt M sem E G Rs F v'.1.2.2)
    (hI : BackInvAt M sem E own G Rs F v) (hI' : BackInvAt M sem E own G Rs F v')
    (t : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (hB : LzBackT M sem E F fz bs v.2 v.1.1 v.1.2.1
      ((Env.lazyOf M sem E G Rs F).part v.1.2.2) (lzOf v.1.2.2) t.1 t.2.1 t.2.2) :
    ∃ t' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q,
      LzBackT M sem E F fz bs v'.2 v'.1.1 v'.1.2.1
        ((Env.lazyOf M sem E G Rs F).part v'.1.2.2) (lzOf v'.1.2.2) t'.1 t'.2.1 t'.2.2 ∧
      ((acc = false ∧ t' = t) ∨
        ((sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).step t t' ∧ (acc = true → F (lzOf v.1.2.2).env.env)) ∨
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move t acc t') := by
  obtain ⟨⟨D, σ, q⟩, gh⟩ := v
  obtain ⟨s', gh'⟩ := v'
  obtain ⟨hm, hg⟩ := hm
  dsimp only at hg
  subst hg
  obtain ⟨D₀, σ₀, x₀⟩ := t
  obtain ⟨D'', σ'', x'', hB', h⟩ := hM D σ q _ acc s' D₀ σ₀ x₀ hB hI hK hm hout hout' hpr hI' hsh'
  exact ⟨(D'', σ'', x''), hB', h⟩

private theorem seq_choose {T : Type*} (R : ℕ → T → Prop) (P : ℕ → T → T → Prop) {t₀ : T}
    (h0 : R 0 t₀) (h : ∀ i t, R i t → ∃ t', R (i + 1) t' ∧ P i t t') :
    ∃ g : ℕ → T, g 0 = t₀ ∧ ∀ i, R i (g i) ∧ P i (g i) (g (i + 1)) := by
  let g : (i : ℕ) → {t // R i t} := fun i => Nat.rec (motive := fun i => {t // R i t})
    ⟨t₀, h0⟩ (fun i t => ⟨Classical.choose (h i t.1 t.2), (Classical.choose_spec (h i t.1 t.2)).1⟩) i
  exact ⟨fun i => (g i).1, rfl, fun i => ⟨(g i).2, (Classical.choose_spec (h i (g i).1 (g i).2)).2⟩⟩

theorem proof_backInv_of_seq (hI : BackInvOk M sem E own G Rs F)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty)
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (h0 : BackInvAt M sem E own G Rs F (f 0)) : ∀ i, BackInvAt M sem E own G Rs F (f i) := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    exact hI (f i) (f (i + 1)) (htr i) (hK i) (hsh i) (hsh (i + 1)) (hsafe i) (hout i)
      (hout (i + 1)) ih

theorem proof_back_inf_of (hS : BackStepOk M sem E fz own G Rs (fun _ => False) bs)
    (hM : BackMoveOk M sem E fz own G Rs (fun _ => False) bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs fun _ => False).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs fun _ => False)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧
      (bkSys M sem (Env.lazyOf M sem E G Rs fun _ => False)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, @Known 𝔸 _ _ S W _ Fml _ Z _ _ _ (Env.lazyOf M sem E G Rs fun _ => False)
      (Env.lazyOfMulAction M sem E G Rs fun _ => False) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs (fun _ => False) (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs (fun _ => False) (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E (fun _ => False) fz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs fun _ => False).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') := by
  let R : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) → Prop := fun i t =>
    LzBackT M sem E (fun _ => False) fz bs (f i).2 (f i).1.1 (f i).1.2.1
      ((Env.lazyOf M sem E G Rs fun _ => False).part (f i).1.2.2) (lzOf (f i).1.2.2) t.1 t.2.1 t.2.2
  let P : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) →
      (Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) → Prop := fun i t t' =>
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach t t' ∧
      ((bkSys M sem (Env.lazyOf M sem E G Rs fun _ => False)).move (f i) true (f (i + 1)) →
        ∃ s₁ s₂, (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach t s₁ ∧
          (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move s₁ true s₂ ∧
          (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach s₂ t')
  have hstep : ∀ i t, R i t → ∃ t', R (i + 1) t' ∧ P i t t' := by
    intro i t hR
    by_cases hmv : (bkSys M sem (Env.lazyOf M sem E G Rs fun _ => False)).move (f i) true (f (i + 1))
    · obtain ⟨t', hB', hd⟩ := back_move_one hM _ _ hmv (hout i) (hout (i + 1)) (hpr (i + 1)) (hK i)
        (hsh (i + 1)) (hInv i) (hInv (i + 1)) t hR
      rcases hd with ⟨h, -⟩ | ⟨-, h⟩ | h
      · exact Bool.noConfusion h
      · exact False.elim (h rfl)
      · exact ⟨t', hB', Sys.Reach.move h, fun _ => ⟨t, t', Sys.Reach.refl _, h, Sys.Reach.refl _⟩⟩
    · rcases htr i with hs | ⟨acc, hm⟩
      · obtain ⟨t', hB', hm'⟩ := back_step_one hS _ _ hs (hout i) (hout (i + 1)) (hsafe i)
          (hpr (i + 1)) (hK i) (hsh i) (hInv i) (hInv (i + 1)) t hR
        exact ⟨t', hB', Sys.Reach.move (hm' false fun h => absurd h Bool.false_ne_true),
          fun h => absurd h hmv⟩
      · cases acc with
        | true => exact absurd hm hmv
        | false =>
          obtain ⟨t', hB', hd⟩ := back_move_one hM _ _ hm (hout i) (hout (i + 1)) (hpr (i + 1))
            (hK i) (hsh (i + 1)) (hInv i) (hInv (i + 1)) t hR
          refine ⟨t', hB', ?_, fun h => absurd h hmv⟩
          rcases hd with ⟨-, rfl⟩ | ⟨h, -⟩ | h
          · exact Sys.Reach.refl _
          · exact Sys.Reach.step h
          · exact Sys.Reach.move h
  obtain ⟨g, hg0, hg⟩ := seq_choose R P (t₀ := (D', σ', x')) h0 hstep
  have := Sys.Inf.of_seq_reach (S := sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)) (f := g)
    (fun i => (hg i).2.1)
    (fun i => by
      obtain ⟨j, hij, hj⟩ := hmk i
      exact ⟨j, hij, (hg j).2.2 hj⟩) 0
  rwa [hg0] at this

theorem proof_back_live_of (hS : BackStepOk M sem E fz own G Rs F bs)
    (hM : BackMoveOk M sem E fz own G Rs F bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hlv : ∀ i, ∃ j, i ≤ j ∧ ((bkSys M sem (Env.lazyOf M sem E G Rs F)).step (f j) (f (j + 1)) ∨
      (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f j) true (f (j + 1))))
    (hF : ∀ i, F (lzOf (f i).1.2.2).env.env)
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs F (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F fz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (V6807f849.Sys.live (sys M sem (SSA.SC.Pool.Env.liberal M sem E F))).Inf (D', σ', x') := by
  let R : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) → Prop := fun i t =>
    LzBackT M sem E F fz bs (f i).2 (f i).1.1 (f i).1.2.1
      ((Env.lazyOf M sem E G Rs F).part (f i).1.2.2) (lzOf (f i).1.2.2) t.1 t.2.1 t.2.2
  let P : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) →
      (Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) → Prop := fun i t t' =>
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach t t' ∧
      ((bkSys M sem (Env.lazyOf M sem E G Rs F)).step (f i) (f (i + 1)) ∨
          (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f i) true (f (i + 1)) →
        ∃ s₁ s₂, (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach t s₁ ∧
          ((sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).step s₁ s₂ ∨
            (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move s₁ true s₂) ∧
          (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach s₂ t')
  have hstep : ∀ i t, R i t → ∃ t', R (i + 1) t' ∧ P i t t' := by
    intro i t hR
    by_cases hs : (bkSys M sem (Env.lazyOf M sem E G Rs F)).step (f i) (f (i + 1))
    · obtain ⟨t', hB', hm'⟩ := back_step_one hS _ _ hs (hout i) (hout (i + 1)) (hsafe i)
        (hpr (i + 1)) (hK i) (hsh i) (hInv i) (hInv (i + 1)) t hR
      have hm := hm' true fun _ => hF i
      exact ⟨t', hB', Sys.Reach.move hm,
        fun _ => ⟨t, t', Sys.Reach.refl _, Or.inr hm, Sys.Reach.refl _⟩⟩
    · by_cases hmv : (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f i) true (f (i + 1))
      · obtain ⟨t', hB', hd⟩ := back_move_one hM _ _ hmv (hout i) (hout (i + 1)) (hpr (i + 1))
          (hK i) (hsh (i + 1)) (hInv i) (hInv (i + 1)) t hR
        rcases hd with ⟨h, -⟩ | ⟨h, -⟩ | h
        · exact Bool.noConfusion h
        · exact ⟨t', hB', Sys.Reach.step h,
            fun _ => ⟨t, t', Sys.Reach.refl _, Or.inl h, Sys.Reach.refl _⟩⟩
        · exact ⟨t', hB', Sys.Reach.move h,
            fun _ => ⟨t, t', Sys.Reach.refl _, Or.inr h, Sys.Reach.refl _⟩⟩
      · rcases htr i with hs' | ⟨acc, hm⟩
        · exact absurd hs' hs
        · cases acc with
          | true => exact absurd hm hmv
          | false =>
            obtain ⟨t', hB', hd⟩ := back_move_one hM _ _ hm (hout i) (hout (i + 1)) (hpr (i + 1))
              (hK i) (hsh (i + 1)) (hInv i) (hInv (i + 1)) t hR
            refine ⟨t', hB', ?_, fun h => h.elim (fun h => absurd h hs) fun h => absurd h hmv⟩
            rcases hd with ⟨-, rfl⟩ | ⟨h, -⟩ | h
            · exact Sys.Reach.refl _
            · exact Sys.Reach.step h
            · exact Sys.Reach.move h
  obtain ⟨g, hg0, hg⟩ := seq_choose R P (t₀ := (D', σ', x')) h0 hstep
  have := V6807f849.Sys.live_inf_of_seq (S := sys M sem (SSA.SC.Pool.Env.liberal M sem E F)) (f := g)
    (fun i => (hg i).2.1)
    (fun i => by
      obtain ⟨j, hij, hj⟩ := hlv i
      exact ⟨j, hij, (hg j).2.2 hj⟩) 0
  rwa [hg0] at this

end

end SSA.V710257e1.SC.Pool
