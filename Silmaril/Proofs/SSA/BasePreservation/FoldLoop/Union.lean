module

public import Silmaril.Proofs.SSA.BasePreservation.FoldLoop.Index

/-! Combine two loop checks. The right check can call anywhere in
the first domain as well as descend inside its own variant. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.FoldLoop.Proofs
open Ref Nom SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l i k : sig.LTy}
  {S : Specs (model N)} {m : Mode} {L : LTyR (model N) Γ l}
  {s : RTm (model N) Γ l (.lab i)} {t : RTm (model N) Γ (.prod i k) (.lab k)}
  {X Y : LTyR (model N) Γ k} {K : LTyR (model N) Γ i}

theorem restrict (h : Ranked S m L s t X) (a : Covers X Y) : Ranked S m L s t Y := by
  obtain ⟨R, K, V, d, b, c⟩ := h
  exact ⟨R, K, V, d, b, trans c a⟩

private theorem join_checks (prev : Ranked S m L s t X) (T : Rank N m)
    (U F : LTyR (model N) (T.sort :: Γ) k) (ds : Bare S m L s K)
    (dt : Bare S m (.prod K.wk F) t.wk U) (hy : Covers U.ex Y)
    (hf : Covers (X.wk.meet (U.lower T.rel T.perm)) F) :
    Ranked S m L s t (X.meet Y) := by
  obtain ⟨R, J, V, a, b, hx⟩ := prev
  let Z := sum R T
  let V' := image (first R T) V
  let U' := image (second R T) U
  let M := V'.meet U'
  let H := J.meet K
  let W := LTyR.prod H.wk (M.lower Z.rel Z.perm)
  have av (γ : (model N).env Γ) j x : V.at (γ, j) x ⊆ M.at (γ, Sum.inl j) x :=
    (include_input (first R T) V γ j x).trans (left V' U' _ x)
  have au (γ : (model N).env Γ) j x : U.at (γ, j) x ⊆ M.at (γ, Sum.inr j) x :=
    (include_input (second R T) U γ j x).trans (right V' U' _ x)
  have old : Bare S m W t.wk V' := by
    refine move (first R T) b W ?_
    rintro γ j (x | x) w hw
    · simp only [W, LTyR.at, LTyR.at_wk] at hw ⊢
      exact left J K γ x hw
    · simp only [W, LTyR.at] at hw ⊢
      rw [LTyR.at_lower R.rel R.perm V γ j x] at hw
      rw [LTyR.at_lower Z.rel Z.perm M γ _ x]
      obtain ⟨z, hz, h⟩ := hw
      exact ⟨.inl z, Sum.Lex.inl hz, av γ z x h⟩
  have next : Bare S m W t.wk U' := by
    refine move (second R T) dt W ?_
    rintro γ j (x | x) w hw
    · simp only [W, LTyR.at, LTyR.at_wk] at hw ⊢
      exact right J K γ x hw
    · have q := hf (γ, j) x hw
      rw [LTyR.at_meet, LTyR.at_wk, LTyR.at_lower T.rel T.perm U γ j x] at q
      simp only [W, LTyR.at]
      rw [LTyR.at_lower Z.rel Z.perm M γ _ x]
      rcases q with q | ⟨z, hz, h⟩
      · have u := hx γ x q
        rw [LTyR.at_ex] at u
        obtain ⟨z, h⟩ := u
        exact ⟨.inl z, Sum.Lex.sep _ _, av γ z x h⟩
      · exact ⟨.inr z, Sum.Lex.inr hz, au γ z x h⟩
  refine ⟨Z, H, M, meet a ds, meet old next, ?_⟩
  intro γ x w hw
  rw [LTyR.at_ex]
  rw [LTyR.at_meet] at hw
  rcases hw with h | h
  · have u := hx γ x h
    rw [LTyR.at_ex] at u
    obtain ⟨z, hz⟩ := u
    exact ⟨.inl z, av γ z x hz⟩
  · have u := hy γ x h
    rw [LTyR.at_ex] at u
    obtain ⟨z, hz⟩ := u
    exact ⟨.inr z, au γ z x hz⟩

theorem merge (a : Ranked S m L s t X) (b : Ranked S m L s t Y) : Ranked S m L s t (X.meet Y) := by
  obtain ⟨T, _, U, d, r, h⟩ := b
  exact join_checks a T U _ d r h (right _ _)

def start (N : Type) [DecidableEq N] [Infinite N] (m : Mode) : Rank N m where
  sort := .unit
  rel _ _ := False
  perm _ _ _ := id
  wf _ := ⟨fun x => .intro x (fun _ h => h.elim)⟩

theorem unit_cover (Y : LTyR (model N) Γ k) : Covers (Y.wk (A := .unit)).ex Y := by
  intro γ x w h
  rw [LTyR.at_ex]
  refine ⟨(), ?_⟩
  rwa [LTyR.at_wk]

theorem prepend (a : Ranked S m L s t X) (b : Bare S m L s K) (c : Bare S m (.prod K X) t Y) :
    Ranked S m L s t Y :=
  restrict (join_checks a (start N m) Y.wk X.wk b (extend c .unit) (unit_cover Y) (left _ _)) (right X Y)

end SSA.BasePreservation.FoldLoop.Proofs
