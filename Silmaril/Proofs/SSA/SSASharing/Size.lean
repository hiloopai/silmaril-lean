module

public import Silmaril.SSA.SSASharing.Defs

/-! Expanded syntax sizes, with continuation coefficient one. -/

public section

namespace SSA.Sharing.Proofs

open SSA.Ord

variable {S : Sig} {Γ Δ K N : Ctx S} {A : S.Ty} {ε : Eff} {L : S.LTy} {P : S.CTy}

theorem tmSize_ren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) : tmSize (a.ren ρ) = tmSize a := by
  induction a generalizing Δ <;> simp only [Tm.ren, tmSize, *]

theorem tmSize_up (v : Tm S .pure Γ A) : tmSize (v.up (ε := ε)) = tmSize v := by
  fun_induction (v.up (ε := ε)) <;> simp only [tmSize, *]

theorem rgnSize_ren (r : Rgn S Γ K) (ρ : Ren Γ Δ) : rgnSize (r.ren ρ) = rgnSize r := by
  induction r generalizing Δ <;> simp only [Rgn.ren, rgnSize, tmSize_ren, *]

theorem rgnSize_lren (r : Rgn S Γ K) (κ : Ren K N) : rgnSize (r.lren κ) = rgnSize r := by
  induction r generalizing N <;> simp only [Rgn.lren, rgnSize, *]

theorem join_size (r : ARgn S (A :: Γ) K) (b : ARgn S Γ [A]) :
    rgnSize (join r b).rgn = 2 + rgnSize b.rgn + rgnSize r.rgn := by
  simp only [join, ARgn.rgn, rgnSize, blockSum, ARgn.rgn_lren, rgnSize_lren]
  omega

theorem bind_size (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : ARgn S (A :: Δ) K) :
    rgnSize (bind a ρ r).rgn = bindCost a + rgnSize r.rgn := by
  induction a generalizing Δ K <;>
    simp only [bind, bindCost, *, join_size, jump, ARgn.rgn, rgnSize, blockSum, Val.tm,
      tmSize, tmSize_up, ARgn.rgn_ren, ARgn.rgn_lren, rgnSize_ren, rgnSize_lren] <;> omega

theorem bindCost_le (a : Tm S ε Γ A) : bindCost a ≤ 8 * tmSize a := by
  induction a <;> simp only [tmSize, bindCost] <;> omega

theorem route_size (L : S.LTy) (κ : Ren (leaves L) K) :
    rgnSize (route (Γ := Γ) L κ).rgn ≤ 6 * interfaceSize L := by
  induction L generalizing Γ with
  | arr _ | top => simp only [route, ARgn.rgn, rgnSize, blockSum, Val.tm, tmSize, interfaceSize]; omega
  | prod L M ihL ihM =>
    have h := ihL (Γ := .sum L.erase M.erase :: Γ) ((Ren.appR (leaves M)).comp κ)
    have g := ihM (Γ := .sum L.erase M.erase :: Γ) (Ren.appL.comp κ)
    simp only [route, ARgn.rgn, rgnSize, Val.tm, tmSize, interfaceSize]
    omega

theorem lower_size (u : LTm S Γ L P) : tmSize (lower u) ≤ 3 * labSize u := by
  induction u <;>
    simp only [lower, labSize, tmSize, Tm.wk₁, tmSize_ren, tmSize_up] <;> try omega
  case slet Γ L M P t u _ _ =>
    cases P <;> simp only [tmSize, Tm.wk₁, tmSize_ren] <;> omega

theorem back_size (u : LTm S Γ L P) :
    rgnSize (back u).rgn ≤ 24 * labSize u + 6 * interfaceSize L := by
  rw [back, bindId, bind_size]
  have := route_size (Γ := P.ext Γ) L (Ren.id _)
  have := lower_size u
  have := bindCost_le (lower u)
  omega

theorem blockSum_le_mul (N : Ctx S) (f g : ∀ ⦃B⦄, Var N B → Nat) (c : Nat)
    (h : ∀ ⦃B⦄ (x : Var N B), f x ≤ c * g x) :
    blockSum N f ≤ c * blockSum N g := by
  induction N with
  | nil => simp only [blockSum, Nat.mul_zero, Nat.le_refl]
  | cons B N ih =>
    simp only [blockSum, Nat.mul_add]
    exact Nat.add_le_add (h .z) (ih _ _ (fun _ x => h (.s x)))

theorem normalize_size (r : Rgn S Γ K) : rgnSize (normalize r).rgn ≤ 8 * rgnSize r := by
  induction r with
  | wh N r W ih ihW =>
    have g := blockSum_le_mul N (fun _ x => 1 + rgnSize (normalize (W x)).rgn)
      (fun _ x => 1 + rgnSize (W x)) 8 (by intro A x; have := ihW x; omega)
    simp only [normalize, ARgn.rgn, rgnSize]
    omega
  | br _ a | let_ a _ _ | letpair a _ _ | case a _ _ _ _ =>
    have := bindCost_le a
    simp only [normalize, bindId, bind_size, ARgn.rgn, rgnSize, Val.tm, tmSize,
      ARgn.rgn_ren, rgnSize_ren]
    omega

private theorem fork_size {B : S.Ty} (i : Var K (.sum A B)) (b : ARgn S Γ (A :: B :: K)) :
    rgnSize (fork i b).rgn = 9 + rgnSize b.rgn := by
  simp only [fork, ARgn.rgn, rgnSize, blockSum, ARgn.rgn_lren, rgnSize_lren,
    forkBlocks, Val.tm, tmSize]
  omega

theorem withEntries_size (M : S.LTy) (i : Var K M.erase) (f : Client Γ K M) (n : Nat)
    (hf : ∀ J ρ μ, rgnSize (f J ρ μ).rgn = n) :
    rgnSize (withEntries M i f).rgn = 9 * forks M + n := by
  induction M generalizing K n with
  | arr _ | top =>
    simp only [withEntries, forks, Nat.mul_zero, Nat.zero_add]
    exact hf _ _ _
  | prod L M ihL ihM =>
    simp only [withEntries, fork_size, forks]
    rw [ihL _ _ (9 * forks M + n)]
    · omega
    · intro J ρ μ
      exact ihM _ _ n (fun _ _ _ => hf _ _ _)

theorem link_size {M : S.LTy} (q : ARgn S (M.erase :: Γ) K) (b : ARgn S Γ (leaves M)) :
    rgnSize (link (M := M) q b).rgn = 2 + 9 * forks M + rgnSize b.rgn + rgnSize q.rgn := by
  rw [link, join_size, withEntries_size M _ _ (rgnSize b.rgn)]
  · omega
  · intro J ρ μ
    rw [ARgn.rgn_lren, rgnSize_lren]

theorem enter_size {M : S.LTy} (q : ARgn S (M.erase :: Γ) K) (m : Var (leaves M) A) :
    rgnSize (enter (M := M) q m).rgn = 4 + 9 * forks M + rgnSize q.rgn := by
  simp only [enter, link_size, ARgn.rgn_ren, rgnSize_ren, ARgn.rgn, rgnSize, Val.tm, tmSize]
  omega

end SSA.Sharing.Proofs
