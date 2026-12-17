module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Invariance
public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Ghosts

/-! Reconstruct a typing in the original mode. Partial replay requires
inaccessible parallel heads. Equation proofs are used whole. -/

public section
namespace SSA.BasePreservation.ProtectedNames.Proofs
open Ref Nom SSA.Std SepAlg Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty} {nb : Bool}
variable {ax : Table N}
local notation "E" => HeapTypicality.effects N

variable {H : Guard N}

private def Replay (ax : Table N) (H : Guard N) (nb : Bool) : Site.J N → Prop
  | .reg m L r P _ => (H.par → m = .tot) → ∀ g : Fence H _, g.Good nb r →
      WithTable ax (.reg m (g.lab nb L) r (g.cut P) (grade nb))
  | .lab m L t M => (H.par → m = .tot) → ∀ g : Fence H _, g.Good nb t →
      WithTable ax (.lab m (g.lab nb L) t (g.lab nb M))
  | .eqReg .. | .eqLab .. => True

private theorem play (sound : ∀ {j : Site.J N}, WithTable ax j → j.Valid)
    {j : Site.J N} (d : WithTable ax j) : Replay ax H nb j := by
  induction d with
  | eqEffectReg _ _ _ a _ _ | subEffectReg _ _ a => exact a
  | eqEffectLab _ he _ _ a _ _ =>
    intro m g h
    have same := congrArg (g.lab nb) he
    simp only [Fence.set] at same
    exact same ▸ a m g h
  | thenReg _ _ a | thenLab _ _ a => simpa only [Replay, Fence.seq] using a
  | roInv d hr G F δ a =>
    intro m g h
    exact g.invariant nb _ d hr G F δ (a m g h)
  | subLab _ e a => exact fun m g h => .subLab (a m g h) (g.mono nb e)
  | narrowLab _ e a => exact fun m g h => .narrowLab (a m g h) (g.mono nb e)
  | narrowReg _ e a => exact fun m g h => .narrowReg (a m g h) (g.mono nb e)
  | conseq _ e a => exact fun m g h => .conseq (a m g h) (fun _ _ k => ⟨e _ k.1, k.2⟩)
  | meet _ _ a b => intro m g h; rw [g.meet]; exact .meet (a m g h) (b m g h)
  | or _ _ a b => intro m g h; rw [g.either]; exact .or (a m g h) (b m g h)
  | frameReg _ F a => intro m g h; rw [g.frame, g.star]; exact .frameReg (a m g h) (g.cut F)
  | frameLab _ F a => intro m g h; rw [g.frame, g.frame]; exact .frameLab (a m g h) (g.cut F)
  | stoup => exact fun _ _ _ => .stoup
  | top => exact fun _ _ _ => .top
  | fst _ a => exact fun m g h => .fst (a m g h)
  | snd _ a => exact fun m g h => .snd (a m g h)
  | pair _ _ a b => exact fun m g h => .pair (a m g fun γ k => (h γ k).1) (b m g fun γ k => (h γ k).2)
  | sletReg _ _ a b =>
    exact fun m g h => .sletReg (a m g fun γ k => (h γ k).1) (b m g fun γ k => (h γ k).2)
  | sletLab _ _ a b =>
    exact fun m g h => .sletLab (a m g fun γ k => (h γ k).1) (b m g fun γ k => (h γ k).2)
  | exLab _ a =>
    intro m g h
    have u := a m g.skip (g.good_wk nb h)
    rw [g.unused] at u
    exact .subLab (.exLab u) (g.ex nb _)
  | exReg _ a =>
    intro m g h
    have u := a m g.skip (g.good_wk nb h)
    rw [g.unused] at u
    exact .conseq (.exReg u) (fun _ _ ⟨⟨v, hv⟩, k⟩ => ⟨v, hv, k⟩)
  | fixTotal ρ he wf _ _ a b =>
    intro m g h
    have u := b m g.skip (g.good_wk nb (fun γ k => (h γ k).2))
    simp only [Fence.lab, g.unused] at u
    refine .subLab (.fixTotal ρ he wf (a m g (fun γ k => (h γ k).1)) ?_) (g.ex nb _)
    exact .narrowLab u (.prod (.refl _) (g.lower nb _ ρ he))
  | lam _ a =>
    intro m g h
    exact .lam (𝓔 := E) (ε := grade nb)
      (.narrowReg (a m g.lift (fun ⟨γ, v⟩ k => h γ k.1 v k.2)) (g.under nb _))
  | app _ v _ a =>
    intro m g h
    refine .conseq (.app (a m g fun γ k => (h γ k).1) v (Fx.le_refl _)) ?_
    exact fun γ _ ⟨p, k, z⟩ => ⟨p, ⟨k, (h γ k).2⟩, z⟩
  | bot => exact fun _ _ _ => .subEffectReg (.conseq .bot (fun _ _ h => h.1)) (Fx.one_le _)
  | abort v => exact fun _ _ _ => .subEffectReg (.abort v) (Fx.one_le _)
  | let_ _ a =>
    intro m g h
    have b := a m g.lift (fun ⟨γ, v⟩ k => (h γ k.1).2 v k.2)
    refine .let_ (.conseq (.narrowReg b (g.under nb _)) ?_)
    rintro ⟨γ, v⟩ _ ⟨⟨p, k, z⟩, e⟩
    exact ⟨⟨p, e⟩, ⟨k, e.symm ▸ (h γ k).1⟩, z⟩
  | letpair _ a =>
    intro m g h
    have b := a m g.lift.lift (fun ⟨⟨γ, x⟩, y⟩ k => (h γ k.1.1).2 x y k.1.2 k.2)
    refine .letpair (.conseq (.narrowReg (.narrowReg b (g.lift.under nb _)) (g.under nb _).wk) ?_)
    rintro ⟨⟨γ, x⟩, y⟩ _ ⟨⟨p, k, z⟩, e⟩
    have u := (h γ k).1
    change _ = (x, y) at e
    rw [e, Safe, supp_prod, Finset.disjoint_union_left] at u
    exact ⟨⟨p, e⟩, ⟨⟨k, u.1⟩, u.2⟩, z⟩
  | case _ _ a b =>
    intro m g h
    have left := a m g.lift (fun ⟨γ, v⟩ k => (h γ k.1).2.1 v k.2)
    have right := b m g.lift (fun ⟨γ, v⟩ k => (h γ k.1).2.2 v k.2)
    refine .subEffectReg (.case (𝓔 := E) (ε := grade nb) (ε' := grade nb)
      (.conseq (.narrowReg left (g.under nb _)) ?_) (.conseq (.narrowReg right (g.under nb _)) ?_))
      ⟨False.elim, False.elim, fun k => ⟨k, k⟩⟩
    all_goals
      rintro ⟨γ, v⟩ _ ⟨⟨p, k, z⟩, e⟩
      have u := (h γ k).1
      first | change _ = Sum.inl v at e; rw [e, Safe, supp_inl] at u
            | change _ = Sum.inr v at e; rw [e, Safe, supp_inr] at u
      exact ⟨⟨p, e⟩, ⟨k, u⟩, z⟩
  | new _ a =>
    intro m g h
    have b := a m g.lift (fun ⟨γ, v⟩ k => h γ k.1 v k.2)
    refine .subEffectReg (.new (𝓔 := E) (ε := grade nb) (.conseq (.narrowReg b (g.under nb _)) ?_))
      (Fence.nonblocking (ε := .detNb) trivial)
    exact fun ⟨γ, _⟩ _ ⟨⟨p, k, z⟩, e⟩ => ⟨⟨p, e⟩, ⟨k, e.mono_right (g.sub γ)⟩, z⟩
  | op v e _ a =>
    exact fun m g h => g.action v e _ h (a m g.lift fun ⟨γ, x⟩ k => (h γ k.1).2 x k.2)
  | opFresh v e hf _ a =>
    exact fun m g h => g.freshAction v e _ h hf (a m g.lift fun ⟨γ, x⟩ k => (h γ k.1).2 x k.2)
  | exhale e hd _ a =>
    exact fun m g h => g.exhale e h hd (a m g.lift fun ⟨γ, x⟩ k => (h γ k.1).2 x k.2)
  | observe e hf d a =>
    intro m g h
    exact g.observe e sound d h hf (a m g.lift fun ⟨γ, x⟩ k => (h γ k.1).2.2 x k.2)
  | inhale _ a =>
    exact fun m g h => g.inhale h (fun e => Mode.noConfusion e)
      (a m (g.offered _) fun ⟨γ, x⟩ k => (h γ k.1).2.2 x k.2)
  | inhaleTotal ha _ a =>
    exact fun m g h => g.inhale h (fun _ => ha)
      (a m (g.offered _) fun ⟨γ, x⟩ k => (h γ k.1).2.2 x k.2)
  | refillTotal e hd ha _ a =>
    exact fun m g h => g.refill e h hd ha (a m (g.lift.offered _) fun ⟨⟨γ, x⟩, y⟩ k =>
      ((h γ k.1.1).2 x k.1.2).2.2 y k.2)
  | newInhaleTotal ha _ a =>
    exact fun m g h => g.generate h ha (a m (g.lift.offered _) fun ⟨⟨γ, x⟩, y⟩ k =>
      (h γ k.1.1 x k.1.2).2.2 y k.2)
  | fix _ _ a b => exact fun m g h => .fix (a m g fun γ k => (h γ k).1) (b m g fun γ k => (h γ k).2)
  | forgetReg _ a => exact fun _ g h => .forgetReg (a (fun _ => rfl) g h)
  | forgetLab _ a => exact fun _ g h => .forgetLab (a (fun _ => rfl) g h)
  | par =>
    intro m g h
    exact .subEffectReg (.conseq .bot (fun γ _ k => Mode.noConfusion (m (h γ k.2.1)))) (Fx.one_le _)
  | _ => exact trivial

theorem replayWith (sound : ∀ {j : Site.J N}, WithTable ax j → j.Valid)
    {m : Mode} {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg}
    {P : Assn (model N) Γ} {ε : Fx} (d : WithTable ax (.reg m L r P ε))
    (g : Fence H Γ) (mode : H.par → m = .tot) (h : g.Good nb r) :
    WithTable ax (.reg m (g.lab nb L) r (g.cut P) (grade nb)) :=
  play sound d mode g h

theorem valid {j : Site.J N} (d : Proven j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim) d

theorem replay {m : Mode} {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg}
    {P : Assn (model N) Γ} {ε : Fx} (d : Proven (.reg m L r P ε))
    (g : Fence H Γ) (mode : H.par → m = .tot) (h : g.Good nb r) :
    Proven (.reg m (g.lab nb L) r (g.cut P) (grade nb)) :=
  play (ax := (specs N).ax) valid d mode g h

end SSA.BasePreservation.ProtectedNames.Proofs
