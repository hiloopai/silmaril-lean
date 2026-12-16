module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostLift.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostLift.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

theorem proof_liftW_injective {A : Type} [MulAction (FinPerm 𝔸) A] :
    Function.Injective (liftW Fam (A := A) (𝔸 := 𝔸)) := by
  intro 𝓟 𝓠 h
  ext x w
  have e := congrArg (fun 𝓡 : SSA.Fam 𝔸 A (StW 𝔸 Fam) => ((w, emp) : StW 𝔸 Fam) ∈ 𝓡.sat x) h
  exact iff_of_eq e

theorem proof_liftHom_inj : (liftHom (𝔸 := 𝔸) Fam).Inj := by
  refine ⟨fun _ _ h => h, fun k => ?_⟩
  rcases k with k | (s | s | s | _)
  · exact fun _ _ h => h
  · exact proof_liftW_injective
  · exact proof_liftW_injective
  · exact proof_liftW_injective
  · exact fun _ _ h => h

theorem proof_liftW_functional_iff {A : Type} [Nominal 𝔸 A] {𝓟 : SSA.Fam 𝔸 A (Heap 𝔸)} :
    (liftW Fam 𝓟).Functional ↔ 𝓟.Functional :=
  ⟨fun h w w₁ p₁ w₂ p₂ _ _ h1 h2 h3 h4 =>
      h (w := (w, emp)) (w₁ := (w₁, emp)) (p₁ := (p₁, emp)) (w₂ := (w₂, emp)) (p₂ := (p₂, emp))
        ⟨h1, join_emp emp⟩ ⟨h2, join_emp emp⟩ h3 h4,
    liftW_functional⟩

private theorem map_image_eq {α : Type} {F : α → α} {T T' : Option (Set α)} (hT : T = T')
    (hF : ∀ o, F o = o) : T.map (fun O => F '' O) = T' := by
  subst hT
  cases T with
  | none => rfl
  | some O =>
    refine congrArg some (Set.ext fun o => ⟨?_, fun ho => ⟨o, ho, hF o⟩⟩)
    rintro ⟨o', ho', rfl⟩
    rw [hF]
    exact ho'

/-- What `observe` of a lifted family has at the erased memory with no cell, against what the
family has at the erased memory: the same results. -/
private theorem observe_lift_iff {s : Std.sigD16.Ty} {𝓟 : SSA.Fam 𝔸 (TyDen (Std.base 𝔸) s) (Heap 𝔸)}
    {m : Mem 𝔸} {b : TyDen (Std.base 𝔸) s} :
    (∃ O, ((heapW 𝔸 Fam).withGhostTD16 (TyDen (Std.base 𝔸))).step
        (⟨.inr (.observe s), liftW Fam 𝓟⟩ :
          (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam)).Act) (eraseW Fam m) = some O ∧
        Res.mk ∅ (b, eraseW Fam m) ∈ O) ↔
      ∃ O, ((Std.machD16 𝔸).withGhostTD16 (TyDen (Std.base 𝔸))).step
        (⟨.inr (.observe s), 𝓟⟩ :
          (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)).Act) ((over 𝔸).erase m) = some O ∧
        Res.mk ∅ (b, (over 𝔸).erase m) ∈ O := by
  rw [Machine.withGhostT_observe_mem stW_w1, Machine.withGhostT_observe_mem (over 𝔸).sc_w1,
    proof_liftW_functional_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨w₀, p, hj, hp⟩
    exact ⟨w₀.1, p.1, hj.1, hp⟩
  · rintro ⟨h₀, q, hj, hq⟩
    exact ⟨(h₀, emp), (q, emp), ⟨hj, join_emp emp⟩, hq⟩

/-- A ghost step that is not a step of a typed term faults, at a view. -/
private theorem step_not_tstep {S₀ S₁ : ActSig.{0}} {Srt : Type} {El : Srt → Type} {W Mem : Type}
    [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S₀.Ret k)]
    [∀ k, Nominal 𝔸 (S₁.Ret k)] [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S₁.withView 𝔸) Mem)
    (erase : Mem → W) (M₀ : Machine 𝔸 S₀ W) {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ}
    (h : ¬ Machine.TStepD16 𝔸 S₀ El W ⟨.inr γ, 𝓟⟩) (V : RA.View 𝔸) (m : Mem) :
    (ghostMach El MR erase M₀).step
      (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m = none := by
  rw [ghostMach_step_inr, show (M₀.withGhostTD16 El).step
    (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m) = none from
    Machine.only_step_not (M := M₀.withGhost El) h _]
  rfl

/-- The step of `observe` of a lifted family on `machW` is the step of `observe` of the family on
`machG`. -/
private theorem step_observe_lift {s : Std.sigD16.Ty}
    (𝓟 : SSA.Fam 𝔸 (TyDen (Std.base 𝔸) s) (Heap 𝔸)) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (machW 𝔸 Fam).step
        (⟨.inr (.observe s), (liftW Fam 𝓟, V)⟩ : ((gsigW 𝔸 Fam).withView 𝔸).Act) m =
      (machG 𝔸).step (⟨.inr (.observe s), (𝓟, V)⟩ : ((gsig 𝔸).withView 𝔸).Act) m := by
  show (((heapW 𝔸 Fam).withGhostTD16 (TyDen (Std.base 𝔸))).step
      (⟨.inr (.observe s), liftW Fam 𝓟⟩ :
        (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam)).Act) (eraseW Fam m)).map
      (ghostOut V m) =
    (((Std.machD16 𝔸).withGhostTD16 (TyDen (Std.base 𝔸))).step
      (⟨.inr (.observe s), 𝓟⟩ :
        (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)).Act) ((over 𝔸).erase m)).map
      (ghostOut V m)
  rcases hW : ((heapW 𝔸 Fam).withGhostTD16 (TyDen (Std.base 𝔸))).step
      (⟨.inr (.observe s), liftW Fam 𝓟⟩ :
        (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam)).Act) (eraseW Fam m)
    with _ | O <;>
  rcases hG : ((Std.machD16 𝔸).withGhostTD16 (TyDen (Std.base 𝔸))).step
      (⟨.inr (.observe s), 𝓟⟩ :
        (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)).Act) ((over 𝔸).erase m)
    with _ | O'
  · rfl
  · obtain ⟨o, ho⟩ := Machine.withGhostT_ghost_nonempty hG
    obtain ⟨b, rfl⟩ := Machine.withGhostT_ghost_mem (over 𝔸).sc_w1 hG ho
    obtain ⟨O₁, hO₁, -⟩ := (observe_lift_iff (Fam := Fam)).2 ⟨O', hG, ho⟩
    exact (Option.some_ne_none O₁ (hO₁.symm.trans hW)).elim
  · obtain ⟨o, ho⟩ := Machine.withGhostT_ghost_nonempty hW
    obtain ⟨b, rfl⟩ := Machine.withGhostT_ghost_mem stW_w1 hW ho
    obtain ⟨O₁, hO₁, -⟩ := (observe_lift_iff (Fam := Fam)).1 ⟨O, hW, ho⟩
    exact (Option.some_ne_none O₁ (hO₁.symm.trans hG)).elim
  · refine congrArg some (Set.ext fun o => ?_)
    refine (mem_ghostOut_erase_iff stW_w1 (eraseW Fam) (heapW 𝔸 Fam) V hW).trans (Iff.trans ?_
      (mem_ghostOut_erase_iff (over 𝔸).sc_w1 (over 𝔸).erase (Std.machD16 𝔸) V hG).symm)
    refine exists_congr fun b => and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨O₁, hO₁, h₁⟩ := (observe_lift_iff (Fam := Fam)).1 ⟨O, hW, h⟩
      obtain rfl := Option.some.inj (hO₁.symm.trans hG)
      exact h₁
    · obtain ⟨O₁, hO₁, h₁⟩ := (observe_lift_iff (Fam := Fam)).2 ⟨O', hG, h⟩
      obtain rfl := Option.some.inj (hO₁.symm.trans hW)
      exact h₁

variable (𝔸) in
/-- A kind of `gsig`, as a kind of the signature with views (so that the instances are found). -/
private abbrev vk (k : (gsig 𝔸).Kind) : ((gsig 𝔸).withView 𝔸).Kind := k

theorem proof_machW_restrict_liftHom :
    (machW 𝔸 Fam).restrict (liftHom (𝔸 := 𝔸) Fam).withView = machG 𝔸 := by
  have hext : ∀ {M₁ M₂ : Machine 𝔸 ((gsig 𝔸).withView 𝔸) (Mem 𝔸)}, M₁.step = M₂.step →
      M₁ = M₂ := by
    rintro ⟨s₁⟩ ⟨s₂⟩ h
    exact congrArg _ h
  refine hext (funext fun a => funext fun m => ?_)
  obtain ⟨k, 𝓟, V⟩ := a
  have hno : ∀ {γ : GKind Std.sigD16.Ty} {𝓠 : GKind.Arg 𝔸 (TyDen (Std.base 𝔸)) (StW 𝔸 Fam) γ}
      {𝓠' : GKind.Arg 𝔸 (TyDen (Std.base 𝔸)) (Heap 𝔸) γ},
      ¬ Machine.TStepD16 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam) ⟨.inr γ, 𝓠⟩ →
      ¬ Machine.TStepD16 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸) ⟨.inr γ, 𝓠'⟩ →
      (machW 𝔸 Fam).step (⟨.inr γ, (𝓠, V)⟩ : ((gsigW 𝔸 Fam).withView 𝔸).Act) m =
        (machG 𝔸).step (⟨.inr γ, (𝓠', V)⟩ : ((gsig 𝔸).withView 𝔸).Act) m := fun h h' =>
    (step_not_tstep (mach 𝔸) (eraseW Fam) (heapW 𝔸 Fam) h V m).trans
      (step_not_tstep (mach 𝔸) (over 𝔸).erase (Std.machD16 𝔸) h' V m).symm
  rcases k with k | (s | s | s | _)
  · exact map_image_eq (F := Res.map
      (Machine.backOut (W := Mem 𝔸) (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inl k)))
      (Machine.backOut_smul (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inl k)))) rfl fun o => by
      induction o using Res.ind with
      | h B x => rfl
  · exact map_image_eq (F := Res.map
      (Machine.backOut (W := Mem 𝔸) (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inr (.inhale s))))
      (Machine.backOut_smul (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inr (.inhale s)))))
      (hno (by intro h; exact h) (by intro h; exact h)) fun o => by
      induction o using Res.ind with
      | h B x => rfl
  · exact map_image_eq (F := Res.map
      (Machine.backOut (W := Mem 𝔸) (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inr (.exhale s))))
      (Machine.backOut_smul (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inr (.exhale s)))))
      (hno (by intro h; exact h) (by intro h; exact h)) fun o => by
      induction o using Res.ind with
      | h B x => rfl
  · exact map_image_eq (F := Res.map
      (Machine.backOut (W := Mem 𝔸) (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inr (.observe s))))
      (Machine.backOut_smul (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inr (.observe s)))))
      (step_observe_lift 𝓟 V m) fun o => by
      induction o using Res.ind with
      | h B x => rfl
  · exact map_image_eq (F := Res.map
      (Machine.backOut (W := Mem 𝔸) (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inr .new)))
      (Machine.backOut_smul (liftHom (𝔸 := 𝔸) Fam).withView (vk 𝔸 (.inr .new))))
      (hno (by intro h; exact h) (by intro h; exact h)) fun o => by
      induction o using Res.ind with
      | h B x => rfl

end Atomic

end RAV

end SSA
