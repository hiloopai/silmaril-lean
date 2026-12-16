module

public import Silmaril.SSA.Refinement.UniformDer.Two.Defs

/-!
# A two-round derivation with no unrestricted outer uniformity

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.TwoRounds

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open ForgetLocation (K M exit loc void Label)
open Nom SepAlg
open scoped ProdAlg Pointwise

namespace Proofs

noncomputable section

private abbrev O : sigD16.Ty := .sum .unit .unit
private abbrev Step := (thr ℕ).parts.ty O
private abbrev hi : Step := Sum.inl ()
private abbrev lo : Step := Sum.inr ()

private def ρ (a b : Step) : Prop := a = lo ∧ b = hi

private theorem fixed (π : FinPerm ℕ) (a : Step) : π • a = a := by cases a <;> rfl

private theorem perm (π : FinPerm ℕ) (a b : Step) (d : ρ a b) : ρ (π • a) (π • b) := by
  rwa [fixed, fixed]

private theorem wf : WellFounded ρ := by
  constructor
  intro a
  refine .intro a ?_
  rintro b ⟨rfl, _⟩
  exact .intro lo fun _ e => by cases e.2

private def atStep (a : sigD16.Ty) (b : Step) : LTyR (thr ℕ).parts [O] (.arr a) :=
  .arr a ⟨fun γ => {_w | γ.1.2 = b}, fun π γ _ h => (fixed π γ.1.2).trans h⟩ Fx.one

private abbrev V := LTyR.prod (atStep (.base .loc) hi) (atStep .unit lo)

private theorem exStep (a : sigD16.Ty) (b : Step) : (atStep a b).ex = ForgetLocation.all a := by
  unfold atStep Ref.LTyR.ex ForgetLocation.all
  congr 1
  apply Ref.Assn.ext
  intro γ
  ext w
  exact ⟨fun _ => trivial, fun _ => ⟨b, rfl⟩⟩

private theorem exV : V.ex = src := by
  exact congrArg₂ Ref.LTyR.prod (exStep _ hi) (exStep _ lo)

private theorem decreasing : Fixed (.lab .part (.prod K.wk (V.lower ρ perm)) source.wkG V) := by
  refine .pair (.inr rfl) .part ?_ ?_
  · refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.one) (.inr rfl) .part ?_
    refine .conseq (.inr rfl) .part
      (.app (.inr rfl) .part
        (.snd (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part))) .unit (Fx.le_refl _)) ?_
    exact fun _ _ high => ⟨lo, ⟨rfl, high⟩, rfl⟩
  · exact .subLab (.inr rfl) .part (.fst (.inr rfl) .part (.stoup (.inr rfl) .part))
      (.arr (fun _ _ _ => trivial) (Fx.le_refl _))

private abbrev Ty := CDerOn (specs ℕ) (eff ℕ) (ax ℕ) BodyRules

private theorem tySource : Ty (.lab .part (.prod K src) source src) := by
  refine .pair ⟨.inr rfl, by decide⟩ .part ?_ ?_
  · refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.one) ⟨.inr rfl, by decide⟩ .part ?_
    exact .app ⟨.inr rfl, by decide⟩ .part (.snd ⟨.inr rfl, by decide⟩ .part
      (.snd ⟨.inr rfl, by decide⟩ .part (.stoup ⟨.inr rfl, by decide⟩ .part))) .unit (Fx.le_refl _)
  · exact .fst ⟨.inr rfl, by decide⟩ .part (.stoup ⟨.inr rfl, by decide⟩ .part)

private theorem tyTarget : Ty (.lab .part (.prod K dst) target dst) := by
  refine .pair ⟨.inr rfl, by decide⟩ .part ?_ ?_
  · exact .snd ⟨.inr rfl, by decide⟩ .part (.snd ⟨.inr rfl, by decide⟩ .part (.stoup ⟨.inr rfl, by decide⟩ .part))
  · exact .fst ⟨.inr rfl, by decide⟩ .part (.stoup ⟨.inr rfl, by decide⟩ .part)

private theorem tyErase : Ty (.lab .part dst erase src) := by
  refine .pair ⟨.inr rfl, by decide⟩ .part ?_ ?_
  · refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.one) ⟨.inr rfl, by decide⟩ .part ?_
    exact .app ⟨.inr rfl, by decide⟩ .part
      (.fst ⟨.inr rfl, by decide⟩ .part (.stoup ⟨.inr rfl, by decide⟩ .part)) .unit (Fx.le_refl _)
  · exact .snd ⟨.inr rfl, by decide⟩ .part (.stoup ⟨.inr rfl, by decide⟩ .part)

private abbrev projected := erase.ssubst (.snd .stoup : Label (.prod void toTy) toTy)
private abbrev transport := CTm.pair (.fst .stoup) projected
private abbrev next : Label (.prod void toTy) void := .snd (.snd .stoup)

theorem squareDer : Fixed (.eqLab true (.prod K dst) left right src) := by
  have a : Fixed (.lab .part (.prod K dst) (.fst .stoup : Label (.prod void toTy) void) K) :=
    .fst (.inr rfl) .part (.stoup (.inr rfl) .part)
  have b : Fixed (.lab .part (.prod K dst) next K) :=
    .snd (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part))
  have c : Fixed (.lab .part (.prod K dst) projected src) := by
    refine .pair (.inr rfl) .part ?_ b
    refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.one) (.inr rfl) .part ?_
    exact .app (.inr rfl) .part (.fst (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)))
      .unit (Fx.le_refl _)
  have d := Ref.CDerOn.pair (.inr rfl) .part a c
  have r := tyTarget.mono (R' := Rules) (fun _ _ h => h.1)
  have es : Fixed (.eqLab true (.prod K dst) (.snd transport) projected src) :=
    .andBeta2 (.inl (by decide)) (.snd (.inr rfl) .part d) c
  have first : Fixed (.eqLab true (.prod K dst) (.snd (.snd transport)) (.fst target) K) :=
    .transLab (.inl (by decide)) (.congSnd (.inl (by decide)) es)
      (.transLab (.inl (by decide)) (.andBeta2 (.inl (by decide)) (.snd (.inr rfl) .part c) b)
        (.symmLab (.inl (by decide)) (.andBeta1 (.inl (by decide)) (.fst (.inr rfl) .part r) b)))
  have second : Fixed (.eqLab true (.prod K dst) (.fst transport) (.snd target) K) :=
    .transLab (.inl (by decide)) (.andBeta1 (.inl (by decide)) (.fst (.inr rfl) .part d) a)
      (.symmLab (.inl (by decide)) (.andBeta2 (.inl (by decide)) (.snd (.inr rfl) .part r) a))
  have weak := first.wk (.inr rfl) (fun _ _ => .inl (by decide))
    (fun _ _ => Ref.CLaw.substClosed ax_substClosed) (.base .loc)
  exact .congPair (.inl (by decide)) (.congLam (.inl (by decide)) Fx.one
    (.congApp (.inl (by decide)) weak .unit)) second

theorem loopDer : Fixed (.eqLab true K loopL loopR src) := by
  rw [← exV]
  refine derive_feedback (s := exit) (h := erase) (t := source) (t' := target) ρ perm wf ax_substClosed
    (.stoup (.inr rfl) .part) ?_ tyTarget ?_ decreasing ?_
  · rw [exV]
    exact tySource
  · rw [exV]
    exact tyErase
  · rw [exV]
    exact squareDer

theorem losesName : ¬ erase.KeepsNames src := by
  intro keep
  let _ : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
  let _ : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance
  have k := keep () (.inl (0 : ℕ)) (.inl ()) ((emp, emp), Obs.none) trivial rfl
  change supp (𝔸 := ℕ) (Sum.inl 0 : ℕ ⊕ Unit) ⊆ supp () ∪ supp (Sum.inl () : Unit ⊕ Unit) ∪
    supp ((emp, emp) : Part ℕ (Heap ℕ) (thr ℕ).Fml) at k
  have hu : supp (𝔸 := ℕ) () = ∅ := Finset.subset_empty.1 (supp_subset fun _ _ => rfl)
  simp [supp_inl, supp_name, hu, supp_prod, supp_emp] at k

private theorem twice {A X : Type} {R : A → Type}
    (c : X ⊕ Unit → Tree R (Unit ⊕ (X ⊕ Unit))) (x : X)
    (one : c (.inl x) = Tree.ret (.inr (.inr ()))) (two : c (.inr ()) = Tree.ret (.inl ())) :
    Tree.dagger c (.inl x) = Tree.ret () := by
  rw [Tree.dagger_of_silent_step one, Tree.dagger_fix, two, Tree.ret_bind]
  rfl

theorem returns (x : ℕ) : loopL.den () (.inl x) = Tree.ret () ∧ loopR.den () (.inl x) = Tree.ret () := by
  constructor
  · change Tree.bind (Tree.dagger (source.den ()) (.inl x)) Tree.ret = _
    erw [twice (source.den ()) x rfl rfl, Tree.ret_bind]
  · erw [Ref.CTm.den_ssubst_lab, Tree.ret_bind]
    change Tree.bind (Tree.dagger (target.den ()) (.inl ())) Tree.ret = _
    erw [twice (target.den ()) () rfl rfl, Tree.ret_bind]

end

end Proofs

end SSA.Designated.SC.Std.TwoRounds
