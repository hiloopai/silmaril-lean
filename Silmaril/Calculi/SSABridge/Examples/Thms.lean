module

public import Silmaril.Calculi.SSABridge.EEC.Thms
public import Silmaril.Calculi.SSABridge.Spawn.Thms
public import Silmaril.Calculi.SSABridge.Examples.Defs
public import Silmaril.Calculi.SSABridge.Regions.Thms
public import Silmaril.Calculi.SSABridge.Fragments.Thms

/-! # Binder order, feedback and annotation erasure -/

public section

namespace Silmaril.Calculi.SSABridge.Examples

open Isotope

variable {S : SSA.Sig}

theorem capture_code (A B C : S.Ty) :
    toIter (capture A B C) = .let₂ (.bv 1) (.pair (.bv 2) (.bv 1)) := rfl

theorem oneRetry_eval {α σ : Type} (A : S.Ty)
    (instr : Op S → Value α → σ → Value α → σ → Prop) (env : LambdaSSA.Semantics.Env α) (s : σ) :
    LambdaSSA.Semantics.Region.Eval instr env (toRegion (oneRetry A)) s 0 (env 0) s := by
  refine (toRegion_eval_iff _ (bound := fun i => env i.val) (fun _ => rfl)).2 ⟨rfl, ?_⟩
  exact .iter (.inl .unit) (.step (.case_inl .bv (.inr (.inr .unit)))
    (.done (.case_inr .bv (.inl .bv))))

theorem discardTag_same_code (A B : S.Ty) : toIter (discardTag A) = toIter (discardTag B) := rfl

/-- Changing an erased sum annotation leaves the relational EEC arrow unchanged. -/
theorem discardTag_eec (J : SSA.EEC.Interp S SSA.TypeModel.relElgot) (A B : S.Ty) :
    J.interpC (discardTag A).E = J.interpC (discardTag B).E := by
  apply (Relational.EEC.direct_iff J _ _).2
  exact fun _ _ _ => Iff.rfl

theorem discardTag_distinct :
    discardTag (S := S) .unit ≠ discardTag (S := S) .zero := by
  intro h
  cases h

theorem older_code (A B : S.Ty) :
    labelCode (older A B) = .inl (.inr (.bv 0)) := by
  simp [labelCode, older, SSA.LTm.proj, SSA.LTm.D, SSA.Tm.subst₁, SSA.Tm.substTop,
    SSA.Tm.subst, SSA.Tm.up, SSA.Subst.cons, toIter, index]

theorem older_eval {α σ : Type} (A B : S.Ty)
    (instr : Op S → Value α → σ → Value α → σ → Prop) (env : LambdaSSA.Semantics.Env α) (s : σ) :
    LambdaSSA.Semantics.Region.Eval instr env (recordRegion (older A B)) s 1 (env 0) s := by
  refine (recordRegion_eval_iff _ (bound := fun i => env i.val) (fun _ => rfl)).2 ⟨by simp, ?_⟩
  rw [older_code]
  exact .inl (.inr .bv)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  (I : SSA.Ref.Model N S W) (f g : S.EOp)

theorem joinActions_code : Parallel.lower (joinActions I f g) = some (joinCode f g) := rfl

theorem joinActions_tree :
    ∃ d : Isotope.Parallel.Derivation (Op S) .nil (context [S.esrc f, S.esrc g]) (joinCode f g)
        (typeCode (.prod (S.etrg f) (S.etrg g))),
      ∀ γ : I.env [S.esrc f, S.esrc g], Parallel.evaluate I d (Parallel.environment I γ) =
        Parallel.packTree I (A := .prod (S.etrg f) (S.etrg g))
          (I.sch.inter (I.act f γ.2) (I.act g γ.1.2)) := by
  obtain ⟨d, h⟩ := Parallel.lower_den I (joinActions I f g) (joinActions_code I f g)
  refine ⟨d, fun γ => (h γ).trans ?_⟩
  simp [Parallel.source, joinActions, SSA.Ref.RTm.den, SSA.Ref.Model.val, SSA.Ref.Model.var, SSA.Tree.bind_ret]

variable {A B : S.Ty} (p : SSA.Ref.Assn I [B, A])

theorem watch_lower : Parallel.lower (watch I p) = none := rfl

theorem watch_code : (Parallel.compile I (watch I p)).term =
    .let₁ (.op (.ghost (.observe p)) (.pair .unit (.bv 0))) (.bv 0) := rfl

theorem watch_tree (γ : I.env [A]) :
    Parallel.run I (Parallel.compile I (watch I p)) γ = I.observe B (p.fam γ) := by
  rw [Parallel.compile_region]
  simp [watch, SSA.Ref.RTm.den, SSA.Ref.Model.val, SSA.Ref.Model.var, SSA.Tree.bind_ret]

/-- Removing the only input changes the assertion's captured context. -/
theorem watch_subst_distinct (q : SSA.Ref.Assn I [B, .unit]) :
    let σ := (SSA.Subst.id ([] : SSA.Ctx S)).cons .unit
    (Parallel.compile I ((watch I q).subst σ)).term ≠
      (Parallel.substitute I σ (Parallel.compile I (watch I q))).term := by
  intro σ h
  cases h

theorem background_depth : Spawn.depth I (background I f) = 1 := rfl

theorem background_tree (γ : I.env [S.esrc f]) :
    Spawn.run I (Spawn.compile I (background I f)) γ =
      SSA.Machine.Sched.spawnR N (SSA.Tree.bind (I.act f γ.2) fun _ => SSA.Tree.ret PUnit.unit) := by
  rw [Spawn.compile_den]
  simp only [background, SSA.Ref.STm.den, SSA.Ref.RTm.den, SSA.Ref.Model.val, SSA.Ref.Model.var,
    SSA.Machine.Sched.close_lift, SSA.Machine.Sched.seqS_ret_lift]

end Silmaril.Calculi.SSABridge.Examples
