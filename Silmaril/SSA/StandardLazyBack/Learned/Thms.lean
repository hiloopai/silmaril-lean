module

public import Silmaril.SSA.StandardLazyBack.Learned.Defs
public import Silmaril.SSA.StandardLazyBack.Quiet.Thms
import Silmaril.Proofs.SSA.StandardLazyBack.Learned

/-! Independent separation in Neel Krishnaswami's standard SC model.
The comparison fixes the underlying observer and changes the lazy wrapper.
It makes no claim against `Unif`. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.StandardLazyBack.Learned

open Pool SepAlg Quiet
open scoped ProdAlg

attribute [local instance] StandardLazyBack.Quiet.resourceAlg

/-- Both earlier observers can report the pair without making a name,
changing their state, or issuing a stop. -/
theorem reported :
    (historical 2).move (.inl rest) ∅ {0, 1} .quiet true (.inl rest) ∧
    stopOnly.move (.inl rest) ∅ {0, 1} .quiet true (.inl rest) :=
  Proofs.Learned.reported

/-- No observer permission survives at this start, for either mark. -/
theorem blocked {B N : Finset ℕ} {l : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit}
    {b : Bool} {q : (guarded 2).Q} : ¬ (guarded 2).move (.inl rest) B N l b q :=
  Proofs.Learned.blocked

/-- Pool steps leave the observer state unchanged, even when the known domain grows. -/
theorem noMove_reachable {σ : Config} {v : Finset ℕ × Config × (guarded 2).Q}
    (hr : (sys M sem (guarded 2)).Reach (source σ) v) :
    ∀ b w, ¬ (sys M sem (guarded 2)).move v b w :=
  Proofs.Learned.noMove_reachable hr

/-- For any fitting outside pool, the learned-name condition removes all
infinitely marked runs. The stop-only restriction preserves one. -/
theorem separation {σ : Config} (fit : Fits sem σ ((guarded 2).part (.inl rest))) :
    (sys M sem (historical 2)).Inf (source σ) ∧ (sys M sem stopOnly).Inf (source σ) ∧
    ¬ (sys M sem (guarded 2)).Inf (source σ) :=
  Proofs.Learned.separation fit

/-- All three observers admit the same single-thread start data. -/
theorem starts :
    Start (historical 2) D Tbl.nil 0 emp none (.inl rest) ∧
    Start stopOnly D Tbl.nil 0 emp none (.inl rest) ∧
    Start (guarded 2) D Tbl.nil 0 emp none (.inl rest) :=
  Proofs.Learned.starts

/-- The displayed parts coincide. Every choice of the outside thread fits. -/
theorem fits (c : Thread) : FitsAt sem (one c) ((guarded 2).part (.inl rest)) emp :=
  Proofs.Learned.fits c

/-- In particular the separation holds at a fitting one-thread start. -/
theorem single (c : Thread) :
    (sys M sem (historical 2)).Inf (source (one c)) ∧
    (sys M sem stopOnly).Inf (source (one c)) ∧ ¬ (sys M sem (guarded 2)).Inf (source (one c)) :=
  separation ⟨_, fits c⟩

/-- All the model, initial and safety premises in `Quiet` also hold here. -/
theorem emptyPool :
    (sys M sem (historical 2)).Inf (source empty) ∧ (sys M sem stopOnly).Inf (source empty) ∧
    ¬ (sys M sem (guarded 2)).Inf (source empty) :=
  separation ⟨_, Quiet.fits 2⟩

end SSA.StandardLazyBack.Learned
