module

public import Silmaril.SSA.AtomicVisibility.Accounting.Defs
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms

/-! Compatible ownership choices when Neel Krishnaswami's *ssa-v2*
stage also has ghost operations. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.AtomicVisibility.Guarded

open Nom SepAlg RAV RAV.Atomic Accounting
open scoped ProdAlg

variable (A Fam Fml X : Type) [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml] [Nominal A X]

/-- The original signature with its ghost operations. -/
abbrev State := Assignment A Fam Fml X (gsigW A Fam)

variable {A Fam Fml X}

/-- Start the stage from a main thread and an empty atomic reserve. -/
noncomputable def initial (qf lf : A → Fml) (D : Finset A) (V : RA.View A)
    (c : Tree (thrSigF A Fml (gsigW A Fam)).R X) (p z : APart A Fam Fml) : State A Fam Fml X :=
  ⟨(St.init (Tree.forget c), Views.init V), z.1.1, D,
    ⟨fun _ => c, fun _ => p, qf, lf, fun _ => emp, emp⟩, z, ⟨∅, fun _ => emp⟩⟩

variable (semR : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
  (Qm : RPostQ A (CMem A Fam) Fml X) (Spm : RPostS A (CMem A Fam) Fml)
  (g : APart A Fam Fml)

/-- The original good world, with its atomic reserve witnesses. -/
def Fits (w : State A Fam Fml X) : Prop :=
  AGoodW semR app Qm Spm g w.known w.cfg.1 w.cfg.2 w.mem w.data w.whole ∧
    w.reserve.Valid semR app w.data.x w.whole.1

/-- An actual fresh step of the stage. Ghost steps use the same
ownership accounting as all other steps. -/
def Linked (w : State A Fam Fml X) (B : Finset A) (w' : State A Fam Fml X) : Prop :=
  RPoolStep (machW A Fam) w.cfg w.mem B w'.cfg w'.mem ∧ Disjoint B w.known ∧
    w.known ⊆ w'.known ∧ Fits semR app Qm Spm g w' ∧
    Retained w.known w.whole.1.2 w'.whole.1.2 ∧
    Flow w.known w.cfg.1 w.cfg.2 w.data w.reserve w'.cfg.1 w'.cfg.2 w'.data w'.reserve

end SSA.AtomicVisibility.Guarded
