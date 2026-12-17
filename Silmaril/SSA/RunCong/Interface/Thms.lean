module

public import Silmaril.SSA.RunCong.Interface.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms
public import Silmaril.SSA.RunCong.Frame.Thms
public import Silmaril.SSA.RunEffects.Typing.Thms
import Silmaril.Proofs.SSA.RunCong.Interface.Rules

/-! Neel Krishnaswami, *ssa-v2*, refinement §4.15 row 4.
Silmaril's independent proofs on the domain of valid runs, 2026-12-17. -/

@[expose] public section
namespace SSA.SC.PoolRelRuns
end SSA.SC.PoolRelRuns

namespace SSA.Designated.SC
open Nom SepAlg SSA.Designated.Ref SSA.Designated.SC.RunCong
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {X : Type} [Nominal A X]
  {Q : RunCong.Post T X} {Sp : RunCong.Stop T} {D : Finset A}
  {c d e : T.Tr X} {p : Part A W T.Fml}

theorem _root_.SSA.SC.EqSemRuns.valid (E : EqSemRuns T) (h : E.Rel Q Sp D c d p) :
    Pool.ValidRuns I.Mt T.sem Q Sp D c p :=
  E.safe h

theorem _root_.SSA.SC.EqSemRuns.valid' (E : EqSemRuns T) (h : E.Rel Q Sp D c d p) :
    Pool.ValidRuns I.Mt T.sem Q Sp D d p :=
  E.safe' h

namespace EqSemRuns
export _root_.SSA.SC.EqSemRuns (valid valid')
end EqSemRuns

/-- Row 3 for the designated thread model. -/
theorem RunCong.frame (hw : NomSepAlg.W1 A W) : RunCong.Frame T :=
  fun h j => Pool.EquivRet.frame_runs hw T.sem_smul h j

namespace PoolRelRuns

theorem _root_.SSA.SC.PoolRelRuns.valid (h : PoolRelRuns T Q Sp D c d p) : Pool.ValidRuns I.Mt T.sem Q Sp D c p :=
  h.1

theorem _root_.SSA.SC.PoolRelRuns.valid' (h : PoolRelRuns T Q Sp D c d p) : Pool.ValidRuns I.Mt T.sem Q Sp D d p :=
  h.2.1

theorem _root_.SSA.SC.PoolRelRuns.equiv (h : PoolRelRuns T Q Sp D c d p) : Pool.EquivR I.Mt T.sem Sp D c d p :=
  h.2.2

export _root_.SSA.SC.PoolRelRuns (valid valid' equiv)

/-- D8. No monotonicity is needed for the concrete relation. -/
theorem refl (v : Pool.ValidRuns I.Mt T.sem Q Sp D c p) : PoolRelRuns T Q Sp D c c p :=
  ⟨v, v, Pool.EquivR.refl (RunCong.Proofs.anyPost v)⟩

theorem refl_iff : PoolRelRuns T Q Sp D c c p ↔ Pool.ValidRuns I.Mt T.sem Q Sp D c p :=
  ⟨valid, refl⟩

theorem _root_.SSA.SC.PoolRelRuns.symm (h : PoolRelRuns T Q Sp D c d p) : PoolRelRuns T Q Sp D d c p :=
  ⟨h.valid', h.valid, h.equiv.symm⟩

export _root_.SSA.SC.PoolRelRuns (symm)

theorem trans (h : PoolRelRuns T Q Sp D c d p) (k : PoolRelRuns T Q Sp D d e p) :
    PoolRelRuns T Q Sp D c e p :=
  ⟨h.valid, k.valid', h.equiv.trans k.equiv⟩

/-- With growing posts, the historical pool equality implies the new one. -/
theorem of_poolRelR (hQ : Monotone Q) (hSp : Monotone Sp) (h : PoolRelR T Q Sp D c d p) :
    PoolRelRuns T Q Sp D c d p :=
  ⟨h.1.validRuns (fun _ _ k => hQ k) (fun _ _ k => hSp k),
    h.2.1.validRuns (fun _ _ k => hQ k) (fun _ _ k => hSp k), h.2.2⟩

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
  (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)

include hw hm he hi in
/-- D9 from row 1 and the existing comparison on the left of bind. -/
theorem bind_of (right : BindRight T) : BindRule T (PoolRelRuns T) :=
  RunCong.Proofs.bind hw hm he hi right

include hw hm he hi in
/-- D9 from row 2. Weakening the exit post for the comparison leaves
the invariant intact. The conclusion retains the actual exit post. -/
theorem dagger_of (iter : Iter T) : DaggerRule T (PoolRelRuns T) :=
  RunCong.Proofs.dagger hw hm he hi iter

include hw hm he hi in
theorem fork : ForkRule T (PoolRelRuns T) :=
  RunCong.Proofs.fork hw hm he hi

include hw in
/-- D10 from row 3 and framing of the two run triples. -/
theorem frame_of (fr : Frame T) : FrameRule T (PoolRelRuns T) := by
  intro X _ Q D c d p f pf _ _ h j
  exact ⟨h.valid.frame hw T.sem_smul j, h.valid'.frame hw T.sem_smul j, fr h.equiv j⟩

include hw in
theorem frame : FrameRule T (PoolRelRuns T) := frame_of hw (RunCong.frame hw)

include hw he in
theorem forget : ForgetRule T (PoolRelRuns T) :=
  RunCong.Proofs.forget hw he

end PoolRelRuns

/-- Assemble all rules from the three observation congruences. The
validity and support obligations are discharged by the pool rules. -/
def EqSemRuns.poolOf (T : ThrModel I.toInterpretation N)
    (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)
    (right : BindRight T) (iter : Iter T) (fr : Frame T) : EqSemRuns T where
  Rel := PoolRelRuns T
  safe := PoolRelRuns.valid
  refl _ _ _ h := PoolRelRuns.refl h
  symm := PoolRelRuns.symm
  trans := PoolRelRuns.trans
  bind := PoolRelRuns.bind_of hw hm he hi right
  dagger := PoolRelRuns.dagger_of hw hm he hi iter
  fork := PoolRelRuns.fork hw hm he hi
  frame := PoolRelRuns.frame_of hw fr
  forget := PoolRelRuns.forget hw he

/-- Use row 3 and the ordinary SC model hypotheses. Only the two
directional congruences remain as explicit proof inputs. -/
def EqSemRuns.poolOfBindIter (T : ThrModel I.toInterpretation N)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (right : BindRight T) (iter : Iter T) : EqSemRuns T :=
  poolOf T hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    right iter (RunCong.frame hw)

namespace PoolRelRuns

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
  {t t' : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}

theorem Reg.symm (h : Reg L r r' P) : Reg L r' r P :=
  fun γ q hq D hg hp => (h γ q hq D hg hp).symm

theorem Lab.symm (h : Lab L t t' K) : Lab L t' t K :=
  fun γ e q hq D hg hp => (h γ e q hq D hg hp).symm

theorem Reg.valid (h : Reg L r r' P) : (scRuns T).ValidReg L r P :=
  fun γ q hq D hg hp => (h γ q hq D hg hp).valid.conseq
    (fun _ _ hy => hy.1) (fun _ => subset_rfl)

theorem Lab.valid (h : Lab L t t' K) : (scRuns T).ValidLab L t K :=
  fun γ e q hq D hg hp => (h γ e q hq D hg hp).valid.conseq
    (fun _ _ hy => hy.1) (fun _ => subset_rfl)

/-- Under W1 the reflexive domain is exactly partial SC validity on runs. -/
theorem Reg.refl_iff (hw : NomSepAlg.W1 A W) : Reg L r r P ↔ (scRuns T).ValidReg L r P :=
  ⟨Reg.valid, fun h γ q hq D hg hp => PoolRelRuns.refl
    (Pool.ValidRuns.names hw (h γ q hq D hg hp))⟩

theorem Lab.refl_iff (hw : NomSepAlg.W1 A W) : Lab L t t K ↔ (scRuns T).ValidLab L t K :=
  ⟨Lab.valid, fun h γ e q hq D hg hp => PoolRelRuns.refl
    (Pool.ValidRuns.names hw (h γ e q hq D hg hp))⟩

/-- Forget the specified return post to obtain the directional order
used by the run-effect API. -/
theorem Reg.le (h : Reg L r r' P) : RunEffects.RegLe r r' P :=
  fun γ q hq D hg hp => (h γ q hq D hg hp).equiv.1

theorem Lab.le (h : Lab L t t' K) : RunEffects.LabLe t t' K :=
  fun γ e q hq D hg hp => (h γ e q hq D hg hp).equiv.1

/-- The effect typing can ask for a different exit type than the equation. -/
theorem Reg.partial_iff (h : Reg L r r' P) (hw : NomSepAlg.W1 A W)
    (L' : LTyR T.parts Γ l) (δ : Fx) :
    RunEffects.Reg .part L' r P δ ↔ RunEffects.Reg .part L' r' P δ :=
  ⟨RunEffects.Reg.sub hw h.symm.le, RunEffects.Reg.sub hw h.le⟩

theorem Lab.partial_iff (h : Lab L t t' K) (hw : NomSepAlg.W1 A W)
    (L' : LTyR T.parts Γ l) :
    RunEffects.Lab .part L' t K ↔ RunEffects.Lab .part L' t' K :=
  ⟨RunEffects.Lab.sub hw h.symm.le, RunEffects.Lab.sub hw h.le⟩

variable {he : I.mach.Equivariant} {hi : I.mach.NoInvent}
  {hw : NomSepAlg.W1 A W} {hl : ∀ a, I.mach.LocalAct a}

theorem Reg.of_poolR (h : CEqReg (EqSem.poolR T he hi hw hl) L r r' P) : Reg L r r' P :=
  fun γ q hq D hg hp => of_poolRelR (monotone_namesPost _) (fun _ _ _ => subset_rfl)
    (h γ q hq D hg hp)

theorem Lab.of_poolR (h : CEqLab (EqSem.poolR T he hi hw hl) L t t' K) : Lab L t t' K :=
  fun γ e q hq D hg hp => of_poolRelR (monotone_namesPost _) (fun _ _ _ => subset_rfl)
    (h γ e q hq D hg hp)

end PoolRelRuns
end SSA.Designated.SC
