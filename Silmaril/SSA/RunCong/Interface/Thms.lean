module

public import Silmaril.SSA.RunCong.Interface.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms
public import Silmaril.SSA.RunEffects.Typing.Thms

/-! Neel Krishnaswami, *ssa-v2*, refinement §4.15 row 4.
Local compatibility and run-effect transfer proofs, 2026-12-17. -/

@[expose] public section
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

/-- The run-based sequencing theorem needs neither growth premise. -/
theorem RunCong.bindRight (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) : BindRight T :=
  fun _ _ hd hd' hsd h hk => Pool.LeR.bind_right_runs hw hm he hi T.sem_smul hd hd' hsd h hk

/-- Row 2 in the lifted model, for clients of the directional loop rule. -/
theorem RunCong.iter (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) : Iter T :=
  fun hJ hc hc' v v' h _ _ _ hsc hx hp =>
    Pool.LeRet.dagger_runs hw hm he hi T.sem_smul (fun _ _ k => hJ k) hc hc' v v' h hsc hx hp

/-- Only divergence and infinite traces are needed by the author's constructor. -/
theorem RunCong.Iter.inf (iter : Iter T) : PoolDaggerInf T :=
  fun hJ hc hc' v v' h _ _ _ hsc hx hp =>
    let hle := iter hJ hc hc' v v' h hsc hx hp
    ⟨hle.shows.divAt, hle.shows.infs⟩

/-- Row 3 for the designated thread model. -/
theorem RunCong.frame (hw : NomSepAlg.W1 A W) : RunCong.Frame T :=
  fun h j => Pool.EquivRet.frame_runs hw T.sem_smul h j

namespace PoolRelRuns

theorem _root_.SSA.SC.PoolRelRuns.valid (h : PoolRelRuns T Q Sp D c d p) :
    Pool.ValidRuns I.Mt T.sem Q Sp D c p :=
  h.safe

theorem _root_.SSA.SC.PoolRelRuns.valid' (h : PoolRelRuns T Q Sp D c d p) :
    Pool.ValidRuns I.Mt T.sem Q Sp D d p :=
  h.2.1

theorem _root_.SSA.SC.PoolRelRuns.equiv (h : PoolRelRuns T Q Sp D c d p) :
    Pool.EquivR I.Mt T.sem Sp D c d p :=
  h.2.2

export _root_.SSA.SC.PoolRelRuns (valid valid' equiv)

theorem refl_iff : PoolRelRuns T Q Sp D c c p ↔ Pool.ValidRuns I.Mt T.sem Q Sp D c p :=
  ⟨valid, refl⟩

/-- With growing posts, the historical pool equality implies the new one. -/
theorem of_poolRelR (hQ : Monotone Q) (hSp : Monotone Sp) (h : PoolRelR T Q Sp D c d p) :
    PoolRelRuns T Q Sp D c d p :=
  _root_.SSA.SC.PoolRel.poolRelRuns hQ hSp h

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
  (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)

include hw hm he hi in
/-- Compatibility form. Row 1 is now built into the concrete rule. -/
theorem bind_of (right : BindRight T) : BindRule T (PoolRelRuns T) :=
  let _ : BindRight T := @right
  fun _ _ _ hd hd' hsd _ h k => bind hw hm he hi hd hd' hsd h k

include hw hm he hi in
/-- D9 from row 2. Weakening the exit post for the comparison leaves
the invariant intact. The conclusion retains the actual exit post. -/
theorem dagger_of (iter : Iter T) : DaggerRule T (PoolRelRuns T) :=
  fun hQ hJ hc hc' h _ _ _ hsc hx _ hp => dagger hw hm he hi iter.inf hQ hJ hc hc' h hsc hx hp

include hw hm he hi in
theorem fork : ForkRule T (PoolRelRuns T) :=
  fun _ _ _ h h' child parent => _root_.SSA.SC.PoolRelRuns.fork hw hm he hi h h' child parent

include hw in
/-- D10 from row 3 and framing of the two run triples. -/
theorem frame_of (fr : Frame T) : FrameRule T (PoolRelRuns T) := by
  intro X _ Q D c d p f pf _ _ h j
  exact ⟨h.valid.frame hw T.sem_smul j, h.valid'.frame hw T.sem_smul j, fr h.equiv j⟩

include hw in
theorem frame : FrameRule T (PoolRelRuns T) :=
  fun _ _ h j => _root_.SSA.SC.PoolRelRuns.frame hw h j

include hw he in
theorem forget : ForgetRule T (PoolRelRuns T) :=
  fun hQ hc hc' _ h => _root_.SSA.SC.PoolRelRuns.forget hw he hQ hc hc' h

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

/-- Compatibility constructor for clients using the ordinary SC hypotheses. -/
def EqSemRuns.poolOfBindIter (T : ThrModel I.toInterpretation N)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (right : BindRight T) (iter : Iter T) : EqSemRuns T :=
  let _ : BindRight T := @right
  ofPool T he hi hw hl iter.inf

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
  {t t' t'' : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}

namespace EqSemRuns

variable {E : EqSemRuns T}

theorem Reg.symm (h : Reg E L r r' P) : Reg E L r' r P :=
  fun γ q hq D hg hp => E.symm (h γ q hq D hg hp)

theorem Lab.symm (h : Lab E L t t' K) : Lab E L t' t K :=
  fun γ e q hq D hg hp => E.symm (h γ e q hq D hg hp)

theorem Reg.trans (h : Reg E L r r' P) (h' : Reg E L r' r'' P) : Reg E L r r'' P :=
  fun γ q hq D hg hp => E.trans (h γ q hq D hg hp) (h' γ q hq D hg hp)

theorem Lab.trans (h : Lab E L t t' K) (h' : Lab E L t' t'' K) : Lab E L t t'' K :=
  fun γ e q hq D hg hp => E.trans (h γ e q hq D hg hp) (h' γ e q hq D hg hp)

theorem Reg.valid (h : Reg E L r r' P) : (scRuns T).ValidReg L r P :=
  fun γ q hq D hg hp => (E.safe (h γ q hq D hg hp)).conseq
    (fun _ _ hy => hy.1) (fun _ => subset_rfl)

theorem Lab.valid (h : Lab E L t t' K) : (scRuns T).ValidLab L t K :=
  fun γ e q hq D hg hp => (E.safe (h γ e q hq D hg hp)).conseq
    (fun _ _ hy => hy.1) (fun _ => subset_rfl)

/-- W1 records the returned part's names, giving exactly the domain of D8. -/
theorem Reg.refl_iff (hw : NomSepAlg.W1 A W) : Reg E L r r P ↔ (scRuns T).ValidReg L r P :=
  ⟨Reg.valid, fun h γ q hq D hg hp =>
    E.refl (monotone_namesPost _) (fun _ _ _ => subset_rfl) hp
      (Pool.ValidRuns.names hw (h γ q hq D hg hp))⟩

theorem Lab.refl_iff (hw : NomSepAlg.W1 A W) : Lab E L t t K ↔ (scRuns T).ValidLab L t K :=
  ⟨Lab.valid, fun h γ e q hq D hg hp =>
    E.refl (monotone_namesPost _) (fun _ _ _ => subset_rfl) hp
      (Pool.ValidRuns.names hw (h γ e q hq D hg hp))⟩

end EqSemRuns

namespace PoolRelRuns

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

namespace SSA.SC.PoolRelRuns
export _root_.SSA.Designated.SC.PoolRelRuns (refl_iff of_poolRelR)

namespace Reg
export _root_.SSA.Designated.SC.PoolRelRuns.Reg (symm valid refl_iff le partial_iff of_poolR)
end Reg

namespace Lab
export _root_.SSA.Designated.SC.PoolRelRuns.Lab (symm valid refl_iff le partial_iff of_poolR)
end Lab
end SSA.SC.PoolRelRuns

namespace SSA.SC.EqSemRuns
namespace Reg
export _root_.SSA.Designated.SC.EqSemRuns.Reg (symm trans valid refl_iff)
end Reg

namespace Lab
export _root_.SSA.Designated.SC.EqSemRuns.Lab (symm trans valid refl_iff)
end Lab
end SSA.SC.EqSemRuns
