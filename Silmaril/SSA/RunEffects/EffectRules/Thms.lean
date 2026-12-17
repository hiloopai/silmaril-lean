module

public import Silmaril.SSA.RunEffects.ExitTags.Thms
public import Silmaril.SSA.RunEffects.Invariant.Thms
public import Silmaril.SSA.RunEffects.Acquire.Thms
public import Silmaril.SSA.RunEffects.Stoup.Thms
public import Silmaril.SSA.Refinement.Reorder.ImmediateJoin.Thms
import Silmaril.Proofs.SSA.RunEffects.EffectRules

/-! Fold the exit predicate into the read-only bound and prove typed
rules with Neel Krishnaswami’s §7.1 exit and tree clauses. -/

public section

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L L' : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ δ' : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A} {q : LPart A W T.Fml}
  {c d : T.Tr (I.lab l)}

/-- For partial typing only a deterministic tag without a read-only tag
can distinguish the proposed and the fixed-reservation rules. -/
theorem Reg.fixed_iff (hx : δ.ro ∨ ¬ δ.det) :
    Reg .part L r P δ ↔ RunEffects.Reg .part L r P δ :=
  ⟨fun h => hx.elim h.fixed_ro (Proofs.fixed h), Reg.of_fixed⟩

/-- Fold the destination tag into the single bound, even for an uninhabited part. -/
theorem EffAtR.ro_iff (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) :
    EffAtR .ro L D c q ↔
    (∃ e, (L.fx e).ro ∧ Pool.LeRet I.Mt T.sem D c (Tree.ret e) q.1) ∨
      Pool.LeRet I.Mt T.sem D c ⊥ q.1 :=
  Proofs.ro_iff hw he

/-- The immediate join inherits both effect clauses from serial execution,
and conversely. Fault freedom suffices on each side. -/
theorem EffAtR.fork_join (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant)
    {U V : T.Fml} {Z : Type} {body : T.Tr Z}
    {κs : (thrSigF A T.Fml I.sig).R ⟨.inr .stop, PUnit.unit⟩ → T.Tr (I.lab l)}
    (kids : Tree.ChildStops body)
    (par : Refinement.NoFault.Domain I.Mt T.sem (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (U,V)⟩ (Pool.fjK κs body c)) q.1)
    (seq : Refinement.NoFault.Domain I.Mt T.sem (fun _ => ∅) D (body.bind fun _ => c) q.1) :
    EffAtR π L D (Tree.node ⟨.inr .fork, (U,V)⟩ (Pool.fjK κs body c)) q ↔
      EffAtR π L D (body.bind fun _ => c) q :=
  let eq := Refinement.Reorder.fork_join hw (Model.mt_equivariant he) T.sem_smul kids par seq
  ⟨fun e => e.lower hw ((Refinement.RunOrder.leR_fixed_iff e.1).mpr eq.2),
    fun e => e.lower hw ((Refinement.RunOrder.leR_fixed_iff e.1).mpr eq.1)⟩

theorem Reg.roInv (hw : NomSepAlg.W1 A W) {F' F : CAssn T Γ}
    (lk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (h : Reg .part L r P δ) (ro : δ.ro) (φ : Fx) :
    Reg .part (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  Reg.of_fixed (RunEffects.Reg.roInv hw lk (h.fixed_ro ro) ro φ)

theorem Lab.stoup (L : LTyR T.parts Γ l) : Lab .part (ξ := ξ) L .stoup L :=
  Lab.of_fixed (RunEffects.Lab.stoup L)

variable {F : CAssn T Γ} {R : FmlIn T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
  {m : WithTop ℕ} {O : Finset ℕ}

/-- The full effect rule, intersecting the generator and continuation predicates. -/
theorem Reg.acquireSeq (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {δ : Fx}
    (h : Reg .part L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA x hx hx' v.lg R)).star F) δ) :
    Reg .part L (.acquire v r) (((Designated.Ref.obsA T Γ m O).star
      (lockA x hx hx' v.lg R)).star F) ((acquireFx x).both δ) :=
  let weak := h.subEff (Fx.both_le_right (acquireFx x) δ)
  let fixed := Proofs.fixed weak (fun hc => hc.1)
  Reg.of_fixed ((RunEffects.Reg.acquireSeq he hi hw hl fixed).subEff
    (Fx.le_iff.mpr fun _ tag => Fx.has_both.mpr ⟨(Fx.has_both.mp tag).1, tag⟩))

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- Apply a label to a read-only region, preserving the requested predicates. -/
theorem Reg.slet_ro {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ k .reg}
    {t : CTm T Γ ξ l (.lab k)} (ht : Lab .part L t N) (hr : Reg .part N r P δ) (ro : δ.ro) :
    Reg .part L (.slet t r) P δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.slet (scRuns_seq he hw hi hl) ht.1 hr.1,
    fun π hp γ q hq D hd hk => Proofs.bind_label he hi hw hl hd hk
      (hr.1 γ q hq D hd hk) (hr.2 .ro ro γ q hq D hd hk) (hr.2 π hp γ q hq D hd hk) ht.2⟩

/-- The same rule for labels with read-only input at every entry. -/
theorem Lab.slet_ro {j : S.LTy} {K : LTyR T.parts Γ j} {s : CTm T Γ ξ k (.lab j)}
    {t : CTm T Γ ξ l (.lab k)} (ht : Lab .part L t N) (hs : Lab .part N s K)
    (ro : ∀ e, (K.fx e).ro) : Lab .part L (.slet t s) K :=
  ⟨Designated.Ref.SafeRel.ValidLab.slet (scRuns_seq he hw hi hl) ht.1 hs.1,
    fun π γ e hp q hq D hd hk => Proofs.bind_label he hi hw hl (Finset.subset_union_left.trans hd) hk
      (hs.1 γ e q hq D hd hk) (hs.2 .ro γ e (ro e) q hq D hd hk) (hs.2 π γ e hp q hq D hd hk) ht.2⟩

variable (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
include h0

/-- Reverse one-way refinement using the upper judgement's deterministic effect.
Open-run totality excludes autonomous divergence and joint deadlock at all observer endpoints. -/
theorem reverse (le : RegLe r r' P) (eff : CEffReg L r' P δ) (det : δ.det)
    (total : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Refinement.NoFault.RunTotal I.Mt T.sem Set.univ (fun _ => ∅) D (r'.den γ) q.1) :
    RegLe r' r P :=
  fun γ q hq D hd hk => (DetR.rigid hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_persAct hl hw) (Model.mt_not_blocked h0) T.sem_smul
    (eff .det det γ q hq D hd hk).2 (total γ q hq D hd hk) (le γ q hq D hd hk)).2

/-- The choice equation already supplies both endpoint triples of the historical equality. -/
theorem eq_of_choice_det (eq : CEqReg (EqSem.poolR T he hi hw hl) L (CTm.choice r r') r' P)
    (eff : CEffReg L' r' P δ) (det : δ.det)
    (total : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Refinement.NoFault.RunTotal I.Mt T.sem Set.univ (fun _ => ∅) D (r'.den γ) q.1) :
    CEqReg (EqSem.poolR T he hi hw hl) L r r' P :=
  let ⟨v, v', le⟩ := (ceqReg_poolR_le_iff' he hi hw h0 hl).mp eq
  (ceqReg_poolR_iff_le he hi hw h0 hl).mpr ⟨eq, (ceqReg_poolR_le_iff' he hi hw h0 hl).mpr
    ⟨v', v, reverse he hi hw hl h0 le eff det total⟩⟩

end SSA.RunEffects.Reserved
