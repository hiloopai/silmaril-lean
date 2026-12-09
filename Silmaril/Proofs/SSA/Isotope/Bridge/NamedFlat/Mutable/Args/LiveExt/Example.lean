module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: a selected register that the source never mentions -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveExtExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- **The source never mentions `c`.** -/
theorem ext_untouched : Untouched extR (N 8) = true := by decide
theorem write_untouched : Untouched writeR (N 8) = true := by decide

/-- **The source's support is `a`.** -/
theorem ext_supp : (CFG.Cyclic.Versioning.registers extR).filter (fun reg => decide (reg ≠ N 10)) =
    regsS.map Prod.fst := by decide
theorem write_supp : (CFG.Cyclic.Versioning.registers writeR).filter (fun reg => decide (reg ≠ N 10)) =
    regsS.map Prod.fst := by decide

/-- **Attachment increases the support**: `a, c`. -/
theorem ext_suppA : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) extR)).filter
    (fun reg => decide (reg ≠ N 10)) = regs.map Prod.fst := by decide

theorem regs_perm : (regsS ++ extra).Perm regs := List.Perm.refl _

/-- **Each selected new register is declared with its type.** -/
theorem fields_extra : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra.map Prod.fst → e ∈ extra := by
  intro ℓ e he hx
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
  obtain ⟨x, T⟩ := e
  simp only at hx
  subst hx
  simp only [fields] at he
  split_ifs at he <;> simp_all [ObserveExample.N]

def extL : LiveSilentSource Reg Reg QE extR regs (N 10) rank entryRows (liveNames fields) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 6
  entryBlock := blockS0
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

def writeL : LiveSilentSource Reg Reg QE writeR regs (N 10) rank entryRows (liveNames fields) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 6
  entryBlock := blockS0
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

/-- The sources are typed in their own layout `a`, without `c`. -/
theorem ext_typed : argsTypedD extR exits regsS ptys exitD (fun _ => none) = true := by decide
theorem write_typed : argsTypedD writeR exits regsS ptys exitD (fun _ => none) = true := by decide

/-- **The residual exit invariant**: `Y` selects `a` in the source; `X`
selects nothing old. -/
theorem ext_inv : liveInvD extR regsS ptys (oldFields extra fields) (fun _ => none) = true := by decide
theorem write_inv : liveInvD writeR regsS ptys (oldFields extra fields) (fun _ => none) = true := by decide

/-- **The live-out table is typed** at `a, c`, by weakening. -/
theorem ext_attach_typed :
    argsTypedD (attach (liveNames fields) extR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  attach_typed_ext' extL.hparam extL.hregs ext_supp regs_perm (by decide) (by simpa using ext_untouched) rfl
    fields_extra ext_typed ext_inv

theorem extR_accepted : (compile (attach (liveNames fields) extR) exits
    (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide
theorem writeR_accepted : (compile (attach (liveNames fields) writeR) exits
    (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs_ne_of_next_ret obs_vis_pending_iff)

local notation "PL" => packedExitType (List.ofFn (liveD exits exitD fields))

theorem qe_visible : ∀ f : QE, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The composed iff with the new register**, in the expanded source
layout `p, a, c`. -/
theorem ext_write_iff
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) extR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) extR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QE) (regsβ (entryIns (N 10) UU (regsS ++ extra))),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QE)),
        StoreMatches (entryIns (N 10) UU (regsS ++ extra)) ρ store →
        StoreMatches (entryIns (N 10) UU (regsS ++ extra)) ρ store' →
        choiceObsLive false ch extR exits (liveNames fields) store PL =
          choiceObsLive false ch writeR exits (liveNames fields) store' PL :=
  LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_extS qe_visible fields extL writeL regs_perm regs_perm
    (by simpa using ext_untouched) (by simpa using write_untouched) fields_extra fields_extra (by decide)
    (by decide) (by decide) UU rfl rfl _ _ ext_supp write_supp ext_typed write_typed ext_inv write_inv
    accepted accepted' hg hg'

abbrev V1 := Value (ULift.{1} (RAtom Unit QE))

noncomputable abbrev M (ch : Choice Unit QE) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

theorem call_eq (ch : Choice Unit QE) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) .q x =
      vis (Event.call .q (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qe_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QE) (graph : CFG Reg Reg QE) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))

theorem resume_silent (ch : Choice Unit QE) (graph : CFG Reg Reg QE) (t t' : CFG.Cyclic.Transfer Reg Reg V1)
    (h : CFG.Cyclic.step (M ch) graph.blocks t = pure (.inr t')) : resume ch graph t = resume ch graph t' := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t, h, pure_bind]
  rfl

theorem choiceRun_resume (ch : Choice Unit QE) (graph : CFG Reg Reg QE)
    (hentry : graph.entry = .term (.br (N 6) (.var (N 10)))) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 6, store (N 10), store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (N 6, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

theorem mapTree_pure'.{u, v} {A : Type u} {B : Type v} (a : A → B) (x : A) :
    mapTree a (pure x : Tree (Event QE (RAtom Unit QE)) A) = pure (a x) :=
  Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QE (RAtom Unit QE) R)
    (k : R → Tree (Event QE (RAtom Unit QE)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

/-- The attached `S0` on `p = inl ()`: to `A`, store unchanged at `a` and `c`. -/
theorem stepL_S0 (ch : Choice Unit QE) (graph : CFG Reg Reg QE)
    (h : graph.blocks.lookup (N 6) = some ⟨N 10, .term (.case (.val (.var (N 10))) (N 20) (.br (N 0) (.var (N 10)))
      (N 21) (.br (N 9) (.pair (.var (N 10)) (.pair (.var (N 8)) .unit))))⟩) (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) graph.blocks (N 6, .inl .unit, σ) = pure (.inr (N 0, .inl .unit, σ')) ∧
      σ' (N 7) = σ (N 7) ∧ σ' (N 8) = σ (N 8) :=
  ⟨_, by simp [CFG.Cyclic.step, h, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl,
    by simp [upd], by simp [upd]⟩

/-- The attached `A` of `extR`: one request, then exit `Y` with
`(z, (a, (c, ())))`. -/
theorem resumeL_A (ch : Choice Unit QE) (σ : Reg → V1) (v : V1) :
    resume ch (attach (liveNames fields) extR) (N 0, v, σ) =
      vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down))
        (fun y => pure (treeExitNumber exits (N 11, .pair (y.map ULift.up) (.pair (σ (N 7)) (.pair (σ (N 8)) .unit))))) := by
  have h : (attach (liveNames fields) extR).blocks.lookup (N 0) = some ⟨N 10, .let1 (N 1)
      (.app .q (.pair (.var (N 10)) (.var (N 7))))
      (.term (.br (N 11) (.pair (.var (N 1)) (.pair (.var (N 7)) (.pair (.var (N 8)) .unit)))))⟩ := rfl
  have hY : (attach (liveNames fields) extR).blocks.lookup (N 11) = none := rfl
  unfold resume
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind]
  congr 1
  funext y
  simp only [pure_bind, CFG.Term.exec, Val.eval, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp [CFG.Cyclic.step, hY, upd]
  rfl

/-- The attached `A` of `writeR`: the exit reads the written `a = z`. -/
theorem resumeL_writeA (ch : Choice Unit QE) (σ : Reg → V1) (v : V1) :
    resume ch (attach (liveNames fields) writeR) (N 0, v, σ) =
      vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down))
        (fun y => pure (treeExitNumber exits (N 11, .pair (y.map ULift.up) (.pair (y.map ULift.up)
          (.pair (σ (N 8)) .unit))))) := by
  have h : (attach (liveNames fields) writeR).blocks.lookup (N 0) = some ⟨N 10, .let1 (N 1)
      (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.let1 (N 7) (.val (.var (N 1)))
      (.term (.br (N 11) (.pair (.var (N 1)) (.pair (.var (N 7)) (.pair (.var (N 8)) .unit))))))⟩ := rfl
  have hY : (attach (liveNames fields) writeR).blocks.lookup (N 11) = none := rfl
  unfold resume
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind]
  congr 1
  funext y
  simp only [pure_bind, CFG.Term.exec, Val.eval, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp [CFG.Cyclic.step, hY, upd]
  rfl

/-- The attached `S0` lookup, shared by both tables. -/
theorem lookupL_S0 (graph : CFG Reg Reg QE) (hg : graph = attach (liveNames fields) extR ∨
    graph = attach (liveNames fields) writeR) :
    graph.blocks.lookup (N 6) = some ⟨N 10, .term (.case (.val (.var (N 10))) (N 20) (.br (N 0) (.var (N 10)))
      (N 21) (.br (N 9) (.pair (.var (N 10)) (.pair (.var (N 8)) .unit))))⟩ := by
  rcases hg with rfl | rfl <;> rfl

/-- **The visible path of `extR`, observed with live-outs**: one request
`q((p, a))`, then `Y` exposes the reply, `a` and `c`. -/
theorem choiceObsLive_ext (ch : Choice Unit QE) (store : Reg → V1) (hp : store (N 10) = .inl .unit) :
    choiceObsLive (false : Bool) ch extR exits (liveNames fields) store PL =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs PL
        (vis (Event.call .q ((Value.pair (.inl .unit : V1) (store (N 7))).map ULift.down)) fun y =>
          pure (packedExitValue 1 ((Value.pair (y.map ULift.up) (.pair (store (N 7)) (.pair (store (N 8)) .unit))).map
            ULift.down))) := by
  rw [← choiceObs_attach']
  unfold choiceObs
  rw [choiceRun_resume ch _ rfl, hp]
  obtain ⟨σ, hσ, ha, hc⟩ := stepL_S0 ch _ (lookupL_S0 _ (.inl rfl)) store
  rw [resume_silent ch _ _ _ hσ, resumeL_A, ha, hc, mapTree_vis', vis_bind]
  congr 1
  refine congrArg _ (funext fun y => ?_)
  rw [mapTree_pure', pure_bind]
  rfl

/-- The visible path of `writeR`: `Y` exposes the reply as `a`. -/
theorem choiceObsLive_write (ch : Choice Unit QE) (store : Reg → V1) (hp : store (N 10) = .inl .unit) :
    choiceObsLive (false : Bool) ch writeR exits (liveNames fields) store PL =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs PL
        (vis (Event.call .q ((Value.pair (.inl .unit : V1) (store (N 7))).map ULift.down)) fun y =>
          pure (packedExitValue 1 ((Value.pair (y.map ULift.up) (.pair (y.map ULift.up) (.pair (store (N 8)) .unit))).map
            ULift.down))) := by
  rw [← choiceObs_attach']
  unfold choiceObs
  rw [choiceRun_resume ch _ rfl, hp]
  obtain ⟨σ, hσ, ha, hc⟩ := stepL_S0 ch _ (lookupL_S0 _ (.inr rfl)) store
  rw [resume_silent ch _ _ _ hσ, resumeL_writeA, ha, hc, mapTree_vis', vis_bind]
  congr 1
  refine congrArg _ (funext fun y => ?_)
  rw [mapTree_pure', pure_bind]
  rfl

/-- The store `p = inl ()`, `a = inl ()`, and `c = c₀`. -/
abbrev storeC (c₀ : V1) : Reg → V1 := upd (fun _ => .inl .unit) (N 8) c₀

/-- **The prior request does not depend on `c`**: for every initial `c`,
the run can stop pending on the same request `q((inl (), inl ()))`. -/
theorem request_indep (ch : Choice Unit QE) (c₀ : V1) :
    ((.error ⟨QE.q, ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QE (.product UU UU))⟩, 1) :
      Except (CCall Unit QE) (CVal Unit QE PL) × FreeMonoid (CEvent Unit QE)) ∈
      choiceObsLive (false : Bool) ch extR exits (liveNames fields) (storeC c₀) PL := by
  rw [choiceObsLive_ext ch _ (by simp [storeC, upd])]
  have e : (Value.pair (.inl .unit : V1) (storeC c₀ (N 7))).map ULift.down =
      (.pair (.inl .unit) (.inl .unit) : Value (RAtom Unit QE)) := by
    simp [storeC, upd, Value.map]
  rw [e]
  exact (obs_vis_pending_iff (A := PL) (f := QE.q)
    ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QE (.product UU UU)) _ _).mpr rfl

theorem PL_eq : PL = .coprod (.product UU (.product UU .unit))
    (.coprod (.product UU (.product UU (.product UU .unit))) .empty) := rfl

/-- **Varying the new register's initial value changes the observation.**
With `p = inl ()` and `a = inl ()` fixed, `c = inl ()` and `c = inr ()`
make the same request, and `Y` then exposes different values of `c`. -/
theorem choiceObsLive_c_ne (ch : Choice Unit QE) :
    choiceObsLive (false : Bool) ch extR exits (liveNames fields) (storeC (.inl .unit)) PL ≠
      choiceObsLive (false : Bool) ch extR exits (liveNames fields) (storeC (.inr .unit)) PL := by
  rw [choiceObsLive_ext ch _ (by simp [storeC, upd]), choiceObsLive_ext ch _ (by simp [storeC, upd])]
  have e : (Value.pair (.inl .unit : V1) (storeC (.inr .unit) (N 7))).map ULift.down =
      (Value.pair (.inl .unit : V1) (storeC (.inl .unit) (N 7))).map ULift.down := by
    simp [storeC, upd]
  rw [e]
  have e' : (Value.pair (.inl .unit : V1) (storeC (.inl .unit) (N 7))).map ULift.down =
      encodeValue _ (.product UU UU) ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QE (.product UU UU)) := by
    simp [storeC, upd, Value.map]; rfl
  rw [e']
  refine obs_ne_of_next_ret (A := PL) (f := QE.q) _ _ _ (Sum.inl PUnit.unit : CVal Unit QE UU)
    (PL_eq ▸ Sum.inr (Sum.inl (Sum.inl PUnit.unit, (Sum.inl PUnit.unit, (Sum.inl PUnit.unit, PUnit.unit)))))
    (PL_eq ▸ Sum.inr (Sum.inl (Sum.inl PUnit.unit, (Sum.inl PUnit.unit, (Sum.inr PUnit.unit, PUnit.unit)))))
    ?_ ?_ ?_
  · simp [storeC, upd, Value.map, packedExitValue]; rfl
  · simp [storeC, upd, Value.map, packedExitValue]; rfl
  · simp [PL_eq]; intro h; cases h

/-- **The write to the old register `a` is observed at `Y`.** With the
reply `inr ()`, `extR` exposes the initial `a = inl ()` and `writeR`
exposes `a = inr ()`; `c = inl ()` is the same on both sides. -/
theorem choiceObsLive_ext_ne_write (ch : Choice Unit QE) :
    choiceObsLive (false : Bool) ch extR exits (liveNames fields) (storeC (.inl .unit)) PL ≠
      choiceObsLive (false : Bool) ch writeR exits (liveNames fields) (storeC (.inl .unit)) PL := by
  rw [choiceObsLive_ext ch _ (by simp [storeC, upd]), choiceObsLive_write ch _ (by simp [storeC, upd])]
  have e' : (Value.pair (.inl .unit : V1) (storeC (.inl .unit) (N 7))).map ULift.down =
      encodeValue _ (.product UU UU) ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QE (.product UU UU)) := by
    simp [storeC, upd, Value.map]; rfl
  rw [e']
  refine obs_ne_of_next_ret (A := PL) (f := QE.q) _ _ _ (Sum.inr PUnit.unit : CVal Unit QE UU)
    (PL_eq ▸ Sum.inr (Sum.inl (Sum.inr PUnit.unit, (Sum.inl PUnit.unit, (Sum.inl PUnit.unit, PUnit.unit)))))
    (PL_eq ▸ Sum.inr (Sum.inl (Sum.inr PUnit.unit, (Sum.inr PUnit.unit, (Sum.inl PUnit.unit, PUnit.unit)))))
    ?_ ?_ ?_
  · simp [storeC, upd, Value.map, packedExitValue]; rfl
  · simp [storeC, upd, Value.map, packedExitValue]; rfl
  · simp [PL_eq]; intro h; cases h

/-- **The pair is not compiled-valid**, through the composed iff with the
new register's input slot. -/
theorem ext_write_invalid
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) extR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) extR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ρ : BoundEnv (CVal Unit QE) (regsβ (entryIns (N 10) UU (regsS ++ extra))) :=
    BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0)
      (Sum.inl PUnit.unit)) (Sum.inl PUnit.unit)) (Sum.inl PUnit.unit)
  have hs : StoreMatches (entryIns (N 10) UU (regsS ++ extra)) ρ (storeC (.inl .unit)) := by
    intro i
    fin_cases i
    · simp [encEnv, ρ, storeC, upd]; rfl
    · simp [encEnv, ρ, storeC, upd]; rfl
    · simp [encEnv, ρ, storeC, upd]; rfl
  exact choiceObsLive_ext_ne_write (fun _ _ => none)
    ((ext_write_iff accepted accepted' hg hg').mp hv _ (fun f hf => (qe_visible f hf).elim) ρ _ _ hs hs)

/-- The compiled live-out tables are typed, so the invalidity is not vacuous. -/
theorem ext_write_typed
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) extR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) extR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g') :
    LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)) ∧
      LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields)) :=
  ⟨SilentExitSource.compiled_hasType' extL.toAttach' (ptys := ptys) rfl ext_attach_typed accepted,
    SilentExitSource.compiled_hasType' writeL.toAttach' (ptys := ptys) rfl
      (attach_typed_ext' writeL.hparam writeL.hregs write_supp regs_perm (by decide) (by simpa using write_untouched)
        rfl fields_extra write_typed write_inv) accepted'⟩

end Silmaril.Isotope.Bridge.NamedFlat.LiveExtExample
