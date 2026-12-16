module

public import Silmaril.SSA.ExecGhost.Witnesses.Defs

/-! # Witnesses for the hypotheses of S12 in Neel Krishnaswami's calculus -/

public section

namespace SSA.ExecGhost.Proofs

open Nom Ref Machine Pool SepAlg
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (T : ThrModel I)

theorem loop_separated : Separated (observeLoop T) (.all []) := by
  exact (erase_defined _ _).mp rfl

theorem false_separated : Separated (observeFalse T) (.all []) := by
  exact (erase_defined _ _).mp rfl

local notation "AUnit" => I.lab (LTy.arr Ty.unit)
local notation "ann" => (thrSigF 𝔸 T.Fml I.sig)
local notation "Ω" => CTm.den (observeLoop T) ()

private theorem loop_head :
    Ω = Tree.node (⟨.inl (.inr (.observe .unit)),
      (Assn.emp (I := I) (Γ := [.unit, .unit])).fam ((), ())⟩ : ActSig.Act ann) (fun _ => Ω) := by
  let c : AUnit → T.Tr (AUnit ⊕ AUnit) := fun x =>
    Tree.bind (Tree.thrF (I.observe .unit ((Assn.emp (Γ := [.unit, .unit])).fam ((), x))))
      fun _ => Tree.ret (.inr ())
  change Tree.bind (Tree.dagger c ()) Tree.ret = _
  rw [Tree.dagger_fix]
  unfold c Model.observe observeT Tree.op
  erw [Tree.thrF_node_mk, Tree.bind_node, Tree.bind_node, Tree.bind_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind]
  rfl

/-- The erased program is a tail call with no intervening action. -/
theorem loop_bottom : erasedTree (observeLoop T) (.all []) (loop_separated T) () = ⊥ := by
  let c : AUnit → (unmarked T).Tr (AUnit ⊕ AUnit) := fun _ => Tree.ret (.inr ())
  have hb : Tree.dagger c () = ⊥ := by
    refine bot_unique (Tree.dagger_le c (φ := fun _ => ⊥) ?_ ())
    intro x
    unfold Tree.dagF c
    rw [Tree.ret_bind]
    exact le_rfl
  change Tree.forget (Tree.bind (Tree.dagger c ()) Tree.ret) = ⊥
  rw [hb, Tree.bot_bind, Tree.forget_bot]

private theorem unit_step (w : W) :
    I.Mt.step ⟨.inr (.observe .unit), (Assn.emp (I := I) (Γ := [.unit, .unit])).fam ((), ())⟩ w =
      some {Res.mk ∅ ((), w)} := by
  let P := (Assn.emp (I := I) (Γ := [.unit, .unit])).fam ((), ())
  have hf : P.Functional := fun _ _ _ _ _ a b _ _ _ _ => by cases a; cases b; rfl
  have hd : Determines P w () := ⟨⟨w, emp, join_emp w, rfl⟩, fun a _ => by cases a; rfl⟩
  change (I.mach.withGhostT (TyDen I.base)).step (obsA _ .unit P) w = _
  rw [withGhostT_step_observe hf, observe_set hd, orFault_singleton]
  rfl

/-- This loop satisfies partial safety for every postcondition. -/
theorem loop_safe (D : Finset 𝔸) (k : Part 𝔸 W T.Fml)
    (Q : Finset 𝔸 → Set (I.lab (.arr .unit) × Part 𝔸 W T.Fml)) :
    I.Mt.SafeD T.sem Q (fun _ => ∅) D ((observeLoop T).den ()) k := by
  refine ⟨fun _ _ _ c _ => c = Ω, rfl, ?_⟩
  rintro Q Sp D c k rfl
  have hs : Supports (↑D : Set 𝔸) Ω := fun π _ => CTm.den_smul π (observeLoop T) ()
  rw [loop_head T] at hs ⊢
  refine safeDF_base hs ?_
  intro g w hj
  have e := unit_step (I := I) w
  refine ⟨by rw [e]; exact Option.some_ne_none _, ?_⟩
  rintro B b w' ⟨O, step, mem, _, _⟩ _
  rw [Option.some.inj (step.symm.trans e)] at mem
  obtain ⟨eq, _⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp mem)
  have he : w' = w := congrArg Prod.snd eq
  subst w'
  exact ⟨k.1, hj, loop_head T⟩

/-- Even from a whole with no initial tokens this program can diverge
in the original resource pool. No observation premise is assumed. -/
theorem loop_diverges (hE : I.mach.Equivariant) (m : 𝔸) (w : W) :
    DivG I.Mt T.sem emp {m} (Cfg.closed m ((observeLoop T).den ()) (w, emp)) := by
  let exec := executable I (fun _ => True)
  have he : Admits exec True (observeLoop T) := by simp [Admits, observeLoop]
  have hs := loop_safe T {m} (w, emp) (fun _ => ∅)
  have fit := fitsAt_closed (sem := T.sem) (t₀ := m) (c := Ω)
    (join_emp ((w, emp) : Part 𝔸 W T.Fml))
  have known : (emp : Tok 𝔸 T.Fml).2.2.dom ⊆ {m} := Finset.empty_subset _
  have hm := Finset.mem_singleton_self m
  have hM := Model.mt_equivariant hE
  have hv := valid_of_no_fault exec (no_scheduler_fault hM (Pool.Rel.init hs fit known hm))
  have eq := executable_scheduler hM (loop_separated T) he hv
  apply (diverges_closed_iff hM hs fit known hm).mp
  apply eq.diverges.mpr
  rw [loop_bottom]
  apply diverges_of_poolDiverges hM
  refine ⟨fun σ _ => σ.tree Thr.main = some ⊥, ?_, fun _ _ h => .inl ⟨_, h⟩⟩
  exact St.tree_init_main ⟨∅, fun π _ => Tree.smul_bot π⟩

/-- No finite observation-prefix relation can erase this region. -/
theorem loop_unbounded (exec : (actSigOf S I.base).Kind → Prop) (u : Thread 𝔸 I.sig (I.lab (.arr .unit))) :
    ¬ Erases (kinds exec) (Tree.forget ((observeLoop T).den ())) u := by
  intro he
  have ht := congrArg Tree.forget (loop_head T)
  erw [Tree.forget_node] at ht
  rcases erases_cases he with h | ⟨k, v, f, eq, hp, hf⟩
  · rw [ht] at h
    cases (head_node h).1
  · cases Tree.node_act_inj (ht.symm.trans eq)
    cases Tree.node_inj (ht.symm.trans eq)
    exact Nat.lt_irrefl _ (hf ()).2

private theorem false_head :
    Tree.forget ((observeFalse T).den ()) = Tree.node
      (⟨.inl (.inr (.observe .unit)), (Assn.bot (I := I) (Γ := [.unit])).fam ()⟩ :
        (thrSig 𝔸 I.sig).Act) (fun _ => Tree.ret ()) := by
  simp only [observeFalse, CTm.den, Model.observe, observeT, Tree.op]
  erw [Tree.thrF_node_mk, Tree.bind_node, Tree.forget_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.ret_bind, Tree.forget_ret]

private theorem false_step (w : W) :
    I.Mt.step ⟨.inr (.observe .unit), (Assn.bot (I := I) (Γ := [.unit])).fam ()⟩ w = none := by
  by_contra hn
  obtain ⟨_, ⟨⟨_, _, _, hp⟩, _⟩, _⟩ := typed_observe hn
  exact hp

/-- Separation and the action test alone cannot justify erasing an
observation with an unsatisfiable predicate. The removed step faults. -/
theorem invalid_observation_counterexample (hE : I.mach.Equivariant) (w : W) :
    Admits (executable I (fun _ => True)) True (observeFalse T) ∧
    I.Mt.withSched.Faults (run (St.init (Tree.forget ((observeFalse T).den ())))) w ∧
    ¬ I.Mt.withSched.Faults (run (St.init (erasedTree (observeFalse T) (.all []) (false_separated T) ()))) w := by
  refine ⟨by simp [observeFalse, Admits], ?_, ?_⟩
  · have ht := St.tree_init_main ⟨_, Tree.forget_supports ((observeFalse T).supports_den ())⟩
    apply faults_of_poolFaults (Model.mt_equivariant hE)
    exact ⟨_, _, .refl _ _, .base (ht.trans (congrArg some (false_head T))) (false_step w)⟩
  · let u := erasedTree (observeFalse T) (.all []) (false_separated T) ()
    have hu : u = Tree.ret () := Tree.forget_ret _
    have ht : (St.init u).tree Thr.main = some (Tree.ret ()) := by
      rw [hu]
      exact St.tree_init_main ⟨∅, fun π _ => Tree.smul_ret π _⟩
    have hd : (St.init u).Done () := by
      refine St.done_iff.mpr ⟨ht, fun i t hi => ?_⟩
      have him := St.mem_threads.mpr ⟨t, hi⟩
      rw [St.threads_init, Finset.mem_singleton] at him
      subst i
      rw [ht, Option.some.injEq] at hi
      exact hi ▸ ended_ret _
    rw [run_done hd]
    exact not_faults_ret (M := I.Mt.withSched)

end SSA.ExecGhost.Proofs
