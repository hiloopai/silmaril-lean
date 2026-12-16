module

public import Silmaril.SSA.ConcurrentMorphisms.Gap.Defs
import Silmaril.Proofs.SSA.ConcurrentMorphisms.Uniform

/-! Compute the token pullback and separate an observation beside the taking environment. -/

public section

namespace SSA.ConcurrentMorphisms.Gap.Proofs

open Nom Machine Machine.DetCounter Ref.ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem held (a : language.Act) : (spec 𝔸).step a .held = some {Res.mk ∅ ((), .held)} := by
  change collapse (mach 𝔸) freeTake .held = _
  unfold freeTake
  refine collapse_node (s := ∅) (fun π _ _ => smul_takeT π) (y := ()) (v := .absent) rfl ?_
  unfold takeT
  exact collapse_node (s := ∅) (fun π _ _ => Tree.smul_ret π ()) (y := ()) (v := .held)
    rfl (collapse_return _ _)

theorem absent (a : language.Act) : (spec 𝔸).step a .absent = none :=
  collapse_none.mpr (Or.inl (faults_node_none rfl))

theorem effect (a : language.Act) : Updates (spec 𝔸) a .held () .held := by
  intro g w j
  obtain ⟨_, rfl⟩ := join_held j
  exact ⟨.held, j, held a⟩

theorem localAct (a : language.Act) : (spec 𝔸).LocalAct a := by
  apply Updates.localAct
  intro h safe
  cases h with
  | absent => exact (safe (absent a)).elim
  | held => exact ⟨(), _, effect a⟩

theorem sequential (a : language.Act) (w : DetCounter.Tok) :
    (spec 𝔸).out (Tree.op a) w = (mach 𝔸).out (code a) w := by
  cases w with
  | absent =>
    have sf : (spec 𝔸).Faults (Tree.op a) .absent := faults_op_iff.mpr (absent a)
    have tf : (mach 𝔸).Faults (code a) .absent := faults_node_none rfl
    rw [out, ite_eq_left sf, out, ite_eq_left tf]
  | held =>
    refine pull_op (C := code) a _ (fun hf => ?_)
    have eq : (spec 𝔸).step a .held = none := faults_op_iff.mp hf
    rw [held] at eq
    cases eq

theorem total :
    (mach 𝔸).TripleTotal freeTake {DetCounter.Tok.held} {((), DetCounter.Tok.held)} := by
  refine ConcurrentMorphisms.Proofs.total_of_singletons (s := ∅) ?_ ?_
  · intro π _
    rw [Set.smul_set_singleton]
    rfl
  intro h pre g w j
  obtain rfl := Set.mem_singleton_iff.mp pre
  obtain ⟨_, rfl⟩ := join_held j
  refine ⟨(), .held, .held, j, held refresh, ?_, rfl⟩
  exact ConcurrentMorphisms.Proofs.unblocked_node (y := ()) (v := .absent) rfl
    (ConcurrentMorphisms.Proofs.unblocked_node (y := ()) (v := .held) rfl
      ConcurrentMorphisms.Proofs.unblocked_ret)

private theorem keep (D : Finset 𝔸) :
    Reduces (spec 𝔸) (mach 𝔸) D (Tree.op refresh) .held (Tree.ret ()) .held := by
  rw [← Tree.bind_ret (Tree.op refresh)]
  refine .fold (.erase (fun _ h => h) (by rw [supp_tok]; exact Finset.empty_subset _) ?_)
  intro g B x h _ st
  obtain ⟨rfl, rfl, rfl⟩ := (effect refresh).unique st
  exact ⟨rfl, .fold .done⟩

theorem cannot_cover (D : Finset 𝔸) :
    ¬ (spec 𝔸).ACovers (env 𝔸) D (Tree.op refresh) .held .absent .held := by
  intro cov
  have fit : (env 𝔸).Fits .held .absent := ⟨.held, .inr ⟨rfl, rfl⟩⟩
  have impossible := (keep D).replay (E := env 𝔸) (ob := .cover .held) (Finset.Subset.refl D) fit cov
  obtain ⟨_, _, _, _, run⟩ := aCovers_iff.mp impossible
  obtain ⟨_, j⟩ := run.moves_of_ret.2.2.2.fits fit
  cases (join_held j).1

private theorem peer_step : (mach 𝔸).Step peer .absent ∅ (Tree.op aFree) .held :=
  Step.node_empty (s := ∅) (Tree.supports_node_const (fun _ _ => rfl)
    (Tree.supports_op (fun _ _ => rfl))) (b := ()) rfl rfl

private theorem free_step : (mach 𝔸).Step (Tree.op aFree) .held ∅ (Tree.ret ()) .absent :=
  step_op_iff.mpr ⟨_, (), rfl, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _,
    Finset.disjoint_empty_left _, rfl⟩

theorem peer_exit (D : Finset 𝔸) :
    (mach 𝔸).AExits (beside 𝔸) D (code refresh) .held (peer, .absent, .absent)
      ∅ ∅ () .held (Tree.ret (), .absent, .absent) := by
  let before : (beside 𝔸).Q := (peer, .absent, .absent)
  let during : (beside 𝔸).Q := (Tree.op aFree, .held, .held)
  let after : (beside 𝔸).Q := (Tree.ret (), .absent, .absent)
  have take : (beside 𝔸).move before ∅ true during :=
    ⟨peer_step, .inr ⟨rfl, rfl⟩, Finset.disjoint_empty_left _⟩
  have give : (beside 𝔸).move during ∅ true after :=
    ⟨free_step, .inr ⟨rfl, rfl⟩, Finset.disjoint_empty_left _⟩
  have exit : (mach 𝔸).AExits (beside 𝔸) D freeTake .held before
      (∅ ∪ (∅ ∪ ∅)) (∅ ∪ (∅ ∪ ∅)) () .held after := by
    refine .step (.inr ⟨rfl, rfl⟩) freeTake_step (h' := .absent) (.inr ⟨rfl, rfl⟩) (Finset.disjoint_empty_left _) ?_
    refine .move take (w := .held) (.inl ⟨rfl, rfl⟩)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) ?_
    refine .move give (w := .absent) (.inl ⟨rfl, rfl⟩)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) ?_
    exact .step (.inr ⟨rfl, rfl⟩) takeT_step (.inr ⟨rfl, rfl⟩) (Finset.disjoint_empty_left _) (.ret _ _ _ _)
  rw [Finset.empty_union, Finset.empty_union] at exit
  exact exit

private theorem cannot_start {D N : Finset 𝔸} {r q : (beside 𝔸).Q}
    (m : (beside 𝔸).Moves .held D r N q) (hr : r = (peer, .absent, .absent)) : q.1 = peer := by
  cases m with
  | refl => rw [hr]
  | move action fit _ _ _ =>
    rw [hr] at action
    obtain ⟨st, j, _⟩ := action
    obtain ⟨_, _, raw, mem, sub, _⟩ := st.node_inv
    obtain rfl := Option.some.inj raw
    have eq := (Prod.mk.inj (res_eq_empty mem sub).1).2
    have missing := (join_held fit).1
    cases eq.symm.trans ((join_absent j).symm.trans missing)

theorem no_peer_exit (D N : Finset 𝔸) (o : Res 𝔸 (Unit × DetCounter.Tok)) :
    ¬ (spec 𝔸).AExitsTo (beside 𝔸) D (Tree.op refresh) .held (peer, .absent, .absent)
      N (Tree.ret (), .absent, .absent) o := by
  rintro ⟨B, x, u, exit, _⟩
  have fit : (beside 𝔸).Fits .held (peer, .absent, .absent) := ⟨.held, .inr ⟨rfl, rfl⟩⟩
  have e := (keep D).replay (E := beside 𝔸) (ob := .exit B N x u (Tree.ret (), .absent, .absent))
    (Finset.Subset.refl D) fit exit
  exact Tree.ret_ne_node _ _ _ (cannot_start (AExits.moves_of_ret e) rfl)

end SSA.ConcurrentMorphisms.Gap.Proofs
