module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.ReturningDefs
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Reservation
import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/-! Open-pool comparison at a permanently disabled join in Neel Krishnaswami’s heap.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.SchedulerAdequacy.ReturningChild

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

variable {M : Machine A (Std.modelD16 A).sig (Heap A)} {l t t₀ a : A}
  {g p z : Resources A} {r r' : A → Code A} {D B N : Finset A}

local notation "sem" => Std.Fml.sem
local notation "cfg" => Cfg A (Ref.ModelD16.sig (Std.modelD16 A)) (Heap A) (Std.Fml A) PUnit
local notation "frame" => Pool.Env A (Heap A) (Std.Fml A) PUnit
local notation "owned" => part l (Val.num 0)

variable {σ τ : Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) PUnit}
  {E : Pool.Env A (Heap A) (Std.Fml A) PUnit}

namespace Proofs

private inductive Pair (l : A) : Code A → Code A → Prop
  | fork (r r' : A → Code A) : Pair l (spawn l r) (spawn l r')
  | join (a : A) (k k' : Code A) : Pair l (joinN a k) (joinN a k')
  | ret : Pair l (Tree.ret .unit) (Tree.ret .unit)

private theorem pair_flip {c d : Code A} (h : Pair l c d) : Pair l d c := by
  cases h <;> constructor

private theorem shape_not_bot (h : Shape l σ) : ¬ σ.AtBot := by
  rintro ⟨i, p, ht⟩
  have no : ∀ {c : Code A}, Ready l c p → c ≠ ⊥ := by
    intro c hc
    cases hc with
    | before | waiting => exact (Tree.bot_ne_node _ _).symm
    | child => exact (Tree.bot_ne_ret _).symm
  exact no (h _ _ _ ht) rfl

private theorem reserve {c k : Code A} (h : Ready l c p) (eq : c = joinN a k) :
    Join owned (hdl (Heap A) a (zero l)) p := by
  cases h with
  | before => cases congrArg ActSig.Act.kind (Tree.node_act_inj eq)
  | child => exact (Tree.ret_ne_node _ _ _ eq).elim
  | waiting b _ _ hj =>
    have he : b = a := by
      have ha := Tree.node_act_inj eq
      cases ha
      rfl
    exact he ▸ hj

private theorem stepping_head {c d : Code A} (pair : Pair l c d) (live : Ready l c p)
    (ht : σ.pool.val t = some (c, p)) (fit : FitsAt sem σ g z) (st : Step M sem σ g t B N τ) :
    Pool.Head (Pair l) Eq c d := by
  cases pair with
  | ret => exact .ret rfl
  | fork =>
    refine .node ?_
    rintro (a | u)
    · exact .join _ _ _
    · exact .ret
  | join => exact (no_join fit ht (reserve live rfl) st).elim

private abbrev State (E : frame) := Finset A × cfg × E.Q

private inductive Paired (l : A) (E : frame) : State E → State E → Prop
  | mk {D σ τ q} : Shape l σ → Shape l τ → PRel (Pair l) Eq σ τ → Paired l E (D, σ, q) (D, τ, q)

private theorem paired_flip {u v : State E} (h : Paired l E u v) : Paired l E v u := by
  cases h with | mk s t r => exact .mk t s (r.flip.mono (fun _ _ h => pair_flip h) (fun _ _ h => h.symm))

private theorem step_same {u v u' : State E} (h : Paired l E u v) (hs : (sys M sem E).step u u') :
    ∃ v', (sys M sem E).step v v' ∧ Paired l E u' v' := by
  cases h with
  | mk hs₁ hs₂ rel =>
    cases hs with
    | mk fit st hd =>
      obtain ⟨_, st', next⟩ := Step.rel rel st (by
        intro c d p ent ent' _
        obtain ⟨_, e, hd⟩ := rel.thr ent
        obtain rfl := (Prod.mk.inj (Option.some.inj (e.symm.trans ent'))).1
        exact stepping_head hd (hs₁ _ _ _ ent) ent fit st)
      exact ⟨_, .mk (rel.fitsAt fit) st' hd, .mk (shape_step hs₁ fit st)
        (shape_step hs₂ (rel.fitsAt fit) st') next⟩

private theorem move_same {u v u' : State E} {b : Bool} (h : Paired l E u v) (hs : (sys M sem E).move u b u') :
    ∃ v', (sys M sem E).move v b v' ∧ Paired l E u' v' := by
  cases h with
  | mk hs₁ hs₂ rel =>
    cases hs with
    | mk fit mv act fit' hd =>
      obtain ⟨_, _, act', next, lbl⟩ := Move.rel rel act
      obtain rfl := lbl.eq
      exact ⟨_, .mk (rel.fitsAt fit) mv act' (next.fits_iff.mpr fit') hd,
        .mk (fun i c p ht => hs₁ i c p (act.pool_eq ▸ ht))
          (fun i c p ht => hs₂ i c p (act'.pool_eq ▸ ht)) next⟩

private theorem simulation : (sys M sem E).ISim (sys M sem E) (fun _ => Paired l E) := by
  constructor
  · intro _ _ _ _ h st
    obtain ⟨_, st', next⟩ := step_same h st
    exact .inl ⟨0, _, _, st', .refl, next⟩
  · intro _ _ _ b _ h mv
    obtain ⟨_, mv', next⟩ := move_same h mv
    exact ⟨0, b, _, mv', id, next⟩
  · intro _ _ _ h hb
    cases h with | mk live _ _ => exact (shape_not_bot live hb).elim

private theorem disabled {u v : State E} (h : Paired l E u v)
    (hu : Observations.Disabled (sys M sem E) u) : Observations.Disabled (sys M sem E) v := by
  rintro _ (st | ⟨b, mv⟩)
  · obtain ⟨_, st', _⟩ := step_same (paired_flip h) st
    exact hu _ (.inl st')
  · obtain ⟨_, mv', _⟩ := move_same (paired_flip h) mv
    exact hu _ (.inr ⟨b, mv'⟩)

private theorem compare {q : E.Q} (h : Paired l E (D, σ, q) (D, τ, q)) :
    Observations.PoolOrder M sem {Observations.dead} E D σ τ q := by
  have sim := simulation (l := l) (E := E) (M := M)
  constructor
  · refine PoolLe.of_isim sim ?_ (n := 0) h
    intro _ _ _ hp
    cases hp with | mk _ _ rel => exact ⟨rfl, rel.eq_of_dom_empty⟩
  · intro P hP q' obs
    obtain rfl := Set.mem_singleton_iff.mp hP
    obtain ⟨_, _, run, live, _, dead⟩ := obs
    obtain ⟨_, _, run', hp⟩ := sim.reach (n := 0) h run
    have dis := disabled hp dead
    cases hp with
    | mk _ hs rel =>
      exact ⟨_, _, run', rel.pool.dom_eq.symm ▸ live, shape_not_bot hs, dis⟩

theorem equivalence (hc : Supports (↑D : Set A) (spawn l r)) (hd : Supports (↑D : Set A) (spawn l r')) :
    NoFault.EquivS M sem (fun _ => ∅) D (spawn l r) (spawn l r') owned := by
  have dir : ∀ {r r' : A → Code A}, Supports (↑D : Set A) (spawn l r) → Supports (↑D : Set A) (spawn l r') →
      NoFault.LeS M sem (fun _ => ∅) D (spawn l r) (spawn l r') owned := by
    intro r r' hc hd
    refine ⟨domain hc, domain hd, ?_⟩
    intro E _ B q t T o _ _ _ _
    exact compare (.mk shape_start shape_start (prel_one_of T t (.fork r r') owned o))
  exact ⟨dir hc hd, dir hd hc⟩

end Proofs

end SSA.Refinement.SchedulerAdequacy.ReturningChild
