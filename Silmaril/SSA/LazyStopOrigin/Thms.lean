module

public import Silmaril.SSA.LazyStopOrigin.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBack.Defs
import Silmaril.Proofs.SSA.LazyStopOrigin.Transitions
import Silmaril.Proofs.SSA.LazyStopOrigin.Run
import Silmaril.Proofs.SSA.LazyStopOrigin.Slots
import Silmaril.Proofs.SSA.LazyStopOrigin.Simulation

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg
universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W Fml X : Type u} {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' p p' : Part 𝔸 W Fml}

/-- Trace a nontrivial orphan back across any pool step, preserving its formula. -/
theorem of_step [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hf : FitsAt sem σ g z) (hf' : FitsAt sem σ' g z')
    (hh : NontrivialOrphan sem σ'.toTbl z' a Q) : NontrivialOrphan sem σ.toTbl z a Q :=
  Proofs.of_step h hf hf' hh

/-- Trace it back across any environment move, including collection of a result. -/
theorem of_move {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g')
    (hf : FitsAt sem σ g z) (hf' : FitsAt sem σ' g' z')
    (hh : NontrivialOrphan sem σ'.toTbl z' a Q) : NontrivialOrphan sem σ.toTbl z a Q :=
  Proofs.of_move h hf hf' hh

/-- A stop either leaves a subpart of the displayed part, or has no table entry.
In the latter case a nonempty label witnesses a nontrivial orphan. -/
theorem stop_cases {b : 𝔸} (h : Move sem σ g (.node (.stop b p)) σ' g') (hf : FitsAt sem σ g z) :
    (σ.th.val b ≠ none ∧ Sub p g) ∨ (σ.th.val b = none ∧
      (p = emp ∨ ∃ R, NontrivialOrphan sem σ.toTbl z b R ∧ p ∈ sem R)) :=
  Proofs.stop_cases h hf

section Runs

variable [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W} {t : 𝔸} {D : Finset 𝔸}
  {E : Env 𝔸 W Fml X}
  {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- A finite run cannot create a run token with no entry and a nontrivial formula.
Such a token at the end was already present without an entry at the start. -/
theorem of_reach (h : (sys M sem E).Reach s s') (hf : FitsAt sem s.2.1 (E.part s.2.2) z)
    (hf' : FitsAt sem s'.2.1 (E.part s'.2.2) z') (hh : NontrivialOrphan sem s'.2.1.toTbl z' a Q) :
    NontrivialOrphan sem s.2.1.toTbl z a Q :=
  Proofs.of_reach h hf hf' hh

/-- The rest changes only by adding parts of the *initial* nontrivial orphans.
In particular it stays unchanged if there were none. -/
theorem rest_invariant (A : Part 𝔸 W Fml → Prop) (hf : FitsAt sem s.2.1 (E.part s.2.2) z)
    (init : A s.2.1.rest)
    (closed : ∀ a Q p r v, NontrivialOrphan sem s.2.1.toTbl z a Q → p ∈ sem Q → A r → Join p r v → A v)
    (h : (sys M sem E).Reach s s') : A s'.2.1.rest :=
  Proofs.rest_invariant A hf init closed h

/-- Pool run-token IDs stay live or in the outbox if initially so. -/
theorem token_ids (h : (sys M sem E).Reach s s') (ids : s.2.1.tok.dom ⊆ s.2.1.pool.dom ∪ s.2.1.out.dom) :
    s'.2.1.tok.dom ⊆ s'.2.1.pool.dom ∪ s'.2.1.out.dom :=
  Proofs.token_ids h ids

variable [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q]
  {q : E.Q}

/-- From a fitting start under (F), all keys of parts accumulating in the rest
belong to the initial domain. Run-token slots have live or returned IDs. -/
theorem slots_of_start (hF : TokNamed sem) {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (h : (sys M sem E).Reach (D, Cfg.one T t c p o, q) s') :
    s'.2.1.tok.dom ⊆ s'.2.1.pool.dom ∪ s'.2.1.out.dom ∧ SSA.V2a3fbcd1.SC.Pool.tkn s'.2.1.rest ⊆ D :=
  Proofs.slots_of_start hF hs hf h

end Runs

open SSA.V2a3fbcd1.SC.Pool (LzBd lzOf)
open SSA.V2a3fbcd1.SC.Pool.Env (lazy)
variable {Y : Type u} {E : Env 𝔸 W Fml Y}
  {G D B N : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {Rs : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {acc : Bool} {l : MvLbl 𝔸 W Fml X}
variable [∀ i, Nominal 𝔸 (S.Arg i)] [∀ i, Nominal 𝔸 (S.Ret i)] [Nominal 𝔸 Y] [Nominal 𝔸 X]
  [MulAction (FinPerm 𝔸) E.Q] {M : Machine 𝔸 S W}

variable {q q' : (lazy M sem E G hid Rs F).Q}
  {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (lazy M sem E G hid Rs F).Q}

/-- The comparison environment is precisely the late binding of the restricted rest layer. -/
theorem guarded_eq : guarded M sem E G hid Rs F =
    (guardedRest M sem E G hid Rs F).late sem (LzBd (S := S) (Y := Y) (Z := X)) :=
  Proofs.guarded_eq

/-- The only additional permission check is on a stop. No binding move can stop. -/
theorem permission_iff :
    (guarded M sem E G hid Rs F).move q B N l acc q' ↔
      (lazy M sem E G hid Rs F).move q B N l acc q' ∧
        (∀ a p, l = .node (.stop a p) → SSA.SC.Pool.stripTok (lzOf q).priv p = p) :=
  Proofs.permission_iff

/-- The restricted observer retains the namedness of the historical one. -/
theorem named (h : (lazy M sem E G hid Rs F).Named D) :
    (guarded M sem E G hid Rs F).Named D :=
  Proofs.named h

/-- At a reachable state, the actual pool move ensures that the original permission
passes the stop check, with the same label, made and learned sets, mark and successor. -/
theorem permit (hF : TokNamed sem) (hfit : FitsAt sem s.2.1 ((lazy M sem E G hid Rs F).part s.2.2) z)
    (hs : Supports (↑s.1 : Set 𝔸) z) (hn : (lazy M sem E G hid Rs F).Named s.1)
    (hk : (lzOf s.2.2).priv = ∅) (hw : (lzOf s.2.2).wait ⊆ s.1)
    (hr : (sys M sem (lazy M sem E G hid Rs F)).Reach s (D, σ, q))
    (hf : FitsAt sem σ ((lazy M sem E G hid Rs F).part q) z')
    (hm : Move sem σ ((lazy M sem E G hid Rs F).part q) l σ' ((lazy M sem E G hid Rs F).part q'))
    (per : (lazy M sem E G hid Rs F).move q B N l acc q') :
    (guarded M sem E G hid Rs F).move q B N l acc q' :=
  Proofs.permit hF hfit hs hn hk hw hr hf hm per

/-- From an initially fitting pool with supported whole and no rest-private keys,
the two systems agree under (F) if the initial domain contains the stand-ins
and names the observer. There is no support bound on the trees. -/
theorem simulate (hF : TokNamed sem) (hf : FitsAt sem s.2.1 ((lazy M sem E G hid Rs F).part s.2.2) z)
    (hs : Supports (↑s.1 : Set 𝔸) z) (hn : (lazy M sem E G hid Rs F).Named s.1)
    (hk : (lzOf s.2.2).priv = ∅) (hw : (lzOf s.2.2).wait ⊆ s.1) :
    RunAgreement (sys M sem (lazy M sem E G hid Rs F)) (sys M sem (guarded M sem E G hid Rs F)) s :=
  Proofs.simulate hF hf hs hn hk hw

/-- Without any initial nontrivial orphan, agreement allows arbitrary private
keys. It needs neither (F) nor a named observer. -/
theorem simulate_no_orphan (hf : FitsAt sem s.2.1 ((lazy M sem E G hid Rs F).part s.2.2) z)
    (no : ∀ a Q, ¬ NontrivialOrphan sem s.2.1.toTbl z a Q) :
    RunAgreement (sys M sem (lazy M sem E G hid Rs F)) (sys M sem (guarded M sem E G hid Rs F)) s :=
  Proofs.simulate_no_orphan hf no

/-- At a fitting one-thread start, no support of the tree or absence of orphan tokens
is required. At a lazy start the private set is empty by definition. -/
theorem at_start (hF : TokNamed sem) {t : 𝔸} {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Start (lazy M sem E G hid Rs F) D T t p o q)
    (hf : Fits sem (Cfg.one T t c p o) ((lazy M sem E G hid Rs F).part q))
    (hk : (lzOf q).priv = ∅) :
    RunAgreement (sys M sem (lazy M sem E G hid Rs F)) (sys M sem (guarded M sem E G hid Rs F))
      (D, Cfg.one T t c p o, q) :=
  Proofs.at_start hF hs hf hk

end SSA.Pool.StopOrigin
