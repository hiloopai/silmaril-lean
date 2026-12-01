module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery

/-! # Commuting a pure binding past a request

A pure binding commutes natively with any term that does not use its answer
(`let_comm`), with the two newest slots of the continuation exchanged. An
interleaved program therefore replays natively to its request-first form
(`interleave_normal`), where `ReplyQueryProofs.request_lists_reflect`
applies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.InterleaveProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- Exchange the two newest slots, typed. -/
@[expose] def swapRen (Δ : BoundCtx (Ty α) n) (X R : Ty α) :
    BoundCtx.Renaming ((Δ.snoc X).snoc R) ((Δ.snoc R).snoc X) :=
  ⟨swapTwo n, Fin.cases rfl (Fin.cases rfl (fun _ => rfl))⟩

/-- **Native commutation.** A pure binding commutes with any term that does
not use its answer. -/
theorem let_comm {p e : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {X R D : Ty α}
    (pp : Pure pe p) (tp : HasType Φ Γ₀ Δ p X) (te : HasType Φ Γ₀ Δ e R)
    (tk : HasType Φ Γ₀ ((Δ.snoc X).snoc R) k D) :
    Equiv pe Γ₀ Δ (.let₁ p (.let₁ (e.rename Fin.succ) k))
      (.let₁ e (.let₁ (p.rename Fin.succ) (k.rename (swapTwo n)))) D := by
  have left : Equiv pe Γ₀ Δ (.let₁ p (.let₁ (e.rename Fin.succ) k))
      (Tm.instantiate (.let₁ (e.rename Fin.succ) k) p) D :=
    Equiv.letBeta pp tp (.let₁ (te.rename (BoundCtx.Renaming.succ Δ X)) tk)
  have right : Equiv pe Γ₀ (Δ.snoc R) (.let₁ (p.rename Fin.succ) (k.rename (swapTwo n)))
      (Tm.instantiate (k.rename (swapTwo n)) (p.rename Fin.succ)) D :=
    Equiv.letBeta (pp.rename Fin.succ) (tp.rename (BoundCtx.Renaming.succ Δ R))
      (tk.rename (swapRen Δ X R))
  have same : Tm.instantiate (.let₁ (e.rename Fin.succ) k) p =
      .let₁ e (Tm.instantiate (k.rename (swapTwo n)) (p.rename Fin.succ)) := by
    change Tm.let₁ ((e.rename Fin.succ).bsubst (Fin.cases p Tm.bv))
      (k.bsubst (Tm.upSub (Fin.cases p Tm.bv))) = _
    unfold Tm.instantiate
    rw [Tm.bsubst_rename, Tm.bsubst_rename]
    congr 1
    · exact (Tm.bsubst_congr (fun _ => rfl) e).trans (Tm.bsubst_id e)
    · refine Tm.bsubst_congr (fun i => ?_) k
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  rw [same] at left
  exact left.trans (Equiv.let₁ (.refl te) right).symm

/-- The typed renaming of an interleaved body into its request-first
context. -/
@[expose] def normalRen (p : Query Φ Δ) (g : Φ) (s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) :
    BoundCtx.Renaming (interleaveCtx p g s) (answerCtx _ (requestFirstList p g s)) :=
  (swapRen Δ (instrTrg (τ := Ty α) p.op) (instrTrg (τ := Ty α) g)).up (instrTrg (τ := Ty α) s.op)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem swap_up_succ :
    ∀ i : Fin (n + 1), swapTwo n (Tm.up Fin.succ i) = Fin.succ i := by
  intro i
  cases i using Fin.cases <;> rfl

/-- **Request-first replay.** An interleaved program is natively its
request-first form. -/
theorem interleave_normal (p : Query Φ Δ) (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    (s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) (hp : IsPure pe p.op)
    {body : Tm Empty Φ (n + 3)} {D : Ty α} (d : Derivation Φ Γ₀ (interleaveCtx p g s) body D) :
    Equiv pe Γ₀ Δ (interleave p g a s body)
      (.let₁ (.op g a.term)
        (bindQueries (requestFirstList p g s) (body.rename (Tm.up (swapTwo n))))) D := by
  have pp : Pure pe (.op p.op p.arg.term : Tm Empty Φ n) :=
    .op hp (Bool.BoolProofs.symbol_pure p.arg)
  have tp := (Derivation.op (f := p.op) p.arg.derivation : Derivation Φ Γ₀ Δ _ _).toHasType
  have te := (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ Δ _ _).toHasType
  have tk := (Derivation.let₁ (.op (f := s.op) (s.arg.rename
    ((BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) p.op)).up (instrTrg (τ := Ty α) g))).derivation)
      d).toHasType
  have c := let_comm pp tp te tk
  have eq_left : interleave p g a s body = .let₁ (.op p.op p.arg.term)
      (.let₁ ((Tm.op g a.term).rename Fin.succ) (.let₁ (.op s.op ((s.arg.rename
        ((BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) p.op)).up
          (instrTrg (τ := Ty α) g))).term)) body)) := by
    simp only [interleave, Symbol.rename_term]
    rfl
  have eq_right : (Tm.let₁ (Tm.op g a.term) (Tm.let₁ ((Tm.op p.op p.arg.term).rename Fin.succ)
      ((Tm.let₁ (.op s.op ((s.arg.rename
        ((BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) p.op)).up
          (instrTrg (τ := Ty α) g))).term)) body).rename (swapTwo n))) : Tm Empty Φ n) =
      .let₁ (.op g a.term)
        (bindQueries (requestFirstList p g s) (body.rename (Tm.up (swapTwo n)))) := by
    simp only [bindQueries, requestFirstList, Query.pair, Query.rename, Symbol.rename_term,
      Tm.rename, Tm.rename_comp]
    congr 3
    · exact (Symbol.rename_term (Φ := Φ) (BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) g))
        p.arg).symm.trans (Tm.rename_id _).symm
    · simp only [show (Fin.last 1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
      refine congrArg _ (Tm.rename_congr (fun i => ?_) _)
      cases i using Fin.cases <;> rfl
  rw [eq_left, ← eq_right]
  exact c

/-- The request-first derivation. -/
def normalDerivation (p : Query Φ Δ) (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    (s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) {body : Tm Empty Φ (n + 3)} {D : Ty α}
    (d : Derivation Φ Γ₀ (interleaveCtx p g s) body D) :
    Derivation Φ Γ₀ Δ (.let₁ (.op g a.term)
      (bindQueries (requestFirstList p g s) (body.rename (Tm.up (swapTwo n))))) D :=
  .let₁ (.op (f := g) a.derivation)
    (bindDerivation (requestFirstList p g s) (d.rename (normalRen p g s)))

theorem requestFirst_pure {p : Query Φ Δ} {g : Φ} {s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))}
    (hp : IsPure pe p.op) (hs : IsPure pe s.op) (i : Fin 2) :
    IsPure pe (requestFirstList p g s i).op := by
  cases i using Fin.cases with
  | zero => exact hp
  | succ _ => exact hs

theorem requestFirst_not_prod {p : Query Φ Δ} {g : Φ}
    {s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))}
    (hp : ¬ ProdTy (instrTrg (τ := Ty α) p.op)) (hs : ¬ ProdTy (instrTrg (τ := Ty α) s.op))
    (i : Fin 2) : ¬ ProdTy (instrTrg (τ := Ty α) (requestFirstList p g s i).op) := by
  cases i using Fin.cases with
  | zero => exact hp
  | succ _ => exact hs

/-- **Interleaved reflection.** Two programs, each binding one early fixed
query, then a shared request whose argument does not use it, then one late
fixed query that may use the reply but not the early answer, then a
product-calling body, are valid-equal only if natively equal. -/
theorem interleave_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) (p p' : Query Φ Δ)
    (s s' : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hp : IsPure pe p.op) (hp' : IsPure pe p'.op) (hs : IsPure pe s.op) (hs' : IsPure pe s'.op)
    (hTp : ¬ ProdTy (instrTrg (τ := Ty α) p.op)) (hTp' : ¬ ProdTy (instrTrg (τ := Ty α) p'.op))
    (hTs : ¬ ProdTy (instrTrg (τ := Ty α) s.op)) (hTs' : ¬ ProdTy (instrTrg (τ := Ty α) s'.op))
    {body body' : Tm Empty Φ (n + 3)} {D : Ty α}
    (d : Derivation Φ Γ₀ (interleaveCtx p g s) body D)
    (d' : Derivation Φ Γ₀ (interleaveCtx p' g s') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (interleaveDerivation p g a s d) (interleaveDerivation p' g a s' d')) :
    AbortEquiv pe Γ₀ Δ (interleave p g a s body) (interleave p' g a s' body') D := by
  have E : AbortEquiv pe Γ₀ Δ (interleave p g a s body) _ D := .equiv (interleave_normal p g a s hp d)
  have E' : AbortEquiv pe Γ₀ Δ (interleave p' g a s' body') _ D :=
    .equiv (interleave_normal p' g a s' hp' d')
  have valid : ValidAt pe (normalDerivation p g a s d) (normalDerivation p' g a s' d') :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans
        (validAt_of_abortEquiv _ (interleaveDerivation p g a s d) E.symm) h)
      (validAt_of_abortEquiv _ _ E')
  have core := ReplyQueryProofs.request_lists_reflect hps hg a
    (requestFirstList p g s) (requestFirstList p' g s')
    (requestFirst_pure hp hs) (requestFirst_not_prod hTp hTs)
    (requestFirst_pure hp' hs') (requestFirst_not_prod hTp' hTs')
    (d.rename (normalRen p g s)) (d'.rename (normalRen p' g s'))
    (QueryReplayProofs.prodCalls_rename _ hb) (QueryReplayProofs.prodCalls_rename _ hb') valid
  exact E.trans (core.trans E'.symm)

theorem interleave_iff (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) (p p' : Query Φ Δ)
    (s s' : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hp : IsPure pe p.op) (hp' : IsPure pe p'.op) (hs : IsPure pe s.op) (hs' : IsPure pe s'.op)
    (hTp : ¬ ProdTy (instrTrg (τ := Ty α) p.op)) (hTp' : ¬ ProdTy (instrTrg (τ := Ty α) p'.op))
    (hTs : ¬ ProdTy (instrTrg (τ := Ty α) s.op)) (hTs' : ¬ ProdTy (instrTrg (τ := Ty α) s'.op))
    {body body' : Tm Empty Φ (n + 3)} {D : Ty α}
    (d : Derivation Φ Γ₀ (interleaveCtx p g s) body D)
    (d' : Derivation Φ Γ₀ (interleaveCtx p' g s') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (interleave p g a s body) (interleave p' g a s' body') D ↔
      ValidAt pe (interleaveDerivation p g a s d) (interleaveDerivation p' g a s' d') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h,
    interleave_reflect hps hg a p p' s s' hp hp' hs hs' hTp hTp' hTs hTs' d d' hb hb'⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.InterleaveProofs
