module

public import Silmaril.Proofs.SSA.BorrowedCell.Restore
public import Silmaril.SSA.BorrowedCell.Defs
public import Silmaril.SSA.RecordBasis.Thms
public import Silmaril.SSA.RecordSaturation.Thms
public import Silmaril.SSA.WitnessElimination.Table.Thms
public import Silmaril.SSA.WitnessViews.Thms

/-! # Hiding across a finite sequence of reversible writes

Independent proofs about Neel Krishnaswami's SSA-v2 base label equations,
§4.11. Based on the Silmaril contributors' heap rules, argument recovery
and witness elimination. Developed with OpenAI Codex.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/borrowed-cell.md`. -/

@[expose] public noncomputable section

namespace SSA.BorrowedCell.Proofs

open Ref SSA.Std Nom SepAlg RuleCorrespondence HeapTypicality BaseRuleRepair
open WitnessViews (Reads look)
open RecordSaturation (hidden)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B Y : sig.Ty} {l : sig.LTy}

local notation "D" => Der (baseSpecs N) (effects N)
local notation "I" => model N

section

variable {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {U : Assn (model N) (A :: Γ)} {φ : Fx}
local notation "TE" => TypedEquation (baseSpecs N) (effects N)

-- Lift only the reversible heap relation. Retain precisely the same
-- hidden witness that justified the pre-edit state.
def carry (e : Edit N (A :: Γ)) (P : Assn I (A :: Y :: Γ)) : Assn I (A :: Y :: Γ) where
  sat δ := {q | ∃ p, p ∈ P.sat δ ∧ Turn e.put e.undo (δ.1.1, δ.2) p q}
  smul_mem π δ _ h := let ⟨p, m, t⟩ := h; ⟨π • p, P.smul_mem π δ p m, t.smul π⟩

theorem hidden_carry (e : Edit N (A :: Γ)) (P : Assn I (A :: Y :: Γ)) :
    hidden (carry e P) = e.image (hidden P) := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext q
  exact ⟨fun ⟨y, p, m, t⟩ => ⟨p, ⟨y, m⟩, t⟩, fun ⟨p, ⟨y, m⟩, t⟩ => ⟨y, p, m, t⟩⟩

theorem onWitness (e : Edit N (A :: Γ)) (P : Assn I (A :: Y :: Γ)) :
    D (.lab .part (arr P) (edit e.undo).wk (arr (carry e P))) := by
  rw [edit_wk]
  refine edit_type (S := insert e.undo Y) (fun δ => e.readUndo (δ.1.1, δ.2)) ?_
  rintro δ q ⟨p, m, k, a, b, f, i, j, _, v⟩
  exact ⟨(k, a), p, v, ⟨b, f, j, i⟩, m⟩

theorem transfer (h : Encodable U) {P : Assn I (A :: Y :: Γ)} (dom : hidden P = U)
    (d : TE L.wk t.wk u.wk (.arr A P φ)) : TE L t u (.arr A (hidden P) φ) := by
  induction h generalizing P t u φ with
  | done read =>
    rw [← dom] at read
    exact BaseRecordEquality.ex_recoverable (T := .arr A P φ) (BaseStructure.heapSubst N) (ε := Fx.one) trivial read d
  | step e ok _ ih =>
    subst_vars
    let r := edit e.undo
    have b := onWitness e P
    have shifted : TE L.wk (RTm.slet t r).wk (RTm.slet u r).wk (arr (carry e P)) :=
      ⟨.sletLab d.left b, .sletLab d.right b,
        .congSletLab (M := arr P) (.effEqLab d.equation rfl rfl) b.reflLab⟩
    have res := ih (hidden_carry e P) shifted
    rw [hidden_carry] at res
    have a := Der.exLab d.left
    have v := Der.exLab d.right
    have out := edit_type e.readUndo (undo e (hidden P))
    have inp := edit_type e.readPut (put e (hidden P) ok)
    have eq := BaseRecordEquality.cancel_encoding a v (.sletLab .stoup out) inp
      (cancel e (hidden P) ok) res.left res.right res.equation
    exact ⟨a, v, eq.effEqLab rfl rfl⟩

end

/-! ## Reducing to minimal remaining inputs -/

section

open WitnessElimination.Table (core)
open RecordBasis (basis)
variable {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P : Assn (model N) (A :: Y :: Γ)} {φ : Fx}
local notation "TE" => TypedEquation (baseSpecs N) (effects N)

theorem on_core (es : List (Tm sig .pure Γ Y)) (h : Encodable (basis (core P es)))
    (d : TE L.wk t.wk u.wk (.arr A P φ)) : TE L t u (.arr A (hidden P) φ) := by
  let U := basis (core P es)
  let Q := P.and (skip U Y)
  have z : hidden Q = U := by
    apply Assn.ext
    rintro ⟨γ, x⟩
    ext w
    exact ⟨fun ⟨_, _, p⟩ => p, fun p => let ⟨y, g⟩ := p.1.1.1; ⟨y, g, p⟩⟩
  have a : TE L.wk t.wk u.wk (arr P) := ⟨d.left, d.right, d.equation.effEqLab rfl rfl⟩
  have k : SubD (arr P) (arr Q) := .arr (fun _ _ p => p.1) (Fx.le_refl _)
  have r : TE L.wk t.wk u.wk (arr Q) := ⟨a.left.subLab k, a.right.subLab k, a.equation.subEq k⟩
  have b := (transfer h z r).equation
  rw [z] at b
  have j : SubD (arr (hidden P)) (arr (core P es)) := .arr (fun _ _ p => p.1.1) (Fx.le_refl _)
  have m := d.left.exLab
  have n := d.right.exLab
  have eq : D (.eqLab L t u (arr (core P es))) :=
    RecordSaturation.of_framed (M := arr (core P es)) (m.subLab j) (n.subLab j) b
      (fun γ x => RecordBasis.basis_covers (core P es) (γ, x))
  have res := (WitnessElimination.Table.core_iff (T := baseSpecs N) a es).mpr eq
  exact ⟨m, n, res.effEqLab rfl rfl⟩

theorem forget {k : sig.LTy} (T : LTyR I (Y :: Γ) k) :
    (T.set .none).ex = T.ex.set .none := by
  induction T with
  | top | arr => rfl
  | prod U V x y => exact congrArg₂ LTyR.prod x y

theorem ex_of_cores {k : sig.LTy} {r s : RTm I Γ l (.lab k)} {T : LTyR I (Y :: Γ) k}
    (h : CoreEntries T) (d : TE L.wk r.wk s.wk T) : TE L r s T.ex := by
  have a := Der.exLab d.left
  have b := Der.exLab d.right
  rw [forget] at a b
  refine ⟨a, b, ?_⟩
  induction T with
  | top => exact (Der.topEta a .top).transLab (Der.topEta b .top).symmLab
  | prod X Z i j =>
    exact BaseRecordEquality.record_ext a b
      (i h.1 ⟨d.left.fst, d.right.fst, d.equation.congFst⟩ a.fst b.fst)
      (j h.2 ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩ a.snd b.snd)
  | arr A P φ =>
    obtain ⟨es, c⟩ := h
    exact (on_core es c d).equation

theorem restrict {V W : Assn I (A :: Γ)} (h : Encodable V) (sub : W.Entails V) :
    Encodable W := by
  induction h generalizing W with
  | done g => exact .done (fun γ _ _ _ _ _ _ _ i j a b => g γ i j (sub _ a) (sub _ b))
  | step e c _ ih =>
    refine .step e (fun δ p a => c δ p (sub δ a)) (ih ?_)
    rintro δ _ ⟨p, m, t⟩
    exact ⟨p, sub δ m, t⟩

theorem cores {k : sig.LTy} {T : LTyR I (Y :: Γ) k} (h : Entries T.ex) : CoreEntries T := by
  induction T with
  | top => exact trivial
  | prod _ _ i j => exact ⟨i h.1, j h.2⟩
  | arr A P φ => exact ⟨[], restrict (V := hidden P) h (fun _ _ p => p.1.1.1)⟩

-- Writing allocated cells leaves the domain fixed. When this domain
-- misses the ambient support a disjoint copy rules out recovery.
theorem no_ambient {V : Assn I (A :: Γ)} (h : Encodable V)
    {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}
    (p : w ∈ V.sat (γ, x)) (free : Disjoint w.dom (supp γ)) :
    supp (𝔸 := N) x ⊆ supp γ := by
  induction h generalizing w with
  | done f =>
    by_contra bad
    obtain ⟨_, y, ne, q, a, _, _, _, i, j⟩ := WitnessViews.ambiguous_of_disjoint p free bad
    exact ne (f γ j i a p)
  | step e ok _ ih =>
    obtain ⟨q, t⟩ := ok (γ, x) w p
    have dom : w.dom = q.dom := by
      obtain ⟨_, _, _, _, i, j, _⟩ := t
      rw [Heap.join_dom i, Heap.join_dom j, Heap.single_dom, Heap.single_dom]
    exact ih ⟨w, p, t⟩ (dom ▸ free)

end

end SSA.BorrowedCell.Proofs
