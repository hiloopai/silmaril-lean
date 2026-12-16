module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Plug

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)
open Existing.Proofs (sound)

variable {P : Assn (model N) Γ} {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
  {γ : (model N).env Γ} {w q : Heap N} {B : Finset N} {b : (model N).ty (sig.etrg f)}
  {r t : R N (sig.etrg f :: Γ) A} {d n e m : ℕ}

-- Postcondition of one action including freshness for the parameters.
@[expose] noncomputable def next (P : Assn (model N) Γ) (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) :
    Assn (model N) (sig.etrg f :: Γ) where
  sat δ := {q | ∃ w ∈ P.sat δ.1, ∃ B, Disjoint B (supp δ.1) ∧
    (model N).M.Exits ((model N).act f ((model N).val v δ.1)) w B δ.2 q}
  smul_mem π δ _ h := by
    obtain ⟨w, hw, B, hd, he⟩ := h
    refine ⟨π • w, P.smul_mem π _ _ hw, B.map π.toEmbedding, ?_, ?_⟩
    · change Disjoint _ (supp (π • δ.1))
      rw [supp_smul]
      exact (Finset.disjoint_map _).mpr hd
    · have h' := Machine.Exits.smul (Machine.withGhost_equivariant equivariant) he π
      rw [(model N).smul_act, ← (model N).val_smul] at h'
      exact h'

private def update : (f : SEOp) → (model N).ty (sig.esrc f) →
    (model N).ty (sig.etrg f) → Heap N → Heap N
  | .read, _, _, w | .ch, _, _, w => w
  | .write, p, _, w => w.set p.1 p.2
  | .alloc, a, b, w => w.set b a
  | .free, x, _, w => w.erase x

theorem alloc_inv {v : V Γ} {x : N} (hd : Disjoint B (supp γ))
    (he : (model N).M.Exits ((model N).act .alloc ((model N).val v γ)) w B x q) :
    x ∉ supp γ ∧ x ∉ supp w ∧ q = w.set x ((model N).val v γ) := by
  obtain ⟨_, hs, hm, hb, _, hw⟩ := Machine.exits_op_iff.mp he
  obtain ⟨rfl, hx, _, hq⟩ := SSA.Std.alloc_mem hs hm hb (hd.mono_right (supp_val v γ)) hw
  exact ⟨Finset.disjoint_singleton_left.mp hd, hx, hq⟩

private theorem result (hf : f ≠ .ch) (hd : Disjoint B (supp γ))
    (he : (model N).M.Exits ((model N).act f ((model N).val v γ)) w B b q) :
    q = update f ((model N).val v γ) b w := by
  obtain ⟨O, hs, hm, hb, _⟩ := Machine.exits_op_iff.mp he
  have hn : (mach N).step ⟨f, (model N).val v γ⟩ w ≠ none := by
    change (mach N).step ⟨f, (model N).val v γ⟩ w = some O at hs
    rw [hs]
    exact Option.some_ne_none _
  cases f with
  | ch => exact (hf rfl).elim
  | alloc => exact (alloc_inv hd he).2.2
  | read => exact (SSA.Std.read_mem (SSA.Std.read_ne_none hn).choose_spec hs hm hb).2.2
  | write => exact (SSA.Std.write_mem (SSA.Std.write_ne_none hn) hs hm hb).2
  | free => exact (SSA.Std.free_mem (SSA.Std.free_ne_none hn) hs hm hb).2

theorem exact_next (hf : f ≠ .ch) (hp : Exact P) : Exact (next P f v) := by
  rintro ⟨γ, b⟩ q ⟨w, hw, B, hb, he⟩ q' ⟨w', hw', C, hc, he'⟩
  obtain rfl := hp γ hw hw'
  exact (result hf hb he).trans (result hf hc he').symm

theorem safe_next (h : Safe P (.op f v r)) : Safe (next P f v) r := by
  rintro ⟨γ, b⟩ _ ⟨w, hw, B, hb, he⟩
  exact Machine.not_faults_cont (funSupports_cont r γ id (fun _ _ => rfl)) (h γ w hw) he hb

theorem safe_head (h : Safe P (.op f v r)) (hw : w ∈ P.sat γ) :
    ¬ (model N).M.Faults ((model N).act f ((model N).val v γ)) w :=
  Machine.not_faults_of_bind (Machine.withGhost_equivariant equivariant)
    (funSupports_cont r γ id (fun _ _ => rfl)) (h γ w hw)

end SSA.TypedCompleteness.Reserve.Proofs
