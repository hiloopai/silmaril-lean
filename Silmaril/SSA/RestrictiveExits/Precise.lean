module

public import Silmaril.SSA.RestrictiveExits.Realizes
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Precise

/-!
# Threaded S8 without uniformity for standard reads, writes, frees and choices

New lifting theorems for Neel Krishnaswami's pinned calculus. Only one
endpoint is inspected. All typing rules and both equation flags are available.
See `docs/projects/compilers/ssa-restrictive-exits.md`.
-/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
open ConcurrentSyntax (BasicEq Within)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : CRule → Prop} {μ : Mode} {b : Bool}

section Generic

variable {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {u v : LTm S Γ l p} {L : LTyR T.parts Γ l} {M : Refinement T Γ p}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ l} {K : LTyR T.parts Γ l} {r s P},
    Ax K r s P → CValidReg K r P → CValidReg K s P → TEqAt K r s P)

include hE hI hW1 hW2 hL hLP hSg hAx

/-- The machine and axiom hypotheses are those of the pinned inner soundness
theorem at tree equality. Only symbols in the first endpoint need realization. -/
theorem realized_on (ok : Within (Realizes Sg) u) (d : TypedOn Sg 𝓔 Ax R μ L u M) :
    ∃ B, Admits Sg B L (u.emb T) M :=
  Proofs.realized_on hE hI hW1 hW2 hL hLP hSg hAx ok d

theorem lift_realized (eq : BasicEq u v) (ok : Within (Realizes Sg) u)
    (d : Typed Sg 𝓔 Ax L u M) : CEq Sg 𝓔 Ax b (equation L u v M) :=
  lift eq (realized_on hE hI hW1 hW2 hL hLP hSg hAx ok (Proofs.to_full d)).choose_spec

end Generic

open _root_.SSA.Std

variable {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {u v : LTm sig Γ l p}
  {L : LTyR (thr 𝔸).parts Γ l} {M : Refinement (thr 𝔸) Γ p} {P : CAssn (thr 𝔸) Γ}

/-- A local syntax check. No condition on contexts, refinements or intermediate programs. -/
abbrev NoAlloc (t : LTm sig Γ l p) := Within (fun f => f ≠ SEOp.alloc) t

/-- Exact boundary of the unbound-step test, including both scheduler results. -/
theorem heap_realizes (f : SEOp) : Realizes (specs 𝔸) f ↔ f ≠ .alloc :=
  ⟨fun h e => Proofs.alloc_not_realized (e ▸ h), Proofs.heap_steps f⟩

/-- Both modes and arbitrary rule sets, including simultaneous use of roInv and eqEffect. -/
theorem heap_on (ok : NoAlloc u) (d : TypedOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R μ L u M) :
    ∃ B, Admits (specs 𝔸) B L (u.emb (thr 𝔸)) M :=
  Proofs.heap_on ok d

theorem heap_admits (ok : NoAlloc u) (d : Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L u M) :
    ∃ B, Admits (specs 𝔸) B L (u.emb (thr 𝔸)) M :=
  heap_on ok (Proofs.to_full d)

theorem heap_reg_iff {r : Reg sig Γ l} (ok : NoAlloc r) :
    Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L r P ↔ ∃ B, Admits (specs 𝔸) B L (r.emb (thr 𝔸)) P :=
  ⟨heap_admits ok, fun h => type_reg h.choose_spec⟩

/-- One full typing suffices at arbitrary exits. The second term may allocate. -/
theorem lift_heap (eq : BasicEq u v) (ok : NoAlloc u)
    (d : Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L u M) :
    CEq (specs 𝔸) (eff 𝔸) (ax 𝔸) b (equation L u v M) :=
  lift eq (heap_admits ok d).choose_spec

/-- Two-sided S8 as in the notes. It suffices that *either* endpoint avoids allocation. -/
theorem heap_two_sided (eq : BasicEq u v) (hu : Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L u M)
    (hv : Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L v M) (ok : NoAlloc u ∨ NoAlloc v) :
    CEq (specs 𝔸) (eff 𝔸) (ax 𝔸) b (equation L u v M) :=
  ok.elim (fun h => lift_heap eq h hu)
    (fun h => lift eq ((admits_iff eq).mpr (heap_admits h hv).choose_spec))

/-- Rewrite at a region's exact original partial grade and return the equation. -/
theorem rewrite_heap {r s : Reg sig Γ l} {ε : (eff 𝔸).E Γ}
    (eq : BasicEq r s) (ok : NoAlloc r)
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (r.emb (thr 𝔸)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L (r.emb (thr 𝔸)) (s.emb (thr 𝔸)) P) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (s.emb (thr 𝔸)) P ε) := by
  obtain ⟨B, h⟩ := heap_admits ok ⟨ε, d⟩
  exact ⟨lift eq h, same_reg eq h d⟩

theorem rewrite_heap_lab {s t : Lbl sig Γ l k} {N : LTyR (thr 𝔸).parts Γ k}
    (eq : BasicEq s t) (ok : NoAlloc s)
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L (s.emb (thr 𝔸)) N)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqLab b L (s.emb (thr 𝔸)) (t.emb (thr 𝔸)) N) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L (t.emb (thr 𝔸)) N) := by
  obtain ⟨B, h⟩ := heap_admits ok d
  exact ⟨lift eq h, same_lab eq h d⟩

/-- Inline a continuation block immediately after a heap action. No typing of
the body at an inferred postcondition or of the inlined program is required. -/
theorem inline_after {f : SEOp} {a : Tm sig .pure Γ (sig.esrc f)}
    {t : Lbl sig (sig.etrg f :: Γ) l k} {r : Reg sig (sig.etrg f :: Γ) k} {ε : (eff 𝔸).E Γ}
    (ok : NoAlloc (.op f a (.slet t r)))
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L ((LTm.op f a (.slet t r)).emb (thr 𝔸)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L ((LTm.op f a (.slet t r)).emb (thr 𝔸))
      ((LTm.op f a (r.ssubst t)).emb (thr 𝔸)) P) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L ((LTm.op f a (r.ssubst t)).emb (thr 𝔸)) P ε) :=
  rewrite_heap (.op_congr (by decide) _ (.refl _) (.slet_beta (by decide) _ _)) ok d

end Silmaril.SSA.RestrictiveExits
