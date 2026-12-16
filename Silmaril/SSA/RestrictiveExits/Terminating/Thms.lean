module

public import Silmaril.SSA.RestrictiveExits.Terminating.Defs
public import Silmaril.SSA.RestrictiveExits.Uniform.Defs
import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Reduction
import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Extraction
import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Rebuild

/-! # Total S8 for Neel Krishnaswami's standard threaded heap

These are new results about the unmodified rules of *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See
`NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-heap-total.md`.
The equality input is full λ_lab equality, including pure uniformity.
 -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

section Generic
variable {Sg : Specs I} {B : S.Ty} {L : LTyR T.parts Γ l} {M : Refinement T Γ p}
  {u v : LTm S Γ l p}

/-- Full λ_lab equality preserves the inductive transformer, even for
exit families without a common finite support. -/
theorem twp_equal (a : LEqv u v) (γ : I.env Γ) (Q : Family T (I.lab l)) :
    twp Sg B (u.emb T) γ Q = twp Sg B (v.emb T) γ Q :=
  Arguments.twp_equal a γ Q

theorem admitted_iff (a : LEqv u v) : Admitted Sg B L u M ↔ Admitted Sg B L v M :=
  ⟨Arguments.transfer a, Arguments.transfer a.symm⟩

theorem Admitted.partial (d : Admitted Sg B L u M) : Admits Sg B L (u.emb T) M :=
  Arguments.forget d

end Generic

open _root_.SSA.Std

variable {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy} {B : sig.Ty} {b : Bool}
  {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {M : Refinement (thr 𝔸) Γ p} {u v : LTm sig Γ l p}
  {s t : Lbl sig Γ l k} {r r' : Reg sig Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}

/-- Each admitted feedback input has a finite bound on visits to
this body. No bound uniform in the entry, resource or environment is needed. -/
theorem heap_stages (body : Lbl sig Γ (.prod k m) m) (γ : (model 𝔸).env Γ)
    (x : (model 𝔸).lab m) (w : Owned (thr 𝔸)) :
    w ∈ twp (specs 𝔸) B ((LTm.fix .stoup body).emb (thr 𝔸)) γ (K.at γ) x ↔
      ∃ i, w ∈ stage (specs 𝔸) B body γ K i x := by
  rw [Arguments.stages]
  rfl

/-- The standard specifications compute a domain containing every total
typing. Typing can use arbitrary intermediate threaded terms and all rules. -/
theorem heap_admission (d : TypedOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => True) .tot L u M) :
    ∃ B, Admitted (specs 𝔸) B L u M :=
  Arguments.heap_admission d

/-- Exact domain of total region typing when effect promises are forgotten. -/
theorem heap_reg_iff :
    (∃ ε, CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (r.emb (thr 𝔸)) P ε)) ↔
      ∃ B, Admitted (specs 𝔸) B L r P :=
  ⟨fun ⟨ε, d⟩ => heap_admission (u := r) ⟨ε, d.toOn⟩,
    fun ⟨_, d⟩ => ⟨_, Arguments.total_reg d⟩⟩

/-- Admission gives a total label typing with the requested assertion
at each entry. An effect promise requires independent evidence. -/
theorem total_lab (d : Admitted (specs 𝔸) B L s K) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .tot L (s.emb (thr 𝔸)) (K.set .none)) :=
  Arguments.total_lab d

/-- One inductively admitted endpoint suffices for either equation flag. -/
theorem heap_lift (a : LEqv u v) (d : Admitted (specs 𝔸) B L u M) :
    CEq (specs 𝔸) (eff 𝔸) (ax 𝔸) b (equation L u v M) :=
  Arguments.derive a d

/-- Region S8 with one total typing, hence also with two total typings
at independently chosen grades. -/
theorem heap_reg (a : LEqv r r') (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (r.emb (thr 𝔸)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L (r.emb (thr 𝔸)) (r'.emb (thr 𝔸)) P) :=
  heap_lift a (heap_reg_iff.mp ⟨ε, d⟩).choose_spec

/-- Label S8 at the original entry refinement. -/
theorem heap_lab (a : LEqv s t) (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .tot L (s.emb (thr 𝔸)) K)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqLab b L (s.emb (thr 𝔸)) (t.emb (thr 𝔸)) K) :=
  heap_lift a (heap_admission (u := s) d.toOn).choose_spec

/-- Preserve the original total mode and region effect using inner equality. -/
theorem same_reg (a : LEqv r r') (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (r.emb (thr 𝔸)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (r'.emb (thr 𝔸)) P ε) := by
  obtain ⟨_, h⟩ := heap_reg_iff.mp ⟨ε, d⟩
  exact .eqEffectReg .tot (Arguments.total_reg ((admitted_iff a).mp h)) (.symmReg (heap_lift a h)) (.forgetReg d)

/-- Preserve the original total mode and every entry promise. -/
theorem same_lab (a : LEqv s t) (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .tot L (s.emb (thr 𝔸)) K)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .tot L (t.emb (thr 𝔸)) K) := by
  obtain ⟨_, h⟩ := heap_admission (u := s) d.toOn
  exact .eqEffectLab .tot (total_lab ((admitted_iff a).mp h)) (LTyR.set_set ..)
    (.symmLab (heap_lift a h)) (.forgetLab d)

/-- A total real hole may be rewritten in a typed threaded context.
The surrounding context need not be total. -/
theorem heap_context {J : CCtxJ (thr 𝔸) Γ l} {R : CRule → Prop}
    (ctx : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R L P J)
    (a : LEqv r r') (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (r.emb (thr 𝔸)) P ε)) :
    CEq (specs 𝔸) (eff 𝔸) (ax 𝔸) b (J.eq (r.emb (thr 𝔸)) (r'.emb (thr 𝔸))) :=
  CCtxDer.cong_cDer (CLaw.substClosed ax_substClosed) (heap_reg a d) ctx

end Silmaril.SSA.RestrictiveExits.Terminating
