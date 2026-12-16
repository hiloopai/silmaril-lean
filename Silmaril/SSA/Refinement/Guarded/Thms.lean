module

public import Silmaril.SSA.Refinement.Guarded.Defs
import Silmaril.Proofs.SSA.Refinement.Guarded.Sound

/-!
# Soundness of guarded SC derivations

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {j : CJudg T 𝓔} {e : CEqJ T}

/-- Reuse any admitted source step with guarded premises. -/
theorem Der.step {c : CRuleD16} (h : CStep Sg 𝓔 Ax (Der Sg 𝓔 Ax) c j)
    (ok : Allowed j c) : Der Sg 𝓔 Ax j :=
  .next ok h (fun _ hi => hi)

/-- Forget the side conditions. The repair adds no equations to the original calculus. -/
theorem Der.original (h : Der Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j :=
  Proofs.original h

theorem Equation.original (h : Equation Sg 𝓔 Ax e) : CEq Sg 𝓔 Ax true e :=
  Der.original h

/-- The repair keeps exactly the original typing and inner equation judgements. -/
theorem base_iff (hf : j.flag = false) : Der Sg 𝓔 Ax j ↔ CDer Sg 𝓔 Ax j :=
  ⟨Der.original, .base hf⟩

/-- Import an existing rule-set derivation unchanged. Outer law leaves,
when needed, enter separately with their guard. -/
theorem Der.ofOn {R : Bool → CRuleD16 → Prop}
    (law : ¬ R true .law) (det : ¬ R true .det) (unif : ¬ R true .fixUnif)
    (h : CDerOn Sg 𝓔 Ax R j) : Der Sg 𝓔 Ax j :=
  Proofs.embed law det unif h

variable (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax)

include inputs in
/-- Soundness for arbitrary proof trees. Typings retain their modes and effects. -/
theorem Der.sound (h : Der Sg 𝓔 Ax j) : j.Sem (fun _ => H.outer T) H.eff :=
  Proofs.sound H inputs h

include inputs in
/-- Both forms of equation retain both partial typings and all five observations. -/
theorem Equation.sound (h : Equation Sg 𝓔 Ax e) : e.Holds (H.outer T) := by
  cases e <;> exact Der.sound H inputs h

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {x y : CTm T Γ ξ l .reg}
  {M : LTyR T.parts Γ k} {s t : CTm T Γ ξ l (.lab k)}

include H inputs in
/-- Pointwise five-clause equivalence on the actual region denotations.
Neither safety nor pool comparisons are hypotheses. -/
theorem Equation.region (h : Equation Sg 𝓔 Ax (.reg L x y P)) :
    CValidReg L x P ∧ CValidReg L y P ∧
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      NoFault.EquivS I.Mt T.sem (fun _ => ∅) D (x.den γ) (y.den γ) q.1 :=
  have eq : CEqReg (H.outer T) L x y P := h.sound H inputs
  ⟨eq.left, eq.right, fun γ q hq D hD hp => (eq γ q hq D hD hp).2.2⟩

include H inputs in
/-- Label terms also quantify over the entry and its names. -/
theorem Equation.label (h : Equation Sg 𝓔 Ax (.lab L s t M)) :
    CValidLab L s M ∧ CValidLab L t M ∧
    ∀ γ a, ∀ q ∈ M.at γ a, ∀ D : Finset 𝔸, supp γ ∪ supp a ⊆ D → supp q.1 ⊆ D →
      NoFault.EquivS I.Mt T.sem (fun _ => ∅) D (s.den γ a) (t.den γ a) q.1 :=
  have eq : CEqLab (H.outer T) L s t M := h.sound H inputs
  ⟨eq.left, eq.right, fun γ a q hq D hD hp => (eq γ a q hq D hD hp).2.2⟩

variable {ε ε' : 𝓔.E Γ}

/-- Apply any inherited law with the original typings, without the swap test. -/
theorem Equation.inherited (hl : CLaw 𝓔 Ax (CDer Sg 𝓔 Ax) false L x y P)
    (hx : CDer Sg 𝓔 Ax (.reg .part L x P ε)) (hy : CDer Sg 𝓔 Ax (.reg .part L y P ε')) :
    Equation Sg 𝓔 Ax (.reg L x y P) :=
  Der.inner (e := .reg L x y P) (CDer.law' hl hx hy)

/-- Every premise consulted by a law is a typing. This includes both
local totality checks and the read-only premises. -/
theorem liftLaw {b : Bool} (h : CLaw 𝓔 Ax (CDer Sg 𝓔 Ax) b L x y P) :
    CLaw 𝓔 Ax (Der Sg 𝓔 Ax) b L x y P := by
  cases h <;> (rule_by_tag SSA.Interpreted.Ref.CLaw <;> first | assumption | exact .base rfl ‹_›)

/-- Apply an outer law with the original side conditions and partial typings. -/
theorem Equation.law (hl : CLaw 𝓔 Ax (CDer Sg 𝓔 Ax) true L x y P)
    (ok : ¬ ThreadAxioms.Unguarded x y P)
    (hx : CDer Sg 𝓔 Ax (.reg .part L x P ε)) (hy : CDer Sg 𝓔 Ax (.reg .part L y P ε')) :
    Equation Sg 𝓔 Ax (.reg L x y P) :=
  Der.step (.law (liftLaw hl) (fun _ h => h) (.base rfl hx) (.base rfl hy))
    ⟨rfl, by decide, by decide, fun _ => ok⟩

theorem Equation.swap (v w : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (guard : ThreadAxioms.SwapGuard (ξ := ξ) v w P)
    (hx : CDer Sg 𝓔 Ax (.reg .part L (.acquire v (.acquire w r)) P ε))
    (hy : CDer Sg 𝓔 Ax (.reg .part L (.acquire w (.acquire v r)) P ε')) :
    Equation Sg 𝓔 Ax (.reg L (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P) :=
  Equation.law (.acquireAcquire v w r) ((swap_iff v w r).2 guard) hx hy

/-- Change exit and body simultaneously, with a shared loop invariant. -/
theorem Equation.fix {k' : S.LTy} {N : LTyR T.parts Γ k'}
    {u v : CTm T Γ ξ (.prod k k') (.lab k')}
    (exit : Equation Sg 𝓔 Ax (.lab L s t M)) (body : Equation Sg 𝓔 Ax (.lab (.prod M N) u v N)) :
    Equation Sg 𝓔 Ax (.lab L (.fix s u) (.fix t v) N) :=
  Der.step (.congFix exit body) ⟨rfl, by decide, by decide, fun h => nomatch h⟩

end Ref.Guarded

end SSA.Interpreted
