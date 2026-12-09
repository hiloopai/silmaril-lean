module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Basic
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Examples
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Iso
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Shape
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Final
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.EnvRight
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Cut
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Lin
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Par
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.BufCount
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.BufLast
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Blocks
public import Silmaril.Semantics.Pomset.Split.Thms
import Mathlib.Tactic.FinCases
public import Silmaril.Semantics.Pomset.Thms

/-!
# SPARC TSO: laws of pomset footprints

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4, Def. 3.4.

* Only nonempty pomsets have footsteps (`FP.nonempty`). In particular
  `⟦∅⟧_Λ = ∅`, so the trivial splits `P = P;∅` and `P = P ∥ ∅` add nothing.
* Every footstep consists of finite states (`FP.finite`), i.e. lies in `Σ × Σ`.
* For a one-event pomset `{λ}`, `Act` is the only rule that applies
  (`FP.single_iff`). This gives the paper's equation
  `⟦{λ}⟧_{Λ₁;{λ};Λ₂} = ⟦Λ₁⟧* ◁ ⟦λ⟧ ◁ ⟦Λ₂⟧*` (`pomsetFp_single`).
* `⟦P⟧_Λ` and `Γ(P)` are invariant under isomorphism (`FP.iso_iff`,
  `pomsetFp_iso`, `Gamma.iso_iff`), with `Λ` transported along the isomorphism.
  In particular `⟦(P₁;P₂);P₃⟧_Λ = ⟦P₁;(P₂;P₃)⟧_Λ` and
  `⟦(P₁∥P₂)∥P₃⟧_Λ = ⟦P₁∥(P₂∥P₃)⟧_Λ` (`pomsetFp_seq_assoc`, `pomsetFp_par_assoc`).
* Prop. 3.5: a pomset with a footstep is series-parallel (`SP.of_pomsetFp_nonempty`),
  and finite (`FP.finite_events`).
* Cor. 3.16: `τ(x)` is the last global write to `x` in `Λ` (`FP.final_glob`), for
  every `Λ`. Hence the `τ₁ ⇑ τ₂` premise of `Par` is derivable (`FP.par_of_zeta`).
* Every event of `P` occurs in `Λ` (`FP.mem`).
* Prop. 3.6 for one component: `⟦P⟧_{E₀;Λ;E₁} = ⟦E₀⟧* ◁ ⟦P⟧_Λ ◁ ⟦E₁⟧*`
  (`pomsetFp_env_left`, `pomsetFp_env_right`, `pomsetFp_env`).
* Footprints of sub-pomsets inside an ambient pomset: `FPR P S Λ s ↔ FP (P↾S) Λ' s`
  for `Λ = Λ'.map (Slot.lift S)` (`FPR.iff_fp`).
* Prop. 3.6: a proper cut gives `⟦P⟧_{Λ₁;Λ₂} = ⟦P↾D⟧_{Λ₁} ◁ ⟦P↾¬D⟧_{Λ₂}`
  (`pomsetFp_cut`), and for nonempty `P₁`, `P₂`
  `⟦P₁·P₂⟧_{E₀;Λ₁;E₁;Λ₂;E₂} = ⟦E₀⟧* ◁ ⟦P₁⟧_{Λ₁} ◁ ⟦E₁⟧* ◁ ⟦P₂⟧_{Λ₂} ◁ ⟦E₂⟧*`
  (`pomsetFp_concat_env`).
* Cor. 3.7: for a chain `e₁ < ⋯ < eₙ` (`n ≥ 1`),
  `⟦·⟧_{E₀;{e₁};E₁;⋯;{eₙ};Eₙ} = ⟦E₀⟧* ◁ ⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*`
  (`FPR.lin` inside an ambient pomset, `pomsetFp_lin` for a whole linear pomset).
* Prop. 3.8: a proper parallel split gives `⟦P⟧_Λ = ⟦P↾D⟧_{Λ₁} ∥ ⟦P↾¬D⟧_{Λ₂}`
  with the `Par` projections (`pomsetFp_par`), and for nonempty components
  `⟦P₁ ∥ P₂⟧_Λ = ⟦P₁⟧_{Λ₁} ∥ ⟦P₂⟧_{Λ₂}` (`pomsetFp_par_par`).
* `n`-ary forms: Prop. 3.6 for ordered blocks (`FPR.seq_blocks`, `pomsetFp_blocks`)
  and Prop. 3.8 for unrelated blocks (`FPR.par_blocks`, `pomsetFp_parBlocks`).
* Buffer counts: `x̄ ∈ dom τ` iff `P` writes or buffer-writes `x` (`FP.buf_dom`,
  Prop. 3.15(3)); `x̄ ∈ dom τ → x̄ ∈ dom σ` (`FP.buf_sub`); and Prop. 3.11,
  `σ[x̄] + b_x = τ[x̄] + g_x` (`FP.buf_count`), each also for sub-pomsets (`FPR.*`).
* Regressions: a buffered write and its flush, by `Seq`, and `δ ∥ δ`, by `Par`.

Proofs are in `Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint`.
-/

public section

namespace Silmaril.Semantics.SparcTso

open Pomset BState Footstep

universe u u' v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem FP.nonempty {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : Nonempty P.E :=
  Proofs.Semantics.SparcTso.PomsetFootprint.nonempty h

theorem FP.finite {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : s.Finite :=
  Proofs.Semantics.SparcTso.PomsetFootprint.finite h

theorem FP.single_iff {P : Pomset.{u} (Act Loc Val)} (e : P.E) (he : ∀ e', e' = e)
    (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FP P Λ s ↔ ∃ L₁ L₂ : List (Loc × Val), Λ = L₁.map .inr ++ .inl e :: L₂.map .inr ∧
      s ∈ seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.single_iff e he Λ s

/-- The `Act` rule as an equation: `⟦{λ}⟧_{Λ₁;{λ};Λ₂} = ⟦Λ₁⟧* ◁ ⟦λ⟧ ◁ ⟦Λ₂⟧*`. -/
theorem pomsetFp_single {P : Pomset.{u} (Act Loc Val)} (e : P.E) (he : ∀ e', e' = e)
    (L₁ L₂ : List (Loc × Val)) :
    pomsetFp P (L₁.map .inr ++ .inl e :: L₂.map .inr) =
      seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.single_eq e he L₁ L₂

omit [DecidableEq Loc] in
theorem Slot.label_map {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (x : Slot P) : (Slot.map e x).label = x.label :=
  Proofs.Semantics.SparcTso.PomsetFootprint.slot_label_map e x

omit [DecidableEq Loc] in
/-- `Γ` is invariant under isomorphism. -/
theorem Gamma.iso_iff {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (Λ : List (Slot P)) : Gamma Q (Λ.map (Slot.map e)) ↔ Gamma P Λ :=
  Proofs.Semantics.SparcTso.PomsetFootprint.gamma_iso_iff e Λ

/-- Footsteps are invariant under isomorphism ("`⟦P⟧_Λ` is well-defined with
regards to our identification of pomsets up-to-isomorphism"). -/
theorem FP.iso_iff {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FP Q (Λ.map (Slot.map e)) s ↔ FP P Λ s :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_iso_iff e Λ s

theorem pomsetFp_iso {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (Λ : List (Slot P)) : pomsetFp Q (Λ.map (Slot.map e)) = pomsetFp P Λ :=
  Set.ext fun s => FP.iso_iff e Λ s

/-- `⟦(P₁;P₂);P₃⟧_Λ = ⟦P₁;(P₂;P₃)⟧_Λ`. -/
theorem pomsetFp_seq_assoc (P₁ P₂ P₃ : Pomset.{u} (Act Loc Val))
    (Λ : List (Slot (Pomset.seq (Pomset.seq P₁ P₂) P₃))) :
    pomsetFp (Pomset.seq P₁ (Pomset.seq P₂ P₃)) (Λ.map (Slot.map (seqAssoc P₁ P₂ P₃))) =
      pomsetFp (Pomset.seq (Pomset.seq P₁ P₂) P₃) Λ :=
  pomsetFp_iso _ Λ

/-- `⟦(P₁∥P₂)∥P₃⟧_Λ = ⟦P₁∥(P₂∥P₃)⟧_Λ`. -/
theorem pomsetFp_par_assoc (P₁ P₂ P₃ : Pomset.{u} (Act Loc Val))
    (Λ : List (Slot (Pomset.par (Pomset.par P₁ P₂) P₃))) :
    pomsetFp (Pomset.par P₁ (Pomset.par P₂ P₃)) (Λ.map (Slot.map (parAssoc P₁ P₂ P₃))) =
      pomsetFp (Pomset.par (Pomset.par P₁ P₂) P₃) Λ :=
  pomsetFp_iso _ Λ

/-- A pomset with a footstep is finite. -/
theorem FP.finite_events {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FP P Λ s) : Finite P.E :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_finite_events h

theorem FP.sp {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : SP P :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_sp h

/-- Prop. 3.5: if `⟦P⟧_Λ ≠ ∅`, then `P` is SP. -/
theorem SP.of_pomsetFp_nonempty {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    (h : (pomsetFp P Λ).Nonempty) : SP P :=
  h.elim fun _ hs => FP.sp hs

theorem lastWrite_append (L₁ L₂ : List (Loc × Val)) (x : Loc) :
    lastWrite (L₁ ++ L₂) x = (lastWrite L₂ x).or (lastWrite L₁ x) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.lastWrite_append L₁ L₂ x

omit [DecidableEq Loc] in
theorem globalWrites_append {P : Pomset.{u} (Act Loc Val)} (Λ₁ Λ₂ : List (Slot P)) :
    globalWrites (Λ₁ ++ Λ₂) = globalWrites Λ₁ ++ globalWrites Λ₂ :=
  Proofs.Semantics.SparcTso.PomsetFootprint.globalWrites_append Λ₁ Λ₂

omit [DecidableEq Loc] in
/-- `Par` keeps every global write: `Λᵢ↾A_w = Λ↾A_w`. -/
theorem globalWrites_parProj {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (Λ : List (Slot P)) : globalWrites (Λ.filterMap (Slot.parProj D)) = globalWrites Λ :=
  Proofs.Semantics.SparcTso.PomsetFootprint.globalWrites_parProj D Λ

/-- Cor. 3.16: for `(σ, τ) ∈ ⟦P⟧_Λ`, `τ(x)` is the last global write to `x` in `Λ`,
i.e. `τ↾Loc = β(Λ↾A_w)`. No hypothesis `Λ ∈ Γ(P)` is needed. -/
theorem FP.final_glob {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) : s.2 (.glob x) = lastWrite (globalWrites Λ) x :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_final h x

/-- Footsteps under environments with the same global writes and empty final
buffers have consistent final states. -/
theorem FP.compat_final {P Q : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    {M : List (Slot Q)} {s t : Footstep Loc Val} (hs : FP P Λ s) (ht : FP Q M t)
    (hW : globalWrites Λ = globalWrites M) (zs : Zeta s.2) (zt : Zeta t.2) :
    Compat s.2 t.2 :=
  Proofs.Semantics.SparcTso.PomsetFootprint.compat_final hs ht hW zs zt

/-- The `Par` rule without its `τ₁ ⇑ τ₂` premise, which is derivable. -/
theorem FP.par_of_zeta (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop)
    (hD : ∀ a b, D a → ¬ D b → ¬ P.lt a b ∧ ¬ P.lt b a) (Λ : List (Slot P))
    (s₁ s₂ : Footstep Loc Val) (h₁ : FP (P.induced D) (Λ.filterMap (Slot.parProj D)) s₁)
    (h₂ : FP (P.induced fun e => ¬ D e) (Λ.filterMap (Slot.parProj _)) s₂)
    (z₁ : Zeta s₁.1) (z₁' : Zeta s₁.2) (z₂ : Zeta s₂.1) (z₂' : Zeta s₂.2)
    (c : Compat s₁.1 s₂.1) : FP P Λ (union s₁.1 s₂.1, union s₁.2 s₂.2) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_par_of_zeta P D hD Λ s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c

/-- Every event of `P` occurs in `Λ`. -/
theorem FP.mem {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (e : P.E) : .inl e ∈ Λ :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_mem h e

/-- Prop. 3.6, leading foreign writes: `⟦P⟧_{E;Λ} = ⟦E⟧* ◁ ⟦P⟧_Λ`. -/
theorem pomsetFp_env_left (P : Pomset.{u} (Act Loc Val)) (E : List (Loc × Val))
    (Λ : List (Slot P)) :
    pomsetFp P (E.map Sum.inr ++ Λ) = seqFp (envFp E) (pomsetFp P Λ) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.env_left P E Λ

/-- Prop. 3.6, trailing foreign writes: `⟦P⟧_{Λ;E} = ⟦P⟧_Λ ◁ ⟦E⟧*`. -/
theorem pomsetFp_env_right (P : Pomset.{u} (Act Loc Val)) (E : List (Loc × Val))
    (Λ : List (Slot P)) :
    pomsetFp P (Λ ++ E.map Sum.inr) = seqFp (pomsetFp P Λ) (envFp E) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.env_right P E Λ

/-- Prop. 3.6 with `n = 1`: `⟦P⟧_{E₀;Λ;E₁} = ⟦E₀⟧* ◁ ⟦P⟧_Λ ◁ ⟦E₁⟧*`. -/
theorem pomsetFp_env (P : Pomset.{u} (Act Loc Val)) (E₀ E₁ : List (Loc × Val))
    (Λ : List (Slot P)) :
    pomsetFp P (E₀.map Sum.inr ++ Λ ++ E₁.map Sum.inr) =
      seqFp (seqFp (envFp E₀) (pomsetFp P Λ)) (envFp E₁) := by
  rw [pomsetFp_env_right, pomsetFp_env_left]

/-- `⟦∅⟧_Λ = ∅`. With `δ ≅ δ;∅`, this refutes Prop. 3.6 when some `Pᵢ` is empty:
`⟦δ⟧_{[δ]} ∋ ([ ],[ ])`, but the right-hand side `⟦δ⟧_{[δ]} ◁ ⟦∅⟧_{[]}` is empty. -/
theorem pomsetFp_empty (Λ : List (Slot (Pomset.empty.{u} (L := Act Loc Val)))) :
    pomsetFp Pomset.empty Λ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => (FP.nonempty h).elim fun e => e.elim

/-- `([ ],[ ]) ∈ ⟦δ⟧_{[δ]}`. -/
theorem unit_mem_skip : ((BState.empty, BState.empty) : Footstep Loc Val) ∈
    pomsetFp (Pomset.single.{u} (Act.skip : Act Loc Val)) [.inl PUnit.unit] := by
  have := pomsetFp_single (P := Pomset.single.{u} (Act.skip : Act Loc Val)) PUnit.unit
    (fun _ => rfl) [] []
  simp only [List.map_nil, List.nil_append] at this
  rw [this]
  change _ ∈ seqFp (seqFp unitFp unitFp) unitFp
  rw [seqFp_unitFp, unitFp_seqFp]
  rfl

/-- `FPR` is Def. 3.4 for the sub-pomset `P↾S`, with environments in `Slot P`. -/
theorem FPR.iff_fp {P : Pomset.{u} (Act Loc Val)} (S : P.E → Prop)
    (Λ : List (Slot (P.induced S))) (s : Footstep Loc Val) :
    FP (P.induced S) Λ s ↔ FPR P S (Λ.map (Slot.lift S)) s :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_iff_fpr S Λ s

theorem FP.iff_fpr_top {P : Pomset.{u} (Act Loc Val)} (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FP P Λ s ↔ FPR P (fun _ => True) Λ s :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_iff_fpr_top Λ s

/-- The cut lemma: for a proper cut `T` of `P↾S` and `Λ = Λ₁;Λ₂` with the `T`-events
in `Λ₁` and the others in `Λ₂`, every footstep of `P↾S` splits along `T`. -/
theorem FPR.cut {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) (T : P.E → Prop) (hTS : ∀ a, T a → S a)
    (hcut : ∀ a b, T a → S b → ¬ T b → P.lt a b) (hT : ∃ a, T a)
    (hT' : ∃ b, S b ∧ ¬ T b) (Λ₁ Λ₂ : List (Slot P)) (hΛ : Λ = Λ₁ ++ Λ₂)
    (hΛ₁ : ∀ a, .inl a ∈ Λ₁ → T a) (hΛ₂ : ∀ a, .inl a ∈ Λ₂ → ¬ T a) :
    ∃ t₁ t₂, FPR P T Λ₁ t₁ ∧ FPR P (fun a => S a ∧ ¬ T a) Λ₂ t₂ ∧ SeqOk t₁ t₂ ∧
      s = t₁.seq t₂ :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fpr_cut h T hTS hcut hT hT' Λ₁ Λ₂ hΛ hΛ₁ hΛ₂

/-- Prop. 3.6 along a proper cut `D`: `⟦P⟧_{Λ₁;Λ₂} = ⟦P↾D⟧_{Λ₁} ◁ ⟦P↾¬D⟧_{Λ₂}`. -/
theorem pomsetFp_cut (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop) (hD : IsCut P D)
    (hp : Proper P D) (Λ₁ : List (Slot (P.induced D)))
    (Λ₂ : List (Slot (P.induced fun e => ¬ D e))) :
    pomsetFp P (Λ₁.map (Slot.lift D) ++ Λ₂.map (Slot.lift _)) =
      seqFp (pomsetFp (P.induced D) Λ₁) (pomsetFp (P.induced fun e => ¬ D e) Λ₂) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.cut_eq P D hD hp Λ₁ Λ₂

/-- Prop. 3.6 for `P₁ · P₂` with nonempty operands: `⟦P₁·P₂⟧_{Λ₁;Λ₂} = ⟦P₁⟧_{Λ₁} ◁ ⟦P₂⟧_{Λ₂}`. -/
theorem pomsetFp_concat (P₁ P₂ : Pomset.{u} (Act Loc Val)) [Nonempty P₁.E] [Nonempty P₂.E]
    (Λ₁ : List (Slot P₁)) (Λ₂ : List (Slot P₂)) :
    pomsetFp (Pomset.concat P₁ P₂)
        (Λ₁.map (Slot.inLeft (Q := P₂)) ++ Λ₂.map (Slot.inRight (Q := P₁))) =
      seqFp (pomsetFp P₁ Λ₁) (pomsetFp P₂ Λ₂) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.concat_eq P₁ P₂ Λ₁ Λ₂

/-- Prop. 3.6 with `n = 2`:
`⟦P₁·P₂⟧_{E₀;Λ₁;E₁;Λ₂;E₂} = ⟦E₀⟧* ◁ ⟦P₁⟧_{Λ₁} ◁ ⟦E₁⟧* ◁ ⟦P₂⟧_{Λ₂} ◁ ⟦E₂⟧*`. -/
theorem pomsetFp_concat_env (P₁ P₂ : Pomset.{u} (Act Loc Val)) [Nonempty P₁.E]
    [Nonempty P₂.E] (E₀ E₁ E₂ : List (Loc × Val)) (Λ₁ : List (Slot P₁)) (Λ₂ : List (Slot P₂)) :
    pomsetFp (Pomset.concat P₁ P₂) (E₀.map Sum.inr ++ Λ₁.map (Slot.inLeft (Q := P₂)) ++
        E₁.map Sum.inr ++ Λ₂.map (Slot.inRight (Q := P₁)) ++ E₂.map Sum.inr) =
      seqFp (seqFp (seqFp (seqFp (envFp E₀) (pomsetFp P₁ Λ₁)) (envFp E₁)) (pomsetFp P₂ Λ₂))
        (envFp E₂) := by
  have hl : E₀.map Sum.inr ++ Λ₁.map (Slot.inLeft (Q := P₂)) ++ E₁.map Sum.inr ++
      Λ₂.map (Slot.inRight (Q := P₁)) ++ E₂.map Sum.inr =
      E₀.map Sum.inr ++ ((Λ₁ ++ E₁.map Sum.inr).map (Slot.inLeft (Q := P₂)) ++
        Λ₂.map (Slot.inRight (Q := P₁))) ++ E₂.map Sum.inr := by
    simp only [List.map_append, List.map_map, List.append_assoc]
    rfl
  rw [hl, pomsetFp_env, pomsetFp_concat, pomsetFp_env_right]
  simp only [seqFp_assoc]

/-- Cor. 3.7 for a chain of events making up `P↾S`. -/
theorem FPR.lin {P : Pomset.{u} (Act Loc Val)} (es : List (P.E × List (Loc × Val)))
    (S : P.E → Prop) (hne : es ≠ []) (hchain : (es.map Prod.fst).Pairwise P.lt)
    (hS : ∀ a, S a ↔ a ∈ es.map Prod.fst) (E₀ : List (Loc × Val)) (s : Footstep Loc Val) :
    FPR P S (E₀.map .inr ++ linEnv es) s ↔
      s ∈ seqFp (envFp E₀) (linFp (es.map fun p => (P.label p.1, p.2))) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fpr_lin es S hne hchain hS E₀ s

/-- Cor. 3.7: if the events of `P` form the chain `e₁ < ⋯ < eₙ` (`n ≥ 1`), then
`⟦P⟧_{E₀;{e₁};E₁;⋯;{eₙ};Eₙ} = ⟦E₀⟧* ◁ ⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*`. -/
theorem pomsetFp_lin {P : Pomset.{u} (Act Loc Val)} (es : List (P.E × List (Loc × Val)))
    (hne : es ≠ []) (hchain : (es.map Prod.fst).Pairwise P.lt)
    (hall : ∀ a, a ∈ es.map Prod.fst) (E₀ : List (Loc × Val)) :
    pomsetFp P (E₀.map .inr ++ linEnv es) =
      seqFp (envFp E₀) (linFp (es.map fun p => (P.label p.1, p.2))) := by
  ext s
  change FP P _ s ↔ _
  rw [FP.iff_fpr_top]
  exact FPR.lin es _ hne hchain (fun a => ⟨fun _ => hall a, fun _ => trivial⟩) E₀ s

/-- The decomposition lemma behind Prop. 3.8, inside an ambient pomset. -/
theorem FPR.par_split {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) (T : P.E → Prop) (hTS : ∀ a, T a → S a)
    (hsplit : ∀ a b, T a → S b → ¬ T b → ¬ P.lt a b ∧ ¬ P.lt b a) (hT : ∃ a, T a)
    (hT' : ∃ b, S b ∧ ¬ T b) :
    ∃ t₁ t₂ : Footstep Loc Val, FPR P T (Λ.filterMap (Slot.relProj T)) t₁ ∧
      FPR P (fun a => S a ∧ ¬ T a) (Λ.filterMap (Slot.relProj fun a => S a ∧ ¬ T a)) t₂ ∧
      Zeta t₁.1 ∧ Zeta t₁.2 ∧ Zeta t₂.1 ∧ Zeta t₂.2 ∧ Compat t₁.1 t₂.1 ∧
      Compat t₁.2 t₂.2 ∧ s = (union t₁.1 t₂.1, union t₁.2 t₂.2) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fpr_par_split h T hTS hsplit hT hT'

/-- Prop. 3.8 along a proper parallel split `D`. -/
theorem pomsetFp_par (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop) (hD : IsParSplit P D)
    (hp : Proper P D) (Λ : List (Slot P)) :
    pomsetFp P Λ = parFp (pomsetFp (P.induced D) (Λ.filterMap (Slot.parProj D)))
      (pomsetFp (P.induced fun e => ¬ D e) (Λ.filterMap (Slot.parProj fun e => ¬ D e))) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.par_eq P D hD hp Λ

/-- Prop. 3.8 for `P₁ ∥ P₂` with nonempty components:
`⟦P₁ ∥ P₂⟧_Λ = ⟦P₁⟧_{Λ₁} ∥ ⟦P₂⟧_{Λ₂}`, where `Λᵢ` keeps `Pᵢ`'s events, turns the other
component's global writes into foreign writes and deletes its other actions. -/
theorem pomsetFp_par_par (P₁ P₂ : Pomset.{u} (Act Loc Val)) [Nonempty P₁.E] [Nonempty P₂.E]
    (Λ : List (Slot (Pomset.par P₁ P₂))) :
    pomsetFp (Pomset.par P₁ P₂) Λ = parFp (pomsetFp P₁ (Λ.filterMap Slot.parLeftProj))
      (pomsetFp P₂ (Λ.filterMap Slot.parRightProj)) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.par_eq_par P₁ P₂ Λ

/-- Prop. 3.15(3), domain part: `x̄ ∈ dom τ` iff `P` has a global write to `x` or a
buffer write to `x̄`. -/
theorem FP.buf_dom {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) :
    (s.2 (.buf x)).isSome ↔ ∃ a v, P.label a = .write x v ∨ P.label a = .bufWrite x v :=
  (Proofs.Semantics.SparcTso.PomsetFootprint.fp_buf_facts h x).1

/-- Buffer entries of the effect are required: `x̄ ∈ dom τ → x̄ ∈ dom σ`. -/
theorem FP.buf_sub {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) : (s.2 (.buf x)).isSome → (s.1 (.buf x)).isSome :=
  (Proofs.Semantics.SparcTso.PomsetFootprint.fp_buf_facts h x).2.1

/-- Prop. 3.11 without truncated subtraction: if `σ(x̄) = v_m` and `τ(x̄) = v'_n`, then
`m + b_x = n + g_x`, i.e. `τ[x̄] = σ[x̄] + b_x − g_x`. -/
theorem FP.buf_count {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) {e e' : BEntry Val} (hσ : s.1 (.buf x) = some e)
    (hτ : s.2 (.buf x) = some e') :
    e.count + bufWriteCount P x = e'.count + writeCount P x :=
  (Proofs.Semantics.SparcTso.PomsetFootprint.fp_buf_facts h x).2.2 e e' hσ hτ

theorem FPR.buf_dom {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) (x : Loc) :
    (s.2 (.buf x)).isSome ↔ ∃ a v, S a ∧ (P.label a = .write x v ∨ P.label a = .bufWrite x v) := by
  obtain ⟨Λ', -, f⟩ := Proofs.Semantics.SparcTso.PomsetFootprint.fpr_to_fp h
  rw [f.buf_dom x]
  exact ⟨fun ⟨a, v, hv⟩ => ⟨a.1, v, a.2, hv⟩, fun ⟨a, v, ha, hv⟩ => ⟨⟨a, ha⟩, v, hv⟩⟩

theorem FPR.buf_sub {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) (x : Loc) :
    (s.2 (.buf x)).isSome → (s.1 (.buf x)).isSome := by
  obtain ⟨Λ', -, f⟩ := Proofs.Semantics.SparcTso.PomsetFootprint.fpr_to_fp h
  exact f.buf_sub x

/-- Prop. 3.11 for the sub-pomset `P↾S`. -/
theorem FPR.buf_count {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) (x : Loc) {e e' : BEntry Val}
    (hσ : s.1 (.buf x) = some e) (hτ : s.2 (.buf x) = some e') :
    e.count + bufWriteCount (P.induced S) x = e'.count + writeCount (P.induced S) x := by
  obtain ⟨Λ', -, f⟩ := Proofs.Semantics.SparcTso.PomsetFootprint.fpr_to_fp h
  exact f.buf_count x hσ hτ

/-- Prop. 3.6 for `n ≥ 1` blocks `(Tᵢ, Λᵢ, Eᵢ)` of `P↾S`: nonempty, ordered
(`Tᵢ`-events precede `Tⱼ`-events for `i < j`), covering `S`, with `Λᵢ`'s events in `Tᵢ`:
`⟦P↾S⟧_{E₀;Λ₁;E₁;⋯;Λₙ;Eₙ} = ⟦E₀⟧* ◁ ⟦P↾T₁⟧_{Λ₁} ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦P↾Tₙ⟧_{Λₙ} ◁ ⟦Eₙ⟧*`.
Each block footprint is `FP (P↾Tᵢ)` by `FPR.iff_fp`. -/
theorem FPR.seq_blocks {P : Pomset.{u} (Act Loc Val)}
    (bs : List ((P.E → Prop) × List (Slot P) × List (Loc × Val))) (S : P.E → Prop)
    (hne : bs ≠ []) (hnonempty : ∀ b ∈ bs, ∃ a, b.1 a)
    (hord : (bs.map (·.1)).Pairwise fun T T' => ∀ a b, T a → T' b → P.lt a b)
    (hS : ∀ a, S a ↔ ∃ b ∈ bs, b.1 a) (hev : ∀ b ∈ bs, ∀ a, .inl a ∈ b.2.1 → b.1 a)
    (E₀ : List (Loc × Val)) (s : Footstep Loc Val) :
    FPR P S (E₀.map .inr ++ blockEnv bs) s ↔ s ∈ seqFp (envFp E₀) (blockFp P bs) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fpr_blocks bs S hne hnonempty hord hS hev E₀ s

/-- Prop. 3.6 for `n ≥ 1` ordered blocks covering all of `P`. -/
theorem pomsetFp_blocks {P : Pomset.{u} (Act Loc Val)}
    (bs : List ((P.E → Prop) × List (Slot P) × List (Loc × Val)))
    (hne : bs ≠ []) (hnonempty : ∀ b ∈ bs, ∃ a, b.1 a)
    (hord : (bs.map (·.1)).Pairwise fun T T' => ∀ a b, T a → T' b → P.lt a b)
    (hall : ∀ a, ∃ b ∈ bs, b.1 a) (hev : ∀ b ∈ bs, ∀ a, .inl a ∈ b.2.1 → b.1 a)
    (E₀ : List (Loc × Val)) :
    pomsetFp P (E₀.map .inr ++ blockEnv bs) = seqFp (envFp E₀) (blockFp P bs) := by
  ext s
  change FP P _ s ↔ _
  rw [FP.iff_fpr_top]
  exact FPR.seq_blocks bs _ hne hnonempty hord (fun a => ⟨fun _ => hall a, fun _ => trivial⟩)
    hev E₀ s

/-- Prop. 3.8 for `n ≥ 1` blocks `Tᵢ` of `P↾S`: nonempty, pairwise disjoint and
unrelated by `<_P`, covering `S`; `Λ`'s events lie in `S`:
`⟦P↾S⟧_Λ = ⟦P↾T₁⟧_{Λ↾T₁} ∥ ⋯ ∥ ⟦P↾Tₙ⟧_{Λ↾Tₙ}`. -/
theorem FPR.par_blocks {P : Pomset.{u} (Act Loc Val)} (Ts : List (P.E → Prop))
    (S : P.E → Prop) (Λ : List (Slot P)) (hne : Ts ≠ []) (hnonempty : ∀ T ∈ Ts, ∃ a, T a)
    (hpw : Ts.Pairwise fun T T' => ∀ a b, T a → T' b → a ≠ b ∧ ¬ P.lt a b ∧ ¬ P.lt b a)
    (hS : ∀ a, S a ↔ ∃ T ∈ Ts, T a) (hΛ : ∀ a, .inl a ∈ Λ → S a) (s : Footstep Loc Val) :
    FPR P S Λ s ↔ s ∈ parBlocks P Λ Ts :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fpr_par_blocks Ts S Λ hne hnonempty hpw hS hΛ s

/-- Prop. 3.8 for `n ≥ 1` unrelated blocks covering all of `P`. -/
theorem pomsetFp_parBlocks {P : Pomset.{u} (Act Loc Val)} (Ts : List (P.E → Prop))
    (Λ : List (Slot P)) (hne : Ts ≠ []) (hnonempty : ∀ T ∈ Ts, ∃ a, T a)
    (hpw : Ts.Pairwise fun T T' => ∀ a b, T a → T' b → a ≠ b ∧ ¬ P.lt a b ∧ ¬ P.lt b a)
    (hall : ∀ a, ∃ T ∈ Ts, T a) : pomsetFp P Λ = parBlocks P Λ Ts := by
  ext s
  change FP P _ s ↔ _
  rw [FP.iff_fpr_top]
  exact FPR.par_blocks Ts _ Λ hne hnonempty hpw (fun a => ⟨fun _ => hall a, fun _ => trivial⟩)
    (fun _ _ => trivial) s

/-- With no buffer write to `x` in `P`, `Λ` has none. -/
theorem lastBufWrite_eq_none {P : Pomset.{u} (Act Loc Val)} (Λ : List (Slot P)) (x : Loc)
    (h : ∀ a v, P.label a ≠ .bufWrite x v) : lastBufWrite Λ x = none :=
  Proofs.Semantics.SparcTso.PomsetFootprint.lastBufWrite_eq_none Λ x h

theorem lastBufWrite_append {P : Pomset.{u} (Act Loc Val)} (A B : List (Slot P)) (x : Loc) :
    lastBufWrite (A ++ B) x = (lastBufWrite B x).or (lastBufWrite A x) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.lastBufWrite_append A B x

theorem lastBufWrite_map_lift {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (Λ : List (Slot (P.induced D))) (x : Loc) :
    lastBufWrite (Λ.map (Slot.lift D)) x = lastBufWrite Λ x :=
  Proofs.Semantics.SparcTso.PomsetFootprint.lastBufWrite_map_lift D Λ x

/-- Prop. 3.15(3)/(4), value part: if `τ(x̄) = w_{n+1}`, then `w` is the value of the
last buffer write to `x` in `Λ`; if `Λ` has none, `σ(x̄) = w_{m+1}`. -/
theorem FP.buf_last {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) {w : Val} {n : ℕ} (hτ : s.2 (.buf x) = some (.succ w n)) :
    lastBufWrite Λ x = some w ∨
      (lastBufWrite Λ x = none ∧ ∃ m, s.1 (.buf x) = some (.succ w m)) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_buf_last h x hτ

/-- `FP.buf_last` for the sub-pomset `P↾S`. -/
theorem FPR.buf_last {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) (x : Loc) {w : Val} {n : ℕ}
    (hτ : s.2 (.buf x) = some (.succ w n)) :
    lastBufWrite Λ x = some w ∨
      (lastBufWrite Λ x = none ∧ ∃ m, s.1 (.buf x) = some (.succ w m)) := by
  obtain ⟨Λ', rfl, f⟩ := Proofs.Semantics.SparcTso.PomsetFootprint.fpr_to_fp h
  rw [lastBufWrite_map_lift]
  exact f.buf_last x hτ

namespace PomsetFootprintExamples

/-- `[x̄:=1, x:=1] ∈ Γ(x̄:=1 → x:=1)`. -/
theorem flush_gamma : Gamma flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)] :=
  Proofs.Semantics.SparcTso.PomsetFootprint.flush_gamma

/-- `([x:0, x̄:v₀], [x:1, x̄:v₀]) ∈ ⟦x̄:=1 → x:=1⟧_{[x̄:=1, x:=1]}`. -/
theorem flush_mem :
    FP flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)]
      (union (gl () 0) (bf () .zero), union (gl () 1) (bf () .zero)) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.flush_mem

/-- `([ ], [ ]) ∈ ⟦δ ∥ δ⟧_{[δ, δ]}`: the `Par` rule deletes the other component's `δ`. -/
theorem skipPar_mem : FP skipPar [.inl false, .inl true] (BState.empty, BState.empty) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.skipPar_mem

/-- Cor. 3.7 on `x̄:=1 → x:=1`: `⟦·⟧_{[x̄:=1, x:=1]} = ⟦x̄:=1⟧ ◁ ⟦x:=1⟧` (with units). -/
theorem flush_lin : pomsetFp flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)] =
    seqFp (envFp []) (linFp [(.bufWrite () 1, []), (.write () 1, [])]) :=
  pomsetFp_lin (P := flushPomset) [((0 : Fin 2), []), ((1 : Fin 2), [])]
    (List.cons_ne_nil _ _) (List.pairwise_pair.2 (show (0 : ℕ) < 1 by omega))
    (fun (a : Fin 2) => by fin_cases a <;> simp) []

/-- Prop. 3.11 on `x̄:=1 → x:=1`: its footstep with empty buffers forces `b_x = g_x`. -/
theorem flush_counts : bufWriteCount flushPomset () = writeCount flushPomset () := by
  have := flush_mem.buf_count () (e := .zero) (e' := .zero) rfl rfl
  simpa [BEntry.count] using this

/-- Prop. 3.6 with two blocks on `x̄:=1 → x:=1`. -/
theorem flush_blocks : pomsetFp flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)] =
    seqFp (envFp []) (blockFp flushPomset
      [((· = (0 : Fin 2)), [.inl (0 : Fin 2)], []), ((· = (1 : Fin 2)), [.inl (1 : Fin 2)], [])]) := by
  let bs : List ((flushPomset.E → Prop) × List (Slot flushPomset) × List (Unit × ℕ)) :=
    [((· = (0 : Fin 2)), [.inl (0 : Fin 2)], []), ((· = (1 : Fin 2)), [.inl (1 : Fin 2)], [])]
  have := pomsetFp_blocks (P := flushPomset) bs (List.cons_ne_nil _ _)
    (by
      intro b hb
      rcases List.mem_pair.1 hb with rfl | rfl
      · exact ⟨(0 : Fin 2), rfl⟩
      · exact ⟨(1 : Fin 2), rfl⟩)
    (List.pairwise_pair.2 fun a b (ha : a = (0 : Fin 2)) (hb : b = (1 : Fin 2)) => by
      subst ha hb; show (0 : ℕ) < 1; omega)
    (fun (a : Fin 2) => by
      fin_cases a
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
    (by
      intro b hb a ha
      rcases List.mem_pair.1 hb with rfl | rfl <;> simpa using ha) []
  exact this

/-- Prop. 3.15(3) on `x̄:=1 → x:=1` (one buffered then flushed write): the last buffer
write in `[x̄:=1, x:=1]` has value `1`. -/
theorem flush_lastBuf : lastBufWrite (P := flushPomset) [.inl (0 : Fin 2), .inl (1 : Fin 2)] () =
    some 1 := rfl

/-- Prop. 3.8 on `δ ∥ δ` under `[δ, δ]`: each component sees only its own `δ`. -/
theorem skip_par_skip :
    pomsetFp (Pomset.par (Pomset.single.{0} (Act.skip : Act Unit ℕ)) (Pomset.single .skip))
        [.inl (.inl PUnit.unit), .inl (.inr PUnit.unit)] =
      parFp (pomsetFp (Pomset.single.{0} (Act.skip : Act Unit ℕ)) [.inl PUnit.unit])
        (pomsetFp (Pomset.single.{0} (Act.skip : Act Unit ℕ)) [.inl PUnit.unit]) :=
  have : Nonempty (Pomset.single.{0} (Act.skip : Act Unit ℕ)).E := ⟨PUnit.unit⟩
  pomsetFp_par_par (Pomset.single .skip) (Pomset.single .skip) _

end PomsetFootprintExamples

end Silmaril.Semantics.SparcTso
