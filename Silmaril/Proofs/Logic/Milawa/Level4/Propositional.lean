module

public import Silmaril.Logic.Milawa.Level1.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level2.Thms

public section

namespace Silmaril.Milawa.Level4.Proofs.Propositional

open Formula (por pnot)
open Level1 (Derives)

variable {ctx : Context} {a b c p f : Formula}

theorem syntaxOk (proof : Derives ctx f) : f.syntaxOk = true := by
  cases proof with
  | step ok _ => exact (Bool.and_eq_true_iff.mp ok).1

theorem schema (wf : a.wellFormed ctx.hasArity = true) (syn : a.syntaxOk = true) :
    Derives ctx (por (pnot a) a) :=
  .step (method := .propositionalSchema) (premises := []) (extras := .none)
    (by
      change (a.syntaxOk && a.syntaxOk && (a.wellFormed ctx.hasArity && decide (a = a))) = true
      simp [syn, wf])
    (by simp)

theorem cut (left : Derives ctx (por a b)) (right : Derives ctx (por (pnot a) c)) :
    Derives ctx (por b c) := by
  have hl := (Bool.and_eq_true_iff.mp (syntaxOk left)).2
  have hr := (Bool.and_eq_true_iff.mp (syntaxOk right)).2
  refine .step (method := .cut) (premises := [por a b, por (pnot a) c]) (extras := .none) ?_ ?_
  · simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed] using And.intro hl hr
  · intro g mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact left
    · exact right

theorem commute (h : Derives ctx (por a b)) : Derives ctx (por b a) :=
  cut h (schema (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1
    (Bool.and_eq_true_iff.mp (syntaxOk h)).1)

theorem assoc (h : Derives ctx (por a (por b c))) : Derives ctx (por (por a b) c) := by
  have ⟨ha, hbc⟩ := Bool.and_eq_true_iff.mp (syntaxOk h)
  have ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp hbc
  refine .step (method := .associativity) (premises := [por a (por b c)]) (extras := .none) ?_ ?_
  · simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed] using And.intro (And.intro ha hb) hc
  · intro g mem
    simpa using (List.mem_singleton.mp mem ▸ h)

theorem rightAssoc (h : Derives ctx (por (por a b) c)) : Derives ctx (por a (por b c)) :=
  commute (assoc (commute (assoc (commute h))))

theorem disjoinedRightAssoc (h : Derives ctx (por p (por (por a b) c))) :
    Derives ctx (por p (por a (por b c))) := by
  let env : Nat → Formula := fun
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => p
  apply Level2.derives_of_shape Level2.shape_disjoined_right_associativity env
  · have wf := Level1.derives_wellFormed h
    simp [Level2.Pattern.substitute, env, Formula.wellFormed, Bool.and_eq_true, and_assoc] at wf ⊢
    exact wf
  · simp
  · simpa [Level2.Pattern.substitute, env] using h

theorem expand (aw : a.wellFormed ctx.hasArity = true) (asyn : a.syntaxOk = true)
    (h : Derives ctx b) : Derives ctx (por a b) := by
  refine .step (method := .expansion) (premises := [b]) (extras := .none) ?_ ?_
  · simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed, aw] using And.intro asyn (syntaxOk h)
  · intro g mem
    exact (List.mem_singleton.mp mem).symm ▸ h

theorem contract (h : Derives ctx (por a a)) : Derives ctx a := by
  refine .step (method := .contraction) (premises := [por a a]) (extras := .none) ?_ ?_
  · have hs : a.syntaxOk = true := (Bool.and_eq_true_iff.mp (syntaxOk h)).1
    simp [Level1.step, hs]
  · intro g mem
    exact (List.mem_singleton.mp mem).symm ▸ h

theorem applyImplication (ha : Derives ctx a) (hab : Derives ctx (por (pnot a) b)) :
    Derives ctx b :=
  contract (cut (commute (expand
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed hab)).2
    (Bool.and_eq_true_iff.mp (syntaxOk hab)).2 ha)) hab)

theorem applyDisjoined (ha : Derives ctx (por p a))
    (hab : Derives ctx (por p (por (pnot a) b))) : Derives ctx (por p b) := by
  have bw : b.wellFormed ctx.hasArity = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed hab)).2).2
  have bs : b.syntaxOk = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (syntaxOk hab)).2).2
  exact commute (contract (cut (commute (assoc (expand bw bs ha)))
    (commute (assoc (commute (assoc hab))))))

theorem applyDisjoinedNegative (ha : Derives ctx (por p (pnot a)))
    (hab : Derives ctx (por p (por a b))) : Derives ctx (por p b) := by
  have bw : b.wellFormed ctx.hasArity = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed hab)).2).2
  have bs : b.syntaxOk = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (syntaxOk hab)).2).2
  exact commute (contract (cut (commute (assoc (commute (assoc hab))))
    (commute (assoc (expand bw bs ha)))))

private theorem disjoinedContract (h : Derives ctx (por p (por a a))) :
    Derives ctx (por p a) :=
  contract (assoc (expand (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1
    (Bool.and_eq_true_iff.mp (syntaxOk h)).1 (commute (assoc h))))

theorem disjoinedCommute (h : Derives ctx (por p (por a b))) : Derives ctx (por p (por b a)) := by
  have ⟨aw, bw⟩ :=
    Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).2
  have ⟨asyn, bsyn⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (syntaxOk h)).2
  let first : Derives ctx (por a (por (por b a) p)) :=
    h |> assoc |> expand aw asyn |> assoc |> commute |> assoc |> assoc |> commute
  exact first |> expand bw bsyn |> assoc |> assoc |> commute |> disjoinedContract

end Silmaril.Milawa.Level4.Proofs.Propositional
