module

public import Silmaril.Logic.Milawa.Level3.ListBuilders.Defs
import Silmaril.Proofs.Logic.Milawa.Level3.ListBuilders.Guards
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level2.Thms
-- Reduce the public rule table when proving the predecessor tag lookups.
import all Silmaril.Logic.Milawa.Level2.Rules.Defs

public section

namespace Silmaril.Milawa.Level3.ListBuilders.Proofs

open Formula (por pnot)
open Level1 (Derives disjoin)

variable {ctx : Context} {a b c p : Formula}

private theorem derivesSyntax (proof : Derives ctx a) : a.syntaxOk = true := by
  cases proof with
  | step accepted _ => exact (Bool.and_eq_true_iff.mp accepted).1

mutual
  private theorem termSyntax {arity : String → Nat → Bool} {scope : String → Bool}
      (t : Term) (wf : t.wellFormed arity scope = true) :
      t.wellFormed (fun _ _ => true) scope = true := by
    cases t with
    | var | quote => exact wf
    | call name args =>
      simp only [Term.wellFormed, Bool.and_eq_true, Bool.and_true] at wf ⊢
      exact ⟨wf.1.1, argumentsSyntax args wf.2⟩
    | lambda formals body args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨⟨wf.1.1, termSyntax body wf.1.2⟩, argumentsSyntax args wf.2⟩

  private theorem argumentsSyntax {arity : String → Nat → Bool} {scope : String → Bool}
      (args : Arguments) (wf : args.wellFormed arity scope = true) :
      args.wellFormed (fun _ _ => true) scope = true := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨termSyntax head wf.1, argumentsSyntax tail wf.2⟩
end

private theorem formulaSyntax (wf : a.wellFormed ctx.hasArity = true) : a.syntaxOk = true := by
  unfold Formula.syntaxOk
  induction a with
  | pequal lhs rhs =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at wf ⊢
    exact ⟨termSyntax lhs wf.1, termSyntax rhs wf.2⟩
  | pnot arg ih => exact ih wf
  | por lhs rhs ihl ihr =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at wf ⊢
    exact ⟨ihl wf.1, ihr wf.2⟩

private theorem schema (wf : a.wellFormed ctx.hasArity = true) : Derives ctx (por (pnot a) a) := by
  refine .step (method := .propositionalSchema) (premises := []) (extras := .none) ?_ (by simp)
  have syn := formulaSyntax wf
  simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed, wf] using syn

private theorem expand (wf : a.wellFormed ctx.hasArity = true) (hb : Derives ctx b) :
    Derives ctx (por a b) := by
  refine .step (method := .expansion) (premises := [b]) (extras := .none) ?_ (by simpa)
  have syntaxA := formulaSyntax wf
  have syntaxB := derivesSyntax hb
  simp [Level1.step, Formula.syntaxOk, Formula.wellFormed] at syntaxA syntaxB ⊢
  simp [syntaxA, syntaxB, wf]

private theorem assoc (proof : Derives ctx (por a (por b c))) : Derives ctx (por (por a b) c) := by
  refine .step (method := .associativity) (premises := [por a (por b c)]) (extras := .none)
    ?_ (by simpa)
  have syntaxOk := derivesSyntax proof
  simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed, Bool.and_assoc] using syntaxOk

private theorem commute (proof : Derives ctx (por a b)) : Derives ctx (por b a) := by
  refine Level2.step_derives (method := .unsupported "BUILD.COMMUTE-OR")
    (premises := [por a b]) (extras := .none) ?_ (by simpa)
  apply (Level2.step_accepts_iff_source (name := "BUILD.COMMUTE-OR") (by rfl) ctx _ _ _).mpr
  have syntaxOk : (por b a).syntaxOk = true := by
    simpa [Formula.syntaxOk, Formula.wellFormed, Bool.and_comm] using derivesSyntax proof
  exact ⟨syntaxOk, rfl, rfl, (fun | 0 => a | _ => b), rfl, rfl, by simp⟩

private theorem modusPonens (arg : Derives ctx a) (base : Derives ctx (por (pnot a) b)) :
    Derives ctx b := by
  refine Level2.step_derives (method := .unsupported "BUILD.MODUS-PONENS")
    (premises := [a, por (pnot a) b]) (extras := .none) ?_ ?_
  · apply (Level2.step_accepts_iff_source (name := "BUILD.MODUS-PONENS") (by rfl) ctx _ _ _).mpr
    have syntaxOk := (Bool.and_eq_true_iff.mp (derivesSyntax base)).2
    exact ⟨syntaxOk, rfl, rfl, (fun | 0 => a | _ => b), rfl, rfl, by simp⟩
  · simpa using And.intro arg base

private theorem disjoinedModusPonens (arg : Derives ctx (por p a))
    (base : Derives ctx (por p (por (pnot a) b))) : Derives ctx (por p b) := by
  refine Level2.step_derives (method := .unsupported "BUILD.DISJOINED-MODUS-PONENS")
    (premises := [por p a, por p (por (pnot a) b)]) (extras := .none) ?_ ?_
  · apply (Level2.step_accepts_iff_source (name := "BUILD.DISJOINED-MODUS-PONENS")
      (by rfl) ctx _ _ _).mpr
    have h := Bool.and_eq_true_iff.mp (derivesSyntax base)
    have syntaxOk : (por p b).syntaxOk = true :=
      Bool.and_eq_true_iff.mpr ⟨h.1, (Bool.and_eq_true_iff.mp h.2).2⟩
    exact ⟨syntaxOk, rfl, rfl, (fun | 0 => a | 1 => b | _ => p), rfl, rfl, by simp⟩
  · simpa using And.intro arg base

private theorem disjoinedLeftExpansion (wf : b.wellFormed ctx.hasArity = true)
    (proof : Derives ctx (por p a)) : Derives ctx (por p (por b a)) := by
  refine Level2.step_derives (method := .unsupported "BUILD.DISJOINED-LEFT-EXPANSION")
    (premises := [por p a]) (extras := .none) ?_ (by simpa)
  apply (Level2.step_accepts_iff_source (name := "BUILD.DISJOINED-LEFT-EXPANSION")
    (by rfl) ctx _ _ _).mpr
  have h := Bool.and_eq_true_iff.mp (derivesSyntax proof)
  have syntaxOk : (por p (por b a)).syntaxOk = true :=
    Bool.and_eq_true_iff.mpr ⟨h.1, Bool.and_eq_true_iff.mpr ⟨formulaSyntax wf, h.2⟩⟩
  exact ⟨syntaxOk, rfl, rfl, (fun | 0 => a | 1 => b | _ => p), rfl, rfl, by simpa⟩

private theorem mergeImplications (ha : Derives ctx (por (pnot a) c))
    (hb : Derives ctx (por (pnot b) c)) : Derives ctx (por (pnot (por a b)) c) := by
  refine Level2.step_derives (method := .unsupported "BUILD.MERGE-IMPLICATIONS")
    (premises := [por (pnot a) c, por (pnot b) c]) (extras := .none) ?_ ?_
  · apply (Level2.step_accepts_iff_source (name := "BUILD.MERGE-IMPLICATIONS")
      (by rfl) ctx _ _ _).mpr
    have sa := Bool.and_eq_true_iff.mp (derivesSyntax ha)
    have sb := Bool.and_eq_true_iff.mp (derivesSyntax hb)
    have syntaxOk : (por (pnot (por a b)) c).syntaxOk = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨sa.1, sb.1⟩, sa.2⟩
    exact ⟨syntaxOk, rfl, rfl, (fun | 0 => a | 1 => b | _ => c), rfl, rfl, by simp⟩
  · simpa using And.intro ha hb

private theorem modusPonensList (args : List Formula) (base : Derives ctx (negatedChain args b))
    (arguments : ∀ f ∈ args, Derives ctx f) : Derives ctx b := by
  induction args with
  | nil => exact base
  | cons a rest ih =>
    exact ih (modusPonens (arguments a List.mem_cons_self) base)
      (fun f mem => arguments f (List.mem_cons_of_mem _ mem))

private theorem disjoinedModusPonensList (args : List Formula)
    (base : Derives ctx (por p (negatedChain args b)))
    (arguments : ∀ f ∈ args, Derives ctx (por p f)) : Derives ctx (por p b) := by
  induction args with
  | nil => exact base
  | cons a rest ih =>
    exact ih (disjoinedModusPonens (arguments a List.mem_cons_self) base)
      (fun f mem => arguments f (List.mem_cons_of_mem _ mem))

private theorem disjoinWellFormed (head : Formula) (tail : List Formula)
    (wf : ∀ f ∈ head :: tail, f.wellFormed ctx.hasArity = true) :
    (disjoin head tail).wellFormed ctx.hasArity = true := by
  induction tail generalizing head with
  | nil => exact wf head List.mem_cons_self
  | cons next rest ih =>
    exact Bool.and_eq_true_iff.mpr ⟨wf head List.mem_cons_self,
      ih next (fun f mem => wf f (List.mem_cons_of_mem _ mem))⟩

private theorem multiAssocExpansion (b : Formula) (bs : List Formula)
    (wf : ∀ f ∈ b :: bs, f.wellFormed ctx.hasArity = true) (member : a ∈ b :: bs)
    (proof : Derives ctx (por a p)) : Derives ctx (por (disjoin b bs) p) := by
  induction bs generalizing b with
  | nil =>
    have eq : a = b := by simpa using member
    subst b
    exact proof
  | cons next rest ih =>
    have tailWf : ∀ f ∈ next :: rest, f.wellFormed ctx.hasArity = true :=
      fun f mem => wf f (List.mem_cons_of_mem _ mem)
    apply assoc
    rcases List.mem_cons.mp member with rfl | tailMember
    · exact disjoinedLeftExpansion (disjoinWellFormed next rest tailWf) proof
    · exact expand (wf b List.mem_cons_self) (ih next tailWf tailMember)

-- Widen each singleton implication to the target, then combine over the source disjunction.
private theorem subsetImplication (a b : Formula) (as bs : List Formula)
    (wf : ∀ f ∈ b :: bs, f.wellFormed ctx.hasArity = true)
    (subset : ∀ f ∈ a :: as, f ∈ b :: bs) :
    Derives ctx (por (pnot (disjoin a as)) (disjoin b bs)) := by
  have lift (f : Formula) (member : f ∈ b :: bs) :
      Derives ctx (por (pnot f) (disjoin b bs)) :=
    commute (multiAssocExpansion b bs wf member (commute (schema (wf f member))))
  induction as generalizing a with
  | nil => exact lift a (subset a List.mem_cons_self)
  | cons next rest ih =>
    exact mergeImplications (lift a (subset a List.mem_cons_self))
      (ih next (fun f mem => subset f (List.mem_cons_of_mem _ mem)))

theorem derives {method : Level1.Method} {claim : Formula} {premises : List Formula}
    {extras : Extras} (accepted : sourceOk ctx method claim premises extras = true)
    (children : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  cases (sourceOk_iff ctx method claim premises extras).mp accepted with
  | modusPonensList claim args =>
    exact modusPonensList args (children _ List.mem_cons_self)
      (fun f mem => children f (List.mem_cons_of_mem _ mem))
  | disjoinedModusPonensList p claim args =>
    exact disjoinedModusPonensList args (children _ List.mem_cons_self)
      (fun f mem => children _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)))
  | genericSubset wf subset =>
    exact modusPonens (children _ List.mem_cons_self) (subsetImplication _ _ _ _ wf subset)
  | multiAssocExpansion wf member =>
    exact multiAssocExpansion _ _ wf member (children _ List.mem_cons_self)

end Silmaril.Milawa.Level3.ListBuilders.Proofs
