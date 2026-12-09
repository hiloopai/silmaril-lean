module

public import Silmaril.Logic.Milawa.Level5.Propositional.Defs
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level5.Proofs

open Formula (por pnot pequal)
open Level1 (Derives)

variable {ctx : Context} {a b c d p : Formula}

theorem syntaxOk {f : Formula} (h : Derives ctx f) : f.syntaxOk = true := by
  cases h with
  | step ok _ => exact (Bool.and_eq_true_iff.mp ok).1

theorem expand (aw : a.wellFormed ctx.hasArity = true) (asyn : a.syntaxOk = true)
    (hb : Derives ctx b) : Derives ctx (por a b) := by
  apply Derives.step (method := .expansion) (extras := .none) (premises := [b])
  · simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed, aw] using
      And.intro asyn (syntaxOk hb)
  · simpa using hb

theorem assoc (h : Derives ctx (por a (por b c))) : Derives ctx (por (por a b) c) := by
  apply Derives.step (method := .associativity) (extras := .none) (premises := [por a (por b c)])
  · simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed, and_assoc] using syntaxOk h
  · simpa using h

theorem contract (h : Derives ctx (por a a)) : Derives ctx a := by
  apply Derives.step (method := .contraction) (extras := .none) (premises := [por a a])
  · simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed] using syntaxOk h
  · simpa using h

theorem cut (h₁ : Derives ctx (por a b)) (h₂ : Derives ctx (por (pnot a) c)) :
    Derives ctx (por b c) := by
  apply Derives.step (method := .cut) (extras := .none) (premises := [por a b, por (pnot a) c])
  · have s₁ := syntaxOk h₁
    have s₂ := syntaxOk h₂
    simp [Formula.syntaxOk, Formula.wellFormed] at s₁ s₂
    simp [Level1.step, Formula.syntaxOk, Formula.wellFormed, s₁.2, s₂.2]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact h₁
    · exact h₂

theorem schema (aw : a.wellFormed ctx.hasArity = true) (asyn : a.syntaxOk = true) :
    Derives ctx (por (pnot a) a) := by
  exact .step (method := .propositionalSchema) (extras := .none) (premises := [])
    (by simpa [Level1.step, Formula.syntaxOk, Formula.wellFormed, aw] using asyn)
    (by simp)

theorem commute (h : Derives ctx (por a b)) : Derives ctx (por b a) :=
  cut h (schema
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1
    (Bool.and_eq_true_iff.mp (syntaxOk h)).1)

theorem contractRight (h : Derives ctx (por p (por a a))) : Derives ctx (por p a) :=
  contract (assoc (expand
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1
    (Bool.and_eq_true_iff.mp (syntaxOk h)).1
    (commute (assoc h))))

theorem commuteRight (h : Derives ctx (por p (por a b))) : Derives ctx (por p (por b a)) := by
  have aw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).2)
  have syn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (syntaxOk h)).2)
  have first : Derives ctx (por a (por (por b a) p)) :=
    commute (assoc (assoc (commute (assoc (expand aw.1 syn.1 (assoc h))))))
  exact contractRight (commute (assoc (assoc (expand aw.2 syn.2 first))))

theorem assocRev (h : Derives ctx (por (por a b) c)) : Derives ctx (por a (por b c)) :=
  commuteRight (commute (assoc (commuteRight (commute h))))

theorem swapLeft (h : Derives ctx (por a (por b c))) : Derives ctx (por b (por a c)) :=
  commute (assoc (commuteRight h))

theorem modusPonens (ha : Derives ctx a) (h : Derives ctx (por (pnot a) b)) : Derives ctx b :=
  contract (cut (commute (expand
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).2
    (Bool.and_eq_true_iff.mp (syntaxOk h)).2 ha)) h)

theorem modusPonensNot (ha : Derives ctx (pnot a)) (h : Derives ctx (por a b)) : Derives ctx b :=
  contract (cut h (commute (expand
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).2
    (Bool.and_eq_true_iff.mp (syntaxOk h)).2 ha)))

theorem disjoinedMP (ha : Derives ctx (por p a)) (h : Derives ctx (por (pnot a) b)) :
    Derives ctx (por p b) :=
  cut (commute ha) h

theorem disjoinedCut (ha : Derives ctx (por p a)) (h : Derives ctx (por p (por (pnot a) b))) :
    Derives ctx (por p b) :=
  commute (contractRight (commute (assoc (cut (commute ha) (swapLeft h)))))

theorem usePremise (p : Option Formula) (ha : Derives ctx (withDisjunct p a))
    (h : Derives ctx (withDisjunct p (por (pnot a) b))) :
    Derives ctx (withDisjunct p b) :=
  match p with
  | none => modusPonens ha h
  | some _ => disjoinedCut ha h

theorem useNegativePremise (p : Option Formula) (ha : Derives ctx (withDisjunct p (pnot a)))
    (h : Derives ctx (withDisjunct p (por a b))) :
    Derives ctx (withDisjunct p b) :=
  match p with
  | none => modusPonensNot ha h
  | some _ => commute (contractRight (commute (assoc (commute (cut (swapLeft h) (commute ha))))))

theorem weaken (p : Option Formula) (wf : ∀ f ∈ p.toList, f.wellFormed ctx.hasArity = true)
    (syn : ∀ f ∈ p.toList, f.syntaxOk = true) (ha : Derives ctx a) :
    Derives ctx (withDisjunct p a) :=
  match p with
  | none => ha
  | some p => expand (wf p (by simp)) (syn p (by simp)) ha

theorem expandRight (wf : b.wellFormed ctx.hasArity = true) (syn : b.syntaxOk = true)
    (h : Derives ctx a) : Derives ctx (por a b) :=
  commute (expand wf syn h)

theorem expandInside (wf : b.wellFormed ctx.hasArity = true) (syn : b.syntaxOk = true)
    (h : Derives ctx (por p a)) : Derives ctx (por p (por b a)) :=
  commute (assoc (expand wf syn (commute h)))

theorem implicationTrans (ha : Derives ctx (por (pnot a) b))
    (hb : Derives ctx (por (pnot b) c)) : Derives ctx (por (pnot a) c) :=
  cut (commute ha) hb

theorem mergeImplications (ha : Derives ctx (por (pnot a) c))
    (hb : Derives ctx (por (pnot b) c)) : Derives ctx (por (pnot (por a b)) c) := by
  have wa : a.wellFormed ctx.hasArity = true :=
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed ha)).1
  have wb : b.wellFormed ctx.hasArity = true :=
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed hb)).1
  have sa : a.syntaxOk = true := (Bool.and_eq_true_iff.mp (syntaxOk ha)).1
  have sb : b.syntaxOk = true := (Bool.and_eq_true_iff.mp (syntaxOk hb)).1
  have base : Derives ctx (por (pnot (por a b)) (por a b)) :=
    schema (Bool.and_eq_true_iff.mpr ⟨wa, wb⟩) (Bool.and_eq_true_iff.mpr ⟨sa, sb⟩)
  have first := cut (commuteRight (swapLeft base)) ha
  have second := cut (assocRev first) hb
  exact contractRight (assocRev second)

theorem impliesLeft (wa : a.wellFormed ctx.hasArity = true) (sa : a.syntaxOk = true)
    (wb : b.wellFormed ctx.hasArity = true) (sb : b.syntaxOk = true) :
    Derives ctx (por (pnot a) (por a b)) :=
  commuteRight (expandInside wb sb (schema wa sa))

theorem impliesRight (wa : a.wellFormed ctx.hasArity = true) (sa : a.syntaxOk = true)
    (wb : b.wellFormed ctx.hasArity = true) (sb : b.syntaxOk = true) :
    Derives ctx (por (pnot b) (por a b)) :=
  expandInside wa sa (schema wb sb)

theorem cross (h : Derives ctx (por (por a d) (por b c))) : Derives ctx (por (por a b) (por c d)) := by
  have ⟨wad, wbc⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)
  have ⟨wa, wd⟩ := Bool.and_eq_true_iff.mp wad
  have ⟨wb, wc⟩ := Bool.and_eq_true_iff.mp wbc
  have ⟨sad, sbc⟩ := Bool.and_eq_true_iff.mp (syntaxOk h)
  have ⟨sa, sd⟩ := Bool.and_eq_true_iff.mp sad
  have ⟨sb, sc⟩ := Bool.and_eq_true_iff.mp sbc
  have wab : (por a b).wellFormed ctx.hasArity = true := Bool.and_eq_true_iff.mpr ⟨wa, wb⟩
  have wcd : (por c d).wellFormed ctx.hasArity = true := Bool.and_eq_true_iff.mpr ⟨wc, wd⟩
  have sab : (por a b).syntaxOk = true := Bool.and_eq_true_iff.mpr ⟨sa, sb⟩
  have scd : (por c d).syntaxOk = true := Bool.and_eq_true_iff.mpr ⟨sc, sd⟩
  have left := impliesLeft wab sab wcd scd
  have right := impliesRight wab sab wcd scd
  have first := mergeImplications (implicationTrans (impliesLeft wa sa wb sb) left)
    (implicationTrans (impliesRight wc sc wd sd) right)
  have second := mergeImplications (implicationTrans (impliesRight wa sa wb sb) left)
    (implicationTrans (impliesLeft wc sc wd sd) right)
  exact modusPonens h (mergeImplications first second)

theorem assocRevInside (h : Derives ctx (por p (por (por a b) c))) :
    Derives ctx (por p (por a (por b c))) :=
  assocRev (cross (assoc (commuteRight h)))

theorem commuteWith (p : Option Formula) (h : Derives ctx (withDisjunct p (por a b))) :
    Derives ctx (withDisjunct p (por b a)) :=
  match p with
  | none => commute h
  | some _ => commuteRight h

theorem theoremMember {f : Formula} (wf : f.wellFormed ctx.hasArity = true)
    (syn : f.syntaxOk = true) (mem : f ∈ ctx.theorems) : Derives ctx f :=
  .step (method := .theorem) (extras := .none) (premises := [])
    (by simp [Level1.step, syn, wf, mem]) (by simp)

theorem axiomMember {f : Formula} (wf : f.wellFormed ctx.hasArity = true)
    (syn : f.syntaxOk = true) (mem : f ∈ ctx.axioms) : Derives ctx f :=
  .step (method := .axiom) (extras := .none) (premises := [])
    (by simp [Level1.step, syn, wf, mem]) (by simp)

theorem instantiate (sigma : Substitution) (ok : substitutionOk sigma = true)
    (h : Derives ctx a) (wf : (a.substitute sigma).wellFormed ctx.hasArity = true)
    (syn : (a.substitute sigma).syntaxOk = true) : Derives ctx (a.substitute sigma) :=
  .step (method := .instantiation) (extras := .substitution sigma) (premises := [a])
    (by simp [Level1.step, ok, wf, syn]) (by simpa using h)

end Silmaril.Milawa.Level5.Proofs
