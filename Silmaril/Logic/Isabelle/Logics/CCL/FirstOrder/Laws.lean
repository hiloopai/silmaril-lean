module

public import Silmaril.Logic.Isabelle.Logics.CCL.FirstOrder.Defs

/-! # CCL source rule instances over Isabelle/FOL -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

open Computational

/-- Ground instances for program and set arguments. Predicates and maps are schematic.
The bound variables of extensionality, monotonicity and abstraction remain quantified. -/
inductive Law : FOL.Formula 0 → Prop where
  | collect (x n) : Law ((member x (.collect n)).iff (pred (Symbol.test n) (quote x)))
  | extension (a b) : Law ((setEq a b).iff (.all
      ((mem (.var 0) (quoteSet a)).iff (mem (.var 0) (quoteSet b)))))
  | empty (x) : Law ((member x .empty).neg)
  | singleton (x y) : Law ((member x (.singleton y)).iff (equal x y))
  | cup (x a b) : Law ((member x (.cup a b)).iff (.disj (member x a) (member x b)))
  | cap (x a b) : Law ((member x (.cap a b)).iff (.conj (member x a) (member x b)))
  | compl (x a) : Law ((member x (.map .compl a)).iff (member x a).neg)
  | lfp_def (x f) : Law ((member x (.lfp f)).iff (.all
      (.imp (subset (mapSet f (.var 0)) (.var 0)) (mem (quote x) (.var 0)))))
  | gfp_def (x f) : Law ((member x (.gfp f)).iff (.ex
      (.conj (subset (.var 0) (mapSet f (.var 0))) (mem (quote x) (.var 0)))))
  | lfp_tarski (f) : Law (.imp (mono f) (setEq (.lfp f) (.map f (.lfp f))))
  | gfp_tarski (f) : Law (.imp (mono f) (setEq (.gfp f) (.map f (.gfp f))))
  | induct (x f a) : Law (.imp (member x (.lfp f)) (.imp (mono f)
      (.imp (included (.map f (.cap (.lfp f) a)) a) (member x a))))
  | coinduct (x f a) : Law (.imp (member x a) (.imp (included a (.map f a)) (member x (.gfp f))))
  | coinduct2 (x f a) : Law (.imp (member x a) (.imp (included a (.cup (.map f a) (.gfp f)))
      (.imp (mono f) (member x (.gfp f)))))
  | coinduct3 (x f a) : Law (.imp (member x a) (.imp (included a (.map f (.closure f a)))
      (.imp (mono f) (member x (.gfp f)))))
  | generator (q a s t) :
      Law ((member (.pair s t) (.map (.gen q) a)).iff (CCL.generator q a s t))
  | gen_mono (q) : Law (mono (.gen q))
  | gen_bit (q a b) : Law (member (.pair (.bit b) (.bit b)) (.map (.gen q) a))
  | gen_pair (q a x y x' y') :
      Law (.imp (member (.pair x x') a) (.imp (member (.pair y y') a)
        (member (.pair (.pair x y) (.pair x' y')) (.map (.gen q) a))))
  | gen_lam (q a f c h e) : Law (.imp (.all (mem
      (binary (Symbol.body (.pair .x .y) .tt) (call f c (.var 0)) (call h e (.var 0)))
      (quoteSet a))) (member (.pair (.lam f c) (.lam h e)) (.map (.gen q) a)))
  | po_bot (a t) : Law (member (.pair .bot t) (.map (.gen false) a))
  | eq_bot (a) : Law (member (.pair .bot .bot) (.map (.gen true) a))
  | po_refl (t) : Law (po t t)
  | po_trans (s t u) : Law (.imp (po s t) (.imp (po t u) (po s u)))
  | po_cong (b : Body) (c s t) : Law (.imp (po s t) (po (b.call c s) (b.call c t)))
  | po_abstractn (f c h e) : Law (.imp (.all (less (call f c (.var 0)) (call h e (.var 0))))
      (po (.lam f c) (.lam h e)))
  | eq_iff (s t) : Law ((equal s t).iff (.conj (po s t) (po t s)))
  | PO_iff (s t) : Law ((po s t).iff (member (.pair s t) (.gfp (.gen false))))
  | EQ_iff (s t) : Law ((equal s t).iff (member (.pair s t) (.gfp (.gen true))))
  | caseB (v : Value) (d e p l c) : Law (equal (.cases v.term d e p l c) (v.select d e p l c))
  | caseBbot (d e p l c) : Law (equal (.cases .bot d e p l c) .bot)
  | apply_def (f x) : Law (equal (.app f x) (f.applyDef x))
  | applyB (b c x) : Law (equal (.app (.lam b c) x) (b.call c x))
  | distinct (v : Value) : Law (equal v.term .bot).neg
  | minimal (t) : Law (po .bot t)

/-- Set comprehension in an arbitrary scope. Equality of a free program or
set variable uses just its own coordinate of the shared FOL carrier. -/
inductive Collection {k : ℕ} : FOL.Formula k → Prop where
  | project (x a) : Collection ((mem x a).iff (mem (CCL.project x) a))
  | collect (x n) : Collection ((mem x (quoteSet (.collect n))).iff (pred (Symbol.test n) x))
  | extension (a b) : Collection ((FOL.Formula.eq (mapSet .id a) (mapSet .id b)).iff
      (.all ((mem (.var 0) a.shift).iff (mem (.var 0) b.shift))))
  | empty (x) : Collection ((mem x (quoteSet .empty)).neg)
  | singleton (x y) : Collection ((mem x (quoteSet (.singleton y))).iff (.eq (CCL.project x) (quote y)))
  | cup (x a b) : Collection ((mem x (binary Symbol.cup a b)).iff (.disj (mem x a) (mem x b)))
  | cap (x a b) : Collection ((mem x (binary Symbol.cap a b)).iff (.conj (mem x a) (mem x b)))
  | compl (x a) : Collection ((mem x (mapSet .compl a)).iff (mem x a).neg)
  | lfp (x f) : Collection ((mem x (quoteSet (.lfp f))).iff (.all
      (.imp (subset (mapSet f (.var 0)) (.var 0)) (mem x.shift (.var 0)))))
  | gfp (x f) : Collection ((mem x (quoteSet (.gfp f))).iff (.ex
      (.conj (subset (.var 0) (mapSet f (.var 0))) (mem x.shift (.var 0)))))
  | closure (x f a) : Collection ((mem x (quoteSet (.closure f a))).iff (.all
      (.imp (subset (binary Symbol.cup (binary Symbol.cup (mapSet f (.var 0)) (quoteSet a))
        (quoteSet (.gfp f))) (.var 0)) (mem x.shift (.var 0)))))

/-- No rule infers an object equality from an evaluation. The four cases
of `Value.select` implement the four caseV rules. -/
inductive Extra : Rules where
  | law {p} : Law p → Extra [] (seq p)
  | collection {k} {p : FOL.Formula k} : Collection p → Extra [] (seq p)
  | value (v : Value) : Extra [] (evaluation v.term v)
  | cases (t d e p l c v w) : Extra [evaluation t v, evaluation (v.select d e p l c) w]
      (evaluation (.cases t d e p l c) w)
  | app (f x b c w) : Extra [evaluation f (.lam b c), evaluation (b.call c x) w]
      (evaluation (.app f x) w)

abbrev system := extend Extra
abbrev sat (m : Model) (j : FOL.Seq) := j.ValidIn (firstOrder m)

end Silmaril.Logic.Isabelle.Logics.CCL
