module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Ordinary.Defs

public import Silmaril.Cerberus.Bmc.Cat.RC11.CoherenceSupport.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section
namespace Silmaril.Cerberus.Bmc.Cat.RC11

variable {n m : Nat} {e : Fin n ≃ Fin m} {x : Env n} {y : Env m}

private theorem vertex_mem {k : Nat} (a : Fin k) : a ∈ vertices k := List.mem_ofFn.mpr ⟨a,rfl⟩

theorem checkedSupport (ok : CoherenceSupport.check e x y = true) : CoherenceSupport e x y := by
  simp only [CoherenceSupport.check, Bool.and_eq_true] at ok
  refine ⟨fun a => beq_iff_eq.mp (List.all_eq_true.mp ok.1.1 a (vertex_mem a)), ?_, ?_⟩
  · intro s hs a ha
    have h := List.all_eq_true.mp (List.all_eq_true.mp ok.1.2 s hs) a (vertex_mem a)
    simpa [ha] using h
  · intro r hr a b ha hb
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok.2 r hr) a (vertex_mem a)) b (vertex_mem b)
    simpa [ha, hb] using h

private def On (e : Fin n ≃ Fin m) (x : Env n) (l : Matrix n) (r : Matrix m) :=
  ∀ a b, x.active a = true → x.active b = true → l a b = r (e a) (e b)

private def SetOn (e : Fin n ≃ Fin m) (x : Env n) (y : Env m) (s : SetExpr) :=
  ∀ a, x.active a = true → s.eval x a = s.eval y (e a)

private theorem setBase (h : CoherenceSupport e x y) (s : BaseSet)
    (hs : s ∈ coherenceSets ∨ s = .u ∨ s = .m) : SetOn e x y (.base s) := by
  intro a ha
  rcases hs with hmem | rfl | rfl
  · cases s <;> simp_all [coherenceSets, SetExpr.eval, Env.baseSet] <;> exact h.sets _ (by decide) a ha
  · rfl
  · simp only [SetExpr.eval, Env.baseSet, h.sets .r (by decide) a ha, h.sets .w (by decide) a ha]

private theorem setUnion (l r : SetExpr) (hl : SetOn e x y l) (hr : SetOn e x y r) :
    SetOn e x y (.union l r) := fun a ha => by simp [SetExpr.eval, hl a ha, hr a ha]

private theorem setInter (l r : SetExpr) (hl : SetOn e x y l) (hr : SetOn e x y r) :
    SetOn e x y (.inter l r) := fun a ha => by simp [SetExpr.eval, hl a ha, hr a ha]

private theorem setDiff (l r : SetExpr) (hl : SetOn e x y l) (hr : SetOn e x y r) :
    SetOn e x y (.diff l r) := fun a ha => by simp [SetExpr.eval, hl a ha, hr a ha]

private theorem setCompl (s : SetExpr) (hs : SetOn e x y s) :
    SetOn e x y (.compl s) := fun a ha => by simp [SetExpr.eval, hs a ha]

private theorem primOn (h : CoherenceSupport e x y) (r : BaseRel)
    (hr : r ∈ coherenceRelations ∨ r = .rfInv ∨ r = .id) : On e x (x.baseRel r) (y.baseRel r) := by
  intro a b ha hb
  rcases hr with hmem | rfl | rfl
  · cases r <;> simp_all [coherenceRelations, Env.baseRel] <;> exact h.relations _ (by decide) a b ha hb
  · exact h.relations .rf (by decide) b a hb ha
  · simp [Env.baseRel, e.apply_eq_iff_eq]

private theorem anyReindex (f : Fin n → Bool) (g : Fin m → Bool)
    (eq : ∀ a, f a = g (e a)) : (vertices n).any f = (vertices m).any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, vertex_mem, true_and]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨e a, (eq a).symm ▸ ha⟩
  · rintro ⟨b, hb⟩; exact ⟨e.symm b, by simpa [eq] using hb⟩

private theorem onSeq (h : CoherenceSupport e x y) {l k : Matrix n} {r z : Matrix m}
    (hl : On e x l r) (hk : On e x k z) :
    On e x ((SimpleExpr.seq (.ref l) (.ref k)).eval x id) ((SimpleExpr.seq (.ref r) (.ref z)).eval y id) := by
  intro a b ha hb
  simp only [SimpleExpr.eval, id_eq]
  apply anyReindex (e := e)
  intro v
  rw [← h.active v]
  cases hv : x.active v
  · rfl
  · rw [hl a v ha hv, hk v b hv hb]

private theorem guardFull (h : CoherenceSupport e x y) {l : Matrix n} {r : Matrix m}
    (agree : On e x l r) (a b : Fin n) : (l.guard x.active) a b = (r.guard y.active) (e a) (e b) := by
  simp only [Matrix.guard, ← h.active]
  cases ha : x.active a <;> cases hb : x.active b
  all_goals simp only [Bool.false_and, Bool.and_false, Bool.true_and]
  exact agree a b ha hb

private theorem onPlus {l : Matrix n} {r : Matrix m}
    (eq : ∀ a b, l a b = r (e a) (e b)) : On e x l.plus r.plus := by
  intro a b _ _
  apply Bool.eq_iff_iff.mpr
  rw [show l.plus a b = true ↔ _ from Matrix.plus_iff _ _ _,
      show r.plus (e a) (e b) = true ↔ _ from Matrix.plus_iff _ _ _]
  constructor
  · apply Relation.TransGen.lift e
    intro u v h
    change r (e u) (e v) = true
    rw [← eq u v]
    exact h
  · intro h
    have h' := Relation.TransGen.lift e.symm (r := r.Holds) (p := l.Holds) (fun u v h => by
      change r u v = true at h
      change l (e.symm u) (e.symm v) = true
      simpa [eq] using h) (e a) (e b) h
    simpa [Function.onFun] using h'

private theorem onStar (h : CoherenceSupport e x y) {l : Matrix n} {r : Matrix m}
    (eq : ∀ a b, l a b = r (e a) (e b)) :
    On e x (fun a b => (x.active a && decide (a = b)) || l.plus a b)
      (fun a b => (y.active a && decide (a = b)) || r.plus a b) := by
  intro a b ha hb
  simp [ha, ← h.active, e.apply_eq_iff_eq, onPlus (x := x) eq a b ha hb]

private theorem bindingOn {l : Expr (Matrix n)} {r : Expr (Matrix m)}
    (hd : l.prepare.1.1 = r.prepare.1.1) (tl : l.prepare.1.2 = r.prepare.1.2)
    (heads : SetOn e x y l.prepare.1.1) (tails : SetOn e x y l.prepare.1.2)
    (body : On e x (l.prepare.2.eval x id) (r.prepare.2.eval y id)) :
    On e x (l.evalBinding x id) (r.evalBinding y id) := by
  intro a b ha hb
  simp only [Expr.evalBinding, tabulate_apply, ← hd, ← tl, heads a ha, tails b hb, body a b ha hb]

private theorem onUnion {l k : Matrix n} {r z : Matrix m} (hl : On e x l r) (hk : On e x k z) :
    On e x (fun a b => l a b || k a b) (fun a b => r a b || z a b) :=
  fun a b ha hb => by simp only [hl a b ha hb, hk a b ha hb]

private theorem onDiff {l k : Matrix n} {r z : Matrix m} (hl : On e x l r) (hk : On e x k z) :
    On e x (fun a b => l a b && !(k a b)) (fun a b => r a b && !(z a b)) :=
  fun a b ha hb => by simp only [hl a b ha hb, hk a b ha hb]

private theorem onInter {l k : Matrix n} {r z : Matrix m} (hl : On e x l r) (hk : On e x k z) :
    On e x (fun a b => l a b && k a b) (fun a b => r a b && z a b) :=
  fun a b ha hb => by simp only [hl a b ha hb, hk a b ha hb]

private theorem onProd {s t : SetExpr} (hs : SetOn e x y s) (ht : SetOn e x y t) :
    On e x (fun a b => s.eval x a && t.eval x b) (fun a b => s.eval y a && t.eval y b) :=
  fun a b ha hb => by simp only [hs a ha, ht b hb]

private theorem onOptional {l : Matrix n} {r : Matrix m} (h : On e x l r) :
    On e x (fun a b => l a b || decide (a = b)) (fun a b => r a b || decide (a = b)) :=
  fun a b ha hb => by simp only [h a b ha hb, e.apply_eq_iff_eq]

private theorem onGuard (h : CoherenceSupport e x y) {l : Matrix n} {r : Matrix m}
    (agree : On e x l r) : On e x (l.guard x.active) (r.guard y.active) :=
  fun a b _ _ => guardFull h agree a b

-- Each equation reduces against the actual program, including its resolver
-- and preparation; these are not definitions of an alternate CAT program.
private abbrev named (η : Env n) (s : String) : SimpleExpr (Matrix n) := .ref (matrix η s)
private abbrev P {k : Nat} := @SimpleExpr.prim (Matrix k)
private abbrev S := SetExpr.base
private abbrev B (η : Env n) (z : Expr (Matrix n)) := z.evalBinding η id

local infixr:60 " |ᵣ " => SimpleExpr.union
local infixr:65 " ;ᵣ " => SimpleExpr.seq
local infixr:70 " &ᵣ " => SimpleExpr.inter
local infixr:65 " |ₛ " => SetExpr.union
local infixr:70 " &ₛ " => SetExpr.inter

private theorem namedSb (η : Env n) : matrix η "sb" =
    B η (.simple (P .po |ᵣ .prod (S .i) (.diff (S .m) (S .i)))) := rfl
private theorem namedRfStar (η : Env n) : matrix η "rfstar" = B η (.star (P .rf)) := rfl
private theorem namedRsPrime (η : Env n) : matrix η "rs_prime" =
    B η (.simple (.identity (S .w) ;ᵣ .optional (named η "sb" &ᵣ P .loc) ;ᵣ
      .identity (S .w &ₛ .compl (S .na)))) := rfl
private theorem namedRs (η : Env n) : matrix η "rs" =
    B η (.simple (named η "rs_prime" ;ᵣ named η "rfstar")) := rfl
private theorem namedSwPrime (η : Env n) : matrix η "sw_prime" =
    B η (.simple (.identity (S .rel |ₛ S .acqRel |ₛ S .sc) ;ᵣ named η "rs" ;ᵣ P .rf ;ᵣ
      .identity (S .r &ₛ .compl (S .na) &ₛ (S .acq |ₛ S .acqRel |ₛ S .sc)))) := rfl
private theorem namedSw (η : Env n) : matrix η "sw" = B η (.simple (named η "sw_prime" |ᵣ P .asw)) := rfl
private theorem namedHb (η : Env n) : matrix η "hb" = B η (.plus (named η "sb" |ᵣ named η "sw")) := rfl
private theorem namedMo (η : Env n) : matrix η "mo" = B η (.simple (P .co)) := rfl
private theorem namedFr (η : Env n) : matrix η "fr" = B η (.simple (.diff (P .rfInv ;ᵣ named η "mo") (P .id))) := rfl
private theorem namedEco (η : Env n) : matrix η "eco" = B η (.simple
    (P .rf |ᵣ named η "mo" |ᵣ named η "fr" |ᵣ named η "mo" ;ᵣ P .rf |ᵣ named η "fr" ;ᵣ P .rf)) := rfl

local macro "reduceBinding" : tactic => `(tactic|
  apply bindingOn <;> (first | rfl | simp only [Expr.prepare, SimpleExpr.bounds, BaseRel.bounds,
    allEvents, SimpleExpr.stripHead, SimpleExpr.stripTail, Expr.eval, SimpleExpr.eval, id_eq]))

local macro "solveSets" h:ident : tactic => `(tactic|
  repeat first
    | apply setBase $h <;> decide
    | apply setUnion
    | apply setInter
    | apply setDiff
    | apply setCompl)

local macro "bounds" h:ident : tactic => `(tactic|
  all_goals solveSets $h)

private theorem namedFhb (η : Env n) : matrix η "fhb" =
    B η (.simple (.identity (S .f &ₛ S .sc) ;ᵣ .optional (named η "hb"))) := rfl
private theorem namedHbf (η : Env n) : matrix η "hbf" =
    B η (.simple (.optional (named η "hb") ;ᵣ .identity (S .f &ₛ S .sc))) := rfl
private theorem namedPscBase (η : Env n) : matrix η "psc_base" =
    B η (.simple ((.identity (S .sc) |ᵣ named η "fhb") ;ᵣ named η "scb" ;ᵣ
      (.identity (S .sc) |ᵣ named η "hbf"))) := rfl
private theorem namedPscF (η : Env n) : matrix η "psc_f" =
    B η (.simple (.identity (S .f &ₛ S .sc) ;ᵣ
      (named η "hb" |ᵣ named η "hb" ;ᵣ named η "eco" ;ᵣ named η "hb") ;ᵣ
      .identity (S .f &ₛ S .sc))) := rfl
private theorem namedPsc (η : Env n) : matrix η "psc" =
    B η (.simple (named η "psc_base" |ᵣ named η "psc_f")) := rfl

private theorem namedSbOther (η : Env n) : matrix η "sb_neq_loc" =
    B η (.simple (.diff (named η "sb") (P .loc))) := rfl

private theorem namedScb (η : Env n) : matrix η "scb" = B η (.simple (scbBody η)) := rfl

private theorem namedExport (η : Env n) : exportedHb η = B η (.simple (named η "hb")) := rfl

private theorem namedConflict (η : Env n) : matrix η "conflict" = B η (.simple
    ((.prod (S .w) (S .u) |ᵣ .prod (S .u) (S .w)) &ᵣ P .loc)) := rfl

private theorem namedRace (η : Env n) : matrix η "race" = B η (.simple
    (P .ext &ᵣ (.diff (.diff (.diff (named η "conflict") (named η "hb")) (.inv (named η "hb")))
      (.prod (S .a) (S .a))))) := rfl

attribute [local irreducible] matrix

theorem conflictCell (η : Env n) (a b : Fin n) (ma : η.baseSet .m a = true) (mb : η.baseSet .m b = true) :
    matrix η "conflict" a b = (η.active a && η.active b && ((η.set .w a || η.set .w b) && η.rel .loc a b)) := by
  rw [namedConflict η]
  simp only [Env.baseSet] at ma mb
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, ma, mb, Env.baseSet, Expr.eval, SimpleExpr.eval, Matrix.guard, Env.baseRel,
    BaseRel.bounds, Bool.and_assoc]

theorem raceCell (η : Env n) (a b : Fin n) : matrix η "race" a b = (η.active a && η.active b &&
    (η.rel .ext a b && (((matrix η "conflict" a b && !matrix η "hb" a b) && !matrix η "hb" b a) &&
      !(η.set .a a && η.set .a b)))) := by
  rw [namedRace η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, Expr.eval, SimpleExpr.eval, Matrix.guard, Env.baseRel,
    BaseRel.bounds]

theorem exportHb (η : Env n) : exportedHb η = (matrix η "hb").guard η.active := by
  rw [namedExport]
  funext a b
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, Expr.eval, SimpleExpr.eval]

theorem hbPlus (η : Env n) : matrix η "hb" =
    (Matrix.guard (fun a b => matrix η "sb" a b || matrix η "sw" a b) η.active).plus := by
  rw [namedHb η]
  funext a b
  simp [Expr.evalBinding, Expr.prepare, tabulate, SetExpr.eval, Env.baseSet, allEvents, Expr.eval, SimpleExpr.eval]

theorem swCell (η : Env n) (a b : Fin n) : matrix η "sw" a b =
    (η.active a && η.active b && (matrix η "sw_prime" a b || η.rel .asw a b)) := by
  rw [namedSw η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, BaseRel.bounds, Env.baseRel]

theorem sbCell (η : Env n) (a b : Fin n) : matrix η "sb" a b =
    (η.active a && η.active b && (η.rel .po a b || (η.set .i a && η.baseSet .m b && !η.set .i b))) := by
  rw [namedSb η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, BaseRel.bounds,
    Env.baseRel, Bool.and_assoc]

theorem swPrimeEmpty (η : Env n) (a b : Fin n) (no : (η.set .rel a || η.set .acqRel a || η.set .sc a) = false) :
    matrix η "sw_prime" a b = false := by
  rw [namedSwPrime η]
  have split : η.set .rel a = false ∧ η.set .acqRel a = false ∧ η.set .sc a = false := by
    simpa [and_assoc] using no
  obtain ⟨rel, acqRel, sc⟩ := split
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SetExpr.eval, Env.baseSet, tabulate, rel, acqRel, sc]

theorem moCell (η : Env n) (a b : Fin n) : matrix η "mo" a b =
    (η.active a && η.active b && η.set .w a && η.set .w b && η.rel .co a b) := by
  rw [namedMo η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, SimpleExpr.eval, Expr.eval, Matrix.guard, BaseRel.bounds, Env.baseRel,
    Bool.and_assoc, Bool.and_left_comm]

theorem frCell (η : Env n) (a b : Fin n) : matrix η "fr" a b =
    (η.active a && η.active b && η.set .r a &&
      (((vertices n).any fun j => η.active j && η.rel .rf j a && matrix η "mo" j b) && decide (a ≠ b))) := by
  rw [namedFr η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, BaseRel.bounds, Env.baseRel,
    Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem rfStarCell (η : Env n) (a b : Fin n) : matrix η "rfstar" a b =
    (η.active a && decide (a = b) || ((η.rel .rf).guard η.active).plus a b) := by
  rw [namedRfStar η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.eval, Expr.eval, tabulate, Env.baseRel, SetExpr.eval,
    allEvents, Env.baseSet]

theorem rsPrimeCut (η : Env n) (a b : Fin n)
    (h : η.active b = false ∨ η.set .w b = false ∨ η.set .na b = true) :
    matrix η "rs_prime" a b = false := by
  rw [namedRsPrime η]
  rcases h with h | h | h <;>
    simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
      tabulate, SetExpr.eval, Env.baseSet, allEvents, Expr.eval, Matrix.guard, h]

theorem rsCell (η : Env n) (a b : Fin n) : matrix η "rs" a b =
    (η.active a && η.active b && (vertices n).any fun j =>
      η.active j && matrix η "rs_prime" a j && matrix η "rfstar" j b) := by
  rw [namedRs η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, Expr.eval, SimpleExpr.eval, Matrix.guard]

theorem ecoCell (η : Env n) (a b : Fin n) : matrix η "eco" a b =
    ((ecoBody η).eval η id).guard η.active a b := by
  rw [namedEco η]
  simp [Expr.evalBinding, Expr.prepare, ecoBody, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, Expr.eval, BaseRel.bounds]

theorem scbCell (η : Env n) (a b : Fin n) : matrix η "scb" a b =
    ((scbBody η).eval η id).guard η.active a b := by
  rw [namedScb η]
  simp [Expr.evalBinding, Expr.prepare, scbBody, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, Expr.eval, BaseRel.bounds]

theorem sbOtherCell (η : Env n) (a b : Fin n) : matrix η "sb_neq_loc" a b =
    (η.active a && η.active b && (matrix η "sb" a b && !η.rel .loc a b)) := by
  rw [namedSbOther η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, Env.baseRel]

theorem hbfEmpty (η : Env n) (a b : Fin n) (cut : η.active b = false ∨ η.set .sc b = false) :
    matrix η "hbf" a b = false := by
  rw [namedHbf η]
  rcases cut with h | h <;>
    simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
      tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, h]

theorem fhbInactive (η : Env n) (a b : Fin n) (inactive : η.active a = false) :
    matrix η "fhb" a b = false := by
  rw [namedFhb η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, inactive]

theorem fhbEmpty (η : Env n) (a b : Fin n) (noSC : η.set .sc a = false) : matrix η "fhb" a b = false := by
  rw [namedFhb η]
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, noSC]

set_option maxHeartbeats 600000 in
theorem pscEmpty (η : Env n) (noSC : ∀ a, η.active a = true → η.set .sc a = false)
    (a b : Fin n) : (matrix η "psc").guard η.active a b = false := by
  cases ha : η.active a <;> cases hb : η.active b <;> simp only [Matrix.guard, ha, hb, Bool.false_and,
    Bool.and_false, Bool.true_and]
  rw [namedPsc η]
  simp only [named]
  rw [namedPscBase η, namedPscF η]
  have hsc := noSC a ha
  simp [named, Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, ha, hb, hsc]
  intro j _ hj
  rw [namedFhb η] at hj
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    tabulate, SetExpr.eval, Env.baseSet, allEvents, SimpleExpr.eval, Expr.eval, Matrix.guard, ha, hsc] at hj

set_option maxHeartbeats 600000 in
private theorem cone (h : CoherenceSupport e x y) :
    On e x (matrix x "hb") (matrix y "hb") ∧ On e x (matrix x "eco") (matrix y "eco") ∧
    On e x (matrix x "sb") (matrix y "sb") ∧ On e x (matrix x "fr") (matrix y "fr") ∧
    On e x (matrix x "mo") (matrix y "mo") := by
  have sbEq : On e x (matrix x "sb") (matrix y "sb") := by
    rw [namedSb x, namedSb y]
    reduceBinding
    bounds h
    exact onGuard h (onUnion (primOn h .po (by decide))
      (onProd (setBase h .i (by decide)) (setDiff _ _ (setBase h .m (by decide)) (setBase h .i (by decide)))))
  have rfstarEq : On e x (matrix x "rfstar") (matrix y "rfstar") := by
    rw [namedRfStar x, namedRfStar y]
    reduceBinding
    bounds h
    apply onStar h
    exact guardFull h (primOn h .rf (by decide))
  have rsPrimeEq : On e x (matrix x "rs_prime") (matrix y "rs_prime") := by
    rw [namedRsPrime x, namedRsPrime y]
    reduceBinding
    bounds h
    exact onGuard h (onOptional (onInter sbEq (primOn h .loc (by decide))))
  have rsEq : On e x (matrix x "rs") (matrix y "rs") := by
    rw [namedRs x, namedRs y]
    reduceBinding
    bounds h
    exact onGuard h (onSeq h rsPrimeEq rfstarEq)
  have swPrimeEq : On e x (matrix x "sw_prime") (matrix y "sw_prime") := by
    rw [namedSwPrime x, namedSwPrime y]
    reduceBinding
    bounds h
    exact onGuard h (onSeq h rsEq (primOn h .rf (by decide)))
  have swEq : On e x (matrix x "sw") (matrix y "sw") := by
    rw [namedSw x, namedSw y]
    reduceBinding
    bounds h
    exact onGuard h (onUnion swPrimeEq (primOn h .asw (by decide)))
  have moEq : On e x (matrix x "mo") (matrix y "mo") := by
    rw [namedMo x, namedMo y]
    reduceBinding
    bounds h
    exact onGuard h (primOn h .co (by decide))
  have frEq : On e x (matrix x "fr") (matrix y "fr") := by
    rw [namedFr x, namedFr y]
    reduceBinding
    bounds h
    exact onGuard h (onDiff (onSeq h (primOn h .rfInv (by decide)) moEq) (primOn h .id (by decide)))
  constructor
  · rw [namedHb x, namedHb y]
    reduceBinding
    bounds h
    apply onPlus
    exact guardFull h (onUnion sbEq swEq)
  · refine ⟨?_,sbEq,frEq,moEq⟩
    rw [namedEco x, namedEco y]
    reduceBinding
    bounds h
    have rf := primOn h .rf (by decide)
    exact onGuard h (onUnion rf (onUnion moEq (onUnion frEq (onUnion (onSeq h moEq rf) (onSeq h frEq rf)))))

theorem coherenceReindex (h : CoherenceSupport e x y) (a b : Fin n) :
    coherence x a b = coherence y (e a) (e b) :=
  guardFull h (onSeq h (cone h).1 (cone h).2.1) a b

theorem atomic1Reindex (h : CoherenceSupport e x y) (a b : Fin n) :
    (matrix x "eco").guard x.active a b = (matrix y "eco").guard y.active (e a) (e b) :=
  guardFull h (cone h).2.1 a b

theorem atomic2Reindex (h : CoherenceSupport e x y) (a b : Fin n) :
    atomicityTwo x a b = atomicityTwo y (e a) (e b) :=
  guardFull h (onSeq h (cone h).2.2.2.1 (cone h).2.2.2.2) a b

theorem sbRfReindex (h : CoherenceSupport e x y) (a b : Fin n) :
    sbRf x a b = sbRf y (e a) (e b) :=
  guardFull h (onUnion (cone h).2.2.1 (primOn h .rf (by decide))) a b

theorem coherenceIff (h : CoherenceSupport e x y) :
    (∀ a, ¬ (coherence x).Holds a a) ↔ ∀ b, ¬ (coherence y).Holds b b := by
  constructor
  · intro hx b
    simpa only [Matrix.Holds, coherenceReindex h, e.apply_symm_apply] using hx (e.symm b)
  · intro hy a
    simpa only [Matrix.Holds, coherenceReindex h] using hy (e a)

end Silmaril.Cerberus.Bmc.Cat.RC11
