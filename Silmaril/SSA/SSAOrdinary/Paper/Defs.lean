module

public import Silmaril.SSA.SSASharing.Thms

/-!
# Ghalayini and Krishnaswami's ANF and SSA rules in the two-effect calculus

See *The Denotational Semantics of SSA*, Figures 23–25 and equations
19, 20 and 28. The syntax and the iteration clause come from Neel
Krishnaswami's `lean/SSA/Ord/Strict.lean`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Ord.Paper

variable {S : Sig} {Γ Δ L N : Ctx S} {ε : Eff} {A : S.Ty}

def isVar : Tm S ε Γ A → Bool
  | .var _ => true
  | _ => false

/-- Figure 23. Even the arguments of pure constructors must be variables. -/
def atomic : Tm S ε Γ A → Bool
  | .var _ | .unit => true
  | .pop _ a | .eop _ a | .inl a | .inr a | .abort a => isVar a
  | .pair a b => isVar a && isVar b
  | _ => false

/-- Figures 24 and 25 admit any atomic binary RHS. Equation 19
always names it first, so the generated binary RHS is a variable. -/
def binaryRhs (named : Bool) (a : Tm S ε Γ A) : Bool :=
  if named then isVar a else atomic a

def NormalForm (named : Bool) {Γ L : Ctx S} : Rgn S Γ L → Prop
  | .br _ a => isVar a
  | .let_ a r => atomic a ∧ NormalForm named r
  | .letpair a r => binaryRhs named a ∧ NormalForm named r
  | .case a r s => isVar a ∧ NormalForm named r ∧ NormalForm named s
  | .wh _ r W => NormalForm named r ∧ ∀ ⦃A⦄ x, NormalForm named (W (A := A) x)

abbrev Normal (r : Rgn S Γ L) := NormalForm false r

/-- Figure 25 allows nested cases of terminators. Abort is a unary RHS. -/
def Terminator {Γ L : Ctx S} : Rgn S Γ L → Prop
  | .br _ a => isVar a
  | .case a r s => isVar a ∧ Terminator r ∧ Terminator s
  | _ => False

/-- Each basic block ends in a terminator with one group, possibly empty. -/
def BasicForm (named : Bool) {Γ L : Ctx S} : Rgn S Γ L → Prop
  | .let_ a r => atomic a ∧ BasicForm named r
  | .letpair a r => binaryRhs named a ∧ BasicForm named r
  | .wh _ t W => Terminator t ∧ ∀ ⦃A⦄ x, BasicForm named (W (A := A) x)
  | _ => False

abbrev Basic (r : Rgn S Γ L) := BasicForm false r

/-- Prioritize the atomic clause over the recursive operand clauses. -/
def prefer (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Rgn S (A :: Δ) L)
    (fallback : Rgn S Δ L) : Rgn S Δ L :=
  if atomic a then .let_ (a.ren ρ) r else fallback

/-- Equation 20. The renaming accounts for the fresh names introduced
in the continuation. The final clause extends the paper with iteration. -/
def name : {ε : Eff} → {Γ Δ L : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Ren Γ Δ →
    Rgn S (A :: Δ) L → Rgn S Δ L
  | ε, _, _, _, _, .var x, ρ, r => .let_ (.var (ε := ε) (ρ x)) r
  | ε, _, _, _, _, .unit, _, r => .let_ (.unit (ε := ε)) r
  | ε, _, _, _, _, .pop p a, ρ, r => prefer (.pop p a) ρ r <|
      name a ρ (.let_ (.pop p (.var (ε := ε) .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .eop f a, ρ, r => prefer (.eop f a) ρ r <|
      name a ρ (.let_ (.eop f (.var .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .let_ a b, ρ, r => name a ρ (name b ρ.lift (r.ren Ren.wk.lift))
  | ε, _, _, _, _, .pair a b, ρ, r => prefer (.pair a b) ρ r <|
      name a ρ (name b (ρ.comp Ren.wk)
        (.let_ (.pair (.var (ε := ε) (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)))
  | _, _, _, _, _, .letpair a b, ρ, r =>
      name a ρ (.letpair (.var (ε := .pure) .z)
        (name b (ρ.comp Ren.wk).lift.lift (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)))
  | ε, _, _, _, _, .inl a, ρ, r => prefer (.inl a) ρ r <|
      name a ρ (.let_ (.inl (.var (ε := ε) .z)) (r.ren Ren.wk.lift))
  | ε, _, _, _, _, .inr a, ρ, r => prefer (.inr a) ρ r <|
      name a ρ (.let_ (.inr (.var (ε := ε) .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .case a b c, ρ, r =>
      name a ρ (.case (.var (ε := .pure) .z)
        (name b (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift))
        (name c (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift)))
  | ε, _, _, _, _, .abort a, ρ, r => prefer (.abort a) ρ r <|
      name a ρ (.let_ (.abort (.var (ε := ε) .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .iter (A := A) a b, ρ, r =>
      name a ρ (.wh [A] (.br .z (.var .z)) fun _ x =>
        match x with
        | .z => name b (ρ.comp Ren.wk).lift
            (.case (.var (ε := .pure) .z)
              ((r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).lren (Ren.appR [A]))
              (.br .z (.var .z))))

abbrev anfLet (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) := name a (Ren.id Γ) r

/-- Equation 19, including the traversal of every where-group. -/
def anf {Γ L : Ctx S} : Rgn S Γ L → Rgn S Γ L
  | .br ℓ a => anfLet a (.br ℓ (.var .z))
  | .let_ a r => anfLet a (anf r)
  | .letpair a r => anfLet a (.letpair (.var (ε := .pure) .z) ((anf r).ren Ren.wk.lift.lift))
  | .case a r s =>
      anfLet a (.case (.var (ε := .pure) .z) ((anf r).ren Ren.wk.lift) ((anf s).ren Ren.wk.lift))
  | .wh N r W => .wh N (anf r) fun _ x => anf (W x)

/-- Number of cases and where-groups at region level, including all siblings.
Re-running ANF on a Figure 24 region preserves this count. -/
def controls {Γ L : Ctx S} : Rgn S Γ L → Nat
  | .br .. => 0
  | .let_ _ r | .letpair _ r => controls r
  | .case _ s t => 1 + controls s + controls t
  | .wh N r W => 1 + controls r + Sharing.blockSum N (fun _ i => controls (W i))

/-! ## The accumulator in equation 28 -/

def empty : Blocks S Γ L [] := fun _ i => nomatch i

/-- Inner blocks may refer to outer blocks. Outer blocks cannot see the new labels. -/
def appendGroup {M : Ctx S} (W : Blocks S Γ L N) (U : Blocks S Γ (N ++ L) M) :
    Blocks S Γ L (M ++ N) :=
  Rgn.catBlocks (fun _ i => (W i).lren (Ren.appR M)) U

/-- Fresh branch labels, in left-to-right order. -/
def arms {B : S.Ty} (s : Rgn S (A :: Γ) L) (t : Rgn S (B :: Γ) L) : Blocks S Γ L [A, B]
  | _, .z => s.lren (Ren.appR [A, B])
  | _, .s .z => t.lren (Ren.appR [A, B])

def branch {B : S.Ty} (e : Tm S ε Γ (.sum A B)) : Rgn S Γ ([A, B] ++ L) :=
  .case e (.br .z (.var .z)) (.br (.s .z) (.var .z))

/-- Graph of the printed SSAa rules. Both rules for a case that is already
a terminator are allowed. Recursive calls to SSA run ANF again. -/
inductive Collect (S : Sig) : {Γ L : Ctx S} → (N : Ctx S) →
    Rgn S Γ (N ++ L) → Blocks S Γ L N → Rgn S Γ L → Prop
  | term {Γ L N : Ctx S} {τ : Rgn S Γ (N ++ L)} {W : Blocks S Γ L N} :
      Terminator τ → Collect S N τ W (.wh N τ W)
  | let_ {Γ L N : Ctx S} {ε : Eff} {A : S.Ty} (a : Tm S ε Γ A)
      {r : Rgn S (A :: Γ) (N ++ L)} {W : Blocks S Γ L N} {s : Rgn S (A :: Γ) L} :
      Collect S N r (fun _ i => (W i).ren Ren.wk.lift) s →
      Collect S N (.let_ a r) W (.let_ a s)
  | letpair {Γ L N : Ctx S} {ε : Eff} {A B : S.Ty} (a : Tm S ε Γ (.prod A B))
      {r : Rgn S (B :: A :: Γ) (N ++ L)} {W : Blocks S Γ L N} {s : Rgn S (B :: A :: Γ) L} :
      Collect S N r (fun _ i => (W i).ren (Ren.wk.comp Ren.wk).lift) s →
      Collect S N (.letpair a r) W (.letpair a s)
  | case_ {Γ L N : Ctx S} {ε : Eff} {A B : S.Ty} (a : Tm S ε Γ (.sum A B))
      {s s' : Rgn S (A :: Γ) (N ++ L)} {t t' : Rgn S (B :: Γ) (N ++ L)} {W : Blocks S Γ L N} :
      Collect S [] (anf s) empty s' → Collect S [] (anf t) empty t' →
      Collect S N (.case a s t) W
        (.wh ([A, B] ++ N) ((branch a).lren (Ren.assocInv [A, B])) (appendGroup W (arms s' t')))
  | wh {Γ L M N : Ctx S} {r : Rgn S Γ (M ++ (N ++ L))}
      {V U : Blocks S Γ (N ++ L) M} {W : Blocks S Γ L N} {s : Rgn S Γ L} :
      (∀ ⦃A⦄ (i : Var M A), Collect S [] (anf (V i)) empty (U i)) →
      Collect S (M ++ N) (r.lren (Ren.assocInv M)) (appendGroup W U) s →
      Collect S N (.wh M r V) W s

/-- SSA first normalizes the input and starts with an empty accumulator. -/
abbrev Compiles (r s : Rgn S Γ L) := Collect S [] (anf r) empty s

/-! ## Reading the result as ordinary SSA (§4.2d) -/

/-- Project a typed variable operand. -/
def operand (a : Tm S ε Γ A) (h : isVar a) : Var Γ A := by
  cases a <;> first | contradiction | assumption

/-- The abort RHS terminates the block and discards the whole continuation. -/
def bindAtomic : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} →
    (a : Tm S ε Γ A) → atomic a → SRgn S (A :: Γ) L → SRgn S Γ L
  | _, _, _, .var x, _, r => .let_ (.var x) r
  | _, _, _, .unit, _, r => .let_ .unit r
  | _, _, _, .pop p v, h, r => .pop p (.var (operand v h)) r
  | _, _, _, .eop f v, h, r => .eop f (.var (operand v h)) r
  | _, _, _, .pair v w, h, r =>
    .let_ (.pair (.var (operand v (Bool.and_eq_true_iff.mp h).1))
      (.var (operand w (Bool.and_eq_true_iff.mp h).2))) r
  | _, _, _, .inl v, h, r => .let_ (.inl (.var (operand v h))) r
  | _, _, _, .inr v, h, r => .let_ (.inr (.var (operand v h))) r
  | _, _, _, .abort v, h, _ => .tmr [] (.abort (.var (operand v h))) fun _ i => nomatch i
  | _, _, _, .let_ .., h, _ | _, _, _, .letpair .., h, _
  | _, _, _, .case .., h, _ | _, _, _, .iter .., h, _ => by contradiction

def readTerm : {Γ L : Ctx S} → (r : Rgn S Γ L) → Terminator r → Tmr S Γ L
  | _, _, .br i a, h => .br i (.var (operand a h))
  | _, _, .case a r s, h => .case (.var (operand a h.1)) (readTerm r h.2.1) (readTerm s h.2.2)
  | _, _, .let_ .., h | _, _, .letpair .., h | _, _, .wh .., h => h.elim

/-- Convert a generated block tree, retaining its bindings and group order
except for the continuations discarded by abort. -/
def adjust : {Γ L : Ctx S} → (s : Rgn S Γ L) → BasicForm true s → SRgn S Γ L
  | _, _, .let_ a r, h => bindAtomic a h.1 (adjust r h.2)
  | _, _, .letpair a r, h => .letpair (.var (operand a h.1)) (adjust r h.2)
  | _, _, .wh N t W, h => .tmr N (readTerm t h.1) fun _ i => adjust (W i) (h.2 i)
  | _, _, .br .., h | _, _, .case .., h => h.elim

end SSA.Ord.Paper
