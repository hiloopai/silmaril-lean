module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Adequacy.Thms
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Adequacy
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Kleisli.Agreement

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
open CategoryTheory
open Typed Concrete
open scoped Elgot.Nondet

variable {A N P T W : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j o s : Shape T} {xs ys ws : Code A N P}
  {m : Type → Type} [Monad m] [LawfulMonad m] [Elgot.Iterate m] [Elgot.LawfulElgotMonad m]
  (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)
  {raw : Effects.HandlerM m A P W} {h : Prefix S (StateT W m)}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "L" => Layout.lift (stackLayout S) (J (StateT W m))
local notation "M" => model rules.test h

private def Matches (raw : Effects.HandlerM m A P W) (ws : Code A N P) (p : (L).Arrow i o) :=
  ∀ (x : Stack S i) w, Denotation.code rules raw ws ⟨x.val, w⟩ =
    reply <$> (show StateT W m (Stack S o) from p.of x).run w

omit [Elgot.LawfulElgotMonad m] in
private theorem same {p q : (L).Arrow i o}
    (hp : Matches rules raw ws p) (hq : Matches rules raw ws q) : p = q := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x w
  exact reply_inj ((hp x w).symm.trans (hq x w))

private theorem skip : Matches rules raw [] (𝟙 ((L).obj i)) := by
  intro x w
  change _ = reply <$> (pure (x, w) : m _)
  simp [reply]

private theorem seq {p : (L).Arrow i j} {q : (L).Arrow j o}
    (hp : Matches rules raw xs p) (hq : Matches rules raw ys q) :
    Matches rules raw (xs ++ ys) (p ≫ q) := by
  intro x w
  rw [Denotation.code_append, hp, Concrete.Proofs.comp_apply]
  simp only [StateT.run_bind, ← bind_pure_comp, bind_assoc, pure_bind, reply, Denotation.after]
  congr 1
  funext y
  rw [hq]
  exact (bind_pure_comp _ _).symm

private theorem literal (a : A) : Matches rules raw [.lit a] ((M).algebra.lit a i) := by
  intro x w
  erw [Concrete.Proofs.lit_of]
  simp [Denotation.code_lit, reply, Stack.push]

private theorem primitive (hm : Realizes raw h) {p : P} (hp : PrimType S p i o) :
    Matches rules raw [.prim p] ((M).algebra.prim p hp) := by
  intro x w
  erw [Concrete.Proofs.prim_of]
  rw [Denotation.code_prim, hm p _ _ hp]
  simp [← bind_pure_comp, bind_assoc, Denotation.after, reply]

private theorem call {p : (L).Arrow i o} {n : N}
    (found : rules.dict n = some ws) (hp : Matches rules raw ws p) :
    Matches rules raw [.call n] p := by
  intro x w
  change Denotation.calls rules raw n _ = _
  rw [Denotation.calls_unfold, found]
  exact hp x w

private theorem branch {l r : N} {t : T} (ok : S.flag t) {p q : (L).Arrow i o}
    (hp : Matches rules raw [.call l] p) (hq : Matches rules raw [.call r] q) :
    Matches rules raw [.branch l r] ((M).algebra.branch ok p q) := by
  intro x w
  rw [Concrete.branch_pop, ← Data.cons_pop x]
  generalize x.pop = pair
  obtain ⟨a, rest⟩ := pair
  rw [Denotation.code_branch]
  have hk : Denotation.after (Denotation.code rules raw []) = pure := by
    funext r
    cases r <;> simp [Denotation.after]
  simp only [Data.cons, Stack.pop, hk, bind_pure]
  cases ht : rules.test a.val
  · exact hq rest w
  · exact hp rest w

private theorem finite (hm : Realizes raw h) (p : Finite S rules.dict ws i o) :
    Matches rules raw ws ((M).denote p) := by
  induction p with
  | skip => exact skip rules
  | seq f g hf hg => exact seq rules hf hg
  | lit a => exact literal rules a
  | prim hp => exact primitive rules hm hp
  | call found _ ih => exact call rules found ih
  | branch ok _ _ hl hr => exact branch rules ok hl hr

theorem finite_code (hm : Realizes raw h) (p : Finite S rules.dict ws i o) (x : Stack S i) (w : W) :
    Denotation.code rules raw ws ⟨x.val, w⟩ = reply <$> (p.denote rules.test (handler h) x).run w := by
  rw [← Concrete.agreement]
  exact finite rules hm p x w

theorem meaning_finite (hm : Realizes raw h) (f : HasType S sig ws i o)
    (p : Finite S rules.dict ws i o) :
    meaning rules b h f = (M).denote p :=
  same rules (code_eq rules b hm f) (finite rules hm p)

private theorem name (hm : Realizes raw h) {n : N} (hp : CallType sig n i o) :
    Matches rules raw [.call n] ((L).instantiate (names rules b h n) hp) := by
  obtain ⟨e, ok, u, rfl, rfl⟩ := hp
  change Matches rules raw [.call n] ((L).frame u (meaning rules b h (b.typing n e ok)))
  rw [← meaning_frame rules b hm]
  exact call rules (b.found n e ok) (code_eq rules b hm _)

private theorem instr (hm : Realizes raw h) {w : Word A N P} (p : Instruction S sig w i o) :
    Matches rules raw [w] ((M).instruction (names rules b h) p) := by
  cases p with
  | lit a => exact literal rules a
  | prim hp => exact primitive rules hm hp
  | call hp => exact name rules b hm hp
  | branch ok l r => exact branch rules ok (name rules b hm l) (name rules b hm r)

theorem meaning_code (hm : Realizes raw h) (f : HasType S sig ws i o) :
    meaning rules b h f = (M).code (names rules b h) f := by
  apply same rules (code_eq rules b hm f)
  induction f with
  | nil => exact skip rules
  | cons w p ih => exact seq rules (instr rules b hm w) ih

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
