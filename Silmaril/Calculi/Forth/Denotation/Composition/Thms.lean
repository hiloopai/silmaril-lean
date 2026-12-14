module

public import Silmaril.Calculi.Forth.Denotation.Defs
public import Silmaril.Calculi.Forth.Denotation.Instructions.Thms
import Silmaril.Proofs.Calculi.Forth.Denotation.Composition

/-! # Sequencing and recursive dictionary equations -/

public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects Elgot

universe v
variable {A N P W : Type} {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (rules : Rules A N P) (h : HandlerM m A P W)

theorem denote_unfold (c : Config A N P W) :
    denote rules h c = stepM rules h c >>= Sum.elim pure (denote rules h) :=
  Proofs.unfold_config rules h c

/-- Resume a suspended configuration after any finite prefix, without replaying its effects. -/
theorem runM_denote (n : Nat) (c : Config A N P W) :
    (runM rules h n c >>= Sum.elim pure (denote rules h)) = denote rules h c :=
  Proofs.runM_denote rules h n c

/-- Move a final observation inside the loop, acting on each exit. -/
theorem denote_naturality {B : Type} (observe : Reply A W → m B) (c : Config A N P W) :
    (denote rules h c >>= observe) = iter (mapReturn (stepM rules h) observe) c :=
  congrFun (LawfulElgotMonad.naturality (stepM rules h) observe) c

/-- Execute in isolation and pass a successful stack and world to the
saved code. A fault at any depth skips all remaining frames. -/
theorem denote_save (c : Config A N P W) (ws : Code A N P) (ks : List (Code A N P)) :
    denote rules h (save c (ws :: ks)) =
      denote rules h c >>= after (fun st => denote rules h ⟨⟨ws, st.stack, ks⟩, st.world⟩) :=
  Proofs.denote_save rules h c ws ks

@[simp] theorem code_nil (st : Store A W) : code rules h [] st = pure (.ok st) :=
  Proofs.code_nil rules h st

theorem code_lit (a : A) (ws : Code A N P) (st : Store A W) :
    code rules h (.lit a :: ws) st = code rules h ws { st with stack := a :: st.stack } :=
  Proofs.code_lit rules h a ws st

theorem code_prim (p : P) (ws : Code A N P) (st : Store A W) :
    code rules h (.prim p :: ws) st = h p st >>= after (code rules h ws) :=
  Proofs.code_prim rules h p ws st

theorem code_call (n : N) (ws : Code A N P) (st : Store A W) :
    code rules h (.call n :: ws) st = match rules.dict n with
      | none => pure (.error .unknown st)
      | some body => code rules h body st >>= after (code rules h ws) :=
  Proofs.code_call rules h n ws st

theorem code_branch (y n : N) (ws : Code A N P) (st : Store A W) :
    code rules h (.branch y n :: ws) st = match st.stack with
      | [] => pure (.error .underflow st)
      | a :: s => calls rules h (if rules.test a then y else n) { st with stack := s } >>=
          after (code rules h ws) :=
  Proofs.code_branch rules h y n ws st

theorem calls_unfold (n : N) (st : Store A W) :
    calls rules h n st = match rules.dict n with
      | none => pure (.error .unknown st)
      | some b => code rules h b st :=
  Proofs.calls_unfold rules h n st

/-- The configuration loop realizes the structural instruction fold when
names are interpreted by the chosen recursive solution. -/
theorem code_block (ws : Code A N P) :
    code rules h ws = block rules.test h (calls rules h) ws :=
  Proofs.code_block rules h ws

/-- Code concatenation is Kleisli sequencing, including for recursive dictionaries. -/
theorem code_append (xs ys : Code A N P) (st : Store A W) :
    code rules h (xs ++ ys) st = code rules h xs st >>= after (code rules h ys) := by
  rw [code_block, code_block, code_block, block_append]

theorem code_cons (x : Word A N P) (xs : Code A N P) (st : Store A W) :
    code rules h (x :: xs) st = code rules h [x] st >>= after (code rules h xs) :=
  code_append rules h [x] xs st

/-- The open trees are equal before restricting or interpreting any replies. -/
theorem tree_append (xs ys : Code A N P) (st : Store A W) :
    tree rules (.start (xs ++ ys) st.stack st.world) =
      tree rules (.start xs st.stack st.world) >>=
        after (fun s => tree rules (.start ys s.stack s.world)) :=
  code_append rules request xs ys st

end Silmaril.Calculi.Forth.Denotation
