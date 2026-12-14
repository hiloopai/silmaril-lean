module

public import Silmaril.Calculi.Forth.ToSSA.Model
public import Silmaril.Calculi.Forth.Typed.Thms
import Silmaril.Proofs.Calculi.Forth.ToSSA.Typing
import Silmaril.Proofs.Calculi.Forth.ToSSA.Operational

/-! # Typing, composition and adequacy of the finite Forth compiler -/

public section
namespace Silmaril.Calculi.Forth.ToSSA

open Typed Isotope Isotope.LambdaSSA Isotope.LambdaSSA.Semantics

universe v
variable {A N P T : Type} {S : Spec A P T} {d : Dictionary A N P}
  {ws vs : Code A N P} {i j o : Shape T}

theorem pack_injective : Function.Injective (pack (A := A)) :=
  Proofs.pack_injective

/-- The input is at zero. No surrounding variables are needed. -/
theorem compile_typed (f : Finite S d ws i o) (Γ : VCtx (Ty T) := []) :
    LambdaSSA.Tm.HasType (stackTy i :: Γ) (compile f) (stackTy o) :=
  Proofs.compile_typed f Γ

theorem compile_seq (f : Finite S d ws i j) (g : Finite S d vs j o) :
    compile (f.seq g) = .let₁ (compile f) (compile g) := rfl

theorem compile_call {n : N} (found : d n = some ws) (f : Finite S d ws i o) :
    compile (.call found f) = compile f := rfl

/-- Adding a stack frame produces exactly the same unannotated term. -/
theorem compile_frame (f : Finite S d ws i o) (s : Shape T) :
    compile (f.frame s) = compile f :=
  Proofs.compile_frame f s

section Monadic

variable {m : Type → Type v} [Monad m] [LawfulMonad m] {test : A → Bool}
  {h : Handler S m} {instr : Erasure.Primitive m (Op S) A} (bad : m (Value A))

/-- The two existing interpretations give equal monadic computations.
Only the stack at index zero matters. The fallback can be arbitrary. -/
theorem agreement (f : Finite S d ws i o) (compat : Compatible test h instr)
    (x : Stack S i) (env : Env A) (he : env 0 = encode x) :
    Erasure.term bad instr env (compile f) = encode <$> f.denote test h x :=
  Proofs.agreement bad f compat x env he

theorem execute_eq (f : Finite S d ws i o) (compat : Compatible test h instr) (x : Stack S i) :
    execute bad instr (compile f) (encode x) = encode <$> f.denote test h x :=
  agreement bad f compat x _ rfl

/-- Run the two separately compiled terms in source order. -/
theorem execute_seq (f : Finite S d ws i j) (g : Finite S d vs j o)
    (compat : Compatible test h instr) (x : Stack S i) :
    execute bad instr (compile (f.seq g)) (encode x) =
      (execute bad instr (compile f) (encode x) >>= execute bad instr (compile g)) :=
  Proofs.execute_seq bad f g compat x

end Monadic

section Trees

open Silmaril.Elgot.ITree
variable {F : Type v → Type v}

private theorem tree_eq {Φ : Type} (op : Interaction.Primitive F Φ A) (env : Env A) (e : LambdaSSA.Tm Φ) :
    Interaction.term op env e = Erasure.term diverge op env e := by
  induction e generalizing env <;> simp only [Interaction.term, Erasure.term, *] <;> rfl

/-- The target interpretation in weak interaction trees agrees with
the source fold using compatible primitive trees. -/
theorem tree_agreement (f : Finite S d ws i o) {test h} {op : Interaction.Primitive F (Op S) A}
    (compat : Compatible test h op) (x : Stack S i) (env : Env A) (he : env 0 = encode x) :
    Interaction.term op env (compile f) = encode <$> f.denote test h x :=
  (tree_eq op env _).trans (agreement (diverge (E := F)) f compat x env he)

end Trees

section Operational

variable {M : Machine A N P} {h : Handler S (Except Fault)}

/-- Exact comparison with the independent call/return machine for pure primitives. -/
theorem eval_id_iff {g : Handler S Id} {instr} (bad : Id (Value A))
    (f : Finite S M.dict ws i o) (hm : Models M g) (compat : Compatible M.test g instr)
    (x : Stack S i) (ys : List A) :
    Eval M ⟨ws, x.val, []⟩ (.ok ys) ↔ execute bad instr (compile f) (encode x) = pack ys :=
  Proofs.eval_id_iff bad f hm compat x ys

/-- A finite expansion with fallible primitives reaches its computed outcome. -/
theorem eval_except (f : Finite S M.dict ws i o) (hm : ModelsExcept M h) (x : Stack S i) :
    Eval M ⟨ws, x.val, []⟩ (Except.map Subtype.val (f.denote M.test h x)) :=
  Proofs.eval hm f x

/-- Both successful stacks and terminal machine faults are preserved and reflected. -/
theorem eval_except_iff {instr} (bad : Except Fault (Value A))
    (f : Finite S M.dict ws i o) (hm : ModelsExcept M h) (compat : Compatible M.test h instr)
    (x : Stack S i) (r : Outcome A) :
    Eval M ⟨ws, x.val, []⟩ r ↔ execute bad instr (compile f) (encode x) = pack <$> r :=
  Proofs.eval_except_iff bad f hm compat x r

theorem run_except_iff {instr} (bad : Except Fault (Value A))
    (f : Finite S M.dict ws i o) (hm : ModelsExcept M h) (compat : Compatible M.test h instr)
    (x : Stack S i) (r : Outcome A) :
    (∃ fuel, M.run fuel ⟨ws, x.val, []⟩ = some r) ↔
      execute bad instr (compile f) (encode x) = pack <$> r :=
  eval_iff_run.symm.trans (eval_except_iff bad f hm compat x r)

end Operational
end Silmaril.Calculi.Forth.ToSSA
