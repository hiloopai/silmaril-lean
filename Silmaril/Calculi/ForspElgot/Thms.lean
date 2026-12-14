module

public import Silmaril.Calculi.ForspElgot.Defs
public import Silmaril.Calculi.ForspCategory.Defs
import Silmaril.Semantics.Elgot.Transfer.Thms
import Silmaril.Proofs.Calculi.ForspElgot.Composition

/-! # Compositional laws for the unbounded interpretation -/

public section
namespace Silmaril.Calculi.ForspElgot

open Forsp Elgot
open ForspTyped.Partial (Boundary)

universe u v

variable {S D P E K W : Type} {m : Type → Type u} {n : Type → Type v}
variable [Monad m] [Iterate m] [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable (rules : Rules S W) (h : HandlerM m S D P E K W)

section Fusion

variable [Monad n] [Iterate n] (φ : IterHom m n)

/-- Interpret the effects before or after the loop. -/
theorem map_denoteConfig (c : Config S D P E K W) :
    φ.map (denoteConfig rules h c) = denoteConfig rules (φ.handler h) c := by
  simp only [denoteConfig, φ.map_iter, Proofs.map_body]

theorem map_denote (expr : Obj S D P) (st : Store E K W) :
    φ.map ((denote rules h expr).run.run st) =
      (denote rules (φ.handler h) expr).run.run st := by
  simp only [denote, ExceptT.run_mk, StateT.run, code, φ.map_bind, map_denoteConfig,
    Function.comp_def, φ.map_pure]

theorem map_denoteValue (expr : Obj S D P) (st : Store E K W) :
    φ.map ((denoteValue rules h expr).run.run st) =
      (denoteValue rules (φ.handler h) expr).run.run st := by
  simp only [denoteValue, ExceptT.run_mk, StateT.run, code, φ.map_bind, map_denoteConfig,
    Function.comp_def, φ.map_pure]

end Fusion

variable [LawfulMonad m] [LawfulElgotMonad m]

theorem denoteConfig_unfold (c : Config S D P E K W) :
    denoteConfig rules h c = body rules h c >>= Sum.elim pure (denoteConfig rules h) :=
  Proofs.unfold_config rules h c

/-- An effectful final observation may be placed at each exit of the loop. -/
theorem denoteConfig_naturality {A : Type} (observe : Outcome S E K W → m A)
    (c : Config S D P E K W) :
    denoteConfig rules h c >>= observe = iter (mapReturn (body rules h) observe) c :=
  congrFun (LawfulElgotMonad.naturality (body rules h) observe) c

/-- A pure simulation of the body suffices, including for infinite recursion. -/
theorem denoteConfig_uniformity {X : Type} (encode : Config S D P E K W → X)
    (target : X → m (Outcome S E K W ⊕ X))
    (square : ∀ c, target (encode c) = body rules h c >>= pure ∘ Sum.map id encode)
    (c : Config S D P E K W) :
    iter target (encode c) = denoteConfig rules h c :=
  Elgot.iter_uniform _ _ _ square c

/-- A call returns with its stack and world. A fault skips the continuation
and keeps the callee's environment as well. -/
theorem denoteConfig_save (c : Config S D P E K W) (rest : Obj S D P) (env : E)
    (k : List (Obj S D P × E)) :
    denoteConfig rules h (c.save ((rest, env) :: k)) =
      denoteConfig rules h c >>=
        after (fun st => denoteConfig rules h ⟨.code rest, { st with env }, k⟩) :=
  Proofs.denoteConfig_save rules h c rest env k

/-- Forcing a value is independent of the code and frames following it. -/
theorem denoteConfig_force (v rest : Obj S D P) (st : Store E K W) (k : List (Obj S D P × E)) :
    denoteConfig rules h ⟨.force v rest, st, k⟩ =
      applyValue rules h v st >>= after (fun s => denoteConfig rules h ⟨.code rest, s, k⟩) :=
  Proofs.denoteConfig_force rules h v rest st k

theorem applyValue_closure (b : Obj S D P) (env : Env S D P) (i : Nat) (st : Store E K W) :
    applyValue rules h (.closure b env i) st =
      code rules h b { st with env := EnvOps.load env } >>= pure ∘ restore st.env :=
  Proofs.applyValue_closure rules h b env i st

theorem applyValue_prim (p : P) (st : Store E K W) :
    applyValue rules h (.prim p) st = h p st >>= respond rules h :=
  Proofs.applyValue_prim rules h p st

@[simp] theorem code_nil (st : Store E K W) : code rules h .nil st = pure (.ok st) :=
  Proofs.code_nil rules h st

theorem code_quote (v rest : Obj S D P) (i j : Nat) (st : Store E K W) :
    code rules h (.pair (.sym rules.quote) (.pair v rest j) i) st =
      code rules h rest { st with stack := StackOps.push v st.stack } :=
  Proofs.code_quote rules h v rest i j st

theorem code_symbol (x : S) (hx : x ≠ rules.quote) (rest : Obj S D P) (i : Nat)
    (st : Store E K W) :
    code rules h (.pair (.sym x) rest i) st = match EnvOps.lookup x st.env with
      | none => pure (.error (.unbound x, st))
      | some v => applyValue rules h v st >>= after (code rules h rest) :=
  Proofs.code_symbol rules h x hx rest i st

/-- Quotation is the only instruction that consumes a second object. -/
theorem code_word (v : Obj S D P) (hv : v ≠ .sym rules.quote) (rest : Obj S D P)
    (i : Nat) (st : Store E K W) :
    code rules h (.pair v rest i) st =
      code rules h (.pair v .nil i) st >>= after (code rules h rest) :=
  Proofs.code_word rules h v hv rest i st

theorem code_append {xs : List (Obj S D P)} (hx : Boundary rules.quote xs)
    (ys : List (Obj S D P)) (st : Store E K W) :
    code rules h (.list (xs ++ ys)) st =
      code rules h (.list xs) st >>= after (code rules h (.list ys)) :=
  Proofs.code_append rules h hx ys st

@[simp] theorem denote_nil : denote rules h .nil = pure () := by
  apply ExceptT.ext
  funext st
  simp [denote, commandResult]; rfl

/-- Program concatenation is Kleisli sequencing in the state-and-exception monad. -/
theorem denote_append {xs : List (Obj S D P)} (hx : Boundary rules.quote xs)
    (ys : List (Obj S D P)) :
    denote rules h (.list (xs ++ ys)) =
      denote rules h (.list xs) >>= fun _ => denote rules h (.list ys) :=
  Proofs.denote_append rules h hx ys

/-- Extract the value once, after executing the suffix. -/
theorem denoteValue_append {xs : List (Obj S D P)} (hx : Boundary rules.quote xs)
    (ys : List (Obj S D P)) :
    denoteValue rules h (.list (xs ++ ys)) =
      denote rules h (.list xs) >>= fun _ => denoteValue rules h (.list ys) :=
  Proofs.denoteValue_append rules h hx ys

namespace Interpretation

open ForspCategory (Program)

variable {A : Carriers} [DecidableEq A.S] [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]
variable (I : Interpretation A m) (f g : Program I.rules.quote A.D A.P)

theorem command_skip : I.command (Program.skip (q := I.rules.quote)).body = pure () :=
  denote_nil I.rules I.handler

theorem command_seq :
    I.command (f.seq g).body = I.command f.body >>= fun _ => I.command g.body :=
  denote_append I.rules I.handler f.property g.val

theorem expression_seq :
    I.expression (f.seq g).body = I.command f.body >>= fun _ => I.expression g.body :=
  denoteValue_append I.rules I.handler f.property g.val

omit [LawfulMonad m] [LawfulElgotMonad m] in
theorem map_expression [Monad n] [Iterate n] (φ : IterHom m n) (b : A.Value) (st : A.Store) :
    φ.map ((I.expression b).run.run st) = ((I.map φ).expression b).run.run st :=
  map_denoteValue I.rules I.handler φ b st

end Interpretation

end Silmaril.Calculi.ForspElgot
