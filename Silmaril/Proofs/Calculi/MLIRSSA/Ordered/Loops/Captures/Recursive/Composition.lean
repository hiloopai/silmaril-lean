module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Semantics
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Syntax
public import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Block

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Proofs

open Silmaril.MLIR
open _root_.SSA (Tree)
open Captures.Proofs (Fits)
open Traces (Behavior source)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ J R : Ctx} {k : Kind} {X Y Z : Type}

theorem chain_ok (x : X) (f : X → Flow M Y) : chain M (Tree.ret (.inr x)) f = f x :=
  Tree.ret_bind _ _

theorem bind_chain (v : Flow M X) (f : X → Flow M Y) (g : Error M ⊕ Y → Computation M Z) :
    Tree.bind (chain M v f) g = Tree.bind v
      (Sum.elim (fun e => g (.inl e)) (fun x => Tree.bind (f x) g)) := by
  rw [chain, Tree.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  cases r with
  | inl _ => exact Tree.ret_bind _ _
  | inr _ => rfl

theorem chain_assoc (v : Flow M X) (f : X → Flow M Y) (g : Y → Flow M Z) :
    chain M (chain M v f) g = chain M v (fun x => chain M (f x) g) :=
  bind_chain M v f _

theorem chain_congr (v : Flow M X) {f g : X → Flow M Y} (eq : ∀ x, f x = g x) :
    chain M v f = chain M v g := congrArg _ (funext eq)

/-- The continuation is checked for every final local scope, assuming
that the saved references still denote the original values. -/
@[expose] def Accepts {F out} (d : Finish O k.Term F out) (z : Arith.Env F)
    (h : k.Value × M.State → Behavior M out) : Prop :=
  ∀ {Δ g} (t : k.Term Δ) (ρ : Layout g Δ) (τ : Layout g F) e x s,
    Fits M ρ e x → Fits M τ e z → source M (d t ρ τ) e s = h (k.read t x, s)

@[expose] def Correct (c : Emit O Γ k) (f : Run M Γ k) : Prop :=
  ∀ {F out} (d : Finish O k.Term F out) (z : Arith.Env F) h, Accepts M d z h →
    ∀ {g} {ρ : Layout g Γ} {τ : Layout g F} {e : Env M g} {x : Arith.Env Γ} s,
      Fits M ρ e x → Fits M τ e z → source M (c d ρ τ) e s = chain M (f (x, s)) h

theorem isolate_eq {c : Emit O Γ (.yield R)} {f : Run M Γ (.yield R)} (ok : Correct M c f)
    (x : Arith.Env Γ) (s : M.State) :
    source M (isolate c) (input M x) s = chain M (f (x, s)) (publish M) := by
  refine ok _ x _ ?_ s (Fits.first M x) (Fits.first M x)
  rintro _ _ ⟨xs⟩ _ _ e y u hy _
  erw [source, hy.pick]; rfl

theorem switch_eq (t : Arith.Var Γ Pure.i1) {yes no : Emit O Γ (.yield J)} {rest : Emit O (J ++ Γ) k}
    {a b : Run M Γ (.yield J)} {f : Run M (J ++ Γ) k}
    (ha : Correct M yes a) (hb : Correct M no b) (hf : Correct M rest f) :
    Correct M (switch t yes no rest) (choose M t a b f) := by
  intro F out d z h hd g ρ τ e x s hx hz
  unfold switch
  erw [source, Captures.Proofs.test_eq M hx t hx.all, choose, chain_assoc]
  have arm (v : Bool) :
      source M (if (if v then 1 else 0 : Fin 2) = 0 then isolate no else isolate yes) (input M x) s =
        chain M ((if v then a else b) (x, s)) (publish M) := by
    cases v
    · exact isolate_eq M hb x s
    · exact isolate_eq M ha x s
  change Tree.bind (source M _ (input M x) s) _ = _
  erw [arm ((x.get t).getLsbD 0), bind_chain]
  refine chain_congr M _ fun p => ?_
  erw [publish, Tree.ret_bind]
  exact hf d z h hd _ (Fits.append (Fits.last M e p.1) (hx.older _)) (hz.older _)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Proofs
