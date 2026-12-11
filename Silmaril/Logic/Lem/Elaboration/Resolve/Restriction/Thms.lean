module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Proposal
import Silmaril.Proofs.Logic.Lem.Elaboration.Resolve.Restriction

/-! # Typing of restricted predicate proposals -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Restriction
open Core

variable {F : Fragment} {d n : Nat}

/-- The inference input has a typed reconstruction exactly when the
collection and predicate have reconstructions sharing one element type. -/
theorem hint_iff (Γ : Ctx n d) (k : Restriction) (c : F.Const k.scheme)
    (xs : Inference.Expr F d) (p : Inference.Expr F (d + 1)) (b : Ty n) :
    (∃ l, Inference.forget l = k.hint c xs p ∧ HasType F Γ l b) ↔
    b = .bool ∧ ∃ a x y,
      Inference.forget x = xs ∧ HasType F Γ x (k.domain a) ∧
      Inference.forget y = p ∧ HasType F (Γ.push a) y .bool :=
  Proofs.hint_iff Γ k c xs p b

/-- At the source binder, recover the preceding scope for the domain and
the extended scope for the remaining quantifiers and body. Both children
must admit typed reconstructions. This is a statement about constraints.
Execution also requires lowering the entire original expression. -/
theorem proposal_iff {w : World} {ns : Namespace} (symbols : Hom w.frag F)
    (atom : Surface.Expr → Option (Entry w.frag))
    (predicate : (k : Restriction) → Option (F.Const k.scheme)) (fuel : Nat)
    (ls : List String) (Γ : Ctx n ls.length) (span : Surface.Span) (all : Bool)
    (binder : Surface.Binder Surface.Expr) (rest : List (Surface.Binder Surface.Expr))
    (body : Surface.Expr) (b : Ty n) :
    (∃ l, proposalTree w ns symbols atom predicate (fuel+1) ls ⟨span, .quant all (binder :: rest) body⟩ =
        some (Inference.forget l) ∧ HasType F Γ l b) ↔
    b = .bool ∧ ∃ k name domain c a x y,
      read ns binder = some (k, name, domain) ∧ predicate k = some c ∧
      proposalTree w ns symbols atom predicate fuel ls domain = some (Inference.forget x) ∧
      HasType F Γ x (k.domain a) ∧
      proposalTree w ns symbols atom predicate fuel (name.val :: ls)
        (if rest.isEmpty then body else ⟨span, .quant all rest body⟩) = some (Inference.forget y) ∧
      HasType F (Γ.push a) y .bool :=
  Proofs.proposal_iff symbols atom predicate fuel ls Γ span all binder rest body b

/-- The pair is one formal. Its second component is local zero. -/
theorem PairImage.callback_iff (Γ : Ctx n d) (op : PairImage.Ops F) (body : Inference.Expr F (d+2)) (out : Ty n) :
    (∃ l, Inference.forget l = .app (.global op.uncurry) (.lam (.lam body)) ∧ HasType F Γ l out) ↔
      ∃ a b c, out = .arr (.prod a b) c ∧
        ∃ l, Inference.forget l = body ∧ HasType F ((Γ.push a).push b) l c :=
  Proofs.callback_iff Γ op body out

/-- A set display proposal has exactly the element type of its
homogeneous list proposal, including for an empty display. -/
theorem PairImage.display_iff (Γ : Ctx n d) (op : PairImage.Ops F) (xs : Inference.Expr F d) (out : Ty n) :
    (∃ l, Inference.forget l = .app (.global op.ofList) xs ∧ HasType F Γ l out) ↔
      ∃ a, out = Sugar.Sets.ty a ∧ ∃ l, Inference.forget l = xs ∧ HasType F Γ l (.list a) :=
  Proofs.display_iff Γ op.ofList xs out

/-- An unrestricted name permits any input type. IN and MEM require
a source set and list respectively with exactly that element type. -/
theorem PairImage.input_iff (op : PairImage.Ops F) (child : PairImage.Child F) (ls : List String)
    (Γ : Ctx n ls.length) (a : Ty n) (r : PairImage.Input) :
    PairImage.Reconstructs Γ (r.tree op child ls) (Sugar.Sets.ty a) ↔ r.Admits child ls Γ a :=
  Proofs.input_iff op child ls Γ a r

/-- All and only typed domain, predicate and projection reconstructions
in the successive lexical scopes of the generators. -/
theorem PairImage.tree_iff (op : PairImage.Ops F) (child : PairImage.Child F) (pred elem : Surface.Expr)
    (ls : List String) (Γ : Ctx n ls.length) (gs : List PairImage.Generator) (out : Ty n) :
    PairImage.Reconstructs Γ (PairImage.tree op child pred elem ls gs) out ↔
      PairImage.Typing child pred elem ls Γ gs out :=
  Proofs.sequence op child pred elem ls Γ gs out

/-- Applications of the anonymous inference symbols impose exactly the
input, guard and projection types after closing the implicit names in scope. -/
theorem PairImage.proposal_iff {w : World} {ns : Namespace} (symbols : Hom w.frag F)
    (atom : Surface.Expr → Option (Entry w.frag))
    (predicate : (k : Restriction) → Option (F.Const k.scheme)) (op : Option (PairImage.Ops F))
    (fuel : Nat) (ls : List String) (Γ : Ctx n ls.length) (span : Surface.Span)
    (bs : List (Surface.Binder Surface.Expr)) (pred elem : Surface.Expr) (out : Ty n) :
    PairImage.Reconstructs Γ (proposalTree w ns symbols atom predicate (fuel+1) ls
        ⟨span, .comprehension false elem bs pred⟩ op) out ↔
    op.isSome ∧ ∃ gs, PairImage.read ns (Sugar.Source.setBinders ns ls elem bs) = some gs ∧
      PairImage.Typing (fun names src => proposalTree w ns symbols atom predicate fuel names src op)
        pred elem ls Γ gs out :=
  Proofs.imageSource symbols atom predicate op fuel ls Γ span bs pred elem out

end Silmaril.Logic.Lem.Elaboration.Restriction
