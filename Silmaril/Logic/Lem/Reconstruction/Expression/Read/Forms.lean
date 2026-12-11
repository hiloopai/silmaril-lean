module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles

/-! # Local form proposals with ordered, independently scoped children -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read
open Core Elaboration
variable (w : World) {ps : List String} {X Y : Forms ps}
    (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag)

/-- A local decomposition. The caller supplies the original site and term.
No child typing derivation or recursive lowering proof is assumed. -/
structure Proposal (q : Site ps) (t : q.Code w.frag) where
  count : Nat
  sites : Fin count → Site ps
  tag : X q sites
  children : ∀ i, (sites i).Code w.frag
  emits : code tag children = t
  ready : ok tag children

abbrev Proposer := (q : Site ps) → (t : q.Code w.frag) → Option (Proposal w code ok q t)

variable {w code ok} {ns : Namespace} {q : Site ps} {t : q.Code w.frag}

def Proposal.finish (p : Proposal w code ok q t)
    (cs : ∀ i, Result w ns code ok (p.sites i).locals (p.sites i).ctx (p.sites i).node (p.children i)) :
    Result w ns code ok q.locals q.ctx q.node t :=
  let eq : (fun i => (cs i).tree.emit code) = p.children := funext fun i => (cs i).emits
  ⟨.form p.tag (fun i => (cs i).tree), (congrArg (code p.tag) eq).trans p.emits,
    eq.symm ▸ p.ready, fun i => (cs i).meets⟩

/-- Collect the results once in source order. The children live in Type 1. -/
def children? {n : Nat} {A : Fin n → Type 1} (f : ∀ i, Option (A i)) : Option (∀ i, A i) :=
  match n with
  | 0 => some (fun i => i.elim0)
  | _+1 => do
    let h ← f 0
    let tl ← children? (fun i => f i.succ)
    return consArg h tl

/-- The original dependent tuple equation, including early failure.
Lookup visits just one tail per successor instead of evaluating all
unused predecessors of the index through nested finite inductions. -/
theorem children?_succ {n : Nat} {A : Fin (n + 1) → Type 1} (f : ∀ i, Option (A i)) :
    children? f = (do
      let h ← f 0
      let tl ← children? (fun i => f i.succ)
      return Fin.cases h tl) := by
  rw [children?]
  simp only [consArg_eq_cases]

def Proposal.read? (p : Proposal w code ok q t) (go : Reader w ns code ok) :
    Option (Result w ns code ok q.locals q.ctx q.node t) := do
  let cs ← children? fun i => go (p.sites i).locals (p.sites i).ctx (p.sites i).node (p.children i)
  return p.finish cs

def Proposer.step (f : Proposer w code ok) : Step w ns code ok :=
  fun go ls Γ e {a} t => (f ⟨ls, Γ, e, a⟩ t).bind (·.read? go)

variable {other : Handler Y (Site.Code w.frag)} {cond : Condition Y w.frag}

def Proposal.left (p : Proposal w code ok q t) :
    Proposal w (code.sum other) (ok.sum cond) q t :=
  ⟨p.count, p.sites, .inl p.tag, p.children, p.emits, p.ready⟩

def Proposal.right (p : Proposal w other cond q t) :
    Proposal w (code.sum other) (ok.sum cond) q t :=
  ⟨p.count, p.sites, .inr p.tag, p.children, p.emits, p.ready⟩

/-- Both sets of rules see children from the joint profile. A successful
left proposal has priority. Use separate steps to backtrack on failure
while checking its children. -/
def Proposer.sum (f : Proposer w code ok) (g : Proposer w other cond) :
    Proposer w (code.sum other) (ok.sum cond) :=
  fun site term => (f site term).map Proposal.left <|> (g site term).map Proposal.right

end Silmaril.Logic.Lem.Reconstruction.Expression.Read
