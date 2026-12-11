module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Branch

/-! # Recognize exact conditional guards in linked Core syntax -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard
open Core Elaboration

variable {w v : World} {n d : Nat} {ids : Names w.types v.types n}
  {γ : Fin d → Shape n} {ps : List (Tree v d)} {s u z : Tree w d}

def Step.apply? : Step ids γ ps s → Step ids γ ps u → Option (Step ids γ ps (.app s u))
  | ⟨.arr a b, f, hf, _, _⟩, ⟨c, x, hx, _, _⟩ =>
    if e : c = a then some ⟨b, .app f x, fun Γ h =>
      by exact Proofs.app (hf Γ h) (e ▸ hx Γ h), [], fun _ _ _ _ => Known.nil⟩ else none
  | _, _ => none

def Step.select? (r : Ref w.frag 0) (x : Step ids γ ps s) (q : Selector w v ids) :
    Option (Step ids γ ps (.app (.global r) s)) := do
  if e : x.shape = q.input then
    let h ← q.identify? r
    let hit ← covers? v (.app (.global q.test) x.term) ps
    return ⟨q.output, .app (.global q.dst) x.term, fun Γ ctx =>
      h.down.symm ▸ q.valid Γ ps s x.term (e ▸ x.valid Γ ctx) hit.down, [], fun _ _ _ _ => Known.nil⟩
  else none

structure Rules (w v : World) (ids : Names w.types v.types n) where
  left : @Sugar.Library w.types _ w.runtime
  right : @Sugar.Library v.types _ v.runtime
  globals : List (Binding w v ids)
  selectors : List (Selector w v ids)

def Step.branch? (rs : Rules w v ids) (r : Ref w.frag 0) (p : Step ids γ ps s)
    (y : Step ids γ (p.positive ++ ps) u) (b : Step ids γ p.negative z) :
    Option (Step ids γ ps (iteTree r s u z)) := do
  if h : p.shape = .bool ∧ b.shape = y.shape then
    let c := Binding.cond ids rs.left rs.right y.shape
    let eq ← c.identify? r
    return ⟨y.shape, iteTree c.dst p.term y.term b.term, fun Γ ctx =>
      by exact eq.down.symm ▸ Proofs.branch p y b rs.left rs.right h.1 h.2 Γ ctx,
      consequent p y b, by exact Proofs.forces p y b rs.left rs.right h.1⟩
  else none

/-- The positive branch inherits the exact condition and any conjuncts
it entails. Under a new binder start afresh: outer de Bruijn indices
cannot be reused there. All global occurrences still need a rule. -/
def step? (rs : Rules w v ids) :
    {d : Nat} → (γ : Fin d → Shape n) → (ps : List (Tree v d)) → (s : Tree w d) → Option (Step ids γ ps s)
  | _, γ, ps, .app f x =>
    (match f with
      | .app (.app (.global r) t) y => do
        let p ← step? rs γ ps t
        let a ← step? rs γ (p.positive ++ ps) y
        let b ← step? rs γ p.negative x
        Step.branch? rs r p a b
      | _ => none) <|> do
      let a ← step? rs γ ps x
      (match f with
        | .global r => rs.selectors.findSome? (Step.select? r a)
        | _ => none) <|> do Step.apply? (← step? rs γ ps f) a
  | _, γ, _, .lam a t => do
    let k ← ids.domain? a
    if h : a = k.type ids.src then
      let p ← step? rs (Fin.cases k γ) [] t
      return .ofTranslation (Translation.binder ids k h p.close)
    else none
  | _, γ, _, s => (Client.translate? ids rs.globals γ s).map Step.ofTranslation

def Rules.translate? (rs : Rules w v ids) : Translator (w := w) (v := v) ids :=
  fun s => (step? rs Fin.elim0 [] s).map Step.close

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard
