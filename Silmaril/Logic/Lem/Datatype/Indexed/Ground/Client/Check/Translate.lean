module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Defs

/-! # Translate existing linked syntax by certified instance substitution -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Elaboration

variable {w v : World} {n d : Nat} {ids : Names w.types v.types n}
  {γ : Fin d → Shape n} {s t : Linked w.frag 0 d}

def Translation.apply? : Translation ids γ s → Translation ids γ t → Option (Translation ids γ (.app s t))
  | ⟨.arr a b, f, hf⟩, ⟨c, x, hx⟩ =>
    if eq : c = a then some ⟨b, .app f x, fun Γ h => by
      subst c
      obtain ⟨p, rfl, rfl⟩ := hf Γ h; obtain ⟨q, rfl, rfl⟩ := hx Γ h
      exact ⟨p.app q, rfl, rfl⟩⟩ else none
  | _, _ => none

def Translation.reference? (r : Ref w.frag 0) (b : Binding w v ids) : Option (Translation ids γ (.global r)) :=
  (b.identify? r).map fun (h : PLift (r = b.src)) =>
    ⟨b.shape, .global b.dst, fun Γ _ => h.down.symm ▸ b.valid Γ⟩

def Translation.binder (ids : Names w.types v.types n) (k : Shape n) {a : Ty 0} (eq : a = k.type ids.src)
    {s : Linked w.frag 0 (d + 1)} (u : Translation ids (Fin.cases k γ) s) : Translation ids γ (.lam a s) :=
  ⟨.arr k u.shape, .lam (k.type ids.dst) u.term, fun Γ h => by
    obtain ⟨p, hs, ht⟩ := u.valid (Γ.push (k.types ids.maps)) (Fin.cases rfl h)
    exact ⟨p.lam, congrArg₂ Linked.lam (eq.trans (ids.left k)).symm hs, congrArg₂ Linked.lam (ids.right k).symm ht⟩⟩

/-- Inspect the source alone. An unrecognized global, binder domain or
application, including an opaque symbol identity, yields no certificate. -/
def translate? (ids : Names w.types v.types n) (rs : List (Binding w v ids)) :
    {d : Nat} → (γ : Fin d → Shape n) → (s : Linked w.frag 0 d) → Option (Translation ids γ s)
  | _, γ, .var i => some ⟨γ i, .var i, fun Γ h => by rw [← h]; exact ⟨.var i, rfl, rfl⟩⟩
  | _, _, .bool b => some ⟨.bool, .bool b, fun _ _ => ⟨.bool b, rfl, rfl⟩⟩
  | _, _, .global r => rs.findSome? (Translation.reference? r)
  | _, γ, .lam a s => do
    let k ← ids.domain? a
    if h : a = k.type ids.src then return Translation.binder ids k h (← translate? ids rs (Fin.cases k γ) s) else none
  | _, γ, .app f x => do Translation.apply? (← translate? ids rs γ f) (← translate? ids rs γ x)

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
