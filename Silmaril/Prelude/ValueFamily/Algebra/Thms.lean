module

public import Silmaril.Prelude.ValueFamily.Algebra.Maps

/-! Regroupings preserve the payload of every field. -/

@[expose] public section
namespace Silmaril.ValueFamily.Map

variable (d : Direction) {A B C : Type _} (F : A) (G : B) (H : C)
variable [Family.{_,0,0} F] [Family.{_,0,0} G] [Family.{_,0,0} H]

def assocR : Map d (Pair (Pair F G) H) (Pair F (Pair G H)) where
  run
    | .inl (.inl s) => ⟨.inl s, d.identity⟩
    | .inl (.inr t) => ⟨.inr (.inl t), d.identity⟩
    | .inr u => ⟨.inr (.inr u), d.identity⟩

def assocL : Map d (Pair F (Pair G H)) (Pair (Pair F G) H) where
  run
    | .inl s => ⟨.inl (.inl s), d.identity⟩
    | .inr (.inl t) => ⟨.inl (.inr t), d.identity⟩
    | .inr (.inr u) => ⟨.inr u, d.identity⟩

def dropL : Map d (Pair Nil F) F where
  run
    | .inl e => nomatch e
    | .inr t => ⟨t, d.identity⟩

def addL : Map d F (Pair Nil F) := ⟨fun t => ⟨.inr t, d.identity⟩⟩

def dropR : Map d (Pair F Nil) F where
  run
    | .inl t => ⟨t, d.identity⟩
    | .inr e => nomatch e

def addR : Map d F (Pair F Nil) := ⟨fun t => ⟨.inl t, d.identity⟩⟩

variable {d F G H} {D : Type _} {K : D} [Family.{_,0,0} K]

/-- Missing labels must also agree. Distinct tags may share a label. -/
def KeepsLabels [Labels F] [Labels G] (f : Map d F G) : Prop :=
  ∀ s, label? G (f.tag s) = label? F s

/-- Exact declaration order. Equal counts keep the right offset stable under Pair. -/
def KeepsOrder [Ordered F] [Ordered G] (f : Map d F G) : Prop :=
  Ordered.count G = Ordered.count F ∧ ∀ s, (toFin G (f.tag s)).val = (toFin F s).val

variable {f : Map d F G} {g : Map d G H} {h : Map d H K}

section Labels
variable [Labels F] [Labels G] [Labels H] [Labels K]

theorem KeepsLabels.comp (b : g.KeepsLabels) (a : f.KeepsLabels) : (g.comp f).KeepsLabels :=
  fun s => (b (f.tag s)).trans (a s)

theorem KeepsLabels.pair (a : f.KeepsLabels) (b : h.KeepsLabels) : (f.pair h).KeepsLabels
  | .inl s => a s
  | .inr t => b t

end Labels

section Ordered
variable [Ordered F] [Ordered G] [Ordered H] [Ordered K]

/-- A strict field map selects the same declaration slot under the target enumeration. -/
theorem KeepsOrder.tag_eq (a : f.KeepsOrder) (s : Tag F) :
    f.tag s = fromFin G (Fin.cast a.1.symm (toFin F s)) :=
  (Ordered.from_to (F := G) _).symm.trans (congrArg (fromFin G) (Fin.ext (a.2 s)))

theorem KeepsOrder.comp (b : g.KeepsOrder) (a : f.KeepsOrder) : (g.comp f).KeepsOrder :=
  ⟨b.1.trans a.1, fun s => (b.2 (f.tag s)).trans (a.2 s)⟩

theorem KeepsOrder.pair (a : f.KeepsOrder) (b : h.KeepsOrder) : (f.pair h).KeepsOrder :=
  ⟨congr (congrArg Nat.add a.1) b.1, fun
    | .inl s => a.2 s
    | .inr t => congr (congrArg Nat.add a.1) (b.2 t)⟩

theorem assocR_order : (assocR d F G H).KeepsOrder :=
  ⟨(Nat.add_assoc _ _ _).symm, fun
    | .inl (.inl _) | .inl (.inr _) => rfl
    | .inr _ => (Nat.add_assoc _ _ _).symm⟩

theorem assocL_order : (assocL d F G H).KeepsOrder :=
  ⟨Nat.add_assoc _ _ _, fun
    | .inl _ | .inr (.inl _) => rfl
    | .inr (.inr _) => Nat.add_assoc _ _ _⟩

end Ordered
end Silmaril.ValueFamily.Map
