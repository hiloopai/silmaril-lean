module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Thms

/-! # Branch-local evidence for translating pattern observations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard
open Core Elaboration

variable {w v : World} {n d : Nat}

abbrev Tree (w : World) (d : Nat) := Linked w.frag 0 d

/-- Facts concern exact Boolean expressions in one binder context. -/
def Holds (v : World) {Γ : Ctx 0 d} (ρ : @Env _ _ v.types Fin.elim0 Γ) (p : Tree v d) : Prop :=
  ∃ t : Term v.frag Γ .bool, t.erase = p ∧ run v.runtime t ρ = true

def Known (v : World) {Γ : Ctx 0 d} (ρ : @Env _ _ v.types Fin.elim0 Γ) (ps : List (Tree v d)) : Prop :=
  ∀ t ∈ ps, Holds v ρ t

variable {Δ : Ctx 0 d} {ρ : @Env _ _ v.types Fin.elim0 Δ} {ts us : List (Tree v d)}

theorem Holds.eval {t : Term v.frag Δ .bool} (h : Holds v ρ t.erase) : run v.runtime t ρ = true := by
  obtain ⟨u, e, b⟩ := h; rwa [Term.erase_injective e] at b

theorem Known.nil : Known v ρ [] := fun _ h => (List.not_mem_nil h).elim

theorem Known.cons {t : Tree v d} (p : Holds v ρ t) (ps : Known v ρ ts) : Known v ρ (t :: ts) :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ p) (ps _)

theorem Known.append (a : Known v ρ ts) (b : Known v ρ us) : Known v ρ (ts ++ us) :=
  fun _ h => (List.mem_append.mp h).elim (a _) (b _)

def Covered (t : Tree v d) (ps : List (Tree v d)) := t ∈ ps ∨ .bool false ∈ ps

theorem Covered.holds {t : Tree v d} (e : Covered t ts) (h : Known v ρ ts) : Holds v ρ t :=
  e.elim (h _) fun m => (Bool.false_ne_true (Holds.eval (t := Term.bool false) (h _ m))).elim

/-- Check the tag reference *and* its full argument. A contradictory
branch premise permits a registered selector but cannot invent a symbol. -/
def covers? (v : World) (t : Tree v d) : (ps : List (Tree v d)) → Option (PLift (Covered t ps))
  | [] => none
  | .bool false :: _ => some ⟨.inr (.head _)⟩
  | p :: ps =>
    ((Directives.Linker.sameSyntaxWith v.symbolEq t p).map fun h => ⟨.inl (List.mem_cons.mpr (.inl h.down))⟩) <|>
      ((covers? v t ps).map fun h => ⟨h.down.imp (.tail _) (.tail _)⟩)

/-- Both halves must be well typed even on an unreachable branch.
Only the evaluation equation is conditional. -/
def Under (Γ : Context w.types v.types d) (a : Types w.types v.types)
    (ps : List (Tree v d)) (s : Tree w d) (t : Tree v d) : Prop :=
  ∃ (x : Term w.frag Γ.src a.src) (y : Term v.frag Γ.dst a.dst),
    x.erase = s ∧ y.erase = t ∧ ∀ ρ, Known v ρ ps → a.back (run v.runtime y ρ) = run w.runtime x (Γ.env ρ)

structure Step (ids : Names w.types v.types n) (γ : Fin d → Shape n)
    (ps : List (Tree v d)) (s : Tree w d) where
  shape : Shape n
  term : Tree v d
  valid : ∀ (Γ : Context w.types v.types d), (∀ i, Γ.slot i = (γ i).types ids.maps) →
    Under Γ (shape.types ids.maps) ps s term
  extra : List (Tree v d) := []
  forces : ∀ (Γ : Context w.types v.types d), (∀ i, Γ.slot i = (γ i).types ids.maps) →
    ∀ ρ : @Env _ _ v.types Fin.elim0 Γ.dst, Holds v ρ term → Known v ρ extra

variable {ids : Names w.types v.types n} {γ : Fin d → Shape n} {ps : List (Tree v d)} {s : Tree w d}

def Step.ofTranslation (p : Translation ids γ s) : Step ids γ ps s :=
  ⟨p.shape, p.term, fun Γ eq => by
    obtain ⟨u, x, y⟩ := p.valid Γ eq; exact ⟨u.src, u.dst, x, y, fun ρ _ => u.commutes ρ⟩,
    [], fun _ _ _ _ => Known.nil⟩

def Step.close (p : Step ids γ [] s) : Translation ids γ s :=
  ⟨p.shape, p.term, fun Γ eq => by
    obtain ⟨x, y, l, r, e⟩ := p.valid Γ eq; exact ⟨⟨x, y, fun ρ => e ρ Known.nil⟩, l, r⟩⟩

/-- A rule for a selector applied to a particular checked argument.
There is no binding for the bare selector. -/
structure Selector (w v : World) (ids : Names w.types v.types n) where
  input : Shape n
  output : Shape n
  src : Ref w.frag 0
  dst : Ref v.frag 0
  test : Ref v.frag 0
  valid : ∀ {d} (Γ : Context w.types v.types d) ps s t,
    Under Γ (input.types ids.maps) ps s t → Covered (.app (.global test) t) ps →
    Under Γ (output.types ids.maps) ps (.app (.global src) s) (.app (.global dst) t)
  identify? : (x : Ref w.frag 0) → Option (PLift (x = src)) := fun x => Directives.Linker.sameRef w.symbolEq x src

def literal? : Tree v d → Option Bool
  | .bool b => some b
  | _ => none

theorem literal_eq {u : Tree v d} {b} (h : literal? u = some b) : u = .bool b := by
  cases u <;> simp_all [literal?]

def Step.positive (p : Step ids γ ps s) := p.term :: p.extra

def Step.negative (p : Step ids γ ps s) :=
  if literal? p.term = some true then .bool false :: ps else ps

def iteTree (r : Ref v.frag 0) (p y z : Tree v d) : Tree v d :=
  .app (.app (.app (.global r) p) y) z

variable {u z : Tree w d} (p : Step ids γ ps s)
  (y : Step ids γ (p.positive ++ ps) u) (b : Step ids γ p.negative z)

/-- The pattern compiler expresses conjunction by branching to false.
A true result in that case entails both positive operands. -/
def consequent : List (Tree v d) :=
  if y.shape = .bool ∧ literal? b.term = some false then p.positive ++ y.positive else []

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard
