module

public import Silmaril.Logic.Isabelle.Logics.Cube.Syntax

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Cube

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.Cube
open Silmaril.Calculi.LambdaCube

theorem quoteTerm_inj : Function.Injective quoteTerm := by
  intro x
  induction x <;> intro y e <;> cases y
  all_goals try cases ‹CubeSort› <;> try cases ‹CubeSort›
  all_goals simp [quoteTerm] at e ⊢
  all_goals grind

theorem quote_inj : Function.Injective quote := by
  intro x y e
  cases x <;> cases y <;>
    simp_all [quote, quoteTerm_inj.eq_iff, (Quote.list_inj quoteTerm_inj).eq_iff]

variable {c d : Corner} {p q : Profile}

theorem step_mono (h : c ≤ d) (hp : p = .source → q = .source)
    {r ps j} (s : Step c p r ps j) : Step d q r ps j := by
  have liftRule {x y : CubeSort} (hr : c.specification.Rule x y y) :
      d.specification.Rule x y y := by
    rcases hr with ⟨he, a | b | f | g⟩
    · exact ⟨he, .inl a⟩
    · exact ⟨he, .inr (.inl ⟨b.1, b.2.1, h.1 b.2.2⟩)⟩
    · exact ⟨he, .inr (.inr (.inl ⟨f.1, f.2.1, h.2.1 f.2.2⟩))⟩
    · exact ⟨he, .inr (.inr (.inr ⟨g.1, g.2.1, h.2.2 g.2.2⟩))⟩
  cases s <;> constructor <;> first | exact liftRule ‹_› | exact hp ‹_›

theorem locallySound (c : Corner) (p : Profile) : (system c p).LocallySound (sat c p) := by
  intro m r ps j hr hs
  cases hr <;> simp [sat] at hs ⊢
  case start => exact fun _ => .start ⟨rfl, rfl⟩
  case var => exact fun h => .var (hs h)
  case weak => exact fun h => .weak (hs.1 h) (hs.2 h)
  case pi g => exact fun h => .pi (hs.1 h) (hs.2 h) g
  case lam g => exact fun h => .lam (hs.2.1 h) (.pi (hs.1 h) (hs.2.2 h) g)
  case app => exact fun h => .app (hs.1 h) (hs.2 h)
  case conv => exact fun h => .conv (hs.1 h) hs.2.1 (hs.2.2 h)
  case rewriteTerm h => simp [h]
  case rewriteType h => simp [h]
  case rewriteCtx h => simp [h]
  case contract => exact .beta _ _ _
  case refl => exact .refl _
  case symm => exact hs.symm
  case trans => exact hs.1.trans hs.2
  case appCongr => exact .app hs.1 hs.2
  case lamCongr => exact .lam hs.1 hs.2
  case piCongr => exact .pi hs.1 hs.2
  case equation => exact ⟨fun h => ⟨hs.1 h, hs.2.1 h⟩, hs.2.2⟩

theorem sound {j} (h : (system c p).derives [] j) : sat c p () j :=
  (system c p).derives_soundFor (locallySound c p) [] j h () (by simp [Consequence.listSat])

theorem derive {r ps j} (s : Step c p r ps j)
    (h : ∀ a ∈ ps, (system c p).derives [] a) : (system c p).derives [] j :=
  inferTree (D := system c p) s h

theorem conversion {t u : Term} (h : Pseudo.Conv t u) :
    (system c p).derives [] (.beta t u) := by
  induction h with
  | refl => exact derive .refl (by simp)
  | symm _ ih => exact derive .symm (by simpa using ih)
  | trans _ _ i j => exact derive .trans (by simpa using And.intro i j)
  | beta => exact derive .contract (by simp)
  | app _ _ i j => exact derive .appCongr (by simpa using And.intro i j)
  | lam _ _ i j => exact derive .lamCongr (by simpa using And.intro i j)
  | pi _ _ i j => exact derive .piCongr (by simpa using And.intro i j)

end Silmaril.Proofs.Logic.Isabelle.Logics.Cube
