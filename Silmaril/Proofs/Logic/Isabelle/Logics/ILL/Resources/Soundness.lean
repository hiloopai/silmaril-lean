module

public import Silmaril.Logic.Isabelle.Logics.ILL.Resources.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ILL

open Silmaril.Logic.Isabelle.Logics.ILL
open Silmaril.Logic.Separation (Resource)

private instance (r : Resource) : Std.Associative r.sep := ⟨r.sep_assoc⟩
private instance (r : Resource) : Std.Commutative r.sep := ⟨r.sep_comm⟩

private theorem sep_emp (r : Resource) (a : Set r.carrier) : r.sep a {r.unit} = a :=
  (r.sep_comm ..).trans (r.emp_sep a)

private theorem sep_empty (r : Resource) (a : Set r.carrier) : r.sep ∅ a = ∅ := by
  ext x
  simp [Resource.sep]

private theorem append (m : Model) (a b : Context) :
    pack m (a ++ b) = m.resource.sep (pack m a) (pack m b) := by
  induction a with
  | nil => exact (m.resource.emp_sep _).symm
  | cons p a ih => simp [pack, ih, Resource.sep_assoc]

private theorem insert (m : Model) (f : Context) (a : Formula) (g : Context) :
    pack m (f ++ a :: g) = m.resource.sep (denote m a) (pack m (f ++ g)) := by
  rw [append, pack, append]
  ac_rfl

private theorem bang_cases (m : Model) (a : Formula) :
    denote m (.bang a) = ∅ ∨ denote m (.bang a) = {m.resource.unit} := by
  by_cases h : m.resource.unit ∈ denote m a
  · right
    exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)
  · left
    ext x
    simp [denote]
    grind

theorem locallySound : restricted.LocallySound sat := by
  intro m r ps c ⟨hr, hs⟩ hp
  cases hs <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      sat] at hp ⊢
  case identity => simp [pack, sep_emp]
  case zerol => simp [insert, denote, sep_empty]
  case derelict =>
    rw [insert] at hp ⊢
    exact (m.resource.sep_mono Set.inter_subset_right le_rfl).trans hp
  case contract f a g c =>
    rcases bang_cases m a with h | h <;>
      simp only [insert, h, sep_empty, Resource.emp_sep] at hp ⊢ <;> exact hp
  case weaken f g a c =>
    rw [insert, append, m.resource.sep_comm (pack m g), ← append]
    exact (m.resource.sep_mono Set.inter_subset_left le_rfl).trans
      ((m.resource.emp_sep _).le.trans hp)
  case promote2 => exact Set.subset_inter hp.2 hp.1
  case promote1 a g h b =>
    constructor
    · rw [← List.append_assoc, insert, List.append_nil]
      exact hp.1
    · rw [insert, List.append_nil]
      exact (m.resource.sep_mono Set.inter_subset_left hp.2).trans (m.resource.emp_sep _).le
  case promote0 => simpa [pack] using hp
  case tensl => simpa only [insert, denote, Resource.sep_assoc] using hp
  case impr =>
    rw [pack, m.resource.sep_comm] at hp
    exact (m.resource.residuation ..).mp hp
  case conjr => exact Set.subset_inter hp.1 hp.2
  case conjll =>
    rw [insert] at hp ⊢
    exact (m.resource.sep_mono Set.inter_subset_left le_rfl).trans hp
  case conjlr =>
    rw [insert] at hp ⊢
    exact (m.resource.sep_mono Set.inter_subset_right le_rfl).trans hp
  case disjrl => exact hp.trans Set.subset_union_left
  case disjrr => exact hp.trans Set.subset_union_right
  case disjl =>
    simp only [insert] at hp ⊢
    rintro x ⟨u, v, hj, ha | hb, hv⟩
    · exact hp.1 ⟨u, v, hj, ha, hv⟩
    · exact hp.2 ⟨u, v, hj, hb, hv⟩
  case tensr =>
    rw [append] at hp
    exact hp.1.trans (m.resource.sep_mono hp.2.1 hp.2.2)
  case impl g f j h a b c =>
    rw [insert]
    rw [append m g f] at hp
    apply (m.resource.sep_mono le_rfl hp.1).trans
    rw [← m.resource.sep_assoc]
    apply (m.resource.sep_mono _ le_rfl).trans hp.2.1
    rintro x ⟨u, v, hj, hw, hv⟩
    exact hw v x hj (hp.2.2 hv)
  case cut j₁ h₁ j₂ h₃ j₃ h₂ j₄ h₄ f a b =>
    have order : pack m (j₁ ++ h₁ ++ j₂ ++ h₃ ++ j₃ ++ h₂ ++ j₄ ++ h₄) =
        m.resource.sep (pack m (h₁ ++ h₂ ++ h₃ ++ h₄)) (pack m (j₁ ++ j₂ ++ (j₃ ++ j₄))) := by
      simp only [append]
      ac_rfl
    rw [order, insert] at hp
    exact hp.1.trans ((m.resource.sep_mono hp.2.1 le_rfl).trans hp.2.2)
  case context1 => exact le_rfl
  case context2 f g h a =>
    rw [insert, insert]
    intro x hx
    obtain ⟨u, v, hj, ⟨hu, ha⟩, hv⟩ := hx
    change u = m.resource.unit at hu
    subst u
    have hh := hp (by rw [insert]; exact ⟨_, v, hj, ⟨rfl, ha⟩, hv⟩)
    exact ⟨_, x, (m.resource.unit_join _ _).mpr rfl, ha, hh⟩
  case context3 =>
    rw [insert, insert]
    exact m.resource.sep_mono le_rfl hp
  case context4a =>
    rw [insert]
    exact (m.resource.sep_mono Set.inter_subset_left le_rfl).trans
      ((m.resource.emp_sep _).le.trans hp)
  case context4b => exact (hr rfl).elim
  case context5 =>
    rw [append, m.resource.sep_comm, ← append]
    exact hp

end Silmaril.Proofs.Logic.Isabelle.Logics.ILL
