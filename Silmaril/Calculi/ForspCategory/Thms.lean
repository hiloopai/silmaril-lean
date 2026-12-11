module

public import Silmaril.Calculi.ForspCategory.Defs
public import Silmaril.Calculi.ForspTyped.Partial.Thms
import Silmaril.Proofs.Calculi.ForspCategory.Sequencing

/-! # Composition and observation of finite Forsp executions -/

public section
namespace Silmaril.Calculi.ForspCategory

open Forsp ForspTyped

variable {S D P W I O : Type} {q : S}

namespace Program

@[simp] theorem skip_seq (f : Program q D P) : seq skip f = f := rfl

@[simp] theorem seq_skip (f : Program q D P) : f.seq skip = f :=
  Subtype.ext (List.append_nil _)

theorem seq_assoc (f g h : Program q D P) : (f.seq g).seq h = f.seq (g.seq h) :=
  Subtype.ext (List.append_assoc ..)

end Program

@[simp] theorem View.full_observe (f : Partial.Transformer S D P W) : View.full.observe f = f := by
  funext st r
  simp [View.full, View.observe]

theorem View.observe_mono (v : View S D P W I O) {f g : Partial.Transformer S D P W}
    (h : ∀ st r, f st r → g st r) {i : I} {o : O} : v.observe f i o → v.observe g i o :=
  fun ⟨st, r, hi, hf, ho⟩ => ⟨st, r, hi, h st r hf, ho⟩

theorem seq_mono {f f' g g' : Partial.Transformer S D P W}
    (hf : ∀ st r, f st r → f' st r) (hg : ∀ st r, g st r → g' st r)
    (st : ListStore S D P W) (r : Partial.Outcome S D P W) :
    Partial.seq f g st r → Partial.seq f' g' st r :=
  Proofs.seq_mono hf hg st r

variable [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)
variable (f g : Program rules.quote D P) (st : ListStore S D P W) (r : Partial.Outcome S D P W)

@[simp] theorem denote_skip : denote rules spec Program.skip = Partial.pureT := rfl

@[simp] theorem denote_quote (v : Obj S D P) :
    denote rules spec (Program.quote v) = Partial.push v :=
  (Partial.denote_quote 0 0).trans (Partial.seq_pure _)

theorem denote_literal (v : Obj S D P) (hv : v ≠ .sym rules.quote) (hl : v.isLiteral = true) :
    denote rules spec (Program.word v hv) = Partial.push v :=
  (Partial.denote_literal hl 0).trans (Partial.seq_pure _)

theorem denote_seq :
    denote rules spec (f.seq g) = Partial.seq (denote rules spec f) (denote rules spec g) :=
  Partial.denote_append f.property g.val

theorem denote_iff_runs :
    denote rules spec f st r ↔ ∃ n, Runs rules spec n (f.start st) (Partial.result r) :=
  Partial.adequacy

/-- The shared input/output judgement can select only successful boxed returns,
or observe the entire store at a fault. -/
theorem View.observe_iff_runs (v : View S D P W I O) (i : I) (o : O) :
    v.observe (denote rules spec f) i o ↔
      ∃ st r, v.input i st ∧ (∃ n, Runs rules spec n (f.start st) (Partial.result r)) ∧
        v.output i st r o := by
  simp only [View.observe, denote_iff_runs]

/-- Both directions concern actual executions. The suffix may even have a
pending quote. The counts are existential since the prefix's final transition
is absent from a concatenated successful path. -/
theorem runs_append_iff (xs : List (Obj S D P)) :
    (∃ n, Runs rules spec n ⟨.code (.list (f.val ++ xs)), st, []⟩ (Partial.result r)) ↔
      (∃ t, (∃ n, Runs rules spec n (f.start st) (.done t)) ∧
        (∃ m, Runs rules spec m ⟨.code (.list xs), t, []⟩ (Partial.result r))) ∨
      (∃ e t, r = .error (e, t) ∧ ∃ n, Runs rules spec n (f.start st) (.error e t)) :=
  Proofs.runs_append_iff rules spec f xs st r

/-- Full finite-outcome refinement is compatible with composition on both sides. -/
theorem denote_seq_mono {a b a' b' : Program rules.quote D P}
    (ha : ∀ x y, denote rules spec a x y → denote rules spec a' x y)
    (hb : ∀ x y, denote rules spec b x y → denote rules spec b' x y) :
    denote rules spec (a.seq b) st r → denote rules spec (a'.seq b') st r := by
  rw [denote_seq, denote_seq]
  exact seq_mono ha hb st r

end Silmaril.Calculi.ForspCategory
