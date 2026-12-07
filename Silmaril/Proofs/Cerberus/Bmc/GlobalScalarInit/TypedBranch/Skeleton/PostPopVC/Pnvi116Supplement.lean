module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi116Supplement.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay Scoped.Pnvi116Supplement

private def addr (m : Model) (ptr : SE) : Int :=
  match pnviDenote m ptr with
  | .allocated _ a => a | .null => m.pnviNullAddress | .fn => m.pnviFnAddress

private theorem installedSum_agrees (m : Model) : intDenote (diagnostic m) installedSum =
    intDenote (diagnostic m) (pnviIndexTerm (pnviGetAddrTerm constructed)) + 3 := rfl

private theorem getAddr_congr (m : Model) (a b : SE) (h : pnviDenote m a = pnviDenote m b) :
    addr m a = addr m b := by unfold addr; rw [h]

private theorem conditional127 {r : Scoped.Result} {m : Model}
    (s : Asserted.sourceRef r.packet (.slot 172) = some 633)
    (i : meaning r.packet.nodes 633 = some input172) (o : meaning r.terms 8120 = some step127)
    (h : InputsOn r.packet (diagnostic m) [.slot 172]) : Holds r.terms (diagnostic m) 8120 := by
  have e := h (.slot 172) (by simp) 633 input172 s i
  change pnviDenote (diagnostic m) named = pnviDenote (diagnostic m) constructed at e
  have q := getAddr_congr (diagnostic m) named constructed e
  change addr (diagnostic m) named = m.pnviAddress base at q
  refine ⟨_,o,?_⟩
  change (m.pnviAddress upper = m.pnviAddress base + 3) ↔
    (m.pnviAddress upper = 3 + addr (diagnostic m) named)
  rw [q, Int.add_comm 3]

private theorem conditional128 {r : Scoped.Result} {m : Model}
    (s : Asserted.sourceRef r.packet (.slot 173) = some 634)
    (i : meaning r.packet.nodes 634 = some input173) (o : meaning r.terms 8122 = some step128)
    (h : InputsOn r.packet m [.slot 173]) : Holds r.terms m 8122 := by
  have e := h (.slot 173) (by simp) 634 input173 s i
  change pnviDenote m aliasPtr = pnviDenote m named at e
  refine ⟨_,o,?_⟩
  change (m.pnviAddress upper = 3 + addr m named) ↔
    (m.pnviAddress upper = 3 + addr m aliasPtr)
  rw [getAddr_congr m aliasPtr named e]

theorem computed123 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources123 r = some [.slot 412,.slot 172,.slot 173] := by
  unfold sources123
  rw [l.row126]
  rfl

theorem computed122 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources122 r = some [.slot 412,.slot 172,.slot 173] := by
  unfold sources122
  rw [computed123 l,l.native.row129]
  rfl

private theorem exactEval {ns : Array Node} {m : Model} {n : Nat} {t : SE}
    (term : meaning ns n = some t) (h : Holds ns m n) : eval m t := by
  obtain ⟨u,hu,v⟩ := h
  rw [term] at hu
  cases hu
  exact v

/-- Separately named conditional arithmetic/congruence reconstruction, not native replay. -/
theorem supplemental123 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources123 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8123 := by
  rw [computed123 l] at deps
  obtain rfl := Option.some.inj deps.symm
  have subset (s : Asserted.Source) (hs : s ∈ [.slot 412,.slot 172,.slot 173]) :
      InputsOn r.packet (diagnostic m) [s] := fun t ht => inputs t (List.mem_singleton.mp ht ▸ hs)
  have h126 := Scoped.validate_row (m := diagnostic m) v l.row126
    (fun _ e => nomatch e) (subset (.slot 412) (by simp))
  have h127 := conditional127 l.slot172 l.tree172 l.term127 (subset (.slot 172) (by simp))
  have h128 := conditional128 l.slot173 l.tree173 l.term128 (subset (.slot 173) (by simp))
  have e127 := exactEval l.term127 h127
  have e128 := exactEval l.term128 h128
  change eval (diagnostic m) installed ↔ eval (diagnostic m) (bound named) at e127
  change eval (diagnostic m) (bound named) ↔ eval (diagnostic m) (bound aliasPtr) at e128
  have e125 : eval (diagnostic m) (bound named) := e127.mp (exactEval l.term126 h126)
  have e124 : eval (diagnostic m) (bound aliasPtr) := e128.mp e125
  refine ⟨_,l.term123,?_⟩
  change intDenote (diagnostic m) (pnviIndexTerm upper) =
    intDenote (diagnostic m) (pnviIndexTerm (pnviAddrTerm offset))
  -- The selector and address equality use the same integer denotation.
  exact e124

theorem supplemental122 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources122 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8110 := by
  have ds : sources123 r = some support := (computed123 l).trans ((computed122 l).symm.trans deps)
  have e123 := exactEval l.term123 (supplemental123 v l ds inputs)
  have e129 := exactEval l.term129 (Scoped.validate_row (m := diagnostic m) v l.native.row129
    (fun _ e => nomatch e) (fun _ e => nomatch e))
  change intDenote (diagnostic m) (pnviIndexTerm upper) =
    intDenote (diagnostic m) (pnviIndexTerm (pnviAddrTerm offset)) at e123
  change intDenote (diagnostic m) (pnviIndexTerm (pnviAddrTerm offset)) =
    intDenote (diagnostic m) offset at e129
  exact ⟨_,l.term122,e123.trans e129⟩

private theorem computed110 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources110 r = some [.slot 407,.slot 173] := by
  unfold sources110
  rw [l.row114,l.native.earlier.earlier.earlier.row105,l.native.earlier.earlier.earlier.row106]
  rfl

theorem computed118 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources118 r = some [.slot 407,.slot 173] := by
  unfold sources118
  rw [l.native.earlier.row119,computed110 l]
  rfl

theorem computed120 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources120 r = some [.slot 412,.slot 172,.slot 173] := by
  unfold sources120
  rw [l.native.earlier.row121,computed122 l]
  rfl

theorem computed116 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources116 r = some [.slot 407,.slot 173,.slot 412,.slot 172] := by
  unfold sources116
  rw [l.native.earlier.earlier.row117,computed118 l,computed120 l]
  rfl

private theorem conditional115 {r : Scoped.Result} {w f s : ByteArray} {m : Model} (l : Attached r w f s)
    (h : InputsOn r.packet m [.slot 173]) : Holds r.terms m 8125 := by
  have e := h (.slot 173) (by simp) 634 input173 l.slot173 l.tree173
  change pnviDenote m aliasPtr = pnviDenote m named at e
  refine ⟨_,l.term115,?_⟩
  change (pnviAddrDenote m eventAddress = addr m named) ↔ (pnviAddrDenote m eventAddress = addr m aliasPtr)
  rw [getAddr_congr m aliasPtr named e]

private theorem supplemental110 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    (inputs : InputsOn r.packet m [.slot 407,.slot 173]) : Holds r.terms m 8098 := by
  have h114 := Scoped.validate_row v l.row114 (fun _ e => nomatch e)
    (show InputsOn r.packet m [.slot 407] from fun s hs => inputs s (by simpa using Or.inl (List.mem_singleton.mp hs)))
  have h115 := conditional115 l (show InputsOn r.packet m [.slot 173] from fun s hs =>
    inputs s (by rw [List.mem_singleton.mp hs]; simp))
  have e115 := exactEval l.term115 h115
  change eval m (compares named) ↔ eval m (compares aliasPtr) at e115
  have e113 : eval m (compares aliasPtr) := e115.mp (exactEval l.term114 h114)
  have h105 := Scoped.validate_row (m := m) v l.native.earlier.earlier.earlier.row105
    (fun _ e => nomatch e) (fun _ e => nomatch e)
  have h106 := Scoped.validate_row (m := m) v l.native.earlier.earlier.earlier.row106
    (fun _ e => nomatch e) (fun _ e => nomatch e)
  have e105 := exactEval l.term105 h105
  have e106 := exactEval l.term106 h106
  change pnviAddrDenote m pivot = pnviAddrDenote m rebuilt at e105
  change pnviAddrDenote m eventAddress = pnviAddrDenote m pivot at e113
  have e112 : pnviAddrDenote m eventAddress = pnviAddrDenote m rebuilt := e113.trans e105
  have e111 : intDenote m (pnviIndexTerm eventAddress) = intDenote m (pnviIndexTerm rebuilt) := e112
  change intDenote m (pnviIndexTerm rebuilt) = intDenote m (pnviIndexTerm pivot) at e106
  exact ⟨_,l.term110,e111.trans e106⟩

theorem supplemental118 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources118 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8101 := by
  rw [computed118 l] at deps
  obtain rfl := Option.some.inj deps.symm
  have e110 := exactEval l.term110 (supplemental110 v l inputs)
  have e119 := exactEval l.term119 (Scoped.validate_row (m := diagnostic m) v l.native.earlier.row119
    (fun _ e => nomatch e) (fun _ e => nomatch e))
  change ¬ eval (diagnostic m) step110 ∨ eval (diagnostic m) step118 ∨ False at e119
  exact ⟨_,l.term118, (e119.resolve_left (fun hn => hn e110)).resolve_right id⟩

theorem supplemental120 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources120 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8106 := by
  have ds : sources122 r = some support := (computed122 l).trans ((computed120 l).symm.trans deps)
  have e122 := exactEval l.term122 (supplemental122 v l ds inputs)
  have e121 := exactEval l.term121 (Scoped.validate_row (m := diagnostic m) v l.native.earlier.row121
    (fun _ e => nomatch e) (fun _ e => nomatch e))
  change ¬ eval (diagnostic m) step122 ∨ eval (diagnostic m) step120 ∨ False at e121
  exact ⟨_,l.term120, (e121.resolve_left (fun hn => hn e122)).resolve_right id⟩

theorem supplemental116 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources116 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8062 := by
  rw [computed116 l] at deps
  obtain rfl := Option.some.inj deps.symm
  have inp118 : InputsOn r.packet (diagnostic m) [.slot 407,.slot 173] := fun t ht => inputs t (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    rcases ht with h | h <;> simp [h])
  have inp120 : InputsOn r.packet (diagnostic m) [.slot 412,.slot 172,.slot 173] := fun t ht => inputs t (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    rcases ht with h | h | h <;> simp [h])
  have e118 := exactEval l.term118 (supplemental118 v l (computed118 l) inp118)
  have e120 := exactEval l.term120 (supplemental120 v l (computed120 l) inp120)
  have e117 := exactEval l.term117 (Scoped.validate_row (m := diagnostic m) v l.native.earlier.earlier.row117
    (fun _ e => nomatch e) (fun _ e => nomatch e))
  change ¬ eval (diagnostic m) step118 ∨ ¬ eval (diagnostic m) step120 ∨ eval (diagnostic m) step116 ∨ False at e117
  exact ⟨_,l.term116, ((e117.resolve_left (fun hn => hn e118)).resolve_left (fun hn => hn e120)).resolve_right id⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement
