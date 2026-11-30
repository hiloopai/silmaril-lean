module

public import Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteLeaves.TranslationCeiling.Return

public section

namespace Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling

open Silmaril.Semantics.TranslationCeiling (SoundOn)
open Silmaril.X86 (Word)

theorem bodyMatch_le_denotationCeiling : bodyMatch ≤ denotationCeiling :=
  fun _ matched => ⟨_, matched, fun _ => rfl⟩

theorem joint_denotation_soundOn (bias : Word) :
    SoundOn (callProfile bias) denotationCeiling (bodyMatch ⊓ contractMatch) :=
  inf_le_right.trans (inf_le_left.trans bodyMatch_le_denotationCeiling)

/-- Agreement of the executable decoded values transfers to a finite machine
return under the checked contract and the admitted call premises. -/
theorem denotation_inf_contract_le_returnCeiling (bias : Word) :
    denotationCeiling ⊓ contractMatch ≤ returnCeiling bias :=
  Proofs.Elf.Corpus.SqliteLeaves.TranslationCeiling.denotation_inf_contract_le_returnCeiling bias

/-- Both syntactic checks together establish the fixed return observation. -/
theorem joint_le_returnCeiling (bias : Word) : bodyMatch ⊓ contractMatch ≤ returnCeiling bias :=
  (inf_le_inf_right contractMatch bodyMatch_le_denotationCeiling).trans
    (denotation_inf_contract_le_returnCeiling bias)

theorem joint_soundOn (bias : Word) :
    SoundOn (callProfile bias) (returnCeiling bias) (bodyMatch ⊓ contractMatch) :=
  inf_le_right.trans (joint_le_returnCeiling bias)

end Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling
