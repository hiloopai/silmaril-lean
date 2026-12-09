module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringWhitespace.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Scan.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

abbrev SpaceScans := ScalarScans IsSplitSpace

abbrev StringSpaceTests := StringScalarTests IsSplitSpace

end Silmaril.Languages.Starlark.Functions.Builtins
