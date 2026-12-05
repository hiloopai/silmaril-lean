module

public import Silmaril.Formats.Cookbook.BytesAscii
public import Silmaril.Formats.Cookbook.OrderedPrefix
public import Silmaril.Formats.Cookbook.JsonNumberCst
public import Silmaril.Formats.Cookbook.TiktokenVocabulary
public import Silmaril.Formats.Cookbook.CarrierLookup

/-!
# Consumer Cookbook Check Suite

Builds all independent consumer cookbook recipes together under `--wfail`:
```sh
lake build --wfail +Silmaril.Formats.Cookbook.Checks
```

Each recipe can also be checked independently:
```sh
lake build --wfail +Silmaril.Formats.Cookbook.BytesAscii
lake build --wfail +Silmaril.Formats.Cookbook.OrderedPrefix
lake build --wfail +Silmaril.Formats.Cookbook.JsonNumberCst
lake build --wfail +Silmaril.Formats.Cookbook.TiktokenVocabulary
lake build --wfail +Silmaril.Formats.Cookbook.CarrierLookup
```
-/
