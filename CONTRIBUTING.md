# Contributing to the heat-smoothing formalization

Keep the five advertised types identical in `Challenge.lean` and `Solution.lean`.
The Challenge imports only mathlib and contains one deliberate hole per statement.
Put proof changes in `HeatSmoothing/` and retain the equation references.
All Lean files use the module system. Preserve the toolchain and dependency pins
unless updating both manifests together. Run the checks in [README.md](README.md)
and describe any changes to scope and provenance in `formalization.yaml`.

The template and its verification scripts come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0).
The registry’s [policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
describes the source, metadata and comparison rules.
