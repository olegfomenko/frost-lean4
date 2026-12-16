import Lake
open Lake DSL

/-!
  # frost-lean4

  Machine-checked FROST (Komlo–Goldberg, SAC 2020): key generation, signing, and
  unforgeability in the random-oracle model. See `README.md`.
-/

package «frost-lean4» where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    -- The header linter demands a copyright/licence header; the licence is the owner's choice.
    ⟨`weak.linter.style.header, false⟩
  ]

require VCVio from git "https://github.com/Verified-zkEVM/VCVio" @ "v4.36.0"

@[default_target] lean_lib Frost
@[default_target] lean_lib Tests
