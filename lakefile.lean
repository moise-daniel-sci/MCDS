import Lake
open Lake DSL

package «MCDS» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`warningAsError, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0-rc2"

@[default_target]
lean_lib «MCDS» where
  globs := #[.submodules `MCDS]
