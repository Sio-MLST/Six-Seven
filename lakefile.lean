import Lake
open Lake DSL

package sixSeven

-- Pinned dependency: Yin-Kai Yu's formalization (vendors the OpenAI interpolation library as `OAI`).
-- Mathlib is pulled in transitively at the commit that repository pins.
require piPower from git
  "https://github.com/YinkaiYu/pi-base-b-irrationality-exponent" @ "9b4e21975e43765af5216efa79ad3649b7512a94"

@[default_target]
lean_lib SixSeven where
  roots := #[`SixSeven.Defs, `SixSeven.Refutation, `SixSeven.Ladder]

lean_lib ERH where
  srcDir := "erh"
  roots := #[`ERH.BBP, `ERH.Reduction, `ERH.Statement]
