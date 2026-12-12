import Lake
open Lake DSL

package a7

-- Yu's Ridout library (vendors Mathlib at fc4f59e5 and the OpenAI interpolation library).
require piRidout from git
  "https://github.com/YinkaiYu/pi-ridout-theorem" @ "cd15c3cb954bcfae74d765b29ef142d2dbb22352"

@[default_target]
lean_lib A7 where
  roots := #[`A7]
