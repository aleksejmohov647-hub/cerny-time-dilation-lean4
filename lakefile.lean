import Lake
open Lake DSL

package «ShiftedMetricMagma» where
  -- Standalone package: Init only, zero external dependencies

@[default_target]
lean_lib «ShiftedMetricMagma_Unified» where
  roots := #[`ShiftedMetricMagma_Unified]
