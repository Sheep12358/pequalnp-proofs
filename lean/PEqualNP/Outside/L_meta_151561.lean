import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151561 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611756388249518144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
