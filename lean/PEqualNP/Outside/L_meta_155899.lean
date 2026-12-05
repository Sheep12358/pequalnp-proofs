import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155899 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1013043899004816911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
