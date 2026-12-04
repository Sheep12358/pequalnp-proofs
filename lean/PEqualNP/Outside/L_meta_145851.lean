import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145851 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14450080878464401407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
