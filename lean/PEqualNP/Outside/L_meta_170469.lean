import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170469 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441889459288850624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
