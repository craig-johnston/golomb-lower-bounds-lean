import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209014 : CertTree := (.conflictDup 2 4 8 11)
theorem t209014_ok : checkTreeNode 12 85 16 [1,3,14,10,12,8,5,6,15,7,2] [] [] t209014 = true := by
  decide +kernel
def t209013 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209013_ok : checkTreeNode 12 85 16 [1,3,14,10,12,8,5,6,0,7,2] [15] [] t209013 = true := by
  decide +kernel
def t204388 : CertTree := (.conflictDup 4 7 8 11)
theorem t204388_ok : checkTreeNode 12 85 15 [1,3,0,12,10,8,5,6,14,7,2] [] [] t204388 = true := by
  decide +kernel
def t204387 : CertTree := (.conflictDup 1 4 4 8)
theorem t204387_ok : checkTreeNode 12 85 15 [1,3,14,12,10,8,5,6,0,7,2] [] [] t204387 = true := by
  decide +kernel
def t204386 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204386_ok : checkTreeNode 12 85 15 [1,3,0,12,10,8,5,6,0,7,2] [14] [] t204386 = true := by
  decide +kernel
def t204385 : CertTree := (.conflictDup 4 6 7 9)
theorem t204385_ok : checkTreeNode 12 85 15 [1,3,0,10,12,8,5,6,14,7,2] [] [] t204385 = true := by
  decide +kernel
def t204384 : CertTree := (.branch false t209013 [(8,t209014)])
theorem t204384_ok : checkTreeNode 12 85 15 [1,3,14,10,12,8,5,6,0,7,2] [] [] t204384 = true := by
  dsimp only [t204384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209013_ok,t209014_ok]
  decide +kernel
def t204383 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204383_ok : checkTreeNode 12 85 15 [1,3,0,10,12,8,5,6,0,7,2] [14] [] t204383 = true := by
  decide +kernel
def t204382 : CertTree := (.conflictDup 3 5 8 10)
theorem t204382_ok : checkTreeNode 12 85 15 [1,3,0,13,9,7,5,6,14,8,2] [] [] t204382 = true := by
  decide +kernel
def t204381 : CertTree := (.conflictDup 0 3 5 8)
theorem t204381_ok : checkTreeNode 12 85 15 [1,3,14,13,9,7,5,6,0,8,2] [] [] t204381 = true := by
  decide +kernel
def t204380 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204380_ok : checkTreeNode 12 85 15 [1,3,0,13,9,7,5,6,0,8,2] [14] [] t204380 = true := by
  decide +kernel
def t204379 : CertTree := (.conflictDup 3 5 8 11)
theorem t204379_ok : checkTreeNode 12 85 15 [1,3,0,9,14,7,5,6,13,8,2] [] [] t204379 = true := by
  decide +kernel
def t204378 : CertTree := (.conflictDup 2 4 8 11)
theorem t204378_ok : checkTreeNode 12 85 15 [1,3,14,9,0,7,5,6,13,8,2] [] [] t204378 = true := by
  decide +kernel
def t204377 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204377_ok : checkTreeNode 12 85 15 [1,3,0,9,0,7,5,6,13,8,2] [14] [] t204377 = true := by
  decide +kernel
def t204376 : CertTree := (.conflictDup 3 5 8 10)
theorem t204376_ok : checkTreeNode 12 85 15 [1,3,0,9,13,7,5,6,14,8,2] [] [] t204376 = true := by
  decide +kernel
def t204375 : CertTree := (.conflictDup 0 3 5 8)
theorem t204375_ok : checkTreeNode 12 85 15 [1,3,14,9,13,7,5,6,0,8,2] [] [] t204375 = true := by
  decide +kernel
def t204374 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204374_ok : checkTreeNode 12 85 15 [1,3,0,9,13,7,5,6,0,8,2] [14] [] t204374 = true := by
  decide +kernel
def t204373 : CertTree := (.conflictDup 2 4 8 10)
theorem t204373_ok : checkTreeNode 12 85 15 [1,3,13,9,0,7,5,6,14,8,2] [] [] t204373 = true := by
  decide +kernel
def t204372 : CertTree := (.conflictDup 0 4 4 7)
theorem t204372_ok : checkTreeNode 12 85 15 [1,3,13,9,14,7,5,6,0,8,2] [] [] t204372 = true := by
  decide +kernel
def t204371 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t204371_ok : checkTreeNode 12 85 15 [1,3,13,9,0,7,5,6,0,8,2] [14] [] t204371 = true := by
  decide +kernel
def t204370 : CertTree := (.conflictDup 4 8 8 11)
theorem t204370_ok : checkTreeNode 12 85 15 [1,3,0,9,7,8,5,6,14,10,2] [] [] t204370 = true := by
  decide +kernel
def t204369 : CertTree := (.conflictDup 1 4 4 8)
theorem t204369_ok : checkTreeNode 12 85 15 [1,3,14,9,7,8,5,6,0,10,2] [] [] t204369 = true := by
  decide +kernel
def t204368 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204368_ok : checkTreeNode 12 85 15 [1,3,0,9,7,8,5,6,0,10,2] [14] [] t204368 = true := by
  decide +kernel
def t204367 : CertTree := (.conflictDup 3 6 8 10)
theorem t204367_ok : checkTreeNode 12 85 15 [1,3,0,7,9,8,5,6,14,10,2] [] [] t204367 = true := by
  decide +kernel
def t204366 : CertTree := (.conflictDup 1 3 4 6)
theorem t204366_ok : checkTreeNode 12 85 15 [1,3,14,7,9,8,5,6,0,10,2] [] [] t204366 = true := by
  decide +kernel
def t204365 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204365_ok : checkTreeNode 12 85 15 [1,3,0,7,9,8,5,6,0,10,2] [14] [] t204365 = true := by
  decide +kernel
def t193143 : CertTree := (.branch false t204386 [(2,t204387),(8,t204388)])
theorem t193143_ok : checkTreeNode 12 85 14 [1,3,0,12,10,8,5,6,0,7,2] [] [] t193143 = true := by
  dsimp only [t193143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204386_ok,t204387_ok,t204388_ok]
  decide +kernel
def t193142 : CertTree := (.branch false t204383 [(2,t204384),(8,t204385)])
theorem t193142_ok : checkTreeNode 12 85 14 [1,3,0,10,12,8,5,6,0,7,2] [] [] t193142 = true := by
  dsimp only [t193142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204383_ok,t204384_ok,t204385_ok]
  decide +kernel
def t193141 : CertTree := (.conflictDup 4 6 6 9)
theorem t193141_ok : checkTreeNode 12 85 14 [1,3,0,12,8,13,5,6,10,7,2] [] [] t193141 = true := by
  decide +kernel
def t193140 : CertTree := (.conflictDup 0 3 8 10)
theorem t193140_ok : checkTreeNode 12 85 14 [1,3,13,12,8,0,5,6,10,7,2] [] [] t193140 = true := by
  decide +kernel
def t193139 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193139_ok : checkTreeNode 12 85 14 [1,3,0,12,8,0,5,6,10,7,2] [13] [] t193139 = true := by
  decide +kernel
def t193138 : CertTree := (.conflictDup 3 5 8 10)
theorem t193138_ok : checkTreeNode 12 85 14 [1,3,0,12,8,10,5,6,13,7,2] [] [] t193138 = true := by
  decide +kernel
def t193137 : CertTree := (.conflictDup 0 4 4 8)
theorem t193137_ok : checkTreeNode 12 85 14 [1,3,13,12,8,10,5,6,0,7,2] [] [] t193137 = true := by
  decide +kernel
def t193136 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193136_ok : checkTreeNode 12 85 14 [1,3,0,12,8,10,5,6,0,7,2] [13] [] t193136 = true := by
  decide +kernel
def t193135 : CertTree := (.conflictDup 4 6 8 10)
theorem t193135_ok : checkTreeNode 12 85 14 [1,3,0,10,8,12,5,6,13,7,2] [] [] t193135 = true := by
  decide +kernel
def t193134 : CertTree := (.conflictDup 2 4 5 8)
theorem t193134_ok : checkTreeNode 12 85 14 [1,3,13,10,8,12,5,6,0,7,2] [] [] t193134 = true := by
  decide +kernel
def t193133 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193133_ok : checkTreeNode 12 85 14 [1,3,0,10,8,12,5,6,0,7,2] [13] [] t193133 = true := by
  decide +kernel
def t193132 : CertTree := (.conflictDup 2 4 8 11)
theorem t193132_ok : checkTreeNode 12 85 14 [1,3,12,10,8,0,5,6,13,7,2] [] [] t193132 = true := by
  decide +kernel
def t193131 : CertTree := (.conflictDup 3 5 5 7)
theorem t193131_ok : checkTreeNode 12 85 14 [1,3,12,10,8,13,5,6,0,7,2] [] [] t193131 = true := by
  decide +kernel
def t193130 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t193130_ok : checkTreeNode 12 85 14 [1,3,12,10,8,0,5,6,0,7,2] [13] [] t193130 = true := by
  decide +kernel
def t193129 : CertTree := (.conflictDup 4 6 8 11)
theorem t193129_ok : checkTreeNode 12 85 14 [1,3,0,8,12,10,5,6,13,7,2] [] [] t193129 = true := by
  decide +kernel
def t193128 : CertTree := (.conflictDup 2 4 5 8)
theorem t193128_ok : checkTreeNode 12 85 14 [1,3,13,8,12,10,5,6,0,7,2] [] [] t193128 = true := by
  decide +kernel
def t193127 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193127_ok : checkTreeNode 12 85 14 [1,3,0,8,12,10,5,6,0,7,2] [13] [] t193127 = true := by
  decide +kernel
def t193126 : CertTree := (.conflictDup 4 6 8 11)
theorem t193126_ok : checkTreeNode 12 85 14 [1,3,0,8,10,12,5,6,13,7,2] [] [] t193126 = true := by
  decide +kernel
def t193125 : CertTree := (.conflictDup 0 3 5 7)
theorem t193125_ok : checkTreeNode 12 85 14 [1,3,13,8,10,12,5,6,0,7,2] [] [] t193125 = true := by
  decide +kernel
def t193124 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193124_ok : checkTreeNode 12 85 14 [1,3,0,8,10,12,5,6,0,7,2] [13] [] t193124 = true := by
  decide +kernel
def t193123 : CertTree := (.conflictDup 2 4 8 10)
theorem t193123_ok : checkTreeNode 12 85 14 [1,3,12,8,10,0,5,6,13,7,2] [] [] t193123 = true := by
  decide +kernel
def t193122 : CertTree := (.conflictDup 0 4 5 8)
theorem t193122_ok : checkTreeNode 12 85 14 [1,3,12,8,10,13,5,6,0,7,2] [] [] t193122 = true := by
  decide +kernel
def t193121 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t193121_ok : checkTreeNode 12 85 14 [1,3,12,8,10,0,5,6,0,7,2] [13] [] t193121 = true := by
  decide +kernel
def t193120 : CertTree := (.conflictDup 4 7 8 10)
theorem t193120_ok : checkTreeNode 12 85 14 [1,3,0,0,9,7,5,6,13,8,2] [] [] t193120 = true := by
  decide +kernel
def t193119 : CertTree := (.branch false t204380 [(2,t204381),(8,t204382)])
theorem t193119_ok : checkTreeNode 12 85 14 [1,3,0,13,9,7,5,6,0,8,2] [] [] t193119 = true := by
  dsimp only [t193119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204380_ok,t204381_ok,t204382_ok]
  decide +kernel
def t193118 : CertTree := (.conflictDup 1 3 4 6)
theorem t193118_ok : checkTreeNode 12 85 14 [1,3,13,0,9,7,5,6,0,8,2] [] [] t193118 = true := by
  decide +kernel
def t193117 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t193117_ok : checkTreeNode 12 85 14 [1,3,0,0,9,7,5,6,0,8,2] [13] [] t193117 = true := by
  decide +kernel
def t193116 : CertTree := (.branch false t204377 [(2,t204378),(4,t204379)])
theorem t193116_ok : checkTreeNode 12 85 14 [1,3,0,9,0,7,5,6,13,8,2] [] [] t193116 = true := by
  dsimp only [t193116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204377_ok,t204378_ok,t204379_ok]
  decide +kernel
def t193115 : CertTree := (.branch false t204374 [(2,t204375),(8,t204376)])
theorem t193115_ok : checkTreeNode 12 85 14 [1,3,0,9,13,7,5,6,0,8,2] [] [] t193115 = true := by
  dsimp only [t193115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204374_ok,t204375_ok,t204376_ok]
  decide +kernel
def t193114 : CertTree := (.branch false t204371 [(4,t204372),(8,t204373)])
theorem t193114_ok : checkTreeNode 12 85 14 [1,3,13,9,0,7,5,6,0,8,2] [] [] t193114 = true := by
  dsimp only [t193114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204371_ok,t204372_ok,t204373_ok]
  decide +kernel
def t193113 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t193113_ok : checkTreeNode 12 85 14 [1,3,0,9,0,7,5,6,0,8,2] [13] [] t193113 = true := by
  decide +kernel
def t193112 : CertTree := (.conflictDup 4 7 8 10)
theorem t193112_ok : checkTreeNode 12 85 14 [1,3,0,12,7,9,5,6,13,8,2] [] [] t193112 = true := by
  decide +kernel
def t193111 : CertTree := (.conflictDup 1 3 4 6)
theorem t193111_ok : checkTreeNode 12 85 14 [1,3,13,12,7,9,5,6,0,8,2] [] [] t193111 = true := by
  decide +kernel
def t193110 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193110_ok : checkTreeNode 12 85 14 [1,3,0,12,7,9,5,6,0,8,2] [13] [] t193110 = true := by
  decide +kernel
def t193109 : CertTree := (.conflictDup 4 6 8 10)
theorem t193109_ok : checkTreeNode 12 85 14 [1,3,0,9,7,13,5,6,12,8,2] [] [] t193109 = true := by
  decide +kernel
def t193108 : CertTree := (.conflictDup 2 4 8 11)
theorem t193108_ok : checkTreeNode 12 85 14 [1,3,13,9,7,0,5,6,12,8,2] [] [] t193108 = true := by
  decide +kernel
def t193107 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193107_ok : checkTreeNode 12 85 14 [1,3,0,9,7,0,5,6,12,8,2] [13] [] t193107 = true := by
  decide +kernel
def t193106 : CertTree := (.conflictDup 5 8 8 11)
theorem t193106_ok : checkTreeNode 12 85 14 [1,3,0,9,7,12,5,6,13,8,2] [] [] t193106 = true := by
  decide +kernel
def t193105 : CertTree := (.conflictDup 0 3 5 7)
theorem t193105_ok : checkTreeNode 12 85 14 [1,3,13,9,7,12,5,6,0,8,2] [] [] t193105 = true := by
  decide +kernel
def t193104 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193104_ok : checkTreeNode 12 85 14 [1,3,0,9,7,12,5,6,0,8,2] [13] [] t193104 = true := by
  decide +kernel
def t193103 : CertTree := (.branch false t204368 [(2,t204369),(8,t204370)])
theorem t193103_ok : checkTreeNode 12 85 14 [1,3,0,9,7,8,5,6,0,10,2] [] [] t193103 = true := by
  dsimp only [t193103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204368_ok,t204369_ok,t204370_ok]
  decide +kernel
def t193102 : CertTree := (.conflictDup 4 6 8 10)
theorem t193102_ok : checkTreeNode 12 85 14 [1,3,0,7,12,9,5,6,13,8,2] [] [] t193102 = true := by
  decide +kernel
def t193101 : CertTree := (.conflictDup 2 4 5 8)
theorem t193101_ok : checkTreeNode 12 85 14 [1,3,13,7,12,9,5,6,0,8,2] [] [] t193101 = true := by
  decide +kernel
def t193100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193100_ok : checkTreeNode 12 85 14 [1,3,0,7,12,9,5,6,0,8,2] [13] [] t193100 = true := by
  decide +kernel
def t193099 : CertTree := (.conflictDup 0 4 8 11)
theorem t193099_ok : checkTreeNode 12 85 14 [1,3,12,7,0,9,5,6,13,8,2] [] [] t193099 = true := by
  decide +kernel
def t193098 : CertTree := (.conflictDup 3 5 5 8)
theorem t193098_ok : checkTreeNode 12 85 14 [1,3,12,7,13,9,5,6,0,8,2] [] [] t193098 = true := by
  decide +kernel
def t193097 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t193097_ok : checkTreeNode 12 85 14 [1,3,12,7,0,9,5,6,0,8,2] [13] [] t193097 = true := by
  decide +kernel
def t193096 : CertTree := (.conflictDup 4 6 8 11)
theorem t193096_ok : checkTreeNode 12 85 14 [1,3,0,7,9,13,5,6,12,8,2] [] [] t193096 = true := by
  decide +kernel
def t193095 : CertTree := (.conflictDup 2 4 8 10)
theorem t193095_ok : checkTreeNode 12 85 14 [1,3,13,7,9,0,5,6,12,8,2] [] [] t193095 = true := by
  decide +kernel
def t193094 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193094_ok : checkTreeNode 12 85 14 [1,3,0,7,9,0,5,6,12,8,2] [13] [] t193094 = true := by
  decide +kernel
def t193093 : CertTree := (.conflictDup 5 8 8 11)
theorem t193093_ok : checkTreeNode 12 85 14 [1,3,0,7,9,12,5,6,13,8,2] [] [] t193093 = true := by
  decide +kernel
def t193092 : CertTree := (.conflictDup 1 4 5 8)
theorem t193092_ok : checkTreeNode 12 85 14 [1,3,13,7,9,12,5,6,0,8,2] [] [] t193092 = true := by
  decide +kernel
def t193091 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193091_ok : checkTreeNode 12 85 14 [1,3,0,7,9,12,5,6,0,8,2] [13] [] t193091 = true := by
  decide +kernel
def t193090 : CertTree := (.branch false t204365 [(2,t204366),(8,t204367)])
theorem t193090_ok : checkTreeNode 12 85 14 [1,3,0,7,9,8,5,6,0,10,2] [] [] t193090 = true := by
  dsimp only [t193090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204365_ok,t204366_ok,t204367_ok]
  decide +kernel
def t169952 : CertTree := (.conflictDup 5 8 8 10)
theorem t169952_ok : checkTreeNode 12 85 13 [1,3,0,0,10,8,5,6,12,7,2] [] [] t169952 = true := by
  decide +kernel
def t169951 : CertTree := (.advance 5 7 t193143)
theorem t169951_ok : checkTreeNode 12 85 13 [1,3,0,12,10,8,5,6,0,7,2] [] [] t169951 = true := by
  dsimp only [t169951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193143_ok]
  decide +kernel
def t169950 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t169950_ok : checkTreeNode 12 85 13 [1,3,12,0,10,8,5,6,0,7,2] [] [] t169950 = true := by
  decide +kernel
def t169949 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169949_ok : checkTreeNode 12 85 13 [1,3,0,0,10,8,5,6,0,7,2] [12] [] t169949 = true := by
  decide +kernel
def t169948 : CertTree := (.conflictDup 5 8 8 10)
theorem t169948_ok : checkTreeNode 12 85 13 [1,3,0,10,0,8,5,6,12,7,2] [] [] t169948 = true := by
  decide +kernel
def t169947 : CertTree := (.advance 5 7 t193142)
theorem t169947_ok : checkTreeNode 12 85 13 [1,3,0,10,12,8,5,6,0,7,2] [] [] t169947 = true := by
  dsimp only [t169947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193142_ok]
  decide +kernel
def t169946 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t169946_ok : checkTreeNode 12 85 13 [1,3,12,10,0,8,5,6,0,7,2] [] [] t169946 = true := by
  decide +kernel
def t169945 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169945_ok : checkTreeNode 12 85 13 [1,3,0,10,0,8,5,6,0,7,2] [12] [] t169945 = true := by
  decide +kernel
def t169944 : CertTree := (.conflictDup 5 7 8 10)
theorem t169944_ok : checkTreeNode 12 85 13 [1,3,0,0,8,12,5,6,10,7,2] [] [] t169944 = true := by
  decide +kernel
def t169943 : CertTree := (.branch false t193139 [(2,t193140),(5,t193141)])
theorem t169943_ok : checkTreeNode 12 85 13 [1,3,0,12,8,0,5,6,10,7,2] [] [] t169943 = true := by
  dsimp only [t169943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193139_ok,t193140_ok,t193141_ok]
  decide +kernel
def t169942 : CertTree := (.conflictDup 0 3 7 9)
theorem t169942_ok : checkTreeNode 12 85 13 [1,3,12,0,8,0,5,6,10,7,2] [] [] t169942 = true := by
  decide +kernel
def t169941 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t169941_ok : checkTreeNode 12 85 13 [1,3,0,0,8,0,5,6,10,7,2] [12] [] t169941 = true := by
  decide +kernel
def t169940 : CertTree := (.conflictDup 5 8 8 11)
theorem t169940_ok : checkTreeNode 12 85 13 [1,3,0,0,8,10,5,6,12,7,2] [] [] t169940 = true := by
  decide +kernel
def t169939 : CertTree := (.branch false t193136 [(2,t193137),(8,t193138)])
theorem t169939_ok : checkTreeNode 12 85 13 [1,3,0,12,8,10,5,6,0,7,2] [] [] t169939 = true := by
  dsimp only [t169939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193136_ok,t193137_ok,t193138_ok]
  decide +kernel
def t169938 : CertTree := (.conflictDup 1 3 5 7)
theorem t169938_ok : checkTreeNode 12 85 13 [1,3,12,0,8,10,5,6,0,7,2] [] [] t169938 = true := by
  decide +kernel
def t169937 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169937_ok : checkTreeNode 12 85 13 [1,3,0,0,8,10,5,6,0,7,2] [12] [] t169937 = true := by
  decide +kernel
def t169936 : CertTree := (.conflictDup 3 5 7 9)
theorem t169936_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,5,6,12,7,2] [] [] t169936 = true := by
  decide +kernel
def t169935 : CertTree := (.branch false t193133 [(2,t193134),(8,t193135)])
theorem t169935_ok : checkTreeNode 12 85 13 [1,3,0,10,8,12,5,6,0,7,2] [] [] t169935 = true := by
  dsimp only [t169935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193133_ok,t193134_ok,t193135_ok]
  decide +kernel
def t169934 : CertTree := (.branch false t193130 [(5,t193131),(8,t193132)])
theorem t169934_ok : checkTreeNode 12 85 13 [1,3,12,10,8,0,5,6,0,7,2] [] [] t169934 = true := by
  dsimp only [t169934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193130_ok,t193131_ok,t193132_ok]
  decide +kernel
def t169933 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t169933_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,5,6,0,7,2] [12] [] t169933 = true := by
  decide +kernel
def t169932 : CertTree := (.conflictDup 5 8 8 11)
theorem t169932_ok : checkTreeNode 12 85 13 [1,3,0,8,0,10,5,6,12,7,2] [] [] t169932 = true := by
  decide +kernel
def t169931 : CertTree := (.branch false t193127 [(2,t193128),(8,t193129)])
theorem t169931_ok : checkTreeNode 12 85 13 [1,3,0,8,12,10,5,6,0,7,2] [] [] t169931 = true := by
  dsimp only [t169931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193127_ok,t193128_ok,t193129_ok]
  decide +kernel
def t169930 : CertTree := (.conflictDup 1 3 5 7)
theorem t169930_ok : checkTreeNode 12 85 13 [1,3,12,8,0,10,5,6,0,7,2] [] [] t169930 = true := by
  decide +kernel
def t169929 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169929_ok : checkTreeNode 12 85 13 [1,3,0,8,0,10,5,6,0,7,2] [12] [] t169929 = true := by
  decide +kernel
def t169928 : CertTree := (.conflictDup 3 5 7 9)
theorem t169928_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,5,6,12,7,2] [] [] t169928 = true := by
  decide +kernel
def t169927 : CertTree := (.branch false t193124 [(2,t193125),(8,t193126)])
theorem t169927_ok : checkTreeNode 12 85 13 [1,3,0,8,10,12,5,6,0,7,2] [] [] t169927 = true := by
  dsimp only [t169927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193124_ok,t193125_ok,t193126_ok]
  decide +kernel
def t169926 : CertTree := (.branch false t193121 [(5,t193122),(8,t193123)])
theorem t169926_ok : checkTreeNode 12 85 13 [1,3,12,8,10,0,5,6,0,7,2] [] [] t169926 = true := by
  dsimp only [t169926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193121_ok,t193122_ok,t193123_ok]
  decide +kernel
def t169925 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t169925_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,5,6,0,7,2] [12] [] t169925 = true := by
  decide +kernel
def t169924 : CertTree := (.branch false t193117 [(2,t193118),(3,t193119),(8,t193120)])
theorem t169924_ok : checkTreeNode 12 85 13 [1,3,0,0,9,7,5,6,0,8,2] [] [] t169924 = true := by
  dsimp only [t169924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193117_ok,t193118_ok,t193119_ok,t193120_ok]
  decide +kernel
def t169923 : CertTree := (.branch false t193113 [(2,t193114),(4,t193115),(8,t193116)])
theorem t169923_ok : checkTreeNode 12 85 13 [1,3,0,9,0,7,5,6,0,8,2] [] [] t169923 = true := by
  dsimp only [t169923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193113_ok,t193114_ok,t193115_ok,t193116_ok]
  decide +kernel
def t169922 : CertTree := (.conflictDup 4 6 8 11)
theorem t169922_ok : checkTreeNode 12 85 13 [1,3,0,0,7,12,5,6,9,8,2] [] [] t169922 = true := by
  decide +kernel
def t169921 : CertTree := (.conflictDup 3 5 8 11)
theorem t169921_ok : checkTreeNode 12 85 13 [1,3,0,12,7,0,5,6,9,8,2] [] [] t169921 = true := by
  decide +kernel
def t169920 : CertTree := (.conflictDup 1 3 7 9)
theorem t169920_ok : checkTreeNode 12 85 13 [1,3,12,0,7,0,5,6,9,8,2] [] [] t169920 = true := by
  decide +kernel
def t169919 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t169919_ok : checkTreeNode 12 85 13 [1,3,0,0,7,0,5,6,9,8,2] [12] [] t169919 = true := by
  decide +kernel
def t169918 : CertTree := (.conflictDup 5 8 8 10)
theorem t169918_ok : checkTreeNode 12 85 13 [1,3,0,0,7,9,5,6,12,8,2] [] [] t169918 = true := by
  decide +kernel
def t169917 : CertTree := (.branch false t193110 [(2,t193111),(8,t193112)])
theorem t169917_ok : checkTreeNode 12 85 13 [1,3,0,12,7,9,5,6,0,8,2] [] [] t169917 = true := by
  dsimp only [t169917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193110_ok,t193111_ok,t193112_ok]
  decide +kernel
def t169916 : CertTree := (.conflictDup 0 3 4 6)
theorem t169916_ok : checkTreeNode 12 85 13 [1,3,12,0,7,9,5,6,0,8,2] [] [] t169916 = true := by
  decide +kernel
def t169915 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169915_ok : checkTreeNode 12 85 13 [1,3,0,0,7,9,5,6,0,8,2] [12] [] t169915 = true := by
  decide +kernel
def t169914 : CertTree := (.branch false t193107 [(2,t193108),(5,t193109)])
theorem t169914_ok : checkTreeNode 12 85 13 [1,3,0,9,7,0,5,6,12,8,2] [] [] t169914 = true := by
  dsimp only [t169914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193107_ok,t193108_ok,t193109_ok]
  decide +kernel
def t169913 : CertTree := (.branch false t193104 [(2,t193105),(8,t193106)])
theorem t169913_ok : checkTreeNode 12 85 13 [1,3,0,9,7,12,5,6,0,8,2] [] [] t169913 = true := by
  dsimp only [t169913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193104_ok,t193105_ok,t193106_ok]
  decide +kernel
def t169912 : CertTree := (.conflictDup 0 3 3 5)
theorem t169912_ok : checkTreeNode 12 85 13 [1,3,12,9,7,0,5,6,0,8,2] [] [] t169912 = true := by
  decide +kernel
def t169911 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t169911_ok : checkTreeNode 12 85 13 [1,3,0,9,7,0,5,6,0,8,2] [12] [] t169911 = true := by
  decide +kernel
def t169910 : CertTree := (.advance 5 7 t193103)
theorem t169910_ok : checkTreeNode 12 85 13 [1,3,0,9,7,8,5,6,0,10,2] [] [] t169910 = true := by
  dsimp only [t169910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193103_ok]
  decide +kernel
def t169909 : CertTree := (.conflictDup 5 8 8 10)
theorem t169909_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,5,6,12,8,2] [] [] t169909 = true := by
  decide +kernel
def t169908 : CertTree := (.branch false t193100 [(2,t193101),(8,t193102)])
theorem t169908_ok : checkTreeNode 12 85 13 [1,3,0,7,12,9,5,6,0,8,2] [] [] t169908 = true := by
  dsimp only [t169908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193100_ok,t193101_ok,t193102_ok]
  decide +kernel
def t169907 : CertTree := (.branch false t193097 [(4,t193098),(8,t193099)])
theorem t169907_ok : checkTreeNode 12 85 13 [1,3,12,7,0,9,5,6,0,8,2] [] [] t169907 = true := by
  dsimp only [t169907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193097_ok,t193098_ok,t193099_ok]
  decide +kernel
def t169906 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169906_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,5,6,0,8,2] [12] [] t169906 = true := by
  decide +kernel
def t169905 : CertTree := (.branch false t193094 [(2,t193095),(5,t193096)])
theorem t169905_ok : checkTreeNode 12 85 13 [1,3,0,7,9,0,5,6,12,8,2] [] [] t169905 = true := by
  dsimp only [t169905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193094_ok,t193095_ok,t193096_ok]
  decide +kernel
def t169904 : CertTree := (.branch false t193091 [(2,t193092),(8,t193093)])
theorem t169904_ok : checkTreeNode 12 85 13 [1,3,0,7,9,12,5,6,0,8,2] [] [] t169904 = true := by
  dsimp only [t169904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193091_ok,t193092_ok,t193093_ok]
  decide +kernel
def t169903 : CertTree := (.conflictDup 0 3 3 5)
theorem t169903_ok : checkTreeNode 12 85 13 [1,3,12,7,9,0,5,6,0,8,2] [] [] t169903 = true := by
  decide +kernel
def t169902 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t169902_ok : checkTreeNode 12 85 13 [1,3,0,7,9,0,5,6,0,8,2] [12] [] t169902 = true := by
  decide +kernel
def t169901 : CertTree := (.advance 5 7 t193090)
theorem t169901_ok : checkTreeNode 12 85 13 [1,3,0,7,9,8,5,6,0,10,2] [] [] t169901 = true := by
  dsimp only [t169901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193090_ok]
  decide +kernel
def t134688 : CertTree := (.branch false t169949 [(2,t169950),(3,t169951),(8,t169952)])
theorem t134688_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,5,6,0,7,2] [] [] t134688 = true := by
  dsimp only [t134688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169949_ok,t169950_ok,t169951_ok,t169952_ok]
  decide +kernel
def t134687 : CertTree := (.branch false t169945 [(2,t169946),(4,t169947),(8,t169948)])
theorem t134687_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,5,6,0,7,2] [] [] t134687 = true := by
  dsimp only [t134687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169945_ok,t169946_ok,t169947_ok,t169948_ok]
  decide +kernel
def t134686 : CertTree := (.branch false t169941 [(2,t169942),(3,t169943),(5,t169944)])
theorem t134686_ok : checkTreeNode 12 85 12 [1,3,0,0,8,0,5,6,10,7,2] [] [] t134686 = true := by
  dsimp only [t134686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169941_ok,t169942_ok,t169943_ok,t169944_ok]
  decide +kernel
def t134685 : CertTree := (.branch false t169937 [(2,t169938),(3,t169939),(8,t169940)])
theorem t134685_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,5,6,0,7,2] [] [] t134685 = true := by
  dsimp only [t134685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169937_ok,t169938_ok,t169939_ok,t169940_ok]
  decide +kernel
def t134684 : CertTree := (.branch false t169933 [(2,t169934),(5,t169935),(8,t169936)])
theorem t134684_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,5,6,0,7,2] [] [] t134684 = true := by
  dsimp only [t134684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169933_ok,t169934_ok,t169935_ok,t169936_ok]
  decide +kernel
def t134683 : CertTree := (.branch false t169929 [(2,t169930),(4,t169931),(8,t169932)])
theorem t134683_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,5,6,0,7,2] [] [] t134683 = true := by
  dsimp only [t134683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169929_ok,t169930_ok,t169931_ok,t169932_ok]
  decide +kernel
def t134682 : CertTree := (.branch false t169925 [(2,t169926),(5,t169927),(8,t169928)])
theorem t134682_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,5,6,0,7,2] [] [] t134682 = true := by
  dsimp only [t134682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169925_ok,t169926_ok,t169927_ok,t169928_ok]
  decide +kernel
def t134681 : CertTree := (.advance 5 7 t169924)
theorem t134681_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,5,6,0,8,2] [] [] t134681 = true := by
  dsimp only [t134681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169924_ok]
  decide +kernel
def t134680 : CertTree := (.advance 5 7 t169923)
theorem t134680_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,6,0,8,2] [] [] t134680 = true := by
  dsimp only [t134680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169923_ok]
  decide +kernel
def t134679 : CertTree := (.branch false t169919 [(2,t169920),(3,t169921),(5,t169922)])
theorem t134679_ok : checkTreeNode 12 85 12 [1,3,0,0,7,0,5,6,9,8,2] [] [] t134679 = true := by
  dsimp only [t134679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169919_ok,t169920_ok,t169921_ok,t169922_ok]
  decide +kernel
def t134678 : CertTree := (.branch false t169915 [(2,t169916),(3,t169917),(8,t169918)])
theorem t134678_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,5,6,0,8,2] [] [] t134678 = true := by
  dsimp only [t134678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169915_ok,t169916_ok,t169917_ok,t169918_ok]
  decide +kernel
def t134677 : CertTree := (.branch false t169911 [(2,t169912),(5,t169913),(8,t169914)])
theorem t134677_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,5,6,0,8,2] [] [] t134677 = true := by
  dsimp only [t134677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169911_ok,t169912_ok,t169913_ok,t169914_ok]
  decide +kernel
def t134676 : CertTree := (.advance 9 11 t169910)
theorem t134676_ok : checkTreeNode 12 85 12 [1,3,0,9,7,8,5,6,0,10,2] [] [] t134676 = true := by
  dsimp only [t134676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169910_ok]
  decide +kernel
def t134675 : CertTree := (.branch false t169906 [(2,t169907),(4,t169908),(8,t169909)])
theorem t134675_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,6,0,8,2] [] [] t134675 = true := by
  dsimp only [t134675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169906_ok,t169907_ok,t169908_ok,t169909_ok]
  decide +kernel
def t134674 : CertTree := (.branch false t169902 [(2,t169903),(5,t169904),(8,t169905)])
theorem t134674_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,5,6,0,8,2] [] [] t134674 = true := by
  dsimp only [t134674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169902_ok,t169903_ok,t169904_ok,t169905_ok]
  decide +kernel
def t134673 : CertTree := (.advance 9 11 t169901)
theorem t134673_ok : checkTreeNode 12 85 12 [1,3,0,7,9,8,5,6,0,10,2] [] [] t134673 = true := by
  dsimp only [t134673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169901_ok]
  decide +kernel
def t96488 : CertTree := (.conflictDup 5 8 8 11)
theorem t96488_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,5,6,10,7,2] [] [] t96488 = true := by
  decide +kernel
def t96487 : CertTree := (.advance 6 8 t134688)
theorem t96487_ok : checkTreeNode 12 85 11 [1,3,0,0,10,8,5,6,0,7,2] [] [] t96487 = true := by
  dsimp only [t96487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134688_ok]
  decide +kernel
def t96486 : CertTree := (.advance 6 8 t134687)
theorem t96486_ok : checkTreeNode 12 85 11 [1,3,0,10,0,8,5,6,0,7,2] [] [] t96486 = true := by
  dsimp only [t96486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134687_ok]
  decide +kernel
def t96485 : CertTree := (.conflictDup 1 3 5 7)
theorem t96485_ok : checkTreeNode 12 85 11 [1,3,10,0,0,8,5,6,0,7,2] [] [] t96485 = true := by
  decide +kernel
def t96484 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t96484_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,5,6,0,7,2] [10] [] t96484 = true := by
  decide +kernel
def t96483 : CertTree := (.advance 6 8 t134686)
theorem t96483_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,5,6,10,7,2] [] [] t96483 = true := by
  dsimp only [t96483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134686_ok]
  decide +kernel
def t96482 : CertTree := (.advance 6 8 t134685)
theorem t96482_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,5,6,0,7,2] [] [] t96482 = true := by
  dsimp only [t96482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134685_ok]
  decide +kernel
def t96481 : CertTree := (.advance 6 8 t134684)
theorem t96481_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,5,6,0,7,2] [] [] t96481 = true := by
  dsimp only [t96481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134684_ok]
  decide +kernel
def t96480 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t96480_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,5,6,0,7,2] [] [] t96480 = true := by
  decide +kernel
def t96479 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96479_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,5,6,0,7,2] [10] [] t96479 = true := by
  decide +kernel
def t96478 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t96478_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,5,6,10,7,2] [] [] t96478 = true := by
  decide +kernel
def t96477 : CertTree := (.advance 6 8 t134683)
theorem t96477_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,5,6,0,7,2] [] [] t96477 = true := by
  dsimp only [t96477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134683_ok]
  decide +kernel
def t96476 : CertTree := (.advance 6 8 t134682)
theorem t96476_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,5,6,0,7,2] [] [] t96476 = true := by
  dsimp only [t96476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134682_ok]
  decide +kernel
def t96475 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t96475_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,5,6,0,7,2] [] [] t96475 = true := by
  decide +kernel
def t96474 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96474_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,5,6,0,7,2] [10] [] t96474 = true := by
  decide +kernel
def t96473 : CertTree := (.advance 6 8 t134681)
theorem t96473_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,5,6,0,8,2] [] [] t96473 = true := by
  dsimp only [t96473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134681_ok]
  decide +kernel
def t96472 : CertTree := (.advance 6 8 t134680)
theorem t96472_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,6,0,8,2] [] [] t96472 = true := by
  dsimp only [t96472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134680_ok]
  decide +kernel
def t96471 : CertTree := (.conflictDup 5 7 9 11)
theorem t96471_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,5,6,0,10,2] [] [] t96471 = true := by
  decide +kernel
def t96470 : CertTree := (.conflictDup 4 6 7 9)
theorem t96470_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,5,6,10,0,2] [] [] t96470 = true := by
  decide +kernel
def t96469 : CertTree := (.conflictDup 2 4 5 8)
theorem t96469_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,5,6,0,0,2] [] [] t96469 = true := by
  decide +kernel
def t96468 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96468_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,5,6,0,0,2] [10] [] t96468 = true := by
  decide +kernel
def t96467 : CertTree := (.advance 6 8 t134679)
theorem t96467_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,6,9,8,2] [] [] t96467 = true := by
  dsimp only [t96467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134679_ok]
  decide +kernel
def t96466 : CertTree := (.advance 6 8 t134678)
theorem t96466_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,5,6,0,8,2] [] [] t96466 = true := by
  dsimp only [t96466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134678_ok]
  decide +kernel
def t96465 : CertTree := (.advance 6 8 t134677)
theorem t96465_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,5,6,0,8,2] [] [] t96465 = true := by
  dsimp only [t96465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134677_ok]
  decide +kernel
def t96464 : CertTree := (.advance 6 8 t134676)
theorem t96464_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,5,6,0,10,2] [] [] t96464 = true := by
  dsimp only [t96464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134676_ok]
  decide +kernel
def t96463 : CertTree := (.conflictDup 3 5 7 9)
theorem t96463_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,5,6,10,0,2] [] [] t96463 = true := by
  decide +kernel
def t96462 : CertTree := (.conflictDup 2 4 5 8)
theorem t96462_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,5,6,0,0,2] [] [] t96462 = true := by
  decide +kernel
def t96461 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96461_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,5,6,0,0,2] [10] [] t96461 = true := by
  decide +kernel
def t96460 : CertTree := (.advance 6 8 t134675)
theorem t96460_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,5,6,0,8,2] [] [] t96460 = true := by
  dsimp only [t96460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134675_ok]
  decide +kernel
def t96459 : CertTree := (.advance 6 8 t134674)
theorem t96459_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,5,6,0,8,2] [] [] t96459 = true := by
  dsimp only [t96459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134674_ok]
  decide +kernel
def t96458 : CertTree := (.advance 6 8 t134673)
theorem t96458_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,5,6,0,10,2] [] [] t96458 = true := by
  dsimp only [t96458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134673_ok]
  decide +kernel
def t96457 : CertTree := (.conflictDup 3 5 7 9)
theorem t96457_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,5,6,10,0,2] [] [] t96457 = true := by
  decide +kernel
def t96456 : CertTree := (.conflictDup 1 3 5 7)
theorem t96456_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,5,6,0,0,2] [] [] t96456 = true := by
  decide +kernel
def t96455 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96455_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,5,6,0,0,2] [10] [] t96455 = true := by
  decide +kernel
def t59051 : CertTree := (.branch false t96484 [(2,t96485),(3,t96486),(4,t96487),(8,t96488)])
theorem t59051_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,5,6,0,7,2] [] [] t59051 = true := by
  dsimp only [t59051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96484_ok,t96485_ok,t96486_ok,t96487_ok,t96488_ok]
  decide +kernel
def t59050 : CertTree := (.branch false t96479 [(2,t96480),(3,t96481),(5,t96482),(8,t96483)])
theorem t59050_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,5,6,0,7,2] [] [] t59050 = true := by
  dsimp only [t59050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96479_ok,t96480_ok,t96481_ok,t96482_ok,t96483_ok]
  decide +kernel
def t59049 : CertTree := (.branch false t96474 [(2,t96475),(4,t96476),(5,t96477),(8,t96478)])
theorem t59049_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,5,6,0,7,2] [] [] t59049 = true := by
  dsimp only [t59049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96474_ok,t96475_ok,t96476_ok,t96477_ok,t96478_ok]
  decide +kernel
def t59048 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t59048_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,6,9,8,2] [] [] t59048 = true := by
  decide +kernel
def t59047 : CertTree := (.advance 9 11 t96473)
theorem t59047_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,5,6,0,8,2] [] [] t59047 = true := by
  dsimp only [t59047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96473_ok]
  decide +kernel
def t59046 : CertTree := (.advance 9 11 t96472)
theorem t59046_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,5,6,0,8,2] [] [] t59046 = true := by
  dsimp only [t59046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96472_ok]
  decide +kernel
def t59045 : CertTree := (.conflictDup 1 3 5 7)
theorem t59045_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,5,6,0,8,2] [] [] t59045 = true := by
  decide +kernel
def t59044 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t59044_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,6,0,8,2] [9] [] t59044 = true := by
  decide +kernel
def t59043 : CertTree := (.conflictDup 6 8 9 11)
theorem t59043_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,6,0,9,2] [] [] t59043 = true := by
  decide +kernel
def t59042 : CertTree := (.conflictDup 4 6 7 9)
theorem t59042_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,6,9,0,2] [] [] t59042 = true := by
  decide +kernel
def t59041 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t59041_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,5,6,0,0,2] [] [] t59041 = true := by
  decide +kernel
def t59040 : CertTree := (.conflictDup 1 3 5 7)
theorem t59040_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,5,6,0,0,2] [] [] t59040 = true := by
  decide +kernel
def t59039 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t59039_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,6,0,0,2] [9] [] t59039 = true := by
  decide +kernel
def t59038 : CertTree := (.conflictDup 6 8 9 11)
theorem t59038_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,5,6,0,9,2] [] [] t59038 = true := by
  decide +kernel
def t59037 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59037_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,5,6,9,0,2] [] [] t59037 = true := by
  decide +kernel
def t59036 : CertTree := (.branch false t96468 [(2,t96469),(8,t96470),(9,t96471)])
theorem t59036_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,5,6,0,0,2] [] [] t59036 = true := by
  dsimp only [t59036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96468_ok,t96469_ok,t96470_ok,t96471_ok]
  decide +kernel
def t59035 : CertTree := (.conflictDup 1 3 5 7)
theorem t59035_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,5,6,0,0,2] [] [] t59035 = true := by
  decide +kernel
def t59034 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t59034_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,5,6,0,0,2] [9] [] t59034 = true := by
  decide +kernel
def t59033 : CertTree := (.advance 9 11 t96467)
theorem t59033_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,6,9,8,2] [] [] t59033 = true := by
  dsimp only [t59033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96467_ok]
  decide +kernel
def t59032 : CertTree := (.advance 9 11 t96466)
theorem t59032_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,5,6,0,8,2] [] [] t59032 = true := by
  dsimp only [t59032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96466_ok]
  decide +kernel
def t59031 : CertTree := (.advance 9 11 t96465)
theorem t59031_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,5,6,0,8,2] [] [] t59031 = true := by
  dsimp only [t59031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96465_ok]
  decide +kernel
def t59030 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t59030_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,5,6,0,8,2] [] [] t59030 = true := by
  decide +kernel
def t59029 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59029_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,6,0,8,2] [9] [] t59029 = true := by
  decide +kernel
def t59028 : CertTree := (.conflictDup 6 8 9 11)
theorem t59028_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,6,8,9,2] [] [] t59028 = true := by
  decide +kernel
def t59027 : CertTree := (.conflictDup 5 7 7 9)
theorem t59027_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,5,6,8,0,2] [] [] t59027 = true := by
  decide +kernel
def t59026 : CertTree := (.dual 25 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0xb96a48b5205a8e4c831431882c518828c2),(1,p 0xb96a48b5205a8e4c831431882c418820c2)] [])
theorem t59026_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,5,6,8,0,2] [] [] t59026 = true := by
  decide +kernel
def t59025 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c931468a41852082902),(1,p 0x16a5063182108)] [])
theorem t59025_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,5,6,8,0,2] [] [] t59025 = true := by
  decide +kernel
def t59024 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t59024_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,6,8,0,2] [9] [] t59024 = true := by
  decide +kernel
def t59023 : CertTree := (.conflictDup 6 8 9 11)
theorem t59023_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,6,0,9,2] [] [] t59023 = true := by
  decide +kernel
def t59022 : CertTree := (.conflictDup 4 6 7 9)
theorem t59022_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,6,9,0,2] [] [] t59022 = true := by
  decide +kernel
def t59021 : CertTree := (.branch false t96461 [(2,t96462),(8,t96463),(9,t96464)])
theorem t59021_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,5,6,0,0,2] [] [] t59021 = true := by
  dsimp only [t59021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96461_ok,t96462_ok,t96463_ok,t96464_ok]
  decide +kernel
def t59020 : CertTree := (.conflictDup 0 3 5 7)
theorem t59020_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,5,6,0,0,2] [] [] t59020 = true := by
  decide +kernel
def t59019 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t59019_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,6,0,0,2] [9] [] t59019 = true := by
  decide +kernel
def t59018 : CertTree := (.conflictDup 6 8 9 11)
theorem t59018_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,5,6,0,9,2] [] [] t59018 = true := by
  decide +kernel
def t59017 : CertTree := (.conflictDup 3 5 7 9)
theorem t59017_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,5,6,9,0,2] [] [] t59017 = true := by
  decide +kernel
def t59016 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t59016_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,5,6,0,0,2] [] [] t59016 = true := by
  decide +kernel
def t59015 : CertTree := (.dual 10001 [(417,p 0x2eb96940b49c99062873103186),(833,p 0x175cb4a04a4e4473143188),(833,p 0xb528318c)] [])
theorem t59015_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,5,6,0,0,2] [] [] t59015 = true := by
  decide +kernel
def t59014 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t59014_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,5,6,0,0,2] [9] [] t59014 = true := by
  decide +kernel
def t59013 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t59013_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,6,9,8,2] [] [] t59013 = true := by
  decide +kernel
def t59012 : CertTree := (.advance 9 11 t96460)
theorem t59012_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,5,6,0,8,2] [] [] t59012 = true := by
  dsimp only [t59012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96460_ok]
  decide +kernel
def t59011 : CertTree := (.advance 9 11 t96459)
theorem t59011_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,5,6,0,8,2] [] [] t59011 = true := by
  dsimp only [t59011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96459_ok]
  decide +kernel
def t59010 : CertTree := (.dual 5 [(1,p 0xb92940949c7962948),(3,p 0x1a294a)] [])
theorem t59010_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,5,6,0,8,2] [] [] t59010 = true := by
  decide +kernel
def t59009 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59009_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,6,0,8,2] [9] [] t59009 = true := by
  decide +kernel
def t59008 : CertTree := (.conflictDup 6 8 9 11)
theorem t59008_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,5,6,0,9,2] [] [] t59008 = true := by
  decide +kernel
def t59007 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59007_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,5,6,9,0,2] [] [] t59007 = true := by
  decide +kernel
def t59006 : CertTree := (.branch false t96455 [(2,t96456),(8,t96457),(9,t96458)])
theorem t59006_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,5,6,0,0,2] [] [] t59006 = true := by
  dsimp only [t59006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96455_ok,t96456_ok,t96457_ok,t96458_ok]
  decide +kernel
def t59005 : CertTree := (.conflictDup 1 4 5 8)
theorem t59005_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,5,6,0,0,2] [] [] t59005 = true := by
  decide +kernel
def t59004 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t59004_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,5,6,0,0,2] [9] [] t59004 = true := by
  decide +kernel
def t59003 : CertTree := (.conflictDup 6 8 9 11)
theorem t59003_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,5,6,0,9,2] [] [] t59003 = true := by
  decide +kernel
def t59002 : CertTree := (.conflictDup 3 5 7 9)
theorem t59002_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,5,6,9,0,2] [] [] t59002 = true := by
  decide +kernel
def t59001 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t59001_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,5,6,0,0,2] [] [] t59001 = true := by
  decide +kernel
def t59000 : CertTree := (.dual 10001 [(241,p 0x2eb96940949c88e62873103986),(964,p 0x175cb4a04a4e4473143188),(60,p 0x175ca4a04a4e4473143188),(181,p 0xbae4a504473143188),(120,p 0x172d291e318a),(121,p 0x5c94a4398c)] [])
theorem t59000_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,5,6,0,0,2] [] [] t59000 = true := by
  decide +kernel
def t58999 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t58999_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,5,6,0,0,2] [9] [] t58999 = true := by
  decide +kernel
def t31303 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t31303_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,6,8,7,2] [] [] t31303 = true := by
  decide +kernel
def t31302 : CertTree := (.advance 9 11 t59051)
theorem t31302_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,5,6,0,7,2] [] [] t31302 = true := by
  dsimp only [t31302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59051_ok]
  decide +kernel
def t31301 : CertTree := (.advance 9 11 t59050)
theorem t31301_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,5,6,0,7,2] [] [] t31301 = true := by
  dsimp only [t31301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59050_ok]
  decide +kernel
def t31300 : CertTree := (.advance 9 11 t59049)
theorem t31300_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,5,6,0,7,2] [] [] t31300 = true := by
  dsimp only [t31300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59049_ok]
  decide +kernel
def t31299 : CertTree := (.conflictDup 1 3 6 8)
theorem t31299_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,5,6,0,7,2] [] [] t31299 = true := by
  decide +kernel
def t31298 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t31298_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,6,0,7,2] [8] [] t31298 = true := by
  decide +kernel
def t31297 : CertTree := (.branch false t59044 [(2,t59045),(3,t59046),(4,t59047),(8,t59048)])
theorem t31297_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,6,0,8,2] [] [] t31297 = true := by
  dsimp only [t31297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59044_ok,t59045_ok,t59046_ok,t59047_ok,t59048_ok]
  decide +kernel
def t31296 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31296_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,6,8,0,2] [] [] t31296 = true := by
  decide +kernel
def t31295 : CertTree := (.branch false t59039 [(2,t59040),(3,t59041),(8,t59042),(9,t59043)])
theorem t31295_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,5,6,0,0,2] [] [] t31295 = true := by
  dsimp only [t31295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59039_ok,t59040_ok,t59041_ok,t59042_ok,t59043_ok]
  decide +kernel
def t31294 : CertTree := (.branch false t59034 [(2,t59035),(4,t59036),(8,t59037),(9,t59038)])
theorem t31294_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,5,6,0,0,2] [] [] t31294 = true := by
  dsimp only [t31294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59034_ok,t59035_ok,t59036_ok,t59037_ok,t59038_ok]
  decide +kernel
def t31293 : CertTree := (.conflictDup 1 3 6 8)
theorem t31293_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,5,6,0,0,2] [] [] t31293 = true := by
  decide +kernel
def t31292 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t31292_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,6,0,0,2] [8] [] t31292 = true := by
  decide +kernel
def t31291 : CertTree := (.branch false t59029 [(2,t59030),(3,t59031),(5,t59032),(8,t59033)])
theorem t31291_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,6,0,8,2] [] [] t31291 = true := by
  dsimp only [t31291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59029_ok,t59030_ok,t59031_ok,t59032_ok,t59033_ok]
  decide +kernel
def t31290 : CertTree := (.branch false t59024 [(2,t59025),(3,t59026),(5,t59027),(9,t59028)])
theorem t31290_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,6,8,0,2] [] [] t31290 = true := by
  dsimp only [t31290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59024_ok,t59025_ok,t59026_ok,t59027_ok,t59028_ok]
  decide +kernel
def t31289 : CertTree := (.branch false t59019 [(2,t59020),(3,t59021),(8,t59022),(9,t59023)])
theorem t31289_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,5,6,0,0,2] [] [] t31289 = true := by
  dsimp only [t31289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59019_ok,t59020_ok,t59021_ok,t59022_ok,t59023_ok]
  decide +kernel
def t31288 : CertTree := (.branch false t59014 [(2,t59015),(5,t59016),(8,t59017),(9,t59018)])
theorem t31288_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,5,6,0,0,2] [] [] t31288 = true := by
  dsimp only [t31288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59014_ok,t59015_ok,t59016_ok,t59017_ok,t59018_ok]
  decide +kernel
def t31287 : CertTree := (.conflictDup 1 3 6 8)
theorem t31287_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,5,6,0,0,2] [] [] t31287 = true := by
  decide +kernel
def t31286 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t31286_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,6,0,0,2] [8] [] t31286 = true := by
  decide +kernel
def t31285 : CertTree := (.branch false t59009 [(2,t59010),(4,t59011),(5,t59012),(8,t59013)])
theorem t31285_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,5,6,0,8,2] [] [] t31285 = true := by
  dsimp only [t31285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59009_ok,t59010_ok,t59011_ok,t59012_ok,t59013_ok]
  decide +kernel
def t31284 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t31284_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,5,6,8,0,2] [] [] t31284 = true := by
  decide +kernel
def t31283 : CertTree := (.branch false t59004 [(2,t59005),(4,t59006),(8,t59007),(9,t59008)])
theorem t31283_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,5,6,0,0,2] [] [] t31283 = true := by
  dsimp only [t31283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59004_ok,t59005_ok,t59006_ok,t59007_ok,t59008_ok]
  decide +kernel
def t31282 : CertTree := (.branch false t58999 [(2,t59000),(5,t59001),(8,t59002),(9,t59003)])
theorem t31282_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,5,6,0,0,2] [] [] t31282 = true := by
  dsimp only [t31282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58999_ok,t59000_ok,t59001_ok,t59002_ok,t59003_ok]
  decide +kernel
def t31281 : CertTree := (.conflictDup 1 3 6 8)
theorem t31281_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,5,6,0,0,2] [] [] t31281 = true := by
  decide +kernel
def t31280 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t31280_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,5,6,0,0,2] [8] [] t31280 = true := by
  decide +kernel
def t15609 : CertTree := (.branch false t31298 [(2,t31299),(3,t31300),(4,t31301),(5,t31302),(8,t31303)])
theorem t15609_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,6,0,7,2] [] [] t15609 = true := by
  dsimp only [t15609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31298_ok,t31299_ok,t31300_ok,t31301_ok,t31302_ok,t31303_ok]
  decide +kernel
def t15608 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t15608_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,6,7,0,2] [] [] t15608 = true := by
  decide +kernel
def t15607 : CertTree := (.branch false t31292 [(2,t31293),(3,t31294),(4,t31295),(8,t31296),(9,t31297)])
theorem t15607_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,5,6,0,0,2] [] [] t15607 = true := by
  dsimp only [t15607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31292_ok,t31293_ok,t31294_ok,t31295_ok,t31296_ok,t31297_ok]
  decide +kernel
def t15606 : CertTree := (.branch false t31286 [(2,t31287),(3,t31288),(5,t31289),(8,t31290),(9,t31291)])
theorem t15606_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,5,6,0,0,2] [] [] t15606 = true := by
  dsimp only [t15606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31286_ok,t31287_ok,t31288_ok,t31289_ok,t31290_ok,t31291_ok]
  decide +kernel
def t15605 : CertTree := (.branch false t31280 [(2,t31281),(4,t31282),(5,t31283),(8,t31284),(9,t31285)])
theorem t15605_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,5,6,0,0,2] [] [] t15605 = true := by
  dsimp only [t15605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31280_ok,t31281_ok,t31282_ok,t31283_ok,t31284_ok,t31285_ok]
  decide +kernel
def t15604 : CertTree := (.conflictDup 0 3 6 8)
theorem t15604_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,5,6,0,0,2] [] [] t15604 = true := by
  decide +kernel
def t15603 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t15603_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,6,0,0,2] [7] [] t15603 = true := by
  decide +kernel
def t7230 : CertTree := (.branch false t15603 [(2,t15604),(3,t15605),(4,t15606),(5,t15607),(8,t15608),(9,t15609)])
theorem t7230_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,6,0,0,2] [] [] t7230 = true := by
  dsimp only [t7230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15603_ok,t15604_ok,t15605_ok,t15606_ok,t15607_ok,t15608_ok,t15609_ok]
  decide +kernel
end Pure12L85
