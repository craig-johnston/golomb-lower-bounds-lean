import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207239 : CertTree := (.conflictDup 1 4 8 10)
theorem t207239_ok : checkTreeNode 12 85 15 [3,1,7,14,5,12,6,10,9,13,2] [] [] t207239 = true := by
  decide +kernel
def t207238 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t207238_ok : checkTreeNode 12 85 15 [3,1,7,0,5,12,6,10,9,13,2] [14] [] t207238 = true := by
  decide +kernel
def t207225 : CertTree := (.conflictDup 1 3 8 11)
theorem t207225_ok : checkTreeNode 12 85 15 [3,1,14,5,12,11,10,9,7,6,2] [] [] t207225 = true := by
  decide +kernel
def t207224 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207224_ok : checkTreeNode 12 85 15 [3,1,0,5,12,11,10,9,7,6,2] [14] [] t207224 = true := by
  decide +kernel
def t199611 : CertTree := (.conflictDup 5 7 8 10)
theorem t199611_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,6,9,11,8,2] [] [] t199611 = true := by
  decide +kernel
def t199610 : CertTree := (.conflictDup 1 4 8 11)
theorem t199610_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,6,9,11,8,2] [] [] t199610 = true := by
  decide +kernel
def t199609 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199609_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,6,9,11,8,2] [13] [] t199609 = true := by
  decide +kernel
def t199608 : CertTree := (.conflictDup 3 6 8 11)
theorem t199608_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,6,9,13,8,2] [] [] t199608 = true := by
  decide +kernel
def t199607 : CertTree := (.conflictDup 1 5 5 8)
theorem t199607_ok : checkTreeNode 12 85 14 [3,1,13,7,5,11,6,9,0,8,2] [] [] t199607 = true := by
  decide +kernel
def t199606 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199606_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,6,9,0,8,2] [13] [] t199606 = true := by
  decide +kernel
def t199605 : CertTree := (.conflictDup 3 6 8 10)
theorem t199605_ok : checkTreeNode 12 85 14 [3,1,0,7,5,9,6,11,13,8,2] [] [] t199605 = true := by
  decide +kernel
def t199604 : CertTree := (.conflictDup 0 3 6 8)
theorem t199604_ok : checkTreeNode 12 85 14 [3,1,13,7,5,9,6,11,0,8,2] [] [] t199604 = true := by
  decide +kernel
def t199603 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199603_ok : checkTreeNode 12 85 14 [3,1,0,7,5,9,6,11,0,8,2] [13] [] t199603 = true := by
  decide +kernel
def t199602 : CertTree := (.conflictDup 6 8 8 11)
theorem t199602_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,6,13,8,9,2] [] [] t199602 = true := by
  decide +kernel
def t199601 : CertTree := (.conflictDup 0 3 8 10)
theorem t199601_ok : checkTreeNode 12 85 14 [3,1,13,7,5,10,6,0,8,9,2] [] [] t199601 = true := by
  decide +kernel
def t199600 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199600_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,6,0,8,9,2] [13] [] t199600 = true := by
  decide +kernel
def t199599 : CertTree := (.conflictDup 5 7 7 9)
theorem t199599_ok : checkTreeNode 12 85 14 [3,1,7,0,5,13,6,10,9,12,2] [] [] t199599 = true := by
  decide +kernel
def t199598 : CertTree := (.conflictDup 1 4 8 10)
theorem t199598_ok : checkTreeNode 12 85 14 [3,1,7,13,5,0,6,10,9,12,2] [] [] t199598 = true := by
  decide +kernel
def t199597 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199597_ok : checkTreeNode 12 85 14 [3,1,7,0,5,0,6,10,9,12,2] [13] [] t199597 = true := by
  decide +kernel
def t199596 : CertTree := (.branch false t207238 [(3,t207239)])
theorem t199596_ok : checkTreeNode 12 85 14 [3,1,7,0,5,12,6,10,9,13,2] [] [] t199596 = true := by
  dsimp only [t199596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207238_ok,t207239_ok]
  decide +kernel
def t199595 : CertTree := (.conflictDup 2 5 6 9)
theorem t199595_ok : checkTreeNode 12 85 14 [3,1,7,13,5,12,6,10,9,0,2] [] [] t199595 = true := by
  decide +kernel
def t199594 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t199594_ok : checkTreeNode 12 85 14 [3,1,7,0,5,12,6,10,9,0,2] [13] [] t199594 = true := by
  decide +kernel
def t199593 : CertTree := (.conflictDup 4 7 8 11)
theorem t199593_ok : checkTreeNode 12 85 14 [3,1,7,0,5,13,6,9,10,12,2] [] [] t199593 = true := by
  decide +kernel
def t199592 : CertTree := (.conflictDup 0 4 8 11)
theorem t199592_ok : checkTreeNode 12 85 14 [3,1,7,13,5,0,6,9,10,12,2] [] [] t199592 = true := by
  decide +kernel
def t199591 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199591_ok : checkTreeNode 12 85 14 [3,1,7,0,5,0,6,9,10,12,2] [13] [] t199591 = true := by
  decide +kernel
def t199492 : CertTree := (.branch false t207224 [(2,t207225)])
theorem t199492_ok : checkTreeNode 12 85 14 [3,1,0,5,12,11,10,9,7,6,2] [] [] t199492 = true := by
  dsimp only [t199492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207224_ok,t207225_ok]
  decide +kernel
def t182283 : CertTree := (.branch false t199609 [(2,t199610),(5,t199611)])
theorem t182283_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,6,9,11,8,2] [] [] t182283 = true := by
  dsimp only [t182283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199609_ok,t199610_ok,t199611_ok]
  decide +kernel
def t182282 : CertTree := (.branch false t199606 [(2,t199607),(8,t199608)])
theorem t182282_ok : checkTreeNode 12 85 13 [3,1,0,7,5,11,6,9,0,8,2] [] [] t182282 = true := by
  dsimp only [t182282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199606_ok,t199607_ok,t199608_ok]
  decide +kernel
def t182281 : CertTree := (.branch false t199603 [(2,t199604),(8,t199605)])
theorem t182281_ok : checkTreeNode 12 85 13 [3,1,0,7,5,9,6,11,0,8,2] [] [] t182281 = true := by
  dsimp only [t182281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199603_ok,t199604_ok,t199605_ok]
  decide +kernel
def t182280 : CertTree := (.branch false t199600 [(2,t199601),(7,t199602)])
theorem t182280_ok : checkTreeNode 12 85 13 [3,1,0,7,5,10,6,0,8,9,2] [] [] t182280 = true := by
  dsimp only [t182280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199600_ok,t199601_ok,t199602_ok]
  decide +kernel
def t182279 : CertTree := (.branch false t199597 [(3,t199598),(5,t199599)])
theorem t182279_ok : checkTreeNode 12 85 13 [3,1,7,0,5,0,6,10,9,12,2] [] [] t182279 = true := by
  dsimp only [t182279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199597_ok,t199598_ok,t199599_ok]
  decide +kernel
def t182278 : CertTree := (.branch false t199594 [(3,t199595),(9,t199596)])
theorem t182278_ok : checkTreeNode 12 85 13 [3,1,7,0,5,12,6,10,9,0,2] [] [] t182278 = true := by
  dsimp only [t182278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199594_ok,t199595_ok,t199596_ok]
  decide +kernel
def t182277 : CertTree := (.conflictDup 2 4 7 9)
theorem t182277_ok : checkTreeNode 12 85 13 [3,1,7,12,5,0,6,10,9,0,2] [] [] t182277 = true := by
  decide +kernel
def t182276 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t182276_ok : checkTreeNode 12 85 13 [3,1,7,0,5,0,6,10,9,0,2] [12] [] t182276 = true := by
  decide +kernel
def t182275 : CertTree := (.conflictDup 4 7 8 10)
theorem t182275_ok : checkTreeNode 12 85 13 [3,1,7,0,5,10,6,0,9,12,2] [] [] t182275 = true := by
  decide +kernel
def t182274 : CertTree := (.conflictDup 4 7 7 9)
theorem t182274_ok : checkTreeNode 12 85 13 [3,1,7,0,5,10,6,12,9,0,2] [] [] t182274 = true := by
  decide +kernel
def t182273 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t182273_ok : checkTreeNode 12 85 13 [3,1,7,12,5,10,6,0,9,0,2] [] [] t182273 = true := by
  decide +kernel
def t182272 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t182272_ok : checkTreeNode 12 85 13 [3,1,7,0,5,10,6,0,9,0,2] [12] [] t182272 = true := by
  decide +kernel
def t182271 : CertTree := (.branch false t199591 [(3,t199592),(5,t199593)])
theorem t182271_ok : checkTreeNode 12 85 13 [3,1,7,0,5,0,6,9,10,12,2] [] [] t182271 = true := by
  dsimp only [t182271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199591_ok,t199592_ok,t199593_ok]
  decide +kernel
def t182270 : CertTree := (.dual 9 [(1,p 0xb96a48b52068a41852082902)] [])
theorem t182270_ok : checkTreeNode 12 85 13 [3,1,7,0,5,12,6,9,10,0,2] [] [] t182270 = true := by
  decide +kernel
def t182269 : CertTree := (.conflictDup 2 4 7 9)
theorem t182269_ok : checkTreeNode 12 85 13 [3,1,7,12,5,0,6,9,10,0,2] [] [] t182269 = true := by
  decide +kernel
def t182268 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t182268_ok : checkTreeNode 12 85 13 [3,1,7,0,5,0,6,9,10,0,2] [12] [] t182268 = true := by
  decide +kernel
def t182133 : CertTree := (.advance 8 10 t199492)
theorem t182133_ok : checkTreeNode 12 85 13 [3,1,0,5,12,11,10,9,7,6,2] [] [] t182133 = true := by
  dsimp only [t182133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199492_ok]
  decide +kernel
def t182132 : CertTree := (.conflictDup 1 3 8 10)
theorem t182132_ok : checkTreeNode 12 85 13 [3,1,12,5,0,11,10,9,7,6,2] [] [] t182132 = true := by
  decide +kernel
def t182131 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182131_ok : checkTreeNode 12 85 13 [3,1,0,5,0,11,10,9,7,6,2] [12] [] t182131 = true := by
  decide +kernel
def t182130 : CertTree := (.conflictDup 4 6 7 10)
theorem t182130_ok : checkTreeNode 12 85 13 [3,1,0,5,12,10,11,9,7,6,2] [] [] t182130 = true := by
  decide +kernel
def t182129 : CertTree := (.conflictDup 1 3 8 10)
theorem t182129_ok : checkTreeNode 12 85 13 [3,1,12,5,0,10,11,9,7,6,2] [] [] t182129 = true := by
  decide +kernel
def t182128 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182128_ok : checkTreeNode 12 85 13 [3,1,0,5,0,10,11,9,7,6,2] [12] [] t182128 = true := by
  decide +kernel
def t182127 : CertTree := (.conflictDup 4 6 7 10)
theorem t182127_ok : checkTreeNode 12 85 13 [3,1,0,5,12,11,9,10,7,6,2] [] [] t182127 = true := by
  decide +kernel
def t182126 : CertTree := (.conflictDup 1 3 8 10)
theorem t182126_ok : checkTreeNode 12 85 13 [3,1,12,5,0,11,9,10,7,6,2] [] [] t182126 = true := by
  decide +kernel
def t182125 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182125_ok : checkTreeNode 12 85 13 [3,1,0,5,0,11,9,10,7,6,2] [12] [] t182125 = true := by
  decide +kernel
def t182124 : CertTree := (.conflictDup 4 6 7 10)
theorem t182124_ok : checkTreeNode 12 85 13 [3,1,0,5,11,12,9,10,7,6,2] [] [] t182124 = true := by
  decide +kernel
def t182123 : CertTree := (.conflictDup 1 3 8 10)
theorem t182123_ok : checkTreeNode 12 85 13 [3,1,12,5,11,0,9,10,7,6,2] [] [] t182123 = true := by
  decide +kernel
def t182122 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182122_ok : checkTreeNode 12 85 13 [3,1,0,5,11,0,9,10,7,6,2] [12] [] t182122 = true := by
  decide +kernel
def t182121 : CertTree := (.conflictDup 3 6 6 9)
theorem t182121_ok : checkTreeNode 12 85 13 [3,1,0,5,12,10,9,11,7,6,2] [] [] t182121 = true := by
  decide +kernel
def t182120 : CertTree := (.conflictDup 1 3 8 10)
theorem t182120_ok : checkTreeNode 12 85 13 [3,1,12,5,0,10,9,11,7,6,2] [] [] t182120 = true := by
  decide +kernel
def t182119 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182119_ok : checkTreeNode 12 85 13 [3,1,0,5,0,10,9,11,7,6,2] [12] [] t182119 = true := by
  decide +kernel
def t182118 : CertTree := (.conflictDup 5 7 7 9)
theorem t182118_ok : checkTreeNode 12 85 13 [3,1,0,5,11,10,9,12,7,6,2] [] [] t182118 = true := by
  decide +kernel
def t182117 : CertTree := (.conflictDup 1 3 8 10)
theorem t182117_ok : checkTreeNode 12 85 13 [3,1,12,5,11,10,9,0,7,6,2] [] [] t182117 = true := by
  decide +kernel
def t182116 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182116_ok : checkTreeNode 12 85 13 [3,1,0,5,11,10,9,0,7,6,2] [12] [] t182116 = true := by
  decide +kernel
def t182115 : CertTree := (.conflictDup 3 5 7 9)
theorem t182115_ok : checkTreeNode 12 85 13 [3,1,0,5,12,9,11,10,7,6,2] [] [] t182115 = true := by
  decide +kernel
def t182114 : CertTree := (.conflictDup 1 3 8 10)
theorem t182114_ok : checkTreeNode 12 85 13 [3,1,12,5,0,9,11,10,7,6,2] [] [] t182114 = true := by
  decide +kernel
def t182113 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182113_ok : checkTreeNode 12 85 13 [3,1,0,5,0,9,11,10,7,6,2] [12] [] t182113 = true := by
  decide +kernel
def t182112 : CertTree := (.conflictDup 3 6 7 11)
theorem t182112_ok : checkTreeNode 12 85 13 [3,1,0,5,12,9,10,11,7,6,2] [] [] t182112 = true := by
  decide +kernel
def t182111 : CertTree := (.conflictDup 1 3 8 10)
theorem t182111_ok : checkTreeNode 12 85 13 [3,1,12,5,0,9,10,11,7,6,2] [] [] t182111 = true := by
  decide +kernel
def t182110 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182110_ok : checkTreeNode 12 85 13 [3,1,0,5,0,9,10,11,7,6,2] [12] [] t182110 = true := by
  decide +kernel
def t182109 : CertTree := (.conflictDup 3 6 7 10)
theorem t182109_ok : checkTreeNode 12 85 13 [3,1,0,5,11,9,10,12,7,6,2] [] [] t182109 = true := by
  decide +kernel
def t182108 : CertTree := (.conflictDup 1 3 8 10)
theorem t182108_ok : checkTreeNode 12 85 13 [3,1,12,5,11,9,10,0,7,6,2] [] [] t182108 = true := by
  decide +kernel
def t182107 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182107_ok : checkTreeNode 12 85 13 [3,1,0,5,11,9,10,0,7,6,2] [12] [] t182107 = true := by
  decide +kernel
def t182106 : CertTree := (.conflictDup 5 7 7 10)
theorem t182106_ok : checkTreeNode 12 85 13 [3,1,0,5,9,12,11,10,7,6,2] [] [] t182106 = true := by
  decide +kernel
def t182105 : CertTree := (.conflictDup 1 3 8 10)
theorem t182105_ok : checkTreeNode 12 85 13 [3,1,12,5,9,0,11,10,7,6,2] [] [] t182105 = true := by
  decide +kernel
def t182104 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182104_ok : checkTreeNode 12 85 13 [3,1,0,5,9,0,11,10,7,6,2] [12] [] t182104 = true := by
  decide +kernel
def t182103 : CertTree := (.conflictDup 3 6 7 11)
theorem t182103_ok : checkTreeNode 12 85 13 [3,1,0,5,9,12,10,11,7,6,2] [] [] t182103 = true := by
  decide +kernel
def t182102 : CertTree := (.conflictDup 1 3 8 10)
theorem t182102_ok : checkTreeNode 12 85 13 [3,1,12,5,9,0,10,11,7,6,2] [] [] t182102 = true := by
  decide +kernel
def t182101 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182101_ok : checkTreeNode 12 85 13 [3,1,0,5,9,0,10,11,7,6,2] [12] [] t182101 = true := by
  decide +kernel
def t182100 : CertTree := (.conflictDup 3 6 7 10)
theorem t182100_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,10,12,7,6,2] [] [] t182100 = true := by
  decide +kernel
def t182099 : CertTree := (.conflictDup 1 3 8 10)
theorem t182099_ok : checkTreeNode 12 85 13 [3,1,12,5,9,11,10,0,7,6,2] [] [] t182099 = true := by
  decide +kernel
def t182098 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182098_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,10,0,7,6,2] [12] [] t182098 = true := by
  decide +kernel
def t182097 : CertTree := (.conflictDup 4 6 7 9)
theorem t182097_ok : checkTreeNode 12 85 13 [3,1,0,5,9,10,11,12,7,6,2] [] [] t182097 = true := by
  decide +kernel
def t182096 : CertTree := (.conflictDup 1 3 8 10)
theorem t182096_ok : checkTreeNode 12 85 13 [3,1,12,5,9,10,11,0,7,6,2] [] [] t182096 = true := by
  decide +kernel
def t182095 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182095_ok : checkTreeNode 12 85 13 [3,1,0,5,9,10,11,0,7,6,2] [12] [] t182095 = true := by
  decide +kernel
def t182094 : CertTree := (.conflictDup 3 5 8 11)
theorem t182094_ok : checkTreeNode 12 85 13 [3,1,0,5,12,10,11,7,9,6,2] [] [] t182094 = true := by
  decide +kernel
def t182093 : CertTree := (.conflictDup 2 4 8 11)
theorem t182093_ok : checkTreeNode 12 85 13 [3,1,12,5,0,10,11,7,9,6,2] [] [] t182093 = true := by
  decide +kernel
def t182092 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182092_ok : checkTreeNode 12 85 13 [3,1,0,5,0,10,11,7,9,6,2] [12] [] t182092 = true := by
  decide +kernel
def t182091 : CertTree := (.conflictDup 3 6 6 9)
theorem t182091_ok : checkTreeNode 12 85 13 [3,1,0,5,10,12,9,7,11,6,2] [] [] t182091 = true := by
  decide +kernel
def t182090 : CertTree := (.conflictDup 2 4 8 10)
theorem t182090_ok : checkTreeNode 12 85 13 [3,1,12,5,10,0,9,7,11,6,2] [] [] t182090 = true := by
  decide +kernel
def t182089 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182089_ok : checkTreeNode 12 85 13 [3,1,0,5,10,0,9,7,11,6,2] [12] [] t182089 = true := by
  decide +kernel
def t182088 : CertTree := (.conflictDup 5 7 8 11)
theorem t182088_ok : checkTreeNode 12 85 13 [3,1,0,5,10,11,9,7,12,6,2] [] [] t182088 = true := by
  decide +kernel
def t182087 : CertTree := (.conflictDup 0 3 6 8)
theorem t182087_ok : checkTreeNode 12 85 13 [3,1,12,5,10,11,9,7,0,6,2] [] [] t182087 = true := by
  decide +kernel
def t182086 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182086_ok : checkTreeNode 12 85 13 [3,1,0,5,10,11,9,7,0,6,2] [12] [] t182086 = true := by
  decide +kernel
def t182085 : CertTree := (.conflictDup 4 6 8 11)
theorem t182085_ok : checkTreeNode 12 85 13 [3,1,0,5,11,9,10,7,12,6,2] [] [] t182085 = true := by
  decide +kernel
def t182084 : CertTree := (.conflictDup 2 4 6 8)
theorem t182084_ok : checkTreeNode 12 85 13 [3,1,12,5,11,9,10,7,0,6,2] [] [] t182084 = true := by
  decide +kernel
def t182083 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182083_ok : checkTreeNode 12 85 13 [3,1,0,5,11,9,10,7,0,6,2] [12] [] t182083 = true := by
  decide +kernel
def t182082 : CertTree := (.conflictDup 5 7 8 11)
theorem t182082_ok : checkTreeNode 12 85 13 [3,1,0,5,10,9,11,7,12,6,2] [] [] t182082 = true := by
  decide +kernel
def t182081 : CertTree := (.conflictDup 1 4 6 8)
theorem t182081_ok : checkTreeNode 12 85 13 [3,1,12,5,10,9,11,7,0,6,2] [] [] t182081 = true := by
  decide +kernel
def t182080 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182080_ok : checkTreeNode 12 85 13 [3,1,0,5,10,9,11,7,0,6,2] [12] [] t182080 = true := by
  decide +kernel
def t182079 : CertTree := (.conflictDup 4 6 8 11)
theorem t182079_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,10,7,12,6,2] [] [] t182079 = true := by
  decide +kernel
def t182078 : CertTree := (.conflictDup 2 4 6 8)
theorem t182078_ok : checkTreeNode 12 85 13 [3,1,12,5,9,11,10,7,0,6,2] [] [] t182078 = true := by
  decide +kernel
def t182077 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182077_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,10,7,0,6,2] [12] [] t182077 = true := by
  decide +kernel
def t182076 : CertTree := (.conflictDup 6 8 8 10)
theorem t182076_ok : checkTreeNode 12 85 13 [3,1,0,5,9,10,11,7,12,6,2] [] [] t182076 = true := by
  decide +kernel
def t182075 : CertTree := (.conflictDup 1 4 6 8)
theorem t182075_ok : checkTreeNode 12 85 13 [3,1,12,5,9,10,11,7,0,6,2] [] [] t182075 = true := by
  decide +kernel
def t182074 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182074_ok : checkTreeNode 12 85 13 [3,1,0,5,9,10,11,7,0,6,2] [12] [] t182074 = true := by
  decide +kernel
def t151826 : CertTree := (.conflictDup 6 8 8 10)
theorem t151826_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,6,11,9,8,2] [] [] t151826 = true := by
  decide +kernel
def t151825 : CertTree := (.conflictDup 5 7 8 10)
theorem t151825_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,6,0,9,8,2] [] [] t151825 = true := by
  decide +kernel
def t151824 : CertTree := (.conflictDup 1 4 8 11)
theorem t151824_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,6,0,9,8,2] [] [] t151824 = true := by
  decide +kernel
def t151823 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151823_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,6,0,9,8,2] [11] [] t151823 = true := by
  decide +kernel
def t151822 : CertTree := (.advance 3 5 t182283)
theorem t151822_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,6,9,11,8,2] [] [] t151822 = true := by
  dsimp only [t151822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182283_ok]
  decide +kernel
def t151821 : CertTree := (.advance 3 5 t182282)
theorem t151821_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,6,9,0,8,2] [] [] t151821 = true := by
  dsimp only [t151821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182282_ok]
  decide +kernel
def t151820 : CertTree := (.conflictDup 0 3 6 8)
theorem t151820_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,6,9,0,8,2] [] [] t151820 = true := by
  decide +kernel
def t151819 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151819_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,6,9,0,8,2] [11] [] t151819 = true := by
  decide +kernel
def t151818 : CertTree := (.conflictDup 3 6 8 11)
theorem t151818_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,6,0,11,8,2] [] [] t151818 = true := by
  decide +kernel
def t151817 : CertTree := (.advance 3 5 t182281)
theorem t151817_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,6,11,0,8,2] [] [] t151817 = true := by
  dsimp only [t151817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182281_ok]
  decide +kernel
def t151816 : CertTree := (.conflictDup 0 3 5 7)
theorem t151816_ok : checkTreeNode 12 85 12 [3,1,11,7,5,9,6,0,0,8,2] [] [] t151816 = true := by
  decide +kernel
def t151815 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151815_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,6,0,0,8,2] [11] [] t151815 = true := by
  decide +kernel
def t151814 : CertTree := (.advance 3 5 t182280)
theorem t151814_ok : checkTreeNode 12 85 12 [3,1,0,7,5,10,6,0,8,9,2] [] [] t151814 = true := by
  dsimp only [t151814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182280_ok]
  decide +kernel
def t151813 : CertTree := (.branch false t182276 [(3,t182277),(5,t182278),(9,t182279)])
theorem t151813_ok : checkTreeNode 12 85 12 [3,1,7,0,5,0,6,10,9,0,2] [] [] t151813 = true := by
  dsimp only [t151813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182276_ok,t182277_ok,t182278_ok,t182279_ok]
  decide +kernel
def t151812 : CertTree := (.branch false t182272 [(3,t182273),(7,t182274),(9,t182275)])
theorem t151812_ok : checkTreeNode 12 85 12 [3,1,7,0,5,10,6,0,9,0,2] [] [] t151812 = true := by
  dsimp only [t151812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182272_ok,t182273_ok,t182274_ok,t182275_ok]
  decide +kernel
def t151811 : CertTree := (.branch false t182268 [(3,t182269),(5,t182270),(9,t182271)])
theorem t151811_ok : checkTreeNode 12 85 12 [3,1,7,0,5,0,6,9,10,0,2] [] [] t151811 = true := by
  dsimp only [t151811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182268_ok,t182269_ok,t182270_ok,t182271_ok]
  decide +kernel
def t151775 : CertTree := (.branch false t182131 [(2,t182132),(4,t182133)])
theorem t151775_ok : checkTreeNode 12 85 12 [3,1,0,5,0,11,10,9,7,6,2] [] [] t151775 = true := by
  dsimp only [t151775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182131_ok,t182132_ok,t182133_ok]
  decide +kernel
def t151774 : CertTree := (.conflictDup 3 5 7 9)
theorem t151774_ok : checkTreeNode 12 85 12 [3,1,0,5,11,0,10,9,7,6,2] [] [] t151774 = true := by
  decide +kernel
def t151773 : CertTree := (.conflictDup 0 3 8 11)
theorem t151773_ok : checkTreeNode 12 85 12 [3,1,11,5,0,0,10,9,7,6,2] [] [] t151773 = true := by
  decide +kernel
def t151772 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151772_ok : checkTreeNode 12 85 12 [3,1,0,5,0,0,10,9,7,6,2] [11] [] t151772 = true := by
  decide +kernel
def t151771 : CertTree := (.branch false t182128 [(2,t182129),(4,t182130)])
theorem t151771_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,11,9,7,6,2] [] [] t151771 = true := by
  dsimp only [t151771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182128_ok,t182129_ok,t182130_ok]
  decide +kernel
def t151770 : CertTree := (.conflictDup 3 5 7 9)
theorem t151770_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,0,9,7,6,2] [] [] t151770 = true := by
  decide +kernel
def t151769 : CertTree := (.conflictDup 0 3 8 11)
theorem t151769_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,0,9,7,6,2] [] [] t151769 = true := by
  decide +kernel
def t151768 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151768_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,0,9,7,6,2] [11] [] t151768 = true := by
  decide +kernel
def t151767 : CertTree := (.branch false t182125 [(2,t182126),(4,t182127)])
theorem t151767_ok : checkTreeNode 12 85 12 [3,1,0,5,0,11,9,10,7,6,2] [] [] t151767 = true := by
  dsimp only [t151767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182125_ok,t182126_ok,t182127_ok]
  decide +kernel
def t151766 : CertTree := (.branch false t182122 [(2,t182123),(5,t182124)])
theorem t151766_ok : checkTreeNode 12 85 12 [3,1,0,5,11,0,9,10,7,6,2] [] [] t151766 = true := by
  dsimp only [t151766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182122_ok,t182123_ok,t182124_ok]
  decide +kernel
def t151765 : CertTree := (.conflictDup 0 3 8 11)
theorem t151765_ok : checkTreeNode 12 85 12 [3,1,11,5,0,0,9,10,7,6,2] [] [] t151765 = true := by
  decide +kernel
def t151764 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151764_ok : checkTreeNode 12 85 12 [3,1,0,5,0,0,9,10,7,6,2] [11] [] t151764 = true := by
  decide +kernel
def t151763 : CertTree := (.branch false t182119 [(2,t182120),(4,t182121)])
theorem t151763_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,9,11,7,6,2] [] [] t151763 = true := by
  dsimp only [t151763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182119_ok,t182120_ok,t182121_ok]
  decide +kernel
def t151762 : CertTree := (.branch false t182116 [(2,t182117),(7,t182118)])
theorem t151762_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,9,0,7,6,2] [] [] t151762 = true := by
  dsimp only [t151762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182116_ok,t182117_ok,t182118_ok]
  decide +kernel
def t151761 : CertTree := (.conflictDup 0 3 8 11)
theorem t151761_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,9,0,7,6,2] [] [] t151761 = true := by
  decide +kernel
def t151760 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151760_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,9,0,7,6,2] [11] [] t151760 = true := by
  decide +kernel
def t151759 : CertTree := (.branch false t182113 [(2,t182114),(4,t182115)])
theorem t151759_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,11,10,7,6,2] [] [] t151759 = true := by
  dsimp only [t151759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182113_ok,t182114_ok,t182115_ok]
  decide +kernel
def t151758 : CertTree := (.conflictDup 3 6 7 11)
theorem t151758_ok : checkTreeNode 12 85 12 [3,1,0,5,11,9,0,10,7,6,2] [] [] t151758 = true := by
  decide +kernel
def t151757 : CertTree := (.conflictDup 0 3 8 11)
theorem t151757_ok : checkTreeNode 12 85 12 [3,1,11,5,0,9,0,10,7,6,2] [] [] t151757 = true := by
  decide +kernel
def t151756 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151756_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,0,10,7,6,2] [11] [] t151756 = true := by
  decide +kernel
def t151755 : CertTree := (.branch false t182110 [(2,t182111),(4,t182112)])
theorem t151755_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,10,11,7,6,2] [] [] t151755 = true := by
  dsimp only [t151755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182110_ok,t182111_ok,t182112_ok]
  decide +kernel
def t151754 : CertTree := (.branch false t182107 [(2,t182108),(7,t182109)])
theorem t151754_ok : checkTreeNode 12 85 12 [3,1,0,5,11,9,10,0,7,6,2] [] [] t151754 = true := by
  dsimp only [t151754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182107_ok,t182108_ok,t182109_ok]
  decide +kernel
def t151753 : CertTree := (.conflictDup 0 3 8 11)
theorem t151753_ok : checkTreeNode 12 85 12 [3,1,11,5,0,9,10,0,7,6,2] [] [] t151753 = true := by
  decide +kernel
def t151752 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151752_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,10,0,7,6,2] [11] [] t151752 = true := by
  decide +kernel
def t151751 : CertTree := (.branch false t182104 [(2,t182105),(5,t182106)])
theorem t151751_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,11,10,7,6,2] [] [] t151751 = true := by
  dsimp only [t151751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182104_ok,t182105_ok,t182106_ok]
  decide +kernel
def t151750 : CertTree := (.conflictDup 3 6 7 11)
theorem t151750_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,0,10,7,6,2] [] [] t151750 = true := by
  decide +kernel
def t151749 : CertTree := (.conflictDup 0 3 8 11)
theorem t151749_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,0,10,7,6,2] [] [] t151749 = true := by
  decide +kernel
def t151748 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151748_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,0,10,7,6,2] [11] [] t151748 = true := by
  decide +kernel
def t151747 : CertTree := (.branch false t182101 [(2,t182102),(5,t182103)])
theorem t151747_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,10,11,7,6,2] [] [] t151747 = true := by
  dsimp only [t151747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182101_ok,t182102_ok,t182103_ok]
  decide +kernel
def t151746 : CertTree := (.branch false t182098 [(2,t182099),(7,t182100)])
theorem t151746_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,10,0,7,6,2] [] [] t151746 = true := by
  dsimp only [t151746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182098_ok,t182099_ok,t182100_ok]
  decide +kernel
def t151745 : CertTree := (.conflictDup 0 3 8 11)
theorem t151745_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,10,0,7,6,2] [] [] t151745 = true := by
  decide +kernel
def t151744 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151744_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,10,0,7,6,2] [11] [] t151744 = true := by
  decide +kernel
def t151743 : CertTree := (.conflictDup 3 6 7 10)
theorem t151743_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,0,11,7,6,2] [] [] t151743 = true := by
  decide +kernel
def t151742 : CertTree := (.branch false t182095 [(2,t182096),(7,t182097)])
theorem t151742_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,11,0,7,6,2] [] [] t151742 = true := by
  dsimp only [t151742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182095_ok,t182096_ok,t182097_ok]
  decide +kernel
def t151741 : CertTree := (.conflictDup 0 3 8 11)
theorem t151741_ok : checkTreeNode 12 85 12 [3,1,11,5,9,10,0,0,7,6,2] [] [] t151741 = true := by
  decide +kernel
def t151740 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t151740_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,0,0,7,6,2] [11] [] t151740 = true := by
  decide +kernel
def t151739 : CertTree := (.branch false t182092 [(2,t182093),(4,t182094)])
theorem t151739_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,11,7,9,6,2] [] [] t151739 = true := by
  dsimp only [t151739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182092_ok,t182093_ok,t182094_ok]
  decide +kernel
def t151738 : CertTree := (.conflictDup 3 5 7 9)
theorem t151738_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,0,7,9,6,2] [] [] t151738 = true := by
  decide +kernel
def t151737 : CertTree := (.conflictDup 1 4 8 11)
theorem t151737_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,0,7,9,6,2] [] [] t151737 = true := by
  decide +kernel
def t151736 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151736_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,0,7,9,6,2] [11] [] t151736 = true := by
  decide +kernel
def t151735 : CertTree := (.conflictDup 5 7 8 11)
theorem t151735_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,9,7,11,6,2] [] [] t151735 = true := by
  decide +kernel
def t151734 : CertTree := (.conflictDup 3 5 6 8)
theorem t151734_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,9,7,0,6,2] [] [] t151734 = true := by
  decide +kernel
def t151733 : CertTree := (.conflictDup 2 4 6 8)
theorem t151733_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,9,7,0,6,2] [] [] t151733 = true := by
  decide +kernel
def t151732 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151732_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,9,7,0,6,2] [11] [] t151732 = true := by
  decide +kernel
def t151731 : CertTree := (.branch false t182089 [(2,t182090),(5,t182091)])
theorem t151731_ok : checkTreeNode 12 85 12 [3,1,0,5,10,0,9,7,11,6,2] [] [] t151731 = true := by
  dsimp only [t151731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182089_ok,t182090_ok,t182091_ok]
  decide +kernel
def t151730 : CertTree := (.branch false t182086 [(2,t182087),(8,t182088)])
theorem t151730_ok : checkTreeNode 12 85 12 [3,1,0,5,10,11,9,7,0,6,2] [] [] t151730 = true := by
  dsimp only [t151730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182086_ok,t182087_ok,t182088_ok]
  decide +kernel
def t151729 : CertTree := (.conflictDup 2 4 6 8)
theorem t151729_ok : checkTreeNode 12 85 12 [3,1,11,5,10,0,9,7,0,6,2] [] [] t151729 = true := by
  decide +kernel
def t151728 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151728_ok : checkTreeNode 12 85 12 [3,1,0,5,10,0,9,7,0,6,2] [11] [] t151728 = true := by
  decide +kernel
def t151727 : CertTree := (.conflictDup 6 8 8 11)
theorem t151727_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,11,7,10,6,2] [] [] t151727 = true := by
  decide +kernel
def t151726 : CertTree := (.conflictDup 3 5 8 10)
theorem t151726_ok : checkTreeNode 12 85 12 [3,1,0,5,11,9,0,7,10,6,2] [] [] t151726 = true := by
  decide +kernel
def t151725 : CertTree := (.conflictDup 2 4 8 10)
theorem t151725_ok : checkTreeNode 12 85 12 [3,1,11,5,0,9,0,7,10,6,2] [] [] t151725 = true := by
  decide +kernel
def t151724 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151724_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,0,7,10,6,2] [11] [] t151724 = true := by
  decide +kernel
def t151723 : CertTree := (.conflictDup 5 7 8 11)
theorem t151723_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,10,7,11,6,2] [] [] t151723 = true := by
  decide +kernel
def t151722 : CertTree := (.branch false t182083 [(2,t182084),(8,t182085)])
theorem t151722_ok : checkTreeNode 12 85 12 [3,1,0,5,11,9,10,7,0,6,2] [] [] t151722 = true := by
  dsimp only [t151722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182083_ok,t182084_ok,t182085_ok]
  decide +kernel
def t151721 : CertTree := (.conflictDup 1 4 6 8)
theorem t151721_ok : checkTreeNode 12 85 12 [3,1,11,5,0,9,10,7,0,6,2] [] [] t151721 = true := by
  decide +kernel
def t151720 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151720_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,10,7,0,6,2] [11] [] t151720 = true := by
  decide +kernel
def t151719 : CertTree := (.conflictDup 4 6 8 11)
theorem t151719_ok : checkTreeNode 12 85 12 [3,1,0,5,10,9,0,7,11,6,2] [] [] t151719 = true := by
  decide +kernel
def t151718 : CertTree := (.branch false t182080 [(2,t182081),(8,t182082)])
theorem t151718_ok : checkTreeNode 12 85 12 [3,1,0,5,10,9,11,7,0,6,2] [] [] t151718 = true := by
  dsimp only [t151718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182080_ok,t182081_ok,t182082_ok]
  decide +kernel
def t151717 : CertTree := (.conflictDup 0 3 3 5)
theorem t151717_ok : checkTreeNode 12 85 12 [3,1,11,5,10,9,0,7,0,6,2] [] [] t151717 = true := by
  decide +kernel
def t151716 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151716_ok : checkTreeNode 12 85 12 [3,1,0,5,10,9,0,7,0,6,2] [11] [] t151716 = true := by
  decide +kernel
def t151715 : CertTree := (.conflictDup 6 8 8 11)
theorem t151715_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,11,7,10,6,2] [] [] t151715 = true := by
  decide +kernel
def t151714 : CertTree := (.conflictDup 3 6 7 11)
theorem t151714_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,0,7,10,6,2] [] [] t151714 = true := by
  decide +kernel
def t151713 : CertTree := (.conflictDup 2 4 8 10)
theorem t151713_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,0,7,10,6,2] [] [] t151713 = true := by
  decide +kernel
def t151712 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151712_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,0,7,10,6,2] [11] [] t151712 = true := by
  decide +kernel
def t151711 : CertTree := (.conflictDup 6 8 8 10)
theorem t151711_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,10,7,11,6,2] [] [] t151711 = true := by
  decide +kernel
def t151710 : CertTree := (.branch false t182077 [(2,t182078),(8,t182079)])
theorem t151710_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,10,7,0,6,2] [] [] t151710 = true := by
  dsimp only [t151710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182077_ok,t182078_ok,t182079_ok]
  decide +kernel
def t151709 : CertTree := (.conflictDup 1 4 6 8)
theorem t151709_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,10,7,0,6,2] [] [] t151709 = true := by
  decide +kernel
def t151708 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151708_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,10,7,0,6,2] [11] [] t151708 = true := by
  decide +kernel
def t151707 : CertTree := (.conflictDup 4 6 8 11)
theorem t151707_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,0,7,11,6,2] [] [] t151707 = true := by
  decide +kernel
def t151706 : CertTree := (.branch false t182074 [(2,t182075),(8,t182076)])
theorem t151706_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,11,7,0,6,2] [] [] t151706 = true := by
  dsimp only [t151706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182074_ok,t182075_ok,t182076_ok]
  decide +kernel
def t151705 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t151705_ok : checkTreeNode 12 85 12 [3,1,11,5,9,10,0,7,0,6,2] [] [] t151705 = true := by
  decide +kernel
def t151704 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151704_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,0,7,0,6,2] [11] [] t151704 = true := by
  decide +kernel
def t112159 : CertTree := (.branch false t151823 [(2,t151824),(5,t151825),(7,t151826)])
theorem t112159_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,6,0,9,8,2] [] [] t112159 = true := by
  dsimp only [t112159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151823_ok,t151824_ok,t151825_ok,t151826_ok]
  decide +kernel
def t112158 : CertTree := (.branch false t151819 [(2,t151820),(5,t151821),(8,t151822)])
theorem t112158_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,6,9,0,8,2] [] [] t112158 = true := by
  dsimp only [t112158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151819_ok,t151820_ok,t151821_ok,t151822_ok]
  decide +kernel
def t112157 : CertTree := (.branch false t151815 [(2,t151816),(7,t151817),(8,t151818)])
theorem t112157_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,6,0,0,8,2] [] [] t112157 = true := by
  dsimp only [t112157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151815_ok,t151816_ok,t151817_ok,t151818_ok]
  decide +kernel
def t112156 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t112156_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,6,10,8,9,2] [] [] t112156 = true := by
  decide +kernel
def t112155 : CertTree := (.advance 9 11 t151814)
theorem t112155_ok : checkTreeNode 12 85 11 [3,1,0,7,5,10,6,0,8,9,2] [] [] t112155 = true := by
  dsimp only [t112155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151814_ok]
  decide +kernel
def t112154 : CertTree := (.conflictDup 1 3 9 11)
theorem t112154_ok : checkTreeNode 12 85 11 [3,1,10,7,5,0,6,0,8,9,2] [] [] t112154 = true := by
  decide +kernel
def t112153 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112153_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,6,0,8,9,2] [10] [] t112153 = true := by
  decide +kernel
def t112152 : CertTree := (.conflictDup 3 5 9 11)
theorem t112152_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,6,0,8,10,2] [] [] t112152 = true := by
  decide +kernel
def t112151 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112151_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,6,10,8,0,2] [] [] t112151 = true := by
  decide +kernel
def t112150 : CertTree := (.conflictDup 0 3 4 6)
theorem t112150_ok : checkTreeNode 12 85 11 [3,1,10,7,5,9,6,0,8,0,2] [] [] t112150 = true := by
  decide +kernel
def t112149 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112149_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,6,0,8,0,2] [10] [] t112149 = true := by
  decide +kernel
def t112148 : CertTree := (.conflictDup 4 7 8 10)
theorem t112148_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,6,0,10,9,2] [] [] t112148 = true := by
  decide +kernel
def t112147 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t112147_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,6,10,0,9,2] [] [] t112147 = true := by
  decide +kernel
def t112146 : CertTree := (.conflictDup 1 3 9 11)
theorem t112146_ok : checkTreeNode 12 85 11 [3,1,10,7,5,8,6,0,0,9,2] [] [] t112146 = true := by
  decide +kernel
def t112145 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t112145_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,6,0,0,9,2] [10] [] t112145 = true := by
  decide +kernel
def t112144 : CertTree := (.conflictDup 3 5 9 11)
theorem t112144_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,6,0,9,10,2] [] [] t112144 = true := by
  decide +kernel
def t112143 : CertTree := (.conflictDup 4 7 7 9)
theorem t112143_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,6,10,9,0,2] [] [] t112143 = true := by
  decide +kernel
def t112142 : CertTree := (.conflictDup 0 3 5 7)
theorem t112142_ok : checkTreeNode 12 85 11 [3,1,10,7,5,8,6,0,9,0,2] [] [] t112142 = true := by
  decide +kernel
def t112141 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112141_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,6,0,9,0,2] [10] [] t112141 = true := by
  decide +kernel
def t112140 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t112140_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,6,0,9,10,2] [] [] t112140 = true := by
  decide +kernel
def t112139 : CertTree := (.advance 0 3 t151813)
theorem t112139_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,6,10,9,0,2] [] [] t112139 = true := by
  dsimp only [t112139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151813_ok]
  decide +kernel
def t112138 : CertTree := (.advance 0 3 t151812)
theorem t112138_ok : checkTreeNode 12 85 11 [3,1,7,0,5,10,6,0,9,0,2] [] [] t112138 = true := by
  dsimp only [t112138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151812_ok]
  decide +kernel
def t112137 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t112137_ok : checkTreeNode 12 85 11 [3,1,7,10,5,0,6,0,9,0,2] [] [] t112137 = true := by
  decide +kernel
def t112136 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t112136_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,6,0,9,0,2] [10] [] t112136 = true := by
  decide +kernel
def t112135 : CertTree := (.dual 9 [(1,p 0x5cb4a04a4e44831468a41852082902),(2,p 0x94a4318c)] [])
theorem t112135_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,6,9,0,10,2] [] [] t112135 = true := by
  decide +kernel
def t112134 : CertTree := (.advance 0 3 t151811)
theorem t112134_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,6,9,10,0,2] [] [] t112134 = true := by
  dsimp only [t112134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151811_ok]
  decide +kernel
def t112133 : CertTree := (.conflictDup 4 6 6 8)
theorem t112133_ok : checkTreeNode 12 85 11 [3,1,7,0,5,10,6,9,0,0,2] [] [] t112133 = true := by
  decide +kernel
def t112132 : CertTree := (.conflictDup 3 5 6 8)
theorem t112132_ok : checkTreeNode 12 85 11 [3,1,7,10,5,0,6,9,0,0,2] [] [] t112132 = true := by
  decide +kernel
def t112131 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t112131_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,6,9,0,0,2] [10] [] t112131 = true := by
  decide +kernel
def t112027 : CertTree := (.branch false t151772 [(2,t151773),(4,t151774),(5,t151775)])
theorem t112027_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,10,9,7,6,2] [] [] t112027 = true := by
  dsimp only [t112027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151772_ok,t151773_ok,t151774_ok,t151775_ok]
  decide +kernel
def t112026 : CertTree := (.branch false t151768 [(2,t151769),(4,t151770),(6,t151771)])
theorem t112026_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,0,9,7,6,2] [] [] t112026 = true := by
  dsimp only [t112026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151768_ok,t151769_ok,t151770_ok,t151771_ok]
  decide +kernel
def t112025 : CertTree := (.conflictDup 3 5 8 11)
theorem t112025_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,0,9,7,6,2] [] [] t112025 = true := by
  decide +kernel
def t112024 : CertTree := (.conflictDup 2 4 8 11)
theorem t112024_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,0,9,7,6,2] [] [] t112024 = true := by
  decide +kernel
def t112023 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t112023_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,0,9,7,6,2] [10] [] t112023 = true := by
  decide +kernel
def t112022 : CertTree := (.branch false t151764 [(2,t151765),(4,t151766),(5,t151767)])
theorem t112022_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,9,10,7,6,2] [] [] t112022 = true := by
  dsimp only [t112022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151764_ok,t151765_ok,t151766_ok,t151767_ok]
  decide +kernel
def t112021 : CertTree := (.branch false t151760 [(2,t151761),(4,t151762),(7,t151763)])
theorem t112021_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,9,0,7,6,2] [] [] t112021 = true := by
  dsimp only [t112021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151760_ok,t151761_ok,t151762_ok,t151763_ok]
  decide +kernel
def t112020 : CertTree := (.conflictDup 3 5 8 11)
theorem t112020_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,9,0,7,6,2] [] [] t112020 = true := by
  decide +kernel
def t112019 : CertTree := (.conflictDup 2 4 8 11)
theorem t112019_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,9,0,7,6,2] [] [] t112019 = true := by
  decide +kernel
def t112018 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t112018_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,9,0,7,6,2] [10] [] t112018 = true := by
  decide +kernel
def t112017 : CertTree := (.branch false t151756 [(2,t151757),(4,t151758),(6,t151759)])
theorem t112017_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,0,10,7,6,2] [] [] t112017 = true := by
  dsimp only [t112017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151756_ok,t151757_ok,t151758_ok,t151759_ok]
  decide +kernel
def t112016 : CertTree := (.branch false t151752 [(2,t151753),(4,t151754),(7,t151755)])
theorem t112016_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,10,0,7,6,2] [] [] t112016 = true := by
  dsimp only [t112016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151752_ok,t151753_ok,t151754_ok,t151755_ok]
  decide +kernel
def t112015 : CertTree := (.conflictDup 3 5 8 11)
theorem t112015_ok : checkTreeNode 12 85 11 [3,1,0,5,10,9,0,0,7,6,2] [] [] t112015 = true := by
  decide +kernel
def t112014 : CertTree := (.conflictDup 2 4 8 11)
theorem t112014_ok : checkTreeNode 12 85 11 [3,1,10,5,0,9,0,0,7,6,2] [] [] t112014 = true := by
  decide +kernel
def t112013 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t112013_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,0,0,7,6,2] [10] [] t112013 = true := by
  decide +kernel
def t112012 : CertTree := (.branch false t151748 [(2,t151749),(5,t151750),(6,t151751)])
theorem t112012_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,0,10,7,6,2] [] [] t112012 = true := by
  dsimp only [t112012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151748_ok,t151749_ok,t151750_ok,t151751_ok]
  decide +kernel
def t112011 : CertTree := (.branch false t151744 [(2,t151745),(5,t151746),(7,t151747)])
theorem t112011_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,10,0,7,6,2] [] [] t112011 = true := by
  dsimp only [t112011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151744_ok,t151745_ok,t151746_ok,t151747_ok]
  decide +kernel
def t112010 : CertTree := (.branch false t151740 [(2,t151741),(6,t151742),(7,t151743)])
theorem t112010_ok : checkTreeNode 12 85 11 [3,1,0,5,9,10,0,0,7,6,2] [] [] t112010 = true := by
  dsimp only [t112010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151740_ok,t151741_ok,t151742_ok,t151743_ok]
  decide +kernel
def t112009 : CertTree := (.conflictDup 2 4 8 11)
theorem t112009_ok : checkTreeNode 12 85 11 [3,1,10,5,9,0,0,0,7,6,2] [] [] t112009 = true := by
  decide +kernel
def t112008 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t112008_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,0,0,7,6,2] [10] [] t112008 = true := by
  decide +kernel
def t112007 : CertTree := (.conflictDup 6 8 8 11)
theorem t112007_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,10,7,9,6,2] [] [] t112007 = true := by
  decide +kernel
def t112006 : CertTree := (.branch false t151736 [(2,t151737),(4,t151738),(6,t151739)])
theorem t112006_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,0,7,9,6,2] [] [] t112006 = true := by
  dsimp only [t112006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151736_ok,t151737_ok,t151738_ok,t151739_ok]
  decide +kernel
def t112005 : CertTree := (.conflictDup 3 5 8 10)
theorem t112005_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,0,7,9,6,2] [] [] t112005 = true := by
  decide +kernel
def t112004 : CertTree := (.conflictDup 2 4 8 10)
theorem t112004_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,0,7,9,6,2] [] [] t112004 = true := by
  decide +kernel
def t112003 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t112003_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,0,7,9,6,2] [10] [] t112003 = true := by
  decide +kernel
def t112002 : CertTree := (.conflictDup 6 8 8 10)
theorem t112002_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,9,7,10,6,2] [] [] t112002 = true := by
  decide +kernel
def t112001 : CertTree := (.branch false t151732 [(2,t151733),(4,t151734),(8,t151735)])
theorem t112001_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,9,7,0,6,2] [] [] t112001 = true := by
  dsimp only [t112001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151732_ok,t151733_ok,t151734_ok,t151735_ok]
  decide +kernel
def t112000 : CertTree := (.branch false t151728 [(2,t151729),(5,t151730),(8,t151731)])
theorem t112000_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,9,7,0,6,2] [] [] t112000 = true := by
  dsimp only [t112000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151728_ok,t151729_ok,t151730_ok,t151731_ok]
  decide +kernel
def t111999 : CertTree := (.conflictDup 1 4 6 8)
theorem t111999_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,9,7,0,6,2] [] [] t111999 = true := by
  decide +kernel
def t111998 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111998_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,9,7,0,6,2] [10] [] t111998 = true := by
  decide +kernel
def t111997 : CertTree := (.branch false t151724 [(2,t151725),(4,t151726),(6,t151727)])
theorem t111997_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,0,7,10,6,2] [] [] t111997 = true := by
  dsimp only [t111997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151724_ok,t151725_ok,t151726_ok,t151727_ok]
  decide +kernel
def t111996 : CertTree := (.branch false t151720 [(2,t151721),(4,t151722),(8,t151723)])
theorem t111996_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,10,7,0,6,2] [] [] t111996 = true := by
  dsimp only [t111996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151720_ok,t151721_ok,t151722_ok,t151723_ok]
  decide +kernel
def t111995 : CertTree := (.branch false t151716 [(2,t151717),(6,t151718),(8,t151719)])
theorem t111995_ok : checkTreeNode 12 85 11 [3,1,0,5,10,9,0,7,0,6,2] [] [] t111995 = true := by
  dsimp only [t111995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151716_ok,t151717_ok,t151718_ok,t151719_ok]
  decide +kernel
def t111994 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a3148),(1,p 0x739c294a)] [])
theorem t111994_ok : checkTreeNode 12 85 11 [3,1,10,5,0,9,0,7,0,6,2] [] [] t111994 = true := by
  decide +kernel
def t111993 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111993_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,0,7,0,6,2] [10] [] t111993 = true := by
  decide +kernel
def t111992 : CertTree := (.branch false t151712 [(2,t151713),(5,t151714),(6,t151715)])
theorem t111992_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,0,7,10,6,2] [] [] t111992 = true := by
  dsimp only [t111992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151712_ok,t151713_ok,t151714_ok,t151715_ok]
  decide +kernel
def t111991 : CertTree := (.branch false t151708 [(2,t151709),(5,t151710),(8,t151711)])
theorem t111991_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,10,7,0,6,2] [] [] t111991 = true := by
  dsimp only [t111991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151708_ok,t151709_ok,t151710_ok,t151711_ok]
  decide +kernel
def t111990 : CertTree := (.branch false t151704 [(2,t151705),(6,t151706),(8,t151707)])
theorem t111990_ok : checkTreeNode 12 85 11 [3,1,0,5,9,10,0,7,0,6,2] [] [] t111990 = true := by
  dsimp only [t111990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151704_ok,t151705_ok,t151706_ok,t151707_ok]
  decide +kernel
def t111989 : CertTree := (.conflictDup 0 3 3 5)
theorem t111989_ok : checkTreeNode 12 85 11 [3,1,10,5,9,0,0,7,0,6,2] [] [] t111989 = true := by
  decide +kernel
def t111988 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111988_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,0,7,0,6,2] [10] [] t111988 = true := by
  decide +kernel
def t73646 : CertTree := (.advance 9 11 t112159)
theorem t73646_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,6,0,9,8,2] [] [] t73646 = true := by
  dsimp only [t73646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112159_ok]
  decide +kernel
def t73645 : CertTree := (.advance 9 11 t112158)
theorem t73645_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,6,9,0,8,2] [] [] t73645 = true := by
  dsimp only [t73645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112158_ok]
  decide +kernel
def t73644 : CertTree := (.advance 9 11 t112157)
theorem t73644_ok : checkTreeNode 12 85 10 [3,1,0,7,5,9,6,0,0,8,2] [] [] t73644 = true := by
  dsimp only [t73644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112157_ok]
  decide +kernel
def t73643 : CertTree := (.conflictDup 1 3 9 11)
theorem t73643_ok : checkTreeNode 12 85 10 [3,1,9,7,5,0,6,0,0,8,2] [] [] t73643 = true := by
  decide +kernel
def t73642 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t73642_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,6,0,0,8,2] [9] [] t73642 = true := by
  decide +kernel
def t73641 : CertTree := (.branch false t112153 [(2,t112154),(5,t112155),(7,t112156)])
theorem t73641_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,6,0,8,9,2] [] [] t73641 = true := by
  dsimp only [t73641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112153_ok,t112154_ok,t112155_ok,t112156_ok]
  decide +kernel
def t73640 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73640_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,6,9,8,0,2] [] [] t73640 = true := by
  decide +kernel
def t73639 : CertTree := (.branch false t112149 [(2,t112150),(7,t112151),(9,t112152)])
theorem t73639_ok : checkTreeNode 12 85 10 [3,1,0,7,5,9,6,0,8,0,2] [] [] t73639 = true := by
  dsimp only [t73639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112149_ok,t112150_ok,t112151_ok,t112152_ok]
  decide +kernel
def t73638 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t73638_ok : checkTreeNode 12 85 10 [3,1,9,7,5,0,6,0,8,0,2] [] [] t73638 = true := by
  decide +kernel
def t73637 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73637_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,6,0,8,0,2] [9] [] t73637 = true := by
  decide +kernel
def t73636 : CertTree := (.branch false t112145 [(2,t112146),(7,t112147),(8,t112148)])
theorem t73636_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,6,0,0,9,2] [] [] t73636 = true := by
  dsimp only [t73636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112145_ok,t112146_ok,t112147_ok,t112148_ok]
  decide +kernel
def t73635 : CertTree := (.branch false t112141 [(2,t112142),(7,t112143),(9,t112144)])
theorem t73635_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,6,0,9,0,2] [] [] t73635 = true := by
  dsimp only [t73635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112141_ok,t112142_ok,t112143_ok,t112144_ok]
  decide +kernel
def t73634 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t73634_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,6,9,0,0,2] [] [] t73634 = true := by
  decide +kernel
def t73633 : CertTree := (.conflictDup 0 3 4 6)
theorem t73633_ok : checkTreeNode 12 85 10 [3,1,9,7,5,8,6,0,0,0,2] [] [] t73633 = true := by
  decide +kernel
def t73632 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t73632_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,6,0,0,0,2] [9] [] t73632 = true := by
  decide +kernel
def t73631 : CertTree := (.conflictDup 0 3 9 11)
theorem t73631_ok : checkTreeNode 12 85 10 [3,1,7,0,5,0,6,0,0,9,2] [] [] t73631 = true := by
  decide +kernel
def t73630 : CertTree := (.branch false t112136 [(3,t112137),(5,t112138),(7,t112139),(9,t112140)])
theorem t73630_ok : checkTreeNode 12 85 10 [3,1,7,0,5,0,6,0,9,0,2] [] [] t73630 = true := by
  dsimp only [t73630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112136_ok,t112137_ok,t112138_ok,t112139_ok,t112140_ok]
  decide +kernel
def t73629 : CertTree := (.branch false t112131 [(3,t112132),(5,t112133),(8,t112134),(9,t112135)])
theorem t73629_ok : checkTreeNode 12 85 10 [3,1,7,0,5,0,6,9,0,0,2] [] [] t73629 = true := by
  dsimp only [t73629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112131_ok,t112132_ok,t112133_ok,t112134_ok,t112135_ok]
  decide +kernel
def t73628 : CertTree := (.dual 5000 [(357,p 0x175d3250710830841468a41852082902),(1786,p 0x174c84202108)] [])
theorem t73628_ok : checkTreeNode 12 85 10 [3,1,7,0,5,9,6,0,0,0,2] [] [] t73628 = true := by
  decide +kernel
def t73627 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t73627_ok : checkTreeNode 12 85 10 [3,1,7,9,5,0,6,0,0,0,2] [] [] t73627 = true := by
  decide +kernel
def t73626 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t73626_ok : checkTreeNode 12 85 10 [3,1,7,0,5,0,6,0,0,0,2] [9] [] t73626 = true := by
  decide +kernel
def t73513 : CertTree := (.branch false t112023 [(2,t112024),(4,t112025),(5,t112026),(6,t112027)])
theorem t73513_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,0,9,7,6,2] [] [] t73513 = true := by
  dsimp only [t73513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112023_ok,t112024_ok,t112025_ok,t112026_ok,t112027_ok]
  decide +kernel
def t73512 : CertTree := (.branch false t112018 [(2,t112019),(4,t112020),(5,t112021),(7,t112022)])
theorem t73512_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,9,0,7,6,2] [] [] t73512 = true := by
  dsimp only [t73512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112018_ok,t112019_ok,t112020_ok,t112021_ok,t112022_ok]
  decide +kernel
def t73511 : CertTree := (.branch false t112013 [(2,t112014),(4,t112015),(6,t112016),(7,t112017)])
theorem t73511_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,0,0,7,6,2] [] [] t73511 = true := by
  dsimp only [t73511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112013_ok,t112014_ok,t112015_ok,t112016_ok,t112017_ok]
  decide +kernel
def t73510 : CertTree := (.branch false t112008 [(2,t112009),(5,t112010),(6,t112011),(7,t112012)])
theorem t73510_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,0,0,7,6,2] [] [] t73510 = true := by
  dsimp only [t73510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112008_ok,t112009_ok,t112010_ok,t112011_ok,t112012_ok]
  decide +kernel
def t73509 : CertTree := (.conflictDup 1 4 8 11)
theorem t73509_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,0,0,7,6,2] [] [] t73509 = true := by
  decide +kernel
def t73508 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t73508_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,0,0,7,6,2] [9] [] t73508 = true := by
  decide +kernel
def t73507 : CertTree := (.branch false t112003 [(2,t112004),(4,t112005),(5,t112006),(6,t112007)])
theorem t73507_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,0,7,9,6,2] [] [] t73507 = true := by
  dsimp only [t73507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112003_ok,t112004_ok,t112005_ok,t112006_ok,t112007_ok]
  decide +kernel
def t73506 : CertTree := (.branch false t111998 [(2,t111999),(4,t112000),(5,t112001),(8,t112002)])
theorem t73506_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,9,7,0,6,2] [] [] t73506 = true := by
  dsimp only [t73506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111998_ok,t111999_ok,t112000_ok,t112001_ok,t112002_ok]
  decide +kernel
def t73505 : CertTree := (.branch false t111993 [(2,t111994),(4,t111995),(6,t111996),(8,t111997)])
theorem t73505_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,0,7,0,6,2] [] [] t73505 = true := by
  dsimp only [t73505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111993_ok,t111994_ok,t111995_ok,t111996_ok,t111997_ok]
  decide +kernel
def t73504 : CertTree := (.branch false t111988 [(2,t111989),(5,t111990),(6,t111991),(8,t111992)])
theorem t73504_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,0,7,0,6,2] [] [] t73504 = true := by
  dsimp only [t73504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111988_ok,t111989_ok,t111990_ok,t111991_ok,t111992_ok]
  decide +kernel
def t73503 : CertTree := (.dual 3 [(1,p 0x2d292279a2948)] [])
theorem t73503_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,0,7,0,6,2] [] [] t73503 = true := by
  decide +kernel
def t73502 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t73502_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,0,7,0,6,2] [9] [] t73502 = true := by
  decide +kernel
def t39710 : CertTree := (.branch false t73642 [(2,t73643),(5,t73644),(7,t73645),(8,t73646)])
theorem t39710_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,6,0,0,8,2] [] [] t39710 = true := by
  dsimp only [t39710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73642_ok,t73643_ok,t73644_ok,t73645_ok,t73646_ok]
  decide +kernel
def t39709 : CertTree := (.branch false t73637 [(2,t73638),(5,t73639),(7,t73640),(9,t73641)])
theorem t39709_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,6,0,8,0,2] [] [] t39709 = true := by
  dsimp only [t39709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73637_ok,t73638_ok,t73639_ok,t73640_ok,t73641_ok]
  decide +kernel
def t39708 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39708_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,6,8,0,0,2] [] [] t39708 = true := by
  decide +kernel
def t39707 : CertTree := (.branch false t73632 [(2,t73633),(7,t73634),(8,t73635),(9,t73636)])
theorem t39707_ok : checkTreeNode 12 85 9 [3,1,0,7,5,8,6,0,0,0,2] [] [] t39707 = true := by
  dsimp only [t39707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73632_ok,t73633_ok,t73634_ok,t73635_ok,t73636_ok]
  decide +kernel
def t39706 : CertTree := (.conflictDup 0 3 3 5)
theorem t39706_ok : checkTreeNode 12 85 9 [3,1,8,7,5,0,6,0,0,0,2] [] [] t39706 = true := by
  decide +kernel
def t39705 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t39705_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,6,0,0,0,2] [8] [] t39705 = true := by
  decide +kernel
def t39704 : CertTree := (.branch false t73626 [(3,t73627),(5,t73628),(7,t73629),(8,t73630),(9,t73631)])
theorem t39704_ok : checkTreeNode 12 85 9 [3,1,7,0,5,0,6,0,0,0,2] [] [] t39704 = true := by
  dsimp only [t39704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73626_ok,t73627_ok,t73628_ok,t73629_ok,t73630_ok,t73631_ok]
  decide +kernel
def t39649 : CertTree := (.branch false t73508 [(2,t73509),(4,t73510),(5,t73511),(6,t73512),(7,t73513)])
theorem t39649_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,0,7,6,2] [] [] t39649 = true := by
  dsimp only [t39649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73508_ok,t73509_ok,t73510_ok,t73511_ok,t73512_ok,t73513_ok]
  decide +kernel
def t39648 : CertTree := (.branch false t73502 [(2,t73503),(4,t73504),(5,t73505),(6,t73506),(8,t73507)])
theorem t39648_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,7,0,6,2] [] [] t39648 = true := by
  dsimp only [t39648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73502_ok,t73503_ok,t73504_ok,t73505_ok,t73506_ok,t73507_ok]
  decide +kernel
def t19667 : CertTree := (.branch false t39705 [(2,t39706),(5,t39707),(7,t39708),(8,t39709),(9,t39710)])
theorem t19667_ok : checkTreeNode 12 85 8 [3,1,0,7,5,0,6,0,0,0,2] [] [] t19667 = true := by
  dsimp only [t19667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39705_ok,t39706_ok,t39707_ok,t39708_ok,t39709_ok,t39710_ok]
  decide +kernel
def t19666 : CertTree := (.advance 1 3 t39704)
theorem t19666_ok : checkTreeNode 12 85 8 [3,1,7,0,5,0,6,0,0,0,2] [] [] t19666 = true := by
  dsimp only [t19666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39704_ok]
  decide +kernel
def t19665 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t19665_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,6,0,0,0,2] [7] [] t19665 = true := by
  decide +kernel
def t19650 : CertTree := (.advance 9 11 t39649)
theorem t19650_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,0,7,6,2] [] [] t19650 = true := by
  dsimp only [t19650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39649_ok]
  decide +kernel
def t19649 : CertTree := (.advance 9 11 t39648)
theorem t19649_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,7,0,6,2] [] [] t19649 = true := by
  dsimp only [t19649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39648_ok]
  decide +kernel
end Pure12L85
