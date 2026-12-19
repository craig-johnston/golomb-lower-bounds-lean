import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205326 : CertTree := (.conflictDup 4 7 7 10)
theorem t205326_ok : checkTreeNode 12 85 15 [1,5,0,7,3,14,8,12,4,9,2] [] [] t205326 = true := by
  decide +kernel
def t205325 : CertTree := (.conflictDup 0 4 7 11)
theorem t205325_ok : checkTreeNode 12 85 15 [1,5,14,7,3,0,8,12,4,9,2] [] [] t205325 = true := by
  decide +kernel
def t205324 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205324_ok : checkTreeNode 12 85 15 [1,5,0,7,3,0,8,12,4,9,2] [14] [] t205324 = true := by
  decide +kernel
def t194752 : CertTree := (.branch false t205324 [(2,t205325),(5,t205326)])
theorem t194752_ok : checkTreeNode 12 85 14 [1,5,0,7,3,0,8,12,4,9,2] [] [] t194752 = true := by
  dsimp only [t194752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205324_ok,t205325_ok,t205326_ok]
  decide +kernel
def t173372 : CertTree := (.conflictDup 3 6 8 11)
theorem t173372_ok : checkTreeNode 12 85 13 [1,5,0,8,3,7,0,9,4,12,2] [] [] t173372 = true := by
  decide +kernel
def t173371 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t173371_ok : checkTreeNode 12 85 13 [1,5,0,8,3,7,12,9,4,0,2] [] [] t173371 = true := by
  decide +kernel
def t173370 : CertTree := (.conflictDup 0 3 3 6)
theorem t173370_ok : checkTreeNode 12 85 13 [1,5,12,8,3,7,0,9,4,0,2] [] [] t173370 = true := by
  decide +kernel
def t173369 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t173369_ok : checkTreeNode 12 85 13 [1,5,0,8,3,7,0,9,4,0,2] [12] [] t173369 = true := by
  decide +kernel
def t173368 : CertTree := (.conflictDup 0 3 9 11)
theorem t173368_ok : checkTreeNode 12 85 13 [1,5,8,0,3,7,9,11,4,12,2] [] [] t173368 = true := by
  decide +kernel
def t173367 : CertTree := (.conflictDup 3 5 7 9)
theorem t173367_ok : checkTreeNode 12 85 13 [1,5,8,12,3,7,9,11,4,0,2] [] [] t173367 = true := by
  decide +kernel
def t173366 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t173366_ok : checkTreeNode 12 85 13 [1,5,8,0,3,7,9,11,4,0,2] [12] [] t173366 = true := by
  decide +kernel
def t173365 : CertTree := (.advance 8 10 t194752)
theorem t173365_ok : checkTreeNode 12 85 13 [1,5,0,7,3,0,8,12,4,9,2] [] [] t173365 = true := by
  dsimp only [t173365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194752_ok]
  decide +kernel
def t173364 : CertTree := (.conflictDup 4 6 8 11)
theorem t173364_ok : checkTreeNode 12 85 13 [1,5,0,7,3,12,8,0,4,9,2] [] [] t173364 = true := by
  decide +kernel
def t173363 : CertTree := (.dual 5 [(1,p 0x2e420e3c73143188)] [])
theorem t173363_ok : checkTreeNode 12 85 13 [1,5,12,7,3,0,8,0,4,9,2] [] [] t173363 = true := by
  decide +kernel
def t173362 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173362_ok : checkTreeNode 12 85 13 [1,5,0,7,3,0,8,0,4,9,2] [12] [] t173362 = true := by
  decide +kernel
def t173361 : CertTree := (.conflictDup 3 6 8 11)
theorem t173361_ok : checkTreeNode 12 85 13 [1,5,0,7,3,8,0,9,4,12,2] [] [] t173361 = true := by
  decide +kernel
def t173360 : CertTree := (.dual 9944 [(109,p 0x172d4916a40b51c528c34518828c2),(656,p 0xb96a48b5205a8e34518828c2),(109,p 0xb96a48b5205a8e2c418820c2),(55,p 0x5cb5245a902c418820c2),(109,p 0x5cb5245a9024418820c2),(164,p 0x5a941c318818c2)] [])
theorem t173360_ok : checkTreeNode 12 85 13 [1,5,0,7,3,8,12,9,4,0,2] [] [] t173360 = true := by
  decide +kernel
def t173359 : CertTree := (.conflictDup 0 3 3 6)
theorem t173359_ok : checkTreeNode 12 85 13 [1,5,12,7,3,8,0,9,4,0,2] [] [] t173359 = true := by
  decide +kernel
def t173358 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t173358_ok : checkTreeNode 12 85 13 [1,5,0,7,3,8,0,9,4,0,2] [12] [] t173358 = true := by
  decide +kernel
def t139156 : CertTree := (.conflictDup 0 3 8 10)
theorem t139156_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,0,8,4,11,2] [] [] t139156 = true := by
  decide +kernel
def t139155 : CertTree := (.dual 5000 [(357,p 0x172d4916a40b51c78c41852082902),(536,p 0x5cb5242908)] [])
theorem t139155_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,11,8,4,0,2] [] [] t139155 = true := by
  decide +kernel
def t139154 : CertTree := (.conflictDup 1 3 3 5)
theorem t139154_ok : checkTreeNode 12 85 12 [1,5,9,11,3,7,0,8,4,0,2] [] [] t139154 = true := by
  decide +kernel
def t139153 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139153_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,0,8,4,0,2] [11] [] t139153 = true := by
  decide +kernel
def t139152 : CertTree := (.conflictDup 5 7 8 10)
theorem t139152_ok : checkTreeNode 12 85 12 [1,5,0,9,3,7,8,0,4,11,2] [] [] t139152 = true := by
  decide +kernel
def t139151 : CertTree := (.conflictDup 5 7 7 9)
theorem t139151_ok : checkTreeNode 12 85 12 [1,5,0,9,3,7,8,11,4,0,2] [] [] t139151 = true := by
  decide +kernel
def t139150 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t139150_ok : checkTreeNode 12 85 12 [1,5,11,9,3,7,8,0,4,0,2] [] [] t139150 = true := by
  decide +kernel
def t139149 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139149_ok : checkTreeNode 12 85 12 [1,5,0,9,3,7,8,0,4,0,2] [11] [] t139149 = true := by
  decide +kernel
def t139148 : CertTree := (.branch false t173369 [(2,t173370),(6,t173371),(9,t173372)])
theorem t139148_ok : checkTreeNode 12 85 12 [1,5,0,8,3,7,0,9,4,0,2] [] [] t139148 = true := by
  dsimp only [t139148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173369_ok,t173370_ok,t173371_ok,t173372_ok]
  decide +kernel
def t139147 : CertTree := (.conflictDup 1 3 9 11)
theorem t139147_ok : checkTreeNode 12 85 12 [1,5,8,0,3,7,9,0,4,11,2] [] [] t139147 = true := by
  decide +kernel
def t139146 : CertTree := (.branch false t173366 [(3,t173367),(9,t173368)])
theorem t139146_ok : checkTreeNode 12 85 12 [1,5,8,0,3,7,9,11,4,0,2] [] [] t139146 = true := by
  dsimp only [t139146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173366_ok,t173367_ok,t173368_ok]
  decide +kernel
def t139145 : CertTree := (.conflictDup 2 4 4 7)
theorem t139145_ok : checkTreeNode 12 85 12 [1,5,8,11,3,7,9,0,4,0,2] [] [] t139145 = true := by
  decide +kernel
def t139144 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t139144_ok : checkTreeNode 12 85 12 [1,5,8,0,3,7,9,0,4,0,2] [11] [] t139144 = true := by
  decide +kernel
def t139143 : CertTree := (.branch false t173362 [(2,t173363),(5,t173364),(7,t173365)])
theorem t139143_ok : checkTreeNode 12 85 12 [1,5,0,7,3,0,8,0,4,9,2] [] [] t139143 = true := by
  dsimp only [t139143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173362_ok,t173363_ok,t173364_ok,t173365_ok]
  decide +kernel
def t139142 : CertTree := (.conflictDup 5 7 8 11)
theorem t139142_ok : checkTreeNode 12 85 12 [1,5,0,7,3,9,8,0,4,11,2] [] [] t139142 = true := by
  decide +kernel
def t139141 : CertTree := (.conflictDup 3 6 6 8)
theorem t139141_ok : checkTreeNode 12 85 12 [1,5,0,7,3,9,8,11,4,0,2] [] [] t139141 = true := by
  decide +kernel
def t139140 : CertTree := (.conflictDup 0 3 5 7)
theorem t139140_ok : checkTreeNode 12 85 12 [1,5,11,7,3,9,8,0,4,0,2] [] [] t139140 = true := by
  decide +kernel
def t139139 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139139_ok : checkTreeNode 12 85 12 [1,5,0,7,3,9,8,0,4,0,2] [11] [] t139139 = true := by
  decide +kernel
def t139138 : CertTree := (.branch false t173358 [(2,t173359),(6,t173360),(9,t173361)])
theorem t139138_ok : checkTreeNode 12 85 12 [1,5,0,7,3,8,0,9,4,0,2] [] [] t139138 = true := by
  dsimp only [t139138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173358_ok,t173359_ok,t173360_ok,t173361_ok]
  decide +kernel
def t100448 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t100448_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,8,10,4,7,2] [] [] t100448 = true := by
  decide +kernel
def t100447 : CertTree := (.conflictDup 4 6 8 11)
theorem t100447_ok : checkTreeNode 12 85 11 [1,5,0,0,3,10,8,0,4,7,2] [] [] t100447 = true := by
  decide +kernel
def t100446 : CertTree := (.conflictDup 3 5 8 11)
theorem t100446_ok : checkTreeNode 12 85 11 [1,5,0,10,3,0,8,0,4,7,2] [] [] t100446 = true := by
  decide +kernel
def t100445 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t100445_ok : checkTreeNode 12 85 11 [1,5,10,0,3,0,8,0,4,7,2] [] [] t100445 = true := by
  decide +kernel
def t100444 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t100444_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,8,0,4,7,2] [10] [] t100444 = true := by
  decide +kernel
def t100443 : CertTree := (.conflictDup 4 6 9 11)
theorem t100443_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,0,7,4,10,2] [] [] t100443 = true := by
  decide +kernel
def t100442 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t100442_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,10,7,4,0,2] [] [] t100442 = true := by
  decide +kernel
def t100441 : CertTree := (.conflictDup 1 3 3 5)
theorem t100441_ok : checkTreeNode 12 85 11 [1,5,8,10,3,9,0,7,4,0,2] [] [] t100441 = true := by
  decide +kernel
def t100440 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t100440_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,0,7,4,0,2] [10] [] t100440 = true := by
  decide +kernel
def t100439 : CertTree := (.conflictDup 3 5 9 11)
theorem t100439_ok : checkTreeNode 12 85 11 [1,5,0,9,3,8,7,0,4,10,2] [] [] t100439 = true := by
  decide +kernel
def t100438 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t100438_ok : checkTreeNode 12 85 11 [1,5,0,9,3,8,7,10,4,0,2] [] [] t100438 = true := by
  decide +kernel
def t100437 : CertTree := (.conflictDup 1 3 5 7)
theorem t100437_ok : checkTreeNode 12 85 11 [1,5,10,9,3,8,7,0,4,0,2] [] [] t100437 = true := by
  decide +kernel
def t100436 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t100436_ok : checkTreeNode 12 85 11 [1,5,0,9,3,8,7,0,4,0,2] [10] [] t100436 = true := by
  decide +kernel
def t100435 : CertTree := (.conflictDup 4 6 9 11)
theorem t100435_ok : checkTreeNode 12 85 11 [1,5,0,8,3,9,7,0,4,10,2] [] [] t100435 = true := by
  decide +kernel
def t100434 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t100434_ok : checkTreeNode 12 85 11 [1,5,0,8,3,9,7,10,4,0,2] [] [] t100434 = true := by
  decide +kernel
def t100433 : CertTree := (.conflictDup 0 3 5 7)
theorem t100433_ok : checkTreeNode 12 85 11 [1,5,10,8,3,9,7,0,4,0,2] [] [] t100433 = true := by
  decide +kernel
def t100432 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t100432_ok : checkTreeNode 12 85 11 [1,5,0,8,3,9,7,0,4,0,2] [10] [] t100432 = true := by
  decide +kernel
def t100431 : CertTree := (.conflictDup 4 6 9 11)
theorem t100431_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,7,0,4,10,2] [] [] t100431 = true := by
  decide +kernel
def t100430 : CertTree := (.conflictDup 0 3 7 9)
theorem t100430_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,7,10,4,0,2] [] [] t100430 = true := by
  decide +kernel
def t100429 : CertTree := (.conflictDup 1 3 3 5)
theorem t100429_ok : checkTreeNode 12 85 11 [1,5,8,10,3,9,7,0,4,0,2] [] [] t100429 = true := by
  decide +kernel
def t100428 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t100428_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,7,0,4,0,2] [10] [] t100428 = true := by
  decide +kernel
def t100427 : CertTree := (.branch false t139153 [(3,t139154),(6,t139155),(9,t139156)])
theorem t100427_ok : checkTreeNode 12 85 11 [1,5,9,0,3,7,0,8,4,0,2] [] [] t100427 = true := by
  dsimp only [t100427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139153_ok,t139154_ok,t139155_ok,t139156_ok]
  decide +kernel
def t100426 : CertTree := (.branch false t139149 [(2,t139150),(7,t139151),(9,t139152)])
theorem t100426_ok : checkTreeNode 12 85 11 [1,5,0,9,3,7,8,0,4,0,2] [] [] t100426 = true := by
  dsimp only [t100426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139149_ok,t139150_ok,t139151_ok,t139152_ok]
  decide +kernel
def t100425 : CertTree := (.advance 3 5 t139148)
theorem t100425_ok : checkTreeNode 12 85 11 [1,5,0,8,3,7,0,9,4,0,2] [] [] t100425 = true := by
  dsimp only [t100425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139148_ok]
  decide +kernel
def t100424 : CertTree := (.branch false t139144 [(3,t139145),(7,t139146),(9,t139147)])
theorem t100424_ok : checkTreeNode 12 85 11 [1,5,8,0,3,7,9,0,4,0,2] [] [] t100424 = true := by
  dsimp only [t100424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139144_ok,t139145_ok,t139146_ok,t139147_ok]
  decide +kernel
def t100423 : CertTree := (.advance 9 11 t139143)
theorem t100423_ok : checkTreeNode 12 85 11 [1,5,0,7,3,0,8,0,4,9,2] [] [] t100423 = true := by
  dsimp only [t100423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139143_ok]
  decide +kernel
def t100422 : CertTree := (.branch false t139139 [(2,t139140),(7,t139141),(9,t139142)])
theorem t100422_ok : checkTreeNode 12 85 11 [1,5,0,7,3,9,8,0,4,0,2] [] [] t100422 = true := by
  dsimp only [t100422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139139_ok,t139140_ok,t139141_ok,t139142_ok]
  decide +kernel
def t100421 : CertTree := (.advance 4 6 t139138)
theorem t100421_ok : checkTreeNode 12 85 11 [1,5,0,7,3,8,0,9,4,0,2] [] [] t100421 = true := by
  dsimp only [t100421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139138_ok]
  decide +kernel
def t100420 : CertTree := (.conflictDup 1 3 9 11)
theorem t100420_ok : checkTreeNode 12 85 11 [1,5,7,0,3,8,9,0,4,10,2] [] [] t100420 = true := by
  decide +kernel
def t100419 : CertTree := (.dual 10002 [(654,p 0x172d4916a40b51c78c41852082902),(94,p 0x172d4916a40b51c78a41852082902),(934,p 0x5cb5242908),(94,p 0x2e5292)] [])
theorem t100419_ok : checkTreeNode 12 85 11 [1,5,7,0,3,8,9,10,4,0,2] [] [] t100419 = true := by
  decide +kernel
def t100418 : CertTree := (.conflictDup 2 4 5 7)
theorem t100418_ok : checkTreeNode 12 85 11 [1,5,7,10,3,8,9,0,4,0,2] [] [] t100418 = true := by
  decide +kernel
def t100417 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t100417_ok : checkTreeNode 12 85 11 [1,5,7,0,3,8,9,0,4,0,2] [10] [] t100417 = true := by
  decide +kernel
def t62582 : CertTree := (.branch false t100444 [(2,t100445),(3,t100446),(5,t100447),(7,t100448)])
theorem t62582_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,8,0,4,7,2] [] [] t62582 = true := by
  dsimp only [t62582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100444_ok,t100445_ok,t100446_ok,t100447_ok,t100448_ok]
  decide +kernel
def t62581 : CertTree := (.conflictDup 7 9 9 11)
theorem t62581_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,0,7,4,9,2] [] [] t62581 = true := by
  decide +kernel
def t62580 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t62580_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,9,7,4,0,2] [] [] t62580 = true := by
  decide +kernel
def t62579 : CertTree := (.branch false t100440 [(3,t100441),(6,t100442),(9,t100443)])
theorem t62579_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,0,7,4,0,2] [] [] t62579 = true := by
  dsimp only [t62579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100440_ok,t100441_ok,t100442_ok,t100443_ok]
  decide +kernel
def t62578 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t62578_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,0,7,4,0,2] [] [] t62578 = true := by
  decide +kernel
def t62577 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t62577_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,0,7,4,0,2] [9] [] t62577 = true := by
  decide +kernel
def t62576 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t62576_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,7,9,4,8,2] [] [] t62576 = true := by
  decide +kernel
def t62575 : CertTree := (.conflictDup 4 6 8 10)
theorem t62575_ok : checkTreeNode 12 85 10 [1,5,0,0,3,9,7,0,4,8,2] [] [] t62575 = true := by
  decide +kernel
def t62574 : CertTree := (.conflictDup 3 5 8 10)
theorem t62574_ok : checkTreeNode 12 85 10 [1,5,0,9,3,0,7,0,4,8,2] [] [] t62574 = true := by
  decide +kernel
def t62573 : CertTree := (.conflictDup 1 3 8 11)
theorem t62573_ok : checkTreeNode 12 85 10 [1,5,9,0,3,0,7,0,4,8,2] [] [] t62573 = true := by
  decide +kernel
def t62572 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t62572_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,7,0,4,8,2] [9] [] t62572 = true := by
  decide +kernel
def t62571 : CertTree := (.conflictDup 4 6 9 11)
theorem t62571_ok : checkTreeNode 12 85 10 [1,5,0,0,3,8,7,0,4,9,2] [] [] t62571 = true := by
  decide +kernel
def t62570 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t62570_ok : checkTreeNode 12 85 10 [1,5,0,0,3,8,7,9,4,0,2] [] [] t62570 = true := by
  decide +kernel
def t62569 : CertTree := (.branch false t100436 [(2,t100437),(7,t100438),(9,t100439)])
theorem t62569_ok : checkTreeNode 12 85 10 [1,5,0,9,3,8,7,0,4,0,2] [] [] t62569 = true := by
  dsimp only [t62569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100436_ok,t100437_ok,t100438_ok,t100439_ok]
  decide +kernel
def t62568 : CertTree := (.conflictDup 0 3 5 7)
theorem t62568_ok : checkTreeNode 12 85 10 [1,5,9,0,3,8,7,0,4,0,2] [] [] t62568 = true := by
  decide +kernel
def t62567 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t62567_ok : checkTreeNode 12 85 10 [1,5,0,0,3,8,7,0,4,0,2] [9] [] t62567 = true := by
  decide +kernel
def t62566 : CertTree := (.conflictDup 3 5 9 11)
theorem t62566_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,7,0,4,9,2] [] [] t62566 = true := by
  decide +kernel
def t62565 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t62565_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,7,9,4,0,2] [] [] t62565 = true := by
  decide +kernel
def t62564 : CertTree := (.branch false t100432 [(2,t100433),(7,t100434),(9,t100435)])
theorem t62564_ok : checkTreeNode 12 85 10 [1,5,0,8,3,9,7,0,4,0,2] [] [] t62564 = true := by
  dsimp only [t62564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100432_ok,t100433_ok,t100434_ok,t100435_ok]
  decide +kernel
def t62563 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t62563_ok : checkTreeNode 12 85 10 [1,5,9,8,3,0,7,0,4,0,2] [] [] t62563 = true := by
  decide +kernel
def t62562 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t62562_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,7,0,4,0,2] [9] [] t62562 = true := by
  decide +kernel
def t62561 : CertTree := (.conflictDup 1 3 8 10)
theorem t62561_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,0,4,9,2] [] [] t62561 = true := by
  decide +kernel
def t62560 : CertTree := (.conflictDup 1 3 7 9)
theorem t62560_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,9,4,0,2] [] [] t62560 = true := by
  decide +kernel
def t62559 : CertTree := (.branch false t100428 [(3,t100429),(7,t100430),(9,t100431)])
theorem t62559_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,7,0,4,0,2] [] [] t62559 = true := by
  dsimp only [t62559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100428_ok,t100429_ok,t100430_ok,t100431_ok]
  decide +kernel
def t62558 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t62558_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,7,0,4,0,2] [] [] t62558 = true := by
  decide +kernel
def t62557 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62557_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,0,4,0,2] [9] [] t62557 = true := by
  decide +kernel
def t62556 : CertTree := (.dual 10000 [(2857,p 0x88e730b1c318818c2),(1429,p 0x1ce71618c6),(1428,p 0x2108)] [])
theorem t62556_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,0,8,4,9,2] [] [] t62556 = true := by
  decide +kernel
def t62555 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t62555_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,9,8,4,0,2] [] [] t62555 = true := by
  decide +kernel
def t62554 : CertTree := (.conflictDup 3 5 7 9)
theorem t62554_ok : checkTreeNode 12 85 10 [1,5,0,9,3,7,0,8,4,0,2] [] [] t62554 = true := by
  decide +kernel
def t62553 : CertTree := (.advance 4 6 t100427)
theorem t62553_ok : checkTreeNode 12 85 10 [1,5,9,0,3,7,0,8,4,0,2] [] [] t62553 = true := by
  dsimp only [t62553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100427_ok]
  decide +kernel
def t62552 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t62552_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,0,8,4,0,2] [9] [] t62552 = true := by
  decide +kernel
def t62551 : CertTree := (.conflictDup 5 7 8 11)
theorem t62551_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,8,0,4,9,2] [] [] t62551 = true := by
  decide +kernel
def t62550 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t62550_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,8,9,4,0,2] [] [] t62550 = true := by
  decide +kernel
def t62549 : CertTree := (.advance 4 6 t100426)
theorem t62549_ok : checkTreeNode 12 85 10 [1,5,0,9,3,7,8,0,4,0,2] [] [] t62549 = true := by
  dsimp only [t62549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100426_ok]
  decide +kernel
def t62548 : CertTree := (.conflictDup 0 3 5 7)
theorem t62548_ok : checkTreeNode 12 85 10 [1,5,9,0,3,7,8,0,4,0,2] [] [] t62548 = true := by
  decide +kernel
def t62547 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t62547_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,8,0,4,0,2] [9] [] t62547 = true := by
  decide +kernel
def t62546 : CertTree := (.conflictDup 3 5 9 11)
theorem t62546_ok : checkTreeNode 12 85 10 [1,5,0,8,3,7,0,0,4,9,2] [] [] t62546 = true := by
  decide +kernel
def t62545 : CertTree := (.advance 4 6 t100425)
theorem t62545_ok : checkTreeNode 12 85 10 [1,5,0,8,3,7,0,9,4,0,2] [] [] t62545 = true := by
  dsimp only [t62545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100425_ok]
  decide +kernel
def t62544 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941442083c618830c2),(3846,p 0x5294)] [])
theorem t62544_ok : checkTreeNode 12 85 10 [1,5,0,8,3,7,9,0,4,0,2] [] [] t62544 = true := by
  decide +kernel
def t62543 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t62543_ok : checkTreeNode 12 85 10 [1,5,9,8,3,7,0,0,4,0,2] [] [] t62543 = true := by
  decide +kernel
def t62542 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t62542_ok : checkTreeNode 12 85 10 [1,5,0,8,3,7,0,0,4,0,2] [9] [] t62542 = true := by
  decide +kernel
def t62541 : CertTree := (.conflictDup 1 3 8 10)
theorem t62541_ok : checkTreeNode 12 85 10 [1,5,8,0,3,7,0,0,4,9,2] [] [] t62541 = true := by
  decide +kernel
def t62540 : CertTree := (.conflictDup 1 3 7 9)
theorem t62540_ok : checkTreeNode 12 85 10 [1,5,8,0,3,7,0,9,4,0,2] [] [] t62540 = true := by
  decide +kernel
def t62539 : CertTree := (.advance 4 6 t100424)
theorem t62539_ok : checkTreeNode 12 85 10 [1,5,8,0,3,7,9,0,4,0,2] [] [] t62539 = true := by
  dsimp only [t62539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100424_ok]
  decide +kernel
def t62538 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t62538_ok : checkTreeNode 12 85 10 [1,5,8,9,3,7,0,0,4,0,2] [] [] t62538 = true := by
  decide +kernel
def t62537 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t62537_ok : checkTreeNode 12 85 10 [1,5,8,0,3,7,0,0,4,0,2] [9] [] t62537 = true := by
  decide +kernel
def t62536 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t62536_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,0,8,4,9,2] [] [] t62536 = true := by
  decide +kernel
def t62535 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t62535_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,9,8,4,0,2] [] [] t62535 = true := by
  decide +kernel
def t62534 : CertTree := (.conflictDup 4 6 7 9)
theorem t62534_ok : checkTreeNode 12 85 10 [1,5,0,7,3,9,0,8,4,0,2] [] [] t62534 = true := by
  decide +kernel
def t62533 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t62533_ok : checkTreeNode 12 85 10 [1,5,9,7,3,0,0,8,4,0,2] [] [] t62533 = true := by
  decide +kernel
def t62532 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t62532_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,0,8,4,0,2] [9] [] t62532 = true := by
  decide +kernel
def t62531 : CertTree := (.advance 3 5 t100423)
theorem t62531_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,8,0,4,9,2] [] [] t62531 = true := by
  dsimp only [t62531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100423_ok]
  decide +kernel
def t62530 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t62530_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,8,9,4,0,2] [] [] t62530 = true := by
  decide +kernel
def t62529 : CertTree := (.advance 3 5 t100422)
theorem t62529_ok : checkTreeNode 12 85 10 [1,5,0,7,3,9,8,0,4,0,2] [] [] t62529 = true := by
  dsimp only [t62529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100422_ok]
  decide +kernel
def t62528 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t62528_ok : checkTreeNode 12 85 10 [1,5,9,7,3,0,8,0,4,0,2] [] [] t62528 = true := by
  decide +kernel
def t62527 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t62527_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,8,0,4,0,2] [9] [] t62527 = true := by
  decide +kernel
def t62526 : CertTree := (.conflictDup 4 6 9 11)
theorem t62526_ok : checkTreeNode 12 85 10 [1,5,0,7,3,8,0,0,4,9,2] [] [] t62526 = true := by
  decide +kernel
def t62525 : CertTree := (.advance 3 5 t100421)
theorem t62525_ok : checkTreeNode 12 85 10 [1,5,0,7,3,8,0,9,4,0,2] [] [] t62525 = true := by
  dsimp only [t62525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100421_ok]
  decide +kernel
def t62524 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941442083c618830c2),(3846,p 0x5294)] [])
theorem t62524_ok : checkTreeNode 12 85 10 [1,5,0,7,3,8,9,0,4,0,2] [] [] t62524 = true := by
  decide +kernel
def t62523 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t62523_ok : checkTreeNode 12 85 10 [1,5,9,7,3,8,0,0,4,0,2] [] [] t62523 = true := by
  decide +kernel
def t62522 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t62522_ok : checkTreeNode 12 85 10 [1,5,0,7,3,8,0,0,4,0,2] [9] [] t62522 = true := by
  decide +kernel
def t62521 : CertTree := (.conflictDup 0 3 8 10)
theorem t62521_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,8,0,4,9,2] [] [] t62521 = true := by
  decide +kernel
def t62520 : CertTree := (.conflictDup 0 3 7 9)
theorem t62520_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,8,9,4,0,2] [] [] t62520 = true := by
  decide +kernel
def t62519 : CertTree := (.conflictDup 1 3 4 6)
theorem t62519_ok : checkTreeNode 12 85 10 [1,5,7,0,3,9,8,0,4,0,2] [] [] t62519 = true := by
  decide +kernel
def t62518 : CertTree := (.conflictDup 1 3 3 5)
theorem t62518_ok : checkTreeNode 12 85 10 [1,5,7,9,3,0,8,0,4,0,2] [] [] t62518 = true := by
  decide +kernel
def t62517 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62517_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,8,0,4,0,2] [9] [] t62517 = true := by
  decide +kernel
def t62516 : CertTree := (.conflictDup 4 6 9 11)
theorem t62516_ok : checkTreeNode 12 85 10 [1,5,7,0,3,8,0,0,4,9,2] [] [] t62516 = true := by
  decide +kernel
def t62515 : CertTree := (.conflictDup 0 3 7 9)
theorem t62515_ok : checkTreeNode 12 85 10 [1,5,7,0,3,8,0,9,4,0,2] [] [] t62515 = true := by
  decide +kernel
def t62514 : CertTree := (.branch false t100417 [(3,t100418),(7,t100419),(9,t100420)])
theorem t62514_ok : checkTreeNode 12 85 10 [1,5,7,0,3,8,9,0,4,0,2] [] [] t62514 = true := by
  dsimp only [t62514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100417_ok,t100418_ok,t100419_ok,t100420_ok]
  decide +kernel
def t62513 : CertTree := (.conflictDup 1 3 3 5)
theorem t62513_ok : checkTreeNode 12 85 10 [1,5,7,9,3,8,0,0,4,0,2] [] [] t62513 = true := by
  decide +kernel
def t62512 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t62512_ok : checkTreeNode 12 85 10 [1,5,7,0,3,8,0,0,4,0,2] [9] [] t62512 = true := by
  decide +kernel
def t33342 : CertTree := (.dual 4 [(1,p 0x2668c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t33342_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,8,4,7,2] [] [] t33342 = true := by
  decide +kernel
def t33341 : CertTree := (.advance 9 11 t62582)
theorem t33341_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,8,0,4,7,2] [] [] t33341 = true := by
  dsimp only [t33341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62582_ok]
  decide +kernel
def t33340 : CertTree := (.conflictDup 4 6 8 10)
theorem t33340_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,0,0,4,7,2] [] [] t33340 = true := by
  decide +kernel
def t33339 : CertTree := (.conflictDup 3 5 8 10)
theorem t33339_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,0,0,4,7,2] [] [] t33339 = true := by
  decide +kernel
def t33338 : CertTree := (.conflictDup 1 3 8 11)
theorem t33338_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,0,0,4,7,2] [] [] t33338 = true := by
  decide +kernel
def t33337 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t33337_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,0,4,7,2] [8] [] t33337 = true := by
  decide +kernel
def t33336 : CertTree := (.dual 4 [(1,p 0x2668c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t33336_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,7,4,8,2] [] [] t33336 = true := by
  decide +kernel
def t33335 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t33335_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,8,7,4,0,2] [] [] t33335 = true := by
  decide +kernel
def t33334 : CertTree := (.conflictDup 4 6 7 9)
theorem t33334_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,0,7,4,0,2] [] [] t33334 = true := by
  decide +kernel
def t33333 : CertTree := (.conflictDup 3 5 7 9)
theorem t33333_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,0,7,4,0,2] [] [] t33333 = true := by
  decide +kernel
def t33332 : CertTree := (.branch false t62577 [(3,t62578),(5,t62579),(6,t62580),(9,t62581)])
theorem t33332_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,0,7,4,0,2] [] [] t33332 = true := by
  dsimp only [t33332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62577_ok,t62578_ok,t62579_ok,t62580_ok,t62581_ok]
  decide +kernel
def t33331 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t33331_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,7,4,0,2] [8] [] t33331 = true := by
  decide +kernel
def t33330 : CertTree := (.branch false t62572 [(2,t62573),(3,t62574),(5,t62575),(7,t62576)])
theorem t33330_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,0,4,8,2] [] [] t33330 = true := by
  dsimp only [t33330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62572_ok,t62573_ok,t62574_ok,t62575_ok,t62576_ok]
  decide +kernel
def t33329 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t33329_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,8,4,0,2] [] [] t33329 = true := by
  decide +kernel
def t33328 : CertTree := (.branch false t62567 [(2,t62568),(3,t62569),(7,t62570),(9,t62571)])
theorem t33328_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,7,0,4,0,2] [] [] t33328 = true := by
  dsimp only [t33328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62567_ok,t62568_ok,t62569_ok,t62570_ok,t62571_ok]
  decide +kernel
def t33327 : CertTree := (.branch false t62562 [(2,t62563),(5,t62564),(7,t62565),(9,t62566)])
theorem t33327_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,7,0,4,0,2] [] [] t33327 = true := by
  dsimp only [t33327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62562_ok,t62563_ok,t62564_ok,t62565_ok,t62566_ok]
  decide +kernel
def t33326 : CertTree := (.branch false t62557 [(3,t62558),(5,t62559),(7,t62560),(9,t62561)])
theorem t33326_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,7,0,4,0,2] [] [] t33326 = true := by
  dsimp only [t33326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62557_ok,t62558_ok,t62559_ok,t62560_ok,t62561_ok]
  decide +kernel
def t33325 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t33325_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,0,4,0,2] [8] [] t33325 = true := by
  decide +kernel
def t33324 : CertTree := (.conflictDup 4 6 9 11)
theorem t33324_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,0,4,8,2] [] [] t33324 = true := by
  decide +kernel
def t33323 : CertTree := (.branch false t62552 [(2,t62553),(3,t62554),(6,t62555),(9,t62556)])
theorem t33323_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,8,4,0,2] [] [] t33323 = true := by
  dsimp only [t33323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62552_ok,t62553_ok,t62554_ok,t62555_ok,t62556_ok]
  decide +kernel
def t33322 : CertTree := (.branch false t62547 [(2,t62548),(3,t62549),(7,t62550),(9,t62551)])
theorem t33322_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,8,0,4,0,2] [] [] t33322 = true := by
  dsimp only [t33322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62547_ok,t62548_ok,t62549_ok,t62550_ok,t62551_ok]
  decide +kernel
def t33321 : CertTree := (.branch false t62542 [(2,t62543),(6,t62544),(7,t62545),(9,t62546)])
theorem t33321_ok : checkTreeNode 12 85 9 [1,5,0,8,3,7,0,0,4,0,2] [] [] t33321 = true := by
  dsimp only [t33321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62542_ok,t62543_ok,t62544_ok,t62545_ok,t62546_ok]
  decide +kernel
def t33320 : CertTree := (.branch false t62537 [(3,t62538),(6,t62539),(7,t62540),(9,t62541)])
theorem t33320_ok : checkTreeNode 12 85 9 [1,5,8,0,3,7,0,0,4,0,2] [] [] t33320 = true := by
  dsimp only [t33320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62537_ok,t62538_ok,t62539_ok,t62540_ok,t62541_ok]
  decide +kernel
def t33319 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t33319_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,0,4,0,2] [8] [] t33319 = true := by
  decide +kernel
def t33318 : CertTree := (.conflictDup 3 5 9 11)
theorem t33318_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,0,4,8,2] [] [] t33318 = true := by
  decide +kernel
def t33317 : CertTree := (.branch false t62532 [(2,t62533),(5,t62534),(6,t62535),(9,t62536)])
theorem t33317_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,8,4,0,2] [] [] t33317 = true := by
  dsimp only [t33317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62532_ok,t62533_ok,t62534_ok,t62535_ok,t62536_ok]
  decide +kernel
def t33316 : CertTree := (.branch false t62527 [(2,t62528),(5,t62529),(7,t62530),(9,t62531)])
theorem t33316_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,8,0,4,0,2] [] [] t33316 = true := by
  dsimp only [t33316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62527_ok,t62528_ok,t62529_ok,t62530_ok,t62531_ok]
  decide +kernel
def t33315 : CertTree := (.branch false t62522 [(2,t62523),(6,t62524),(7,t62525),(9,t62526)])
theorem t33315_ok : checkTreeNode 12 85 9 [1,5,0,7,3,8,0,0,4,0,2] [] [] t33315 = true := by
  dsimp only [t33315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62522_ok,t62523_ok,t62524_ok,t62525_ok,t62526_ok]
  decide +kernel
def t33314 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t33314_ok : checkTreeNode 12 85 9 [1,5,8,7,3,0,0,0,4,0,2] [] [] t33314 = true := by
  decide +kernel
def t33313 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t33313_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,0,4,0,2] [8] [] t33313 = true := by
  decide +kernel
def t33312 : CertTree := (.conflictDup 1 3 8 10)
theorem t33312_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,0,4,8,2] [] [] t33312 = true := by
  decide +kernel
def t33311 : CertTree := (.conflictDup 1 3 7 9)
theorem t33311_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,8,4,0,2] [] [] t33311 = true := by
  decide +kernel
def t33310 : CertTree := (.branch false t62517 [(3,t62518),(5,t62519),(7,t62520),(9,t62521)])
theorem t33310_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,8,0,4,0,2] [] [] t33310 = true := by
  dsimp only [t33310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62517_ok,t62518_ok,t62519_ok,t62520_ok,t62521_ok]
  decide +kernel
def t33309 : CertTree := (.branch false t62512 [(3,t62513),(6,t62514),(7,t62515),(9,t62516)])
theorem t33309_ok : checkTreeNode 12 85 9 [1,5,7,0,3,8,0,0,4,0,2] [] [] t33309 = true := by
  dsimp only [t33309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62512_ok,t62513_ok,t62514_ok,t62515_ok,t62516_ok]
  decide +kernel
def t33308 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t33308_ok : checkTreeNode 12 85 9 [1,5,7,8,3,0,0,0,4,0,2] [] [] t33308 = true := by
  decide +kernel
def t33307 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t33307_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,0,4,0,2] [8] [] t33307 = true := by
  decide +kernel
def t16727 : CertTree := (.branch false t33337 [(2,t33338),(3,t33339),(5,t33340),(6,t33341),(7,t33342)])
theorem t16727_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,0,4,7,2] [] [] t16727 = true := by
  dsimp only [t16727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33337_ok,t33338_ok,t33339_ok,t33340_ok,t33341_ok,t33342_ok]
  decide +kernel
def t16726 : CertTree := (.branch false t33331 [(2,t33332),(3,t33333),(5,t33334),(6,t33335),(9,t33336)])
theorem t16726_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,7,4,0,2] [] [] t16726 = true := by
  dsimp only [t16726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33331_ok,t33332_ok,t33333_ok,t33334_ok,t33335_ok,t33336_ok]
  decide +kernel
def t16725 : CertTree := (.branch false t33325 [(2,t33326),(3,t33327),(5,t33328),(7,t33329),(9,t33330)])
theorem t16725_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,7,0,4,0,2] [] [] t16725 = true := by
  dsimp only [t16725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33325_ok,t33326_ok,t33327_ok,t33328_ok,t33329_ok,t33330_ok]
  decide +kernel
def t16724 : CertTree := (.branch false t33319 [(2,t33320),(3,t33321),(6,t33322),(7,t33323),(9,t33324)])
theorem t16724_ok : checkTreeNode 12 85 8 [1,5,0,0,3,7,0,0,4,0,2] [] [] t16724 = true := by
  dsimp only [t16724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33319_ok,t33320_ok,t33321_ok,t33322_ok,t33323_ok,t33324_ok]
  decide +kernel
def t16723 : CertTree := (.branch false t33313 [(2,t33314),(5,t33315),(6,t33316),(7,t33317),(9,t33318)])
theorem t16723_ok : checkTreeNode 12 85 8 [1,5,0,7,3,0,0,0,4,0,2] [] [] t16723 = true := by
  dsimp only [t16723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33313_ok,t33314_ok,t33315_ok,t33316_ok,t33317_ok,t33318_ok]
  decide +kernel
def t16722 : CertTree := (.branch false t33307 [(3,t33308),(5,t33309),(6,t33310),(7,t33311),(9,t33312)])
theorem t16722_ok : checkTreeNode 12 85 8 [1,5,7,0,3,0,0,0,4,0,2] [] [] t16722 = true := by
  dsimp only [t16722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33307_ok,t33308_ok,t33309_ok,t33310_ok,t33311_ok,t33312_ok]
  decide +kernel
def t16721 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t16721_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,0,4,0,2] [7] [] t16721 = true := by
  decide +kernel
def t7770 : CertTree := (.branch false t16721 [(2,t16722),(3,t16723),(5,t16724),(6,t16725),(7,t16726),(9,t16727)])
theorem t7770_ok : checkTreeNode 12 85 7 [1,5,0,0,3,0,0,0,4,0,2] [] [] t7770 = true := by
  dsimp only [t7770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16721_ok,t16722_ok,t16723_ok,t16724_ok,t16725_ok,t16726_ok,t16727_ok]
  decide +kernel
def t2995 : CertTree := (.advance 0 2 t7770)
theorem t2995_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,0,0,4,0,2] [] [] t2995 = true := by
  dsimp only [t2995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7770_ok]
  decide +kernel
end Pure12L85
