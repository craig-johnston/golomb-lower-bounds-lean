import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210301 : CertTree := (.conflictDup 5 7 8 10)
theorem t210301_ok : checkTreeNode 12 85 17 [1,5,9,0,7,3,16,2,11,8,4] [] [] t210301 = true := by
  decide +kernel
def t210300 : CertTree := (.conflictDup 3 5 8 11)
theorem t210300_ok : checkTreeNode 12 85 17 [1,5,9,16,7,3,0,2,11,8,4] [] [] t210300 = true := by
  decide +kernel
def t210299 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210299_ok : checkTreeNode 12 85 17 [1,5,9,0,7,3,0,2,11,8,4] [16] [] t210299 = true := by
  decide +kernel
def t208612 : CertTree := (.branch false t210299 [(3,t210300),(6,t210301)])
theorem t208612_ok : checkTreeNode 12 85 16 [1,5,9,0,7,3,0,2,11,8,4] [] [] t208612 = true := by
  dsimp only [t208612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210299_ok,t210300_ok,t210301_ok]
  decide +kernel
def t202863 : CertTree := (.conflictDup 2 4 8 10)
theorem t202863_ok : checkTreeNode 12 85 15 [1,6,11,8,0,3,10,2,14,5,4] [] [] t202863 = true := by
  decide +kernel
def t202862 : CertTree := (.conflictDup 1 3 4 6)
theorem t202862_ok : checkTreeNode 12 85 15 [1,6,11,8,14,3,10,2,0,5,4] [] [] t202862 = true := by
  decide +kernel
def t202861 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202861_ok : checkTreeNode 12 85 15 [1,6,11,8,0,3,10,2,0,5,4] [14] [] t202861 = true := by
  decide +kernel
def t202860 : CertTree := (.advance 0 3 t208612)
theorem t202860_ok : checkTreeNode 12 85 15 [1,5,9,0,7,3,0,2,11,8,4] [] [] t202860 = true := by
  dsimp only [t202860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208612_ok]
  decide +kernel
def t189595 : CertTree := (.conflictDup 2 4 8 11)
theorem t189595_ok : checkTreeNode 12 85 14 [1,6,10,12,8,3,0,2,13,5,4] [] [] t189595 = true := by
  decide +kernel
def t189594 : CertTree := (.conflictDup 1 3 5 7)
theorem t189594_ok : checkTreeNode 12 85 14 [1,6,10,12,8,3,13,2,0,5,4] [] [] t189594 = true := by
  decide +kernel
def t189593 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t189593_ok : checkTreeNode 12 85 14 [1,6,10,12,8,3,0,2,0,5,4] [13] [] t189593 = true := by
  decide +kernel
def t189592 : CertTree := (.branch false t202861 [(4,t202862),(8,t202863)])
theorem t189592_ok : checkTreeNode 12 85 14 [1,6,11,8,0,3,10,2,0,5,4] [] [] t189592 = true := by
  dsimp only [t189592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202861_ok,t202862_ok,t202863_ok]
  decide +kernel
def t189591 : CertTree := (.advance 1 3 t202860)
theorem t189591_ok : checkTreeNode 12 85 14 [1,5,9,0,7,3,0,2,11,8,4] [] [] t189591 = true := by
  dsimp only [t189591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202860_ok]
  decide +kernel
def t163239 : CertTree := (.conflictDup 3 6 8 11)
theorem t163239_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,0,2,12,5,4] [] [] t163239 = true := by
  decide +kernel
def t163238 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163238_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,12,2,0,5,4] [] [] t163238 = true := by
  decide +kernel
def t163237 : CertTree := (.conflictDup 1 3 3 5)
theorem t163237_ok : checkTreeNode 12 85 13 [1,6,12,10,8,3,0,2,0,5,4] [] [] t163237 = true := by
  decide +kernel
def t163236 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163236_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,0,2,0,5,4] [12] [] t163236 = true := by
  decide +kernel
def t163235 : CertTree := (.conflictDup 0 3 8 10)
theorem t163235_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,0,2,12,5,4] [] [] t163235 = true := by
  decide +kernel
def t163234 : CertTree := (.conflictDup 0 3 5 8)
theorem t163234_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,12,2,0,5,4] [] [] t163234 = true := by
  decide +kernel
def t163233 : CertTree := (.branch false t189593 [(6,t189594),(8,t189595)])
theorem t163233_ok : checkTreeNode 12 85 13 [1,6,10,12,8,3,0,2,0,5,4] [] [] t163233 = true := by
  dsimp only [t163233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189593_ok,t189594_ok,t189595_ok]
  decide +kernel
def t163232 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163232_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,0,2,0,5,4] [12] [] t163232 = true := by
  decide +kernel
def t163231 : CertTree := (.advance 5 7 t189592)
theorem t163231_ok : checkTreeNode 12 85 13 [1,6,11,8,0,3,10,2,0,5,4] [] [] t163231 = true := by
  dsimp only [t163231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189592_ok]
  decide +kernel
def t163230 : CertTree := (.advance 7 9 t189591)
theorem t163230_ok : checkTreeNode 12 85 13 [1,5,9,0,7,3,0,2,11,8,4] [] [] t163230 = true := by
  dsimp only [t163230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189591_ok]
  decide +kernel
def t125356 : CertTree := (.conflictDup 3 5 8 10)
theorem t125356_ok : checkTreeNode 12 85 12 [1,7,0,6,10,3,0,2,11,5,4] [] [] t125356 = true := by
  decide +kernel
def t125355 : CertTree := (.conflictDup 4 6 6 8)
theorem t125355_ok : checkTreeNode 12 85 12 [1,7,0,6,10,3,11,2,0,5,4] [] [] t125355 = true := by
  decide +kernel
def t125354 : CertTree := (.conflictDup 0 3 3 6)
theorem t125354_ok : checkTreeNode 12 85 12 [1,7,11,6,10,3,0,2,0,5,4] [] [] t125354 = true := by
  decide +kernel
def t125353 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125353_ok : checkTreeNode 12 85 12 [1,7,0,6,10,3,0,2,0,5,4] [11] [] t125353 = true := by
  decide +kernel
def t125352 : CertTree := (.conflictDup 2 4 8 10)
theorem t125352_ok : checkTreeNode 12 85 12 [1,7,10,6,0,3,0,2,11,5,4] [] [] t125352 = true := by
  decide +kernel
def t125351 : CertTree := (.conflictDup 2 4 5 8)
theorem t125351_ok : checkTreeNode 12 85 12 [1,7,10,6,0,3,11,2,0,5,4] [] [] t125351 = true := by
  decide +kernel
def t125350 : CertTree := (.conflictDup 1 3 3 5)
theorem t125350_ok : checkTreeNode 12 85 12 [1,7,10,6,11,3,0,2,0,5,4] [] [] t125350 = true := by
  decide +kernel
def t125349 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125349_ok : checkTreeNode 12 85 12 [1,7,10,6,0,3,0,2,0,5,4] [11] [] t125349 = true := by
  decide +kernel
def t125348 : CertTree := (.conflictDup 2 4 8 10)
theorem t125348_ok : checkTreeNode 12 85 12 [1,7,6,10,0,3,0,2,11,5,4] [] [] t125348 = true := by
  decide +kernel
def t125347 : CertTree := (.conflictDup 1 3 6 8)
theorem t125347_ok : checkTreeNode 12 85 12 [1,7,6,10,0,3,11,2,0,5,4] [] [] t125347 = true := by
  decide +kernel
def t125346 : CertTree := (.conflictDup 0 3 4 6)
theorem t125346_ok : checkTreeNode 12 85 12 [1,7,6,10,11,3,0,2,0,5,4] [] [] t125346 = true := by
  decide +kernel
def t125345 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125345_ok : checkTreeNode 12 85 12 [1,7,6,10,0,3,0,2,0,5,4] [11] [] t125345 = true := by
  decide +kernel
def t125344 : CertTree := (.branch false t163236 [(2,t163237),(6,t163238),(8,t163239)])
theorem t125344_ok : checkTreeNode 12 85 12 [1,6,0,10,8,3,0,2,0,5,4] [] [] t125344 = true := by
  dsimp only [t125344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163236_ok,t163237_ok,t163238_ok,t163239_ok]
  decide +kernel
def t125343 : CertTree := (.branch false t163232 [(3,t163233),(6,t163234),(8,t163235)])
theorem t125343_ok : checkTreeNode 12 85 12 [1,6,10,0,8,3,0,2,0,5,4] [] [] t125343 = true := by
  dsimp only [t125343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163232_ok,t163233_ok,t163234_ok,t163235_ok]
  decide +kernel
def t125342 : CertTree := (.conflictDup 5 7 7 9)
theorem t125342_ok : checkTreeNode 12 85 12 [1,6,0,8,0,3,10,2,11,5,4] [] [] t125342 = true := by
  decide +kernel
def t125341 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a34618830c2),(1429,p 0x94a418c6)] [])
theorem t125341_ok : checkTreeNode 12 85 12 [1,6,0,8,11,3,10,2,0,5,4] [] [] t125341 = true := by
  decide +kernel
def t125340 : CertTree := (.advance 6 8 t163231)
theorem t125340_ok : checkTreeNode 12 85 12 [1,6,11,8,0,3,10,2,0,5,4] [] [] t125340 = true := by
  dsimp only [t125340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163231_ok]
  decide +kernel
def t125339 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125339_ok : checkTreeNode 12 85 12 [1,6,0,8,0,3,10,2,0,5,4] [11] [] t125339 = true := by
  decide +kernel
def t125338 : CertTree := (.conflictDup 3 5 7 10)
theorem t125338_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,0,2,11,5,4] [] [] t125338 = true := by
  decide +kernel
def t125337 : CertTree := (.conflictDup 4 6 6 8)
theorem t125337_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,11,2,0,5,4] [] [] t125337 = true := by
  decide +kernel
def t125336 : CertTree := (.conflictDup 0 3 3 5)
theorem t125336_ok : checkTreeNode 12 85 12 [1,6,11,8,10,3,0,2,0,5,4] [] [] t125336 = true := by
  decide +kernel
def t125335 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125335_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,0,2,0,5,4] [11] [] t125335 = true := by
  decide +kernel
def t125334 : CertTree := (.conflictDup 1 3 8 10)
theorem t125334_ok : checkTreeNode 12 85 12 [1,6,10,8,0,3,0,2,11,5,4] [] [] t125334 = true := by
  decide +kernel
def t125333 : CertTree := (.conflictDup 1 3 5 8)
theorem t125333_ok : checkTreeNode 12 85 12 [1,6,10,8,0,3,11,2,0,5,4] [] [] t125333 = true := by
  decide +kernel
def t125332 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t125332_ok : checkTreeNode 12 85 12 [1,6,10,8,11,3,0,2,0,5,4] [] [] t125332 = true := by
  decide +kernel
def t125331 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125331_ok : checkTreeNode 12 85 12 [1,6,10,8,0,3,0,2,0,5,4] [11] [] t125331 = true := by
  decide +kernel
def t125330 : CertTree := (.conflictDup 4 6 7 9)
theorem t125330_ok : checkTreeNode 12 85 12 [1,6,8,0,10,3,0,2,11,5,4] [] [] t125330 = true := by
  decide +kernel
def t125329 : CertTree := (.conflictDup 4 6 6 8)
theorem t125329_ok : checkTreeNode 12 85 12 [1,6,8,0,10,3,11,2,0,5,4] [] [] t125329 = true := by
  decide +kernel
def t125328 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t125328_ok : checkTreeNode 12 85 12 [1,6,8,11,10,3,0,2,0,5,4] [] [] t125328 = true := by
  decide +kernel
def t125327 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125327_ok : checkTreeNode 12 85 12 [1,6,8,0,10,3,0,2,0,5,4] [11] [] t125327 = true := by
  decide +kernel
def t125326 : CertTree := (.conflictDup 2 4 7 10)
theorem t125326_ok : checkTreeNode 12 85 12 [1,6,8,10,0,3,0,2,11,5,4] [] [] t125326 = true := by
  decide +kernel
def t125325 : CertTree := (.conflictDup 1 3 5 7)
theorem t125325_ok : checkTreeNode 12 85 12 [1,6,8,10,0,3,11,2,0,5,4] [] [] t125325 = true := by
  decide +kernel
def t125324 : CertTree := (.conflictDup 1 3 4 6)
theorem t125324_ok : checkTreeNode 12 85 12 [1,6,8,10,11,3,0,2,0,5,4] [] [] t125324 = true := by
  decide +kernel
def t125323 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125323_ok : checkTreeNode 12 85 12 [1,6,8,10,0,3,0,2,0,5,4] [11] [] t125323 = true := by
  decide +kernel
def t125322 : CertTree := (.advance 9 11 t163230)
theorem t125322_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,0,2,11,8,4] [] [] t125322 = true := by
  dsimp only [t125322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163230_ok]
  decide +kernel
def t125321 : CertTree := (.conflictDup 1 3 5 7)
theorem t125321_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,11,2,0,8,4] [] [] t125321 = true := by
  decide +kernel
def t125320 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125320_ok : checkTreeNode 12 85 12 [1,5,9,11,7,3,0,2,0,8,4] [] [] t125320 = true := by
  decide +kernel
def t125319 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125319_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,0,2,0,8,4] [11] [] t125319 = true := by
  decide +kernel
def t88525 : CertTree := (.dual 8 [(1,p 0x1120e61a314824418820c2),(1,p 0x2241cc34629020c6)] [])
theorem t88525_ok : checkTreeNode 12 85 11 [1,7,0,6,0,3,0,2,10,5,4] [] [] t88525 = true := by
  decide +kernel
def t88524 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d2622414834518828c2)] [])
theorem t88524_ok : checkTreeNode 12 85 11 [1,7,0,6,0,3,10,2,0,5,4] [] [] t88524 = true := by
  decide +kernel
def t88523 : CertTree := (.branch false t125353 [(2,t125354),(6,t125355),(8,t125356)])
theorem t88523_ok : checkTreeNode 12 85 11 [1,7,0,6,10,3,0,2,0,5,4] [] [] t88523 = true := by
  dsimp only [t88523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125353_ok,t125354_ok,t125355_ok,t125356_ok]
  decide +kernel
def t88522 : CertTree := (.branch false t125349 [(4,t125350),(6,t125351),(8,t125352)])
theorem t88522_ok : checkTreeNode 12 85 11 [1,7,10,6,0,3,0,2,0,5,4] [] [] t88522 = true := by
  dsimp only [t88522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125349_ok,t125350_ok,t125351_ok,t125352_ok]
  decide +kernel
def t88521 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88521_ok : checkTreeNode 12 85 11 [1,7,0,6,0,3,0,2,0,5,4] [10] [] t88521 = true := by
  decide +kernel
def t88520 : CertTree := (.dual 8 [(1,p 0x1120e61a68841842082102),(2,p 0xf1ce61a2108)] [])
theorem t88520_ok : checkTreeNode 12 85 11 [1,7,6,0,0,3,0,2,10,5,4] [] [] t88520 = true := by
  decide +kernel
def t88519 : CertTree := (.conflictDup 1 3 5 7)
theorem t88519_ok : checkTreeNode 12 85 11 [1,7,6,0,0,3,10,2,0,5,4] [] [] t88519 = true := by
  decide +kernel
def t88518 : CertTree := (.conflictDup 1 3 4 6)
theorem t88518_ok : checkTreeNode 12 85 11 [1,7,6,0,10,3,0,2,0,5,4] [] [] t88518 = true := by
  decide +kernel
def t88517 : CertTree := (.branch false t125345 [(4,t125346),(6,t125347),(8,t125348)])
theorem t88517_ok : checkTreeNode 12 85 11 [1,7,6,10,0,3,0,2,0,5,4] [] [] t88517 = true := by
  dsimp only [t88517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125345_ok,t125346_ok,t125347_ok,t125348_ok]
  decide +kernel
def t88516 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88516_ok : checkTreeNode 12 85 11 [1,7,6,0,0,3,0,2,0,5,4] [10] [] t88516 = true := by
  decide +kernel
def t88515 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t88515_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,0,2,10,5,4] [] [] t88515 = true := by
  decide +kernel
def t88514 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t88514_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,10,2,0,5,4] [] [] t88514 = true := by
  decide +kernel
def t88513 : CertTree := (.advance 4 6 t125344)
theorem t88513_ok : checkTreeNode 12 85 11 [1,6,0,10,8,3,0,2,0,5,4] [] [] t88513 = true := by
  dsimp only [t88513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125344_ok]
  decide +kernel
def t88512 : CertTree := (.advance 4 6 t125343)
theorem t88512_ok : checkTreeNode 12 85 11 [1,6,10,0,8,3,0,2,0,5,4] [] [] t88512 = true := by
  dsimp only [t88512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125343_ok]
  decide +kernel
def t88511 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88511_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,0,2,0,5,4] [10] [] t88511 = true := by
  decide +kernel
def t88510 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t88510_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,0,2,10,5,4] [] [] t88510 = true := by
  decide +kernel
def t88509 : CertTree := (.branch false t125339 [(2,t125340),(4,t125341),(8,t125342)])
theorem t88509_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,10,2,0,5,4] [] [] t88509 = true := by
  dsimp only [t88509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125339_ok,t125340_ok,t125341_ok,t125342_ok]
  decide +kernel
def t88508 : CertTree := (.branch false t125335 [(2,t125336),(6,t125337),(8,t125338)])
theorem t88508_ok : checkTreeNode 12 85 11 [1,6,0,8,10,3,0,2,0,5,4] [] [] t88508 = true := by
  dsimp only [t88508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125335_ok,t125336_ok,t125337_ok,t125338_ok]
  decide +kernel
def t88507 : CertTree := (.branch false t125331 [(4,t125332),(6,t125333),(8,t125334)])
theorem t88507_ok : checkTreeNode 12 85 11 [1,6,10,8,0,3,0,2,0,5,4] [] [] t88507 = true := by
  dsimp only [t88507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125331_ok,t125332_ok,t125333_ok,t125334_ok]
  decide +kernel
def t88506 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88506_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,0,2,0,5,4] [10] [] t88506 = true := by
  decide +kernel
def t88505 : CertTree := (.conflictDup 0 3 8 10)
theorem t88505_ok : checkTreeNode 12 85 11 [1,6,8,0,0,3,0,2,10,5,4] [] [] t88505 = true := by
  decide +kernel
def t88504 : CertTree := (.conflictDup 0 3 5 8)
theorem t88504_ok : checkTreeNode 12 85 11 [1,6,8,0,0,3,10,2,0,5,4] [] [] t88504 = true := by
  decide +kernel
def t88503 : CertTree := (.branch false t125327 [(3,t125328),(6,t125329),(8,t125330)])
theorem t88503_ok : checkTreeNode 12 85 11 [1,6,8,0,10,3,0,2,0,5,4] [] [] t88503 = true := by
  dsimp only [t88503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125327_ok,t125328_ok,t125329_ok,t125330_ok]
  decide +kernel
def t88502 : CertTree := (.branch false t125323 [(4,t125324),(6,t125325),(8,t125326)])
theorem t88502_ok : checkTreeNode 12 85 11 [1,6,8,10,0,3,0,2,0,5,4] [] [] t88502 = true := by
  dsimp only [t88502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125323_ok,t125324_ok,t125325_ok,t125326_ok]
  decide +kernel
def t88501 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88501_ok : checkTreeNode 12 85 11 [1,6,8,0,0,3,0,2,0,5,4] [10] [] t88501 = true := by
  decide +kernel
def t88500 : CertTree := (.conflictDup 3 5 8 10)
theorem t88500_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,0,2,10,7,4] [] [] t88500 = true := by
  decide +kernel
def t88499 : CertTree := (.conflictDup 4 6 6 8)
theorem t88499_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,10,2,0,7,4] [] [] t88499 = true := by
  decide +kernel
def t88498 : CertTree := (.dual 10000 [(714,p 0x2e5a5044839841ca),(1429,p 0x1529282241cc)] [])
theorem t88498_ok : checkTreeNode 12 85 11 [1,5,10,8,9,3,0,2,0,7,4] [] [] t88498 = true := by
  decide +kernel
def t88497 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88497_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,0,2,0,7,4] [10] [] t88497 = true := by
  decide +kernel
def t88496 : CertTree := (.conflictDup 4 6 7 9)
theorem t88496_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,0,2,10,7,4] [] [] t88496 = true := by
  decide +kernel
def t88495 : CertTree := (.conflictDup 4 6 6 8)
theorem t88495_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,10,2,0,7,4] [] [] t88495 = true := by
  decide +kernel
def t88494 : CertTree := (.dual 10000 [(714,p 0x2e5a5044839841ca),(1429,p 0x1529282241cc)] [])
theorem t88494_ok : checkTreeNode 12 85 11 [1,5,8,10,9,3,0,2,0,7,4] [] [] t88494 = true := by
  decide +kernel
def t88493 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t88493_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,0,2,0,7,4] [10] [] t88493 = true := by
  decide +kernel
def t88492 : CertTree := (.branch false t125319 [(3,t125320),(6,t125321),(8,t125322)])
theorem t88492_ok : checkTreeNode 12 85 11 [1,5,9,0,7,3,0,2,0,8,4] [] [] t88492 = true := by
  dsimp only [t88492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125319_ok,t125320_ok,t125321_ok,t125322_ok]
  decide +kernel
def t52575 : CertTree := (.branch false t88521 [(2,t88522),(4,t88523),(6,t88524),(8,t88525)])
theorem t52575_ok : checkTreeNode 12 85 10 [1,7,0,6,0,3,0,2,0,5,4] [] [] t52575 = true := by
  dsimp only [t52575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88521_ok,t88522_ok,t88523_ok,t88524_ok,t88525_ok]
  decide +kernel
def t52574 : CertTree := (.branch false t88516 [(3,t88517),(4,t88518),(6,t88519),(8,t88520)])
theorem t52574_ok : checkTreeNode 12 85 10 [1,7,6,0,0,3,0,2,0,5,4] [] [] t52574 = true := by
  dsimp only [t52574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88516_ok,t88517_ok,t88518_ok,t88519_ok,t88520_ok]
  decide +kernel
def t52573 : CertTree := (.branch false t88511 [(2,t88512),(3,t88513),(6,t88514),(8,t88515)])
theorem t52573_ok : checkTreeNode 12 85 10 [1,6,0,0,8,3,0,2,0,5,4] [] [] t52573 = true := by
  dsimp only [t52573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88511_ok,t88512_ok,t88513_ok,t88514_ok,t88515_ok]
  decide +kernel
def t52572 : CertTree := (.branch false t88506 [(2,t88507),(4,t88508),(6,t88509),(8,t88510)])
theorem t52572_ok : checkTreeNode 12 85 10 [1,6,0,8,0,3,0,2,0,5,4] [] [] t52572 = true := by
  dsimp only [t52572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88506_ok,t88507_ok,t88508_ok,t88509_ok,t88510_ok]
  decide +kernel
def t52571 : CertTree := (.branch false t88501 [(3,t88502),(4,t88503),(6,t88504),(8,t88505)])
theorem t52571_ok : checkTreeNode 12 85 10 [1,6,8,0,0,3,0,2,0,5,4] [] [] t52571 = true := by
  dsimp only [t52571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88501_ok,t88502_ok,t88503_ok,t88504_ok,t88505_ok]
  decide +kernel
def t52570 : CertTree := (.dual 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] [])
theorem t52570_ok : checkTreeNode 12 85 10 [1,7,5,0,0,3,0,2,9,6,4] [] [] t52570 = true := by
  decide +kernel
def t52569 : CertTree := (.conflictDup 1 3 5 7)
theorem t52569_ok : checkTreeNode 12 85 10 [1,7,5,0,0,3,9,2,0,6,4] [] [] t52569 = true := by
  decide +kernel
def t52568 : CertTree := (.conflictDup 1 3 4 6)
theorem t52568_ok : checkTreeNode 12 85 10 [1,7,5,0,9,3,0,2,0,6,4] [] [] t52568 = true := by
  decide +kernel
def t52567 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t52567_ok : checkTreeNode 12 85 10 [1,7,5,9,0,3,0,2,0,6,4] [] [] t52567 = true := by
  decide +kernel
def t52566 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t52566_ok : checkTreeNode 12 85 10 [1,7,5,0,0,3,0,2,0,6,4] [9] [] t52566 = true := by
  decide +kernel
def t52565 : CertTree := (.conflictDup 7 9 9 11)
theorem t52565_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,2,9,7,4] [] [] t52565 = true := by
  decide +kernel
def t52564 : CertTree := (.conflictDup 6 8 9 11)
theorem t52564_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,9,2,0,7,4] [] [] t52564 = true := by
  decide +kernel
def t52563 : CertTree := (.branch false t88497 [(2,t88498),(6,t88499),(8,t88500)])
theorem t52563_ok : checkTreeNode 12 85 10 [1,5,0,8,9,3,0,2,0,7,4] [] [] t52563 = true := by
  dsimp only [t52563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88497_ok,t88498_ok,t88499_ok,t88500_ok]
  decide +kernel
def t52562 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t52562_ok : checkTreeNode 12 85 10 [1,5,9,8,0,3,0,2,0,7,4] [] [] t52562 = true := by
  decide +kernel
def t52561 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52561_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,2,0,7,4] [9] [] t52561 = true := by
  decide +kernel
def t52560 : CertTree := (.conflictDup 7 9 9 11)
theorem t52560_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,0,2,9,7,4] [] [] t52560 = true := by
  decide +kernel
def t52559 : CertTree := (.conflictDup 6 8 9 11)
theorem t52559_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,9,2,0,7,4] [] [] t52559 = true := by
  decide +kernel
def t52558 : CertTree := (.branch false t88493 [(3,t88494),(6,t88495),(8,t88496)])
theorem t52558_ok : checkTreeNode 12 85 10 [1,5,8,0,9,3,0,2,0,7,4] [] [] t52558 = true := by
  dsimp only [t52558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88493_ok,t88494_ok,t88495_ok,t88496_ok]
  decide +kernel
def t52557 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t52557_ok : checkTreeNode 12 85 10 [1,5,8,9,0,3,0,2,0,7,4] [] [] t52557 = true := by
  decide +kernel
def t52556 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t52556_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,0,2,0,7,4] [9] [] t52556 = true := by
  decide +kernel
def t52555 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t52555_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,0,2,9,8,4] [] [] t52555 = true := by
  decide +kernel
def t52554 : CertTree := (.conflictDup 5 7 9 11)
theorem t52554_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,9,2,0,8,4] [] [] t52554 = true := by
  decide +kernel
def t52553 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a94730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t52553_ok : checkTreeNode 12 85 10 [1,5,0,9,7,3,0,2,0,8,4] [] [] t52553 = true := by
  decide +kernel
def t52552 : CertTree := (.advance 4 6 t88492)
theorem t52552_ok : checkTreeNode 12 85 10 [1,5,9,0,7,3,0,2,0,8,4] [] [] t52552 = true := by
  dsimp only [t52552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88492_ok]
  decide +kernel
def t52551 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52551_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,0,2,0,8,4] [9] [] t52551 = true := by
  decide +kernel
def t52550 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t52550_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,2,9,8,4] [] [] t52550 = true := by
  decide +kernel
def t52549 : CertTree := (.conflictDup 5 7 9 11)
theorem t52549_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,9,2,0,8,4] [] [] t52549 = true := by
  decide +kernel
def t52548 : CertTree := (.conflictDup 4 6 9 11)
theorem t52548_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,0,2,0,8,4] [] [] t52548 = true := by
  decide +kernel
def t52547 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t52547_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,0,2,0,8,4] [] [] t52547 = true := by
  decide +kernel
def t52546 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52546_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,2,0,8,4] [9] [] t52546 = true := by
  decide +kernel
def t27765 : CertTree := (.advance 9 11 t52575)
theorem t27765_ok : checkTreeNode 12 85 9 [1,7,0,6,0,3,0,2,0,5,4] [] [] t27765 = true := by
  dsimp only [t27765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52575_ok]
  decide +kernel
def t27764 : CertTree := (.advance 9 11 t52574)
theorem t27764_ok : checkTreeNode 12 85 9 [1,7,6,0,0,3,0,2,0,5,4] [] [] t27764 = true := by
  dsimp only [t27764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52574_ok]
  decide +kernel
def t27763 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t27763_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,0,2,8,5,4] [] [] t27763 = true := by
  decide +kernel
def t27762 : CertTree := (.dual 9 [(1,p 0xb96940a49c4a4c44d2c418820c2),(2,p 0x59218c6)] [])
theorem t27762_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,8,2,0,5,4] [] [] t27762 = true := by
  decide +kernel
def t27761 : CertTree := (.advance 9 11 t52573)
theorem t27761_ok : checkTreeNode 12 85 9 [1,6,0,0,8,3,0,2,0,5,4] [] [] t27761 = true := by
  dsimp only [t27761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52573_ok]
  decide +kernel
def t27760 : CertTree := (.advance 9 11 t52572)
theorem t27760_ok : checkTreeNode 12 85 9 [1,6,0,8,0,3,0,2,0,5,4] [] [] t27760 = true := by
  dsimp only [t27760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52572_ok]
  decide +kernel
def t27759 : CertTree := (.advance 9 11 t52571)
theorem t27759_ok : checkTreeNode 12 85 9 [1,6,8,0,0,3,0,2,0,5,4] [] [] t27759 = true := by
  dsimp only [t27759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52571_ok]
  decide +kernel
def t27758 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27758_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,0,2,0,5,4] [8] [] t27758 = true := by
  decide +kernel
def t27757 : CertTree := (.branch false t52566 [(3,t52567),(4,t52568),(6,t52569),(8,t52570)])
theorem t27757_ok : checkTreeNode 12 85 9 [1,7,5,0,0,3,0,2,0,6,4] [] [] t27757 = true := by
  dsimp only [t27757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52566_ok,t52567_ok,t52568_ok,t52569_ok,t52570_ok]
  decide +kernel
def t27756 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t27756_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,2,8,7,4] [] [] t27756 = true := by
  decide +kernel
def t27755 : CertTree := (.conflictDup 5 7 9 11)
theorem t27755_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,8,2,0,7,4] [] [] t27755 = true := by
  decide +kernel
def t27754 : CertTree := (.conflictDup 4 6 9 11)
theorem t27754_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,0,2,0,7,4] [] [] t27754 = true := by
  decide +kernel
def t27753 : CertTree := (.branch false t52561 [(2,t52562),(4,t52563),(6,t52564),(8,t52565)])
theorem t27753_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,0,2,0,7,4] [] [] t27753 = true := by
  dsimp only [t27753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52561_ok,t52562_ok,t52563_ok,t52564_ok,t52565_ok]
  decide +kernel
def t27752 : CertTree := (.branch false t52556 [(3,t52557),(4,t52558),(6,t52559),(8,t52560)])
theorem t27752_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,0,2,0,7,4] [] [] t27752 = true := by
  dsimp only [t27752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52556_ok,t52557_ok,t52558_ok,t52559_ok,t52560_ok]
  decide +kernel
def t27751 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27751_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,2,0,7,4] [8] [] t27751 = true := by
  decide +kernel
def t27750 : CertTree := (.branch false t52551 [(2,t52552),(3,t52553),(6,t52554),(8,t52555)])
theorem t27750_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,2,0,8,4] [] [] t27750 = true := by
  dsimp only [t27750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52551_ok,t52552_ok,t52553_ok,t52554_ok,t52555_ok]
  decide +kernel
def t27749 : CertTree := (.conflictDup 4 6 7 9)
theorem t27749_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,2,8,0,4] [] [] t27749 = true := by
  decide +kernel
def t27748 : CertTree := (.conflictDup 4 6 6 8)
theorem t27748_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,8,2,0,0,4] [] [] t27748 = true := by
  decide +kernel
def t27747 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t27747_ok : checkTreeNode 12 85 9 [1,5,0,8,7,3,0,2,0,0,4] [] [] t27747 = true := by
  decide +kernel
def t27746 : CertTree := (.dual 8 [(1,p 0x175cb4a0992730839468c41842082102)] [])
theorem t27746_ok : checkTreeNode 12 85 9 [1,5,8,0,7,3,0,2,0,0,4] [] [] t27746 = true := by
  decide +kernel
def t27745 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t27745_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,2,0,0,4] [8] [] t27745 = true := by
  decide +kernel
def t27744 : CertTree := (.branch false t52546 [(2,t52547),(4,t52548),(6,t52549),(8,t52550)])
theorem t27744_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,2,0,8,4] [] [] t27744 = true := by
  dsimp only [t27744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52546_ok,t52547_ok,t52548_ok,t52549_ok,t52550_ok]
  decide +kernel
def t27743 : CertTree := (.dual 42 [(2,p 0x172d4916a4172ce626414834618830c2),(3,p 0x172d4916a41120e61a314824418820c2)] [])
theorem t27743_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,2,8,0,4] [] [] t27743 = true := by
  decide +kernel
def t27742 : CertTree := (.dual 10002 [(294,p 0x175cb4a05a4e25262241482c518828c2),(294,p 0x175cb4a0524e25262239482c418820c2),(883,p 0xbae4a5025271e314824418820c2),(2058,p 0x5294)] [])
theorem t27742_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,8,2,0,0,4] [] [] t27742 = true := by
  decide +kernel
def t27741 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t27741_ok : checkTreeNode 12 85 9 [1,5,0,7,8,3,0,2,0,0,4] [] [] t27741 = true := by
  decide +kernel
def t27740 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t27740_ok : checkTreeNode 12 85 9 [1,5,8,7,0,3,0,2,0,0,4] [] [] t27740 = true := by
  decide +kernel
def t27739 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t27739_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,2,0,0,4] [8] [] t27739 = true := by
  decide +kernel
def t27738 : CertTree := (.conflictDup 1 3 9 11)
theorem t27738_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,2,0,8,4] [] [] t27738 = true := by
  decide +kernel
def t27737 : CertTree := (.dual 5001 [(104,p 0x172d4916a41324e62268c41842082102),(417,p 0x172d4916a41324e61e68c41842082102),(208,p 0x5cb52452904483986922106),(417,p 0x5a941ce71a2108)] [])
theorem t27737_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,2,8,0,4] [] [] t27737 = true := by
  decide +kernel
def t27736 : CertTree := (.conflictDup 0 3 5 8)
theorem t27736_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,8,2,0,0,4] [] [] t27736 = true := by
  decide +kernel
def t27735 : CertTree := (.dual 8 [(1,p 0x175cb4a0992730839468c41842082102)] [])
theorem t27735_ok : checkTreeNode 12 85 9 [1,5,7,0,8,3,0,2,0,0,4] [] [] t27735 = true := by
  decide +kernel
def t27734 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t27734_ok : checkTreeNode 12 85 9 [1,5,7,8,0,3,0,2,0,0,4] [] [] t27734 = true := by
  decide +kernel
def t27733 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t27733_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,2,0,0,4] [8] [] t27733 = true := by
  decide +kernel
def t14004 : CertTree := (.conflictDup 7 9 9 11)
theorem t14004_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,0,2,7,5,4] [] [] t14004 = true := by
  decide +kernel
def t14003 : CertTree := (.conflictDup 6 8 9 11)
theorem t14003_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,7,2,0,5,4] [] [] t14003 = true := by
  decide +kernel
def t14002 : CertTree := (.dual 10005 [(417,p 0xb9694172ce612728839069a3082),(625,p 0x5cb4a089073083946922082),(833,p 0x25290a1082),(208,p 0xa1082)] [])
theorem t14002_ok : checkTreeNode 12 85 8 [1,0,0,6,7,3,0,2,0,5,4] [] [] t14002 = true := by
  decide +kernel
def t14001 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t14001_ok : checkTreeNode 12 85 8 [1,0,7,6,0,3,0,2,0,5,4] [] [] t14001 = true := by
  decide +kernel
def t14000 : CertTree := (.advance 0 2 t27765)
theorem t14000_ok : checkTreeNode 12 85 8 [1,7,0,6,0,3,0,2,0,5,4] [] [] t14000 = true := by
  dsimp only [t14000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27765_ok]
  decide +kernel
def t13999 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t13999_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,0,2,0,5,4] [7] [] t13999 = true := by
  decide +kernel
def t13998 : CertTree := (.conflictDup 7 9 9 11)
theorem t13998_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,0,2,7,5,4] [] [] t13998 = true := by
  decide +kernel
def t13997 : CertTree := (.conflictDup 6 8 9 11)
theorem t13997_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,7,2,0,5,4] [] [] t13997 = true := by
  decide +kernel
def t13996 : CertTree := (.dual 20 [(2,p 0xb96941320e610728d1883122082),(1,p 0xb96941120e610728d10830e1882),(2,p 0xa1082)] [])
theorem t13996_ok : checkTreeNode 12 85 8 [1,0,6,0,7,3,0,2,0,5,4] [] [] t13996 = true := by
  decide +kernel
def t13995 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t13995_ok : checkTreeNode 12 85 8 [1,0,6,7,0,3,0,2,0,5,4] [] [] t13995 = true := by
  decide +kernel
def t13994 : CertTree := (.advance 0 2 t27764)
theorem t13994_ok : checkTreeNode 12 85 8 [1,7,6,0,0,3,0,2,0,5,4] [] [] t13994 = true := by
  dsimp only [t13994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27764_ok]
  decide +kernel
def t13993 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13993_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,0,2,0,5,4] [7] [] t13993 = true := by
  decide +kernel
def t13992 : CertTree := (.branch false t27758 [(2,t27759),(3,t27760),(4,t27761),(6,t27762),(8,t27763)])
theorem t13992_ok : checkTreeNode 12 85 8 [1,6,0,0,0,3,0,2,0,5,4] [] [] t13992 = true := by
  dsimp only [t13992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27758_ok,t27759_ok,t27760_ok,t27761_ok,t27762_ok,t27763_ok]
  decide +kernel
def t13991 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t13991_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,2,7,6,4] [] [] t13991 = true := by
  decide +kernel
def t13990 : CertTree := (.conflictDup 5 7 9 11)
theorem t13990_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,7,2,0,6,4] [] [] t13990 = true := by
  decide +kernel
def t13989 : CertTree := (.conflictDup 4 6 9 11)
theorem t13989_ok : checkTreeNode 12 85 8 [1,0,5,0,7,3,0,2,0,6,4] [] [] t13989 = true := by
  decide +kernel
def t13988 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t13988_ok : checkTreeNode 12 85 8 [1,0,5,7,0,3,0,2,0,6,4] [] [] t13988 = true := by
  decide +kernel
def t13987 : CertTree := (.advance 0 2 t27757)
theorem t13987_ok : checkTreeNode 12 85 8 [1,7,5,0,0,3,0,2,0,6,4] [] [] t13987 = true := by
  dsimp only [t13987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27757_ok]
  decide +kernel
def t13986 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13986_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,2,0,6,4] [7] [] t13986 = true := by
  decide +kernel
def t13985 : CertTree := (.branch false t27751 [(2,t27752),(3,t27753),(4,t27754),(6,t27755),(8,t27756)])
theorem t13985_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,2,0,7,4] [] [] t13985 = true := by
  dsimp only [t13985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27751_ok,t27752_ok,t27753_ok,t27754_ok,t27755_ok,t27756_ok]
  decide +kernel
def t13984 : CertTree := (.dual 9999 [(1250,p 0x2e5a922d482649cc3cd2c418820c2),(208,p 0x2e5a922d482641cc3cd24318818c2),(417,p 0x5ca52469218c6)] [])
theorem t13984_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,2,7,0,4] [] [] t13984 = true := by
  decide +kernel
def t13983 : CertTree := (.dual 9 [(1,p 0x2eb96940949c4a4c44f24418820c2),(1,p 0x2e4a523491c318818c2),(1,p 0xa5282108)] [])
theorem t13983_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,7,2,0,0,4] [] [] t13983 = true := by
  decide +kernel
def t13982 : CertTree := (.branch false t27745 [(2,t27746),(3,t27747),(6,t27748),(8,t27749),(9,t27750)])
theorem t13982_ok : checkTreeNode 12 85 8 [1,5,0,0,7,3,0,2,0,0,4] [] [] t13982 = true := by
  dsimp only [t13982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27745_ok,t27746_ok,t27747_ok,t27748_ok,t27749_ok,t27750_ok]
  decide +kernel
def t13981 : CertTree := (.branch false t27739 [(2,t27740),(4,t27741),(6,t27742),(8,t27743),(9,t27744)])
theorem t13981_ok : checkTreeNode 12 85 8 [1,5,0,7,0,3,0,2,0,0,4] [] [] t13981 = true := by
  dsimp only [t13981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27739_ok,t27740_ok,t27741_ok,t27742_ok,t27743_ok,t27744_ok]
  decide +kernel
def t13980 : CertTree := (.branch false t27733 [(3,t27734),(4,t27735),(6,t27736),(8,t27737),(9,t27738)])
theorem t13980_ok : checkTreeNode 12 85 8 [1,5,7,0,0,3,0,2,0,0,4] [] [] t13980 = true := by
  dsimp only [t13980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27733_ok,t27734_ok,t27735_ok,t27736_ok,t27737_ok,t27738_ok]
  decide +kernel
def t13979 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t13979_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,2,0,0,4] [7] [] t13979 = true := by
  decide +kernel
def t6380 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6380_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,2,6,5,4] [] [] t6380 = true := by
  decide +kernel
def t6379 : CertTree := (.conflictDup 5 7 9 11)
theorem t6379_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,6,2,0,5,4] [] [] t6379 = true := by
  decide +kernel
def t6378 : CertTree := (.conflictDup 4 6 9 11)
theorem t6378_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,0,2,0,5,4] [] [] t6378 = true := by
  decide +kernel
def t6377 : CertTree := (.branch false t13999 [(1,t14000),(2,t14001),(4,t14002),(6,t14003),(8,t14004)])
theorem t6377_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,0,2,0,5,4] [] [] t6377 = true := by
  dsimp only [t6377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13999_ok,t14000_ok,t14001_ok,t14002_ok,t14003_ok,t14004_ok]
  decide +kernel
def t6376 : CertTree := (.branch false t13993 [(1,t13994),(3,t13995),(4,t13996),(6,t13997),(8,t13998)])
theorem t6376_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,0,2,0,5,4] [] [] t6376 = true := by
  dsimp only [t6376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13993_ok,t13994_ok,t13995_ok,t13996_ok,t13997_ok,t13998_ok]
  decide +kernel
def t6375 : CertTree := (.advance 0 2 t13992)
theorem t6375_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,0,2,0,5,4] [] [] t6375 = true := by
  dsimp only [t6375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13992_ok]
  decide +kernel
def t6374 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6374_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,2,0,5,4] [6] [] t6374 = true := by
  decide +kernel
def t6373 : CertTree := (.branch false t13986 [(1,t13987),(3,t13988),(4,t13989),(6,t13990),(8,t13991)])
theorem t6373_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,2,0,6,4] [] [] t6373 = true := by
  dsimp only [t6373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13986_ok,t13987_ok,t13988_ok,t13989_ok,t13990_ok,t13991_ok]
  decide +kernel
def t6372 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t6372_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,2,6,0,4] [] [] t6372 = true := by
  decide +kernel
def t6371 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4511c83122082),(834,p 0x16a50b10840a1082)] [])
theorem t6371_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,6,2,0,0,4] [] [] t6371 = true := by
  decide +kernel
def t6370 : CertTree := (.dual 16 [(2,p 0x2eb96941320e610728d1883122082),(1,p 0xba64a5020e70e1882)] [])
theorem t6370_ok : checkTreeNode 12 85 7 [1,0,5,0,6,3,0,2,0,0,4] [] [] t6370 = true := by
  decide +kernel
def t6369 : CertTree := (.dual 10002 [(556,p 0x2eb96941324e622314818a3122082),(555,p 0x2eb96941320e61e314818a3122082),(556,p 0x175494a0890730d14a4122082)] [])
theorem t6369_ok : checkTreeNode 12 85 7 [1,0,5,6,0,3,0,2,0,0,4] [] [] t6369 = true := by
  decide +kernel
def t6368 : CertTree := (.dual 8 [(1,p 0x2eb96941324e62268c41842082102),(2,p 0x5294)] [])
theorem t6368_ok : checkTreeNode 12 85 7 [1,6,5,0,0,3,0,2,0,0,4] [] [] t6368 = true := by
  decide +kernel
def t6367 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t6367_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,2,0,0,4] [6] [] t6367 = true := by
  decide +kernel
def t6366 : CertTree := (.branch false t13979 [(2,t13980),(3,t13981),(4,t13982),(6,t13983),(8,t13984),(9,t13985)])
theorem t6366_ok : checkTreeNode 12 85 7 [1,5,0,0,0,3,0,2,0,0,4] [] [] t6366 = true := by
  dsimp only [t6366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13979_ok,t13980_ok,t13981_ok,t13982_ok,t13983_ok,t13984_ok,t13985_ok]
  decide +kernel
def t2389 : CertTree := (.branch false t6374 [(1,t6375),(2,t6376),(3,t6377),(4,t6378),(6,t6379),(8,t6380)])
theorem t2389_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,2,0,5,4] [] [] t2389 = true := by
  dsimp only [t2389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6374_ok,t6375_ok,t6376_ok,t6377_ok,t6378_ok,t6379_ok,t6380_ok]
  decide +kernel
def t2388 : CertTree := (.dual 10002 [(833,p 0x5cb5245a904c939889a6922082),(834,p 0x5cb5245a9044839869a48e1882)] [])
theorem t2388_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,2,5,0,4] [] [] t2388 = true := by
  decide +kernel
def t2387 : CertTree := (.dual 10002 [(174,p 0x5d72d2816938b4989a289e3882),(283,p 0x5d72d2816938b49889e6922082),(608,p 0x5d729281293894988964922082),(87,p 0x5c94a459248e1882),(1022,p 0x16a50b10840a1082),(87,p 0x5a9410840a1082)] [])
theorem t2387_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,5,2,0,0,4] [] [] t2387 = true := by
  decide +kernel
def t2386 : CertTree := (.dual 9998 [(714,p 0x5d72d282e51cc24e52269a3082),(1429,p 0x5c94a438a1082),(714,p 0x5294)] [])
theorem t2386_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,0,2,0,0,4] [] [] t2386 = true := by
  decide +kernel
def t2385 : CertTree := (.dual 10004 [(385,p 0x5d72d282e59cc44829069a3082),(769,p 0x5d72d282641cc3c62905922082),(769,p 0x294a0a1082)] [])
theorem t2385_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,0,2,0,0,4] [] [] t2385 = true := by
  decide +kernel
def t2384 : CertTree := (.branch false t6367 [(1,t6368),(3,t6369),(4,t6370),(6,t6371),(8,t6372),(9,t6373)])
theorem t2384_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,0,2,0,0,4] [] [] t2384 = true := by
  dsimp only [t2384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6367_ok,t6368_ok,t6369_ok,t6370_ok,t6371_ok,t6372_ok,t6373_ok]
  decide +kernel
def t2383 : CertTree := (.advance 0 2 t6366)
theorem t2383_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,0,2,0,0,4] [] [] t2383 = true := by
  dsimp only [t2383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6366_ok]
  decide +kernel
def t2382 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e6962882),(1,p 0xbae5a504c839879a5922082),(2,p 0xbae5a5044839879a4922082),(3,p 0x2e5a5244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t2382_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,2,0,0,4] [5] [] t2382 = true := by
  decide +kernel
def t719 : CertTree := (.dual 48 [(2,p 0x2e5ad45cb4a0ba689e6962882),(1,p 0x2e5ad45cb4a09a279a5922082),(2,p 0x2e5ad45cb4a08a279a4922082),(3,p 0xb96b50b4a489e69638e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t719_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,2,0,3,0] [4] [] t719 = true := by
  decide +kernel
def t718 : CertTree := (.branch false t2382 [(1,t2383),(2,t2384),(3,t2385),(4,t2386),(6,t2387),(8,t2388),(9,t2389)])
theorem t718_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,2,0,0,4] [] [] t718 = true := by
  dsimp only [t718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2382_ok,t2383_ok,t2384_ok,t2385_ok,t2386_ok,t2387_ok,t2388_ok,t2389_ok]
  decide +kernel
end Pure12L85
