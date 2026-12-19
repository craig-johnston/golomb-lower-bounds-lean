import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208664 : CertTree := (.conflictDup 4 6 7 9)
theorem t208664_ok : checkTreeNode 12 85 16 [1,8,5,0,11,6,10,2,15,4,3] [] [] t208664 = true := by
  decide +kernel
def t208663 : CertTree := (.conflictDup 0 4 4 8)
theorem t208663_ok : checkTreeNode 12 85 16 [1,8,5,15,11,6,10,2,0,4,3] [] [] t208663 = true := by
  decide +kernel
def t208662 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208662_ok : checkTreeNode 12 85 16 [1,8,5,0,11,6,10,2,0,4,3] [15] [] t208662 = true := by
  decide +kernel
def t208661 : CertTree := (.conflictDup 5 7 7 10)
theorem t208661_ok : checkTreeNode 12 85 16 [1,8,5,0,6,11,10,2,15,4,3] [] [] t208661 = true := by
  decide +kernel
def t208660 : CertTree := (.conflictDup 3 5 5 7)
theorem t208660_ok : checkTreeNode 12 85 16 [1,8,5,15,6,11,10,2,0,4,3] [] [] t208660 = true := by
  decide +kernel
def t208659 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208659_ok : checkTreeNode 12 85 16 [1,8,5,0,6,11,10,2,0,4,3] [15] [] t208659 = true := by
  decide +kernel
def t202972 : CertTree := (.branch false t208662 [(3,t208663),(8,t208664)])
theorem t202972_ok : checkTreeNode 12 85 15 [1,8,5,0,11,6,10,2,0,4,3] [] [] t202972 = true := by
  dsimp only [t202972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208662_ok,t208663_ok,t208664_ok]
  decide +kernel
def t202971 : CertTree := (.branch false t208659 [(3,t208660),(8,t208661)])
theorem t202971_ok : checkTreeNode 12 85 15 [1,8,5,0,6,11,10,2,0,4,3] [] [] t202971 = true := by
  dsimp only [t202971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208659_ok,t208660_ok,t208661_ok]
  decide +kernel
def t189933 : CertTree := (.advance 0 3 t202972)
theorem t189933_ok : checkTreeNode 12 85 14 [1,8,5,0,11,6,10,2,0,4,3] [] [] t189933 = true := by
  dsimp only [t189933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202972_ok]
  decide +kernel
def t189932 : CertTree := (.advance 0 3 t202971)
theorem t189932_ok : checkTreeNode 12 85 14 [1,8,5,0,6,11,10,2,0,4,3] [] [] t189932 = true := by
  dsimp only [t189932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202971_ok]
  decide +kernel
def t163865 : CertTree := (.conflictDup 0 3 8 11)
theorem t163865_ok : checkTreeNode 12 85 13 [1,8,10,5,11,6,0,2,12,4,3] [] [] t163865 = true := by
  decide +kernel
def t163864 : CertTree := (.conflictDup 1 3 5 7)
theorem t163864_ok : checkTreeNode 12 85 13 [1,8,10,5,11,6,12,2,0,4,3] [] [] t163864 = true := by
  decide +kernel
def t163863 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163863_ok : checkTreeNode 12 85 13 [1,8,10,5,11,6,0,2,0,4,3] [12] [] t163863 = true := by
  decide +kernel
def t163862 : CertTree := (.conflictDup 3 6 8 11)
theorem t163862_ok : checkTreeNode 12 85 13 [1,9,0,5,6,8,0,2,12,4,3] [] [] t163862 = true := by
  decide +kernel
def t163861 : CertTree := (.conflictDup 4 6 6 8)
theorem t163861_ok : checkTreeNode 12 85 13 [1,9,0,5,6,8,12,2,0,4,3] [] [] t163861 = true := by
  decide +kernel
def t163860 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t163860_ok : checkTreeNode 12 85 13 [1,9,12,5,6,8,0,2,0,4,3] [] [] t163860 = true := by
  decide +kernel
def t163859 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163859_ok : checkTreeNode 12 85 13 [1,9,0,5,6,8,0,2,0,4,3] [12] [] t163859 = true := by
  decide +kernel
def t163858 : CertTree := (.conflictDup 4 6 8 10)
theorem t163858_ok : checkTreeNode 12 85 13 [1,8,0,5,6,10,0,2,12,4,3] [] [] t163858 = true := by
  decide +kernel
def t163857 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t163857_ok : checkTreeNode 12 85 13 [1,8,0,5,6,10,12,2,0,4,3] [] [] t163857 = true := by
  decide +kernel
def t163856 : CertTree := (.conflictDup 0 3 3 6)
theorem t163856_ok : checkTreeNode 12 85 13 [1,8,12,5,6,10,0,2,0,4,3] [] [] t163856 = true := by
  decide +kernel
def t163855 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163855_ok : checkTreeNode 12 85 13 [1,8,0,5,6,10,0,2,0,4,3] [12] [] t163855 = true := by
  decide +kernel
def t163854 : CertTree := (.advance 1 3 t189933)
theorem t163854_ok : checkTreeNode 12 85 13 [1,8,5,0,11,6,10,2,0,4,3] [] [] t163854 = true := by
  dsimp only [t163854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189933_ok]
  decide +kernel
def t163853 : CertTree := (.conflictDup 3 5 7 11)
theorem t163853_ok : checkTreeNode 12 85 13 [1,8,5,10,11,6,0,2,12,4,3] [] [] t163853 = true := by
  decide +kernel
def t163852 : CertTree := (.conflictDup 0 3 6 8)
theorem t163852_ok : checkTreeNode 12 85 13 [1,8,5,10,11,6,12,2,0,4,3] [] [] t163852 = true := by
  decide +kernel
def t163851 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163851_ok : checkTreeNode 12 85 13 [1,8,5,10,11,6,0,2,0,4,3] [12] [] t163851 = true := by
  decide +kernel
def t163850 : CertTree := (.advance 1 3 t189932)
theorem t163850_ok : checkTreeNode 12 85 13 [1,8,5,0,6,11,10,2,0,4,3] [] [] t163850 = true := by
  dsimp only [t163850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189932_ok]
  decide +kernel
def t126370 : CertTree := (.conflictDup 3 5 7 9)
theorem t126370_ok : checkTreeNode 12 85 12 [1,9,0,5,8,6,0,2,11,4,3] [] [] t126370 = true := by
  decide +kernel
def t126369 : CertTree := (.conflictDup 3 5 6 8)
theorem t126369_ok : checkTreeNode 12 85 12 [1,9,0,5,8,6,11,2,0,4,3] [] [] t126369 = true := by
  decide +kernel
def t126368 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126368_ok : checkTreeNode 12 85 12 [1,9,11,5,8,6,0,2,0,4,3] [] [] t126368 = true := by
  decide +kernel
def t126367 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126367_ok : checkTreeNode 12 85 12 [1,9,0,5,8,6,0,2,0,4,3] [11] [] t126367 = true := by
  decide +kernel
def t126366 : CertTree := (.conflictDup 0 3 8 11)
theorem t126366_ok : checkTreeNode 12 85 12 [1,9,8,5,0,6,0,2,11,4,3] [] [] t126366 = true := by
  decide +kernel
def t126365 : CertTree := (.conflictDup 2 4 6 8)
theorem t126365_ok : checkTreeNode 12 85 12 [1,9,8,5,0,6,11,2,0,4,3] [] [] t126365 = true := by
  decide +kernel
def t126364 : CertTree := (.conflictDup 1 3 4 6)
theorem t126364_ok : checkTreeNode 12 85 12 [1,9,8,5,11,6,0,2,0,4,3] [] [] t126364 = true := by
  decide +kernel
def t126363 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126363_ok : checkTreeNode 12 85 12 [1,9,8,5,0,6,0,2,0,4,3] [11] [] t126363 = true := by
  decide +kernel
def t126362 : CertTree := (.conflictDup 5 8 8 11)
theorem t126362_ok : checkTreeNode 12 85 12 [1,8,0,5,0,6,10,2,11,4,3] [] [] t126362 = true := by
  decide +kernel
def t126361 : CertTree := (.conflictDup 3 5 5 7)
theorem t126361_ok : checkTreeNode 12 85 12 [1,8,0,5,11,6,10,2,0,4,3] [] [] t126361 = true := by
  decide +kernel
def t126360 : CertTree := (.conflictDup 2 4 5 7)
theorem t126360_ok : checkTreeNode 12 85 12 [1,8,11,5,0,6,10,2,0,4,3] [] [] t126360 = true := by
  decide +kernel
def t126359 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126359_ok : checkTreeNode 12 85 12 [1,8,0,5,0,6,10,2,0,4,3] [11] [] t126359 = true := by
  decide +kernel
def t126358 : CertTree := (.conflictDup 3 5 8 10)
theorem t126358_ok : checkTreeNode 12 85 12 [1,8,0,5,10,6,0,2,11,4,3] [] [] t126358 = true := by
  decide +kernel
def t126357 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t126357_ok : checkTreeNode 12 85 12 [1,8,0,5,10,6,11,2,0,4,3] [] [] t126357 = true := by
  decide +kernel
def t126356 : CertTree := (.conflictDup 2 4 4 6)
theorem t126356_ok : checkTreeNode 12 85 12 [1,8,11,5,10,6,0,2,0,4,3] [] [] t126356 = true := by
  decide +kernel
def t126355 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126355_ok : checkTreeNode 12 85 12 [1,8,0,5,10,6,0,2,0,4,3] [11] [] t126355 = true := by
  decide +kernel
def t126354 : CertTree := (.conflictDup 1 3 8 11)
theorem t126354_ok : checkTreeNode 12 85 12 [1,8,10,5,0,6,0,2,11,4,3] [] [] t126354 = true := by
  decide +kernel
def t126353 : CertTree := (.conflictDup 0 3 5 8)
theorem t126353_ok : checkTreeNode 12 85 12 [1,8,10,5,0,6,11,2,0,4,3] [] [] t126353 = true := by
  decide +kernel
def t126352 : CertTree := (.branch false t163863 [(6,t163864),(8,t163865)])
theorem t126352_ok : checkTreeNode 12 85 12 [1,8,10,5,11,6,0,2,0,4,3] [] [] t126352 = true := by
  dsimp only [t126352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163863_ok,t163864_ok,t163865_ok]
  decide +kernel
def t126351 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126351_ok : checkTreeNode 12 85 12 [1,8,10,5,0,6,0,2,0,4,3] [11] [] t126351 = true := by
  decide +kernel
def t126350 : CertTree := (.branch false t163859 [(2,t163860),(6,t163861),(8,t163862)])
theorem t126350_ok : checkTreeNode 12 85 12 [1,9,0,5,6,8,0,2,0,4,3] [] [] t126350 = true := by
  dsimp only [t126350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163859_ok,t163860_ok,t163861_ok,t163862_ok]
  decide +kernel
def t126349 : CertTree := (.branch false t163855 [(2,t163856),(6,t163857),(8,t163858)])
theorem t126349_ok : checkTreeNode 12 85 12 [1,8,0,5,6,10,0,2,0,4,3] [] [] t126349 = true := by
  dsimp only [t126349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163855_ok,t163856_ok,t163857_ok,t163858_ok]
  decide +kernel
def t126348 : CertTree := (.conflictDup 0 3 8 10)
theorem t126348_ok : checkTreeNode 12 85 12 [1,9,5,8,0,6,0,2,11,4,3] [] [] t126348 = true := by
  decide +kernel
def t126347 : CertTree := (.conflictDup 2 4 6 8)
theorem t126347_ok : checkTreeNode 12 85 12 [1,9,5,8,0,6,11,2,0,4,3] [] [] t126347 = true := by
  decide +kernel
def t126346 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126346_ok : checkTreeNode 12 85 12 [1,9,5,8,11,6,0,2,0,4,3] [] [] t126346 = true := by
  decide +kernel
def t126345 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126345_ok : checkTreeNode 12 85 12 [1,9,5,8,0,6,0,2,0,4,3] [11] [] t126345 = true := by
  decide +kernel
def t126344 : CertTree := (.conflictDup 5 8 8 11)
theorem t126344_ok : checkTreeNode 12 85 12 [1,8,5,0,0,6,10,2,11,4,3] [] [] t126344 = true := by
  decide +kernel
def t126343 : CertTree := (.advance 6 8 t163854)
theorem t126343_ok : checkTreeNode 12 85 12 [1,8,5,0,11,6,10,2,0,4,3] [] [] t126343 = true := by
  dsimp only [t126343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163854_ok]
  decide +kernel
def t126342 : CertTree := (.conflictDup 2 4 5 7)
theorem t126342_ok : checkTreeNode 12 85 12 [1,8,5,11,0,6,10,2,0,4,3] [] [] t126342 = true := by
  decide +kernel
def t126341 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t126341_ok : checkTreeNode 12 85 12 [1,8,5,0,0,6,10,2,0,4,3] [11] [] t126341 = true := by
  decide +kernel
def t126340 : CertTree := (.conflictDup 1 3 7 9)
theorem t126340_ok : checkTreeNode 12 85 12 [1,8,5,0,10,6,0,2,11,4,3] [] [] t126340 = true := by
  decide +kernel
def t126339 : CertTree := (.conflictDup 1 3 6 8)
theorem t126339_ok : checkTreeNode 12 85 12 [1,8,5,0,10,6,11,2,0,4,3] [] [] t126339 = true := by
  decide +kernel
def t126338 : CertTree := (.conflictDup 2 4 4 6)
theorem t126338_ok : checkTreeNode 12 85 12 [1,8,5,11,10,6,0,2,0,4,3] [] [] t126338 = true := by
  decide +kernel
def t126337 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126337_ok : checkTreeNode 12 85 12 [1,8,5,0,10,6,0,2,0,4,3] [11] [] t126337 = true := by
  decide +kernel
def t126336 : CertTree := (.conflictDup 2 4 8 10)
theorem t126336_ok : checkTreeNode 12 85 12 [1,8,5,10,0,6,0,2,11,4,3] [] [] t126336 = true := by
  decide +kernel
def t126335 : CertTree := (.conflictDup 1 3 6 8)
theorem t126335_ok : checkTreeNode 12 85 12 [1,8,5,10,0,6,11,2,0,4,3] [] [] t126335 = true := by
  decide +kernel
def t126334 : CertTree := (.branch false t163851 [(6,t163852),(8,t163853)])
theorem t126334_ok : checkTreeNode 12 85 12 [1,8,5,10,11,6,0,2,0,4,3] [] [] t126334 = true := by
  dsimp only [t126334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163851_ok,t163852_ok,t163853_ok]
  decide +kernel
def t126333 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126333_ok : checkTreeNode 12 85 12 [1,8,5,10,0,6,0,2,0,4,3] [11] [] t126333 = true := by
  decide +kernel
def t126332 : CertTree := (.conflictDup 4 6 8 10)
theorem t126332_ok : checkTreeNode 12 85 12 [1,0,5,0,6,9,8,2,11,4,3] [] [] t126332 = true := by
  decide +kernel
def t126331 : CertTree := (.conflictDup 3 5 5 7)
theorem t126331_ok : checkTreeNode 12 85 12 [1,0,5,11,6,9,8,2,0,4,3] [] [] t126331 = true := by
  decide +kernel
def t126330 : CertTree := (.conflictDup 0 3 5 7)
theorem t126330_ok : checkTreeNode 12 85 12 [1,11,5,0,6,9,8,2,0,4,3] [] [] t126330 = true := by
  decide +kernel
def t126329 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t126329_ok : checkTreeNode 12 85 12 [1,0,5,0,6,9,8,2,0,4,3] [11] [] t126329 = true := by
  decide +kernel
def t126328 : CertTree := (.conflictDup 1 3 7 9)
theorem t126328_ok : checkTreeNode 12 85 12 [1,8,5,0,6,0,10,2,11,4,3] [] [] t126328 = true := by
  decide +kernel
def t126327 : CertTree := (.advance 6 8 t163850)
theorem t126327_ok : checkTreeNode 12 85 12 [1,8,5,0,6,11,10,2,0,4,3] [] [] t126327 = true := by
  dsimp only [t126327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163850_ok]
  decide +kernel
def t126326 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t126326_ok : checkTreeNode 12 85 12 [1,8,5,11,6,0,10,2,0,4,3] [] [] t126326 = true := by
  decide +kernel
def t126325 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t126325_ok : checkTreeNode 12 85 12 [1,8,5,0,6,0,10,2,0,4,3] [11] [] t126325 = true := by
  decide +kernel
def t126324 : CertTree := (.conflictDup 1 3 7 9)
theorem t126324_ok : checkTreeNode 12 85 12 [1,8,5,0,6,10,0,2,11,4,3] [] [] t126324 = true := by
  decide +kernel
def t126323 : CertTree := (.conflictDup 1 3 6 8)
theorem t126323_ok : checkTreeNode 12 85 12 [1,8,5,0,6,10,11,2,0,4,3] [] [] t126323 = true := by
  decide +kernel
def t126322 : CertTree := (.conflictDup 2 4 4 6)
theorem t126322_ok : checkTreeNode 12 85 12 [1,8,5,11,6,10,0,2,0,4,3] [] [] t126322 = true := by
  decide +kernel
def t126321 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126321_ok : checkTreeNode 12 85 12 [1,8,5,0,6,10,0,2,0,4,3] [11] [] t126321 = true := by
  decide +kernel
def t89259 : CertTree := (.branch false t126367 [(2,t126368),(6,t126369),(8,t126370)])
theorem t89259_ok : checkTreeNode 12 85 11 [1,9,0,5,8,6,0,2,0,4,3] [] [] t89259 = true := by
  dsimp only [t89259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126367_ok,t126368_ok,t126369_ok,t126370_ok]
  decide +kernel
def t89258 : CertTree := (.branch false t126363 [(4,t126364),(6,t126365),(8,t126366)])
theorem t89258_ok : checkTreeNode 12 85 11 [1,9,8,5,0,6,0,2,0,4,3] [] [] t89258 = true := by
  dsimp only [t89258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126363_ok,t126364_ok,t126365_ok,t126366_ok]
  decide +kernel
def t89257 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89257_ok : checkTreeNode 12 85 11 [1,8,0,5,0,6,0,2,10,4,3] [] [] t89257 = true := by
  decide +kernel
def t89256 : CertTree := (.branch false t126359 [(2,t126360),(4,t126361),(8,t126362)])
theorem t89256_ok : checkTreeNode 12 85 11 [1,8,0,5,0,6,10,2,0,4,3] [] [] t89256 = true := by
  dsimp only [t89256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126359_ok,t126360_ok,t126361_ok,t126362_ok]
  decide +kernel
def t89255 : CertTree := (.branch false t126355 [(2,t126356),(6,t126357),(8,t126358)])
theorem t89255_ok : checkTreeNode 12 85 11 [1,8,0,5,10,6,0,2,0,4,3] [] [] t89255 = true := by
  dsimp only [t89255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126355_ok,t126356_ok,t126357_ok,t126358_ok]
  decide +kernel
def t89254 : CertTree := (.branch false t126351 [(4,t126352),(6,t126353),(8,t126354)])
theorem t89254_ok : checkTreeNode 12 85 11 [1,8,10,5,0,6,0,2,0,4,3] [] [] t89254 = true := by
  dsimp only [t89254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126351_ok,t126352_ok,t126353_ok,t126354_ok]
  decide +kernel
def t89253 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89253_ok : checkTreeNode 12 85 11 [1,8,0,5,0,6,0,2,0,4,3] [10] [] t89253 = true := by
  decide +kernel
def t89252 : CertTree := (.advance 3 5 t126350)
theorem t89252_ok : checkTreeNode 12 85 11 [1,9,0,5,6,8,0,2,0,4,3] [] [] t89252 = true := by
  dsimp only [t89252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126350_ok]
  decide +kernel
def t89251 : CertTree := (.dual 10002 [(1429,p 0x13446314318824418820c2),(1428,p 0x1134631418c6)] [])
theorem t89251_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,0,2,10,4,3] [] [] t89251 = true := by
  decide +kernel
def t89250 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t89250_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,10,2,0,4,3] [] [] t89250 = true := by
  decide +kernel
def t89249 : CertTree := (.advance 3 5 t126349)
theorem t89249_ok : checkTreeNode 12 85 11 [1,8,0,5,6,10,0,2,0,4,3] [] [] t89249 = true := by
  dsimp only [t89249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126349_ok]
  decide +kernel
def t89248 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t89248_ok : checkTreeNode 12 85 11 [1,8,10,5,6,0,0,2,0,4,3] [] [] t89248 = true := by
  decide +kernel
def t89247 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t89247_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,0,2,0,4,3] [10] [] t89247 = true := by
  decide +kernel
def t89246 : CertTree := (.conflictDup 5 8 8 11)
theorem t89246_ok : checkTreeNode 12 85 11 [1,0,5,0,8,6,9,2,10,4,3] [] [] t89246 = true := by
  decide +kernel
def t89245 : CertTree := (.conflictDup 2 4 5 7)
theorem t89245_ok : checkTreeNode 12 85 11 [1,0,5,10,8,6,9,2,0,4,3] [] [] t89245 = true := by
  decide +kernel
def t89244 : CertTree := (.conflictDup 0 2 6 8)
theorem t89244_ok : checkTreeNode 12 85 11 [1,10,5,0,8,6,9,2,0,4,3] [] [] t89244 = true := by
  decide +kernel
def t89243 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t89243_ok : checkTreeNode 12 85 11 [1,0,5,0,8,6,9,2,0,4,3] [10] [] t89243 = true := by
  decide +kernel
def t89242 : CertTree := (.conflictDup 5 8 8 11)
theorem t89242_ok : checkTreeNode 12 85 11 [1,0,5,8,0,6,9,2,10,4,3] [] [] t89242 = true := by
  decide +kernel
def t89241 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t89241_ok : checkTreeNode 12 85 11 [1,0,5,8,10,6,9,2,0,4,3] [] [] t89241 = true := by
  decide +kernel
def t89240 : CertTree := (.conflictDup 0 2 6 8)
theorem t89240_ok : checkTreeNode 12 85 11 [1,10,5,8,0,6,9,2,0,4,3] [] [] t89240 = true := by
  decide +kernel
def t89239 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t89239_ok : checkTreeNode 12 85 11 [1,0,5,8,0,6,9,2,0,4,3] [10] [] t89239 = true := by
  decide +kernel
def t89238 : CertTree := (.branch false t126345 [(4,t126346),(6,t126347),(8,t126348)])
theorem t89238_ok : checkTreeNode 12 85 11 [1,9,5,8,0,6,0,2,0,4,3] [] [] t89238 = true := by
  dsimp only [t89238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126345_ok,t126346_ok,t126347_ok,t126348_ok]
  decide +kernel
def t89237 : CertTree := (.conflictDup 0 3 8 10)
theorem t89237_ok : checkTreeNode 12 85 11 [1,8,5,0,0,6,0,2,10,4,3] [] [] t89237 = true := by
  decide +kernel
def t89236 : CertTree := (.branch false t126341 [(3,t126342),(4,t126343),(8,t126344)])
theorem t89236_ok : checkTreeNode 12 85 11 [1,8,5,0,0,6,10,2,0,4,3] [] [] t89236 = true := by
  dsimp only [t89236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126341_ok,t126342_ok,t126343_ok,t126344_ok]
  decide +kernel
def t89235 : CertTree := (.branch false t126337 [(3,t126338),(6,t126339),(8,t126340)])
theorem t89235_ok : checkTreeNode 12 85 11 [1,8,5,0,10,6,0,2,0,4,3] [] [] t89235 = true := by
  dsimp only [t89235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126337_ok,t126338_ok,t126339_ok,t126340_ok]
  decide +kernel
def t89234 : CertTree := (.branch false t126333 [(4,t126334),(6,t126335),(8,t126336)])
theorem t89234_ok : checkTreeNode 12 85 11 [1,8,5,10,0,6,0,2,0,4,3] [] [] t89234 = true := by
  dsimp only [t89234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126333_ok,t126334_ok,t126335_ok,t126336_ok]
  decide +kernel
def t89233 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t89233_ok : checkTreeNode 12 85 11 [1,8,5,0,0,6,0,2,0,4,3] [10] [] t89233 = true := by
  decide +kernel
def t89232 : CertTree := (.branch false t126329 [(1,t126330),(3,t126331),(8,t126332)])
theorem t89232_ok : checkTreeNode 12 85 11 [1,0,5,0,6,9,8,2,0,4,3] [] [] t89232 = true := by
  dsimp only [t89232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126329_ok,t126330_ok,t126331_ok,t126332_ok]
  decide +kernel
def t89231 : CertTree := (.conflictDup 5 7 8 11)
theorem t89231_ok : checkTreeNode 12 85 11 [1,0,5,0,6,8,9,2,10,4,3] [] [] t89231 = true := by
  decide +kernel
def t89230 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t89230_ok : checkTreeNode 12 85 11 [1,0,5,10,6,8,9,2,0,4,3] [] [] t89230 = true := by
  decide +kernel
def t89229 : CertTree := (.conflictDup 0 2 6 8)
theorem t89229_ok : checkTreeNode 12 85 11 [1,10,5,0,6,8,9,2,0,4,3] [] [] t89229 = true := by
  decide +kernel
def t89228 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t89228_ok : checkTreeNode 12 85 11 [1,0,5,0,6,8,9,2,0,4,3] [10] [] t89228 = true := by
  decide +kernel
def t89227 : CertTree := (.conflictDup 0 3 8 10)
theorem t89227_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,0,2,10,4,3] [] [] t89227 = true := by
  decide +kernel
def t89226 : CertTree := (.branch false t126325 [(3,t126326),(5,t126327),(8,t126328)])
theorem t89226_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,10,2,0,4,3] [] [] t89226 = true := by
  dsimp only [t89226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126325_ok,t126326_ok,t126327_ok,t126328_ok]
  decide +kernel
def t89225 : CertTree := (.branch false t126321 [(3,t126322),(6,t126323),(8,t126324)])
theorem t89225_ok : checkTreeNode 12 85 11 [1,8,5,0,6,10,0,2,0,4,3] [] [] t89225 = true := by
  dsimp only [t89225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126321_ok,t126322_ok,t126323_ok,t126324_ok]
  decide +kernel
def t89224 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t89224_ok : checkTreeNode 12 85 11 [1,8,5,10,6,0,0,2,0,4,3] [] [] t89224 = true := by
  decide +kernel
def t89223 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t89223_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,0,2,0,4,3] [10] [] t89223 = true := by
  decide +kernel
def t53186 : CertTree := (.conflictDup 3 5 8 10)
theorem t53186_ok : checkTreeNode 12 85 10 [1,0,0,5,8,6,0,2,9,4,3] [] [] t53186 = true := by
  decide +kernel
def t53185 : CertTree := (.dual 10000 [(227,p 0x2e5a502d2716930a49469a3082),(682,p 0x5cb4a06922082),(455,p 0x5cb4a048e1882)] [])
theorem t53185_ok : checkTreeNode 12 85 10 [1,0,0,5,8,6,9,2,0,4,3] [] [] t53185 = true := by
  decide +kernel
def t53184 : CertTree := (.conflictDup 2 4 4 6)
theorem t53184_ok : checkTreeNode 12 85 10 [1,0,9,5,8,6,0,2,0,4,3] [] [] t53184 = true := by
  decide +kernel
def t53183 : CertTree := (.advance 0 2 t89259)
theorem t53183_ok : checkTreeNode 12 85 10 [1,9,0,5,8,6,0,2,0,4,3] [] [] t53183 = true := by
  dsimp only [t53183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89259_ok]
  decide +kernel
def t53182 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t53182_ok : checkTreeNode 12 85 10 [1,0,0,5,8,6,0,2,0,4,3] [9] [] t53182 = true := by
  decide +kernel
def t53181 : CertTree := (.conflictDup 2 4 8 10)
theorem t53181_ok : checkTreeNode 12 85 10 [1,0,8,5,0,6,0,2,9,4,3] [] [] t53181 = true := by
  decide +kernel
def t53180 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d2622414818a3162882),(1667,p 0xa1082)] [])
theorem t53180_ok : checkTreeNode 12 85 10 [1,0,8,5,0,6,9,2,0,4,3] [] [] t53180 = true := by
  decide +kernel
def t53179 : CertTree := (.dual 6 [(1,p 0x172d282241cc1ce5122082)] [])
theorem t53179_ok : checkTreeNode 12 85 10 [1,0,8,5,9,6,0,2,0,4,3] [] [] t53179 = true := by
  decide +kernel
def t53178 : CertTree := (.advance 0 2 t89258)
theorem t53178_ok : checkTreeNode 12 85 10 [1,9,8,5,0,6,0,2,0,4,3] [] [] t53178 = true := by
  dsimp only [t53178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89258_ok]
  decide +kernel
def t53177 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53177_ok : checkTreeNode 12 85 10 [1,0,8,5,0,6,0,2,0,4,3] [9] [] t53177 = true := by
  decide +kernel
def t53176 : CertTree := (.branch false t89253 [(2,t89254),(4,t89255),(6,t89256),(8,t89257)])
theorem t53176_ok : checkTreeNode 12 85 10 [1,8,0,5,0,6,0,2,0,4,3] [] [] t53176 = true := by
  dsimp only [t53176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89253_ok,t89254_ok,t89255_ok,t89256_ok,t89257_ok]
  decide +kernel
def t53175 : CertTree := (.conflictDup 3 5 7 9)
theorem t53175_ok : checkTreeNode 12 85 10 [1,0,0,5,6,8,0,2,9,4,3] [] [] t53175 = true := by
  decide +kernel
def t53174 : CertTree := (.conflictDup 3 5 6 8)
theorem t53174_ok : checkTreeNode 12 85 10 [1,0,0,5,6,8,9,2,0,4,3] [] [] t53174 = true := by
  decide +kernel
def t53173 : CertTree := (.conflictDup 2 4 4 6)
theorem t53173_ok : checkTreeNode 12 85 10 [1,0,9,5,6,8,0,2,0,4,3] [] [] t53173 = true := by
  decide +kernel
def t53172 : CertTree := (.advance 0 2 t89252)
theorem t53172_ok : checkTreeNode 12 85 10 [1,9,0,5,6,8,0,2,0,4,3] [] [] t53172 = true := by
  dsimp only [t53172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89252_ok]
  decide +kernel
def t53171 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t53171_ok : checkTreeNode 12 85 10 [1,0,0,5,6,8,0,2,0,4,3] [9] [] t53171 = true := by
  decide +kernel
def t53170 : CertTree := (.branch false t89247 [(2,t89248),(5,t89249),(6,t89250),(8,t89251)])
theorem t53170_ok : checkTreeNode 12 85 10 [1,8,0,5,6,0,0,2,0,4,3] [] [] t53170 = true := by
  dsimp only [t53170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89247_ok,t89248_ok,t89249_ok,t89250_ok,t89251_ok]
  decide +kernel
def t53169 : CertTree := (.conflictDup 2 4 7 9)
theorem t53169_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,0,2,9,4,3] [] [] t53169 = true := by
  decide +kernel
def t53168 : CertTree := (.conflictDup 2 4 6 8)
theorem t53168_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,9,2,0,4,3] [] [] t53168 = true := by
  decide +kernel
def t53167 : CertTree := (.dual 6 [(1,p 0x172d282241cc1ce5122082)] [])
theorem t53167_ok : checkTreeNode 12 85 10 [1,0,6,5,9,8,0,2,0,4,3] [] [] t53167 = true := by
  decide +kernel
def t53166 : CertTree := (.dual 8 [(1,p 0x172d282241cc3462902946),(1,p 0x992941120e61a2948)] [])
theorem t53166_ok : checkTreeNode 12 85 10 [1,9,6,5,0,8,0,2,0,4,3] [] [] t53166 = true := by
  decide +kernel
def t53165 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53165_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,0,2,0,4,3] [9] [] t53165 = true := by
  decide +kernel
def t53164 : CertTree := (.conflictDup 5 8 8 11)
theorem t53164_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,8,2,9,4,3] [] [] t53164 = true := by
  decide +kernel
def t53163 : CertTree := (.dual 10000 [(417,p 0x5cb4a05a4e2d2614929120831a3082),(416,p 0x2e5a502d2712930d1883122082),(1667,p 0xa1082)] [])
theorem t53163_ok : checkTreeNode 12 85 10 [1,0,5,0,9,6,8,2,0,4,3] [] [] t53163 = true := by
  decide +kernel
def t53162 : CertTree := (.conflictDup 2 4 5 7)
theorem t53162_ok : checkTreeNode 12 85 10 [1,0,5,9,0,6,8,2,0,4,3] [] [] t53162 = true := by
  decide +kernel
def t53161 : CertTree := (.conflictDup 0 2 6 8)
theorem t53161_ok : checkTreeNode 12 85 10 [1,9,5,0,0,6,8,2,0,4,3] [] [] t53161 = true := by
  decide +kernel
def t53160 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t53160_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,8,2,0,4,3] [9] [] t53160 = true := by
  decide +kernel
def t53159 : CertTree := (.dual 10001 [(263,p 0x1724e610728f1883162882),(790,p 0x1320e60e728d1483122082),(789,p 0x2239cc14840e1882)] [])
theorem t53159_ok : checkTreeNode 12 85 10 [1,0,5,0,8,6,0,2,9,4,3] [] [] t53159 = true := by
  decide +kernel
def t53158 : CertTree := (.branch false t89243 [(1,t89244),(3,t89245),(8,t89246)])
theorem t53158_ok : checkTreeNode 12 85 10 [1,0,5,0,8,6,9,2,0,4,3] [] [] t53158 = true := by
  dsimp only [t53158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89243_ok,t89244_ok,t89245_ok,t89246_ok]
  decide +kernel
def t53157 : CertTree := (.conflictDup 2 4 4 6)
theorem t53157_ok : checkTreeNode 12 85 10 [1,0,5,9,8,6,0,2,0,4,3] [] [] t53157 = true := by
  decide +kernel
def t53156 : CertTree := (.conflictDup 1 3 4 6)
theorem t53156_ok : checkTreeNode 12 85 10 [1,9,5,0,8,6,0,2,0,4,3] [] [] t53156 = true := by
  decide +kernel
def t53155 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53155_ok : checkTreeNode 12 85 10 [1,0,5,0,8,6,0,2,0,4,3] [9] [] t53155 = true := by
  decide +kernel
def t53154 : CertTree := (.conflictDup 2 4 8 10)
theorem t53154_ok : checkTreeNode 12 85 10 [1,0,5,8,0,6,0,2,9,4,3] [] [] t53154 = true := by
  decide +kernel
def t53153 : CertTree := (.branch false t89239 [(1,t89240),(4,t89241),(8,t89242)])
theorem t53153_ok : checkTreeNode 12 85 10 [1,0,5,8,0,6,9,2,0,4,3] [] [] t53153 = true := by
  dsimp only [t53153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89239_ok,t89240_ok,t89241_ok,t89242_ok]
  decide +kernel
def t53152 : CertTree := (.dual 6 [(1,p 0x172d282241cc1ce5122082)] [])
theorem t53152_ok : checkTreeNode 12 85 10 [1,0,5,8,9,6,0,2,0,4,3] [] [] t53152 = true := by
  decide +kernel
def t53151 : CertTree := (.advance 0 2 t89238)
theorem t53151_ok : checkTreeNode 12 85 10 [1,9,5,8,0,6,0,2,0,4,3] [] [] t53151 = true := by
  dsimp only [t53151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89238_ok]
  decide +kernel
def t53150 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53150_ok : checkTreeNode 12 85 10 [1,0,5,8,0,6,0,2,0,4,3] [9] [] t53150 = true := by
  decide +kernel
def t53149 : CertTree := (.branch false t89233 [(3,t89234),(4,t89235),(6,t89236),(8,t89237)])
theorem t53149_ok : checkTreeNode 12 85 10 [1,8,5,0,0,6,0,2,0,4,3] [] [] t53149 = true := by
  dsimp only [t53149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89233_ok,t89234_ok,t89235_ok,t89236_ok,t89237_ok]
  decide +kernel
def t53148 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t53148_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,8,2,9,4,3] [] [] t53148 = true := by
  decide +kernel
def t53147 : CertTree := (.advance 6 8 t89232)
theorem t53147_ok : checkTreeNode 12 85 10 [1,0,5,0,6,9,8,2,0,4,3] [] [] t53147 = true := by
  dsimp only [t53147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89232_ok]
  decide +kernel
def t53146 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t53146_ok : checkTreeNode 12 85 10 [1,0,5,9,6,0,8,2,0,4,3] [] [] t53146 = true := by
  decide +kernel
def t53145 : CertTree := (.conflictDup 0 2 6 8)
theorem t53145_ok : checkTreeNode 12 85 10 [1,9,5,0,6,0,8,2,0,4,3] [] [] t53145 = true := by
  decide +kernel
def t53144 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t53144_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,8,2,0,4,3] [9] [] t53144 = true := by
  decide +kernel
def t53143 : CertTree := (.dual 10001 [(263,p 0x1724e610728f1883162882),(790,p 0x1320e60e728d1483122082),(789,p 0x2239cc14840e1882)] [])
theorem t53143_ok : checkTreeNode 12 85 10 [1,0,5,0,6,8,0,2,9,4,3] [] [] t53143 = true := by
  decide +kernel
def t53142 : CertTree := (.branch false t89228 [(1,t89229),(3,t89230),(8,t89231)])
theorem t53142_ok : checkTreeNode 12 85 10 [1,0,5,0,6,8,9,2,0,4,3] [] [] t53142 = true := by
  dsimp only [t53142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89228_ok,t89229_ok,t89230_ok,t89231_ok]
  decide +kernel
def t53141 : CertTree := (.conflictDup 2 4 4 6)
theorem t53141_ok : checkTreeNode 12 85 10 [1,0,5,9,6,8,0,2,0,4,3] [] [] t53141 = true := by
  decide +kernel
def t53140 : CertTree := (.conflictDup 1 3 4 6)
theorem t53140_ok : checkTreeNode 12 85 10 [1,9,5,0,6,8,0,2,0,4,3] [] [] t53140 = true := by
  decide +kernel
def t53139 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53139_ok : checkTreeNode 12 85 10 [1,0,5,0,6,8,0,2,0,4,3] [9] [] t53139 = true := by
  decide +kernel
def t53138 : CertTree := (.branch false t89223 [(3,t89224),(5,t89225),(6,t89226),(8,t89227)])
theorem t53138_ok : checkTreeNode 12 85 10 [1,8,5,0,6,0,0,2,0,4,3] [] [] t53138 = true := by
  dsimp only [t53138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89223_ok,t89224_ok,t89225_ok,t89226_ok,t89227_ok]
  decide +kernel
def t53137 : CertTree := (.conflictDup 2 4 7 9)
theorem t53137_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,0,2,9,4,3] [] [] t53137 = true := by
  decide +kernel
def t53136 : CertTree := (.conflictDup 2 4 6 8)
theorem t53136_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,9,2,0,4,3] [] [] t53136 = true := by
  decide +kernel
def t53135 : CertTree := (.dual 9998 [(333,p 0x2e5a505c939841ca1ce4162882),(667,p 0x172d282641cc1ce5122082),(333,p 0x172d282241cc1ce5122082),(667,p 0x1ce70a1082)] [])
theorem t53135_ok : checkTreeNode 12 85 10 [1,0,5,6,9,8,0,2,0,4,3] [] [] t53135 = true := by
  decide +kernel
def t53134 : CertTree := (.dual 8 [(1,p 0x172d282241cc3462902946),(1,p 0x992941120e61a2948)] [])
theorem t53134_ok : checkTreeNode 12 85 10 [1,9,5,6,0,8,0,2,0,4,3] [] [] t53134 = true := by
  decide +kernel
def t53133 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53133_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,0,2,0,4,3] [9] [] t53133 = true := by
  decide +kernel
def t28208 : CertTree := (.dual 10002 [(1429,p 0x2241cc3c62904922082),(714,p 0x2241cc34629048a1082)] [])
theorem t28208_ok : checkTreeNode 12 85 9 [1,0,0,5,0,6,0,2,8,4,3] [] [] t28208 = true := by
  decide +kernel
def t28207 : CertTree := (.dual 9996 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t28207_ok : checkTreeNode 12 85 9 [1,0,0,5,0,6,8,2,0,4,3] [] [] t28207 = true := by
  decide +kernel
def t28206 : CertTree := (.branch false t53182 [(1,t53183),(2,t53184),(6,t53185),(8,t53186)])
theorem t28206_ok : checkTreeNode 12 85 9 [1,0,0,5,8,6,0,2,0,4,3] [] [] t28206 = true := by
  dsimp only [t28206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53182_ok,t53183_ok,t53184_ok,t53185_ok,t53186_ok]
  decide +kernel
def t28205 : CertTree := (.branch false t53177 [(1,t53178),(4,t53179),(6,t53180),(8,t53181)])
theorem t28205_ok : checkTreeNode 12 85 9 [1,0,8,5,0,6,0,2,0,4,3] [] [] t28205 = true := by
  dsimp only [t28205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53177_ok,t53178_ok,t53179_ok,t53180_ok,t53181_ok]
  decide +kernel
def t28204 : CertTree := (.advance 0 2 t53176)
theorem t28204_ok : checkTreeNode 12 85 9 [1,8,0,5,0,6,0,2,0,4,3] [] [] t28204 = true := by
  dsimp only [t28204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53176_ok]
  decide +kernel
def t28203 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t28203_ok : checkTreeNode 12 85 9 [1,0,0,5,0,6,0,2,0,4,3] [8] [] t28203 = true := by
  decide +kernel
def t28202 : CertTree := (.dual 10001 [(234,p 0x2eb8e62873106922082),(351,p 0x2a78e62863105922082),(351,p 0x2678e628631058e1882),(204,p 0x2678e628631048e1882),(410,p 0xf3c631448e1882),(146,p 0xf3c631448a1082),(29,p 0xf3c631438a1082),(1140,p 0x3c631838a1082)] [])
theorem t28202_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,0,2,8,4,3] [] [] t28202 = true := by
  decide +kernel
def t28201 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t28201_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,8,2,0,4,3] [] [] t28201 = true := by
  decide +kernel
def t28200 : CertTree := (.branch false t53171 [(1,t53172),(2,t53173),(6,t53174),(8,t53175)])
theorem t28200_ok : checkTreeNode 12 85 9 [1,0,0,5,6,8,0,2,0,4,3] [] [] t28200 = true := by
  dsimp only [t28200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53171_ok,t53172_ok,t53173_ok,t53174_ok,t53175_ok]
  decide +kernel
def t28199 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t28199_ok : checkTreeNode 12 85 9 [1,0,8,5,6,0,0,2,0,4,3] [] [] t28199 = true := by
  decide +kernel
def t28198 : CertTree := (.advance 0 2 t53170)
theorem t28198_ok : checkTreeNode 12 85 9 [1,8,0,5,6,0,0,2,0,4,3] [] [] t28198 = true := by
  dsimp only [t28198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53170_ok]
  decide +kernel
def t28197 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t28197_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,0,2,0,4,3] [8] [] t28197 = true := by
  decide +kernel
def t28196 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t28196_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,0,2,8,4,3] [] [] t28196 = true := by
  decide +kernel
def t28195 : CertTree := (.dual 10000 [(517,p 0xb96940b49c9a2414818a3162882),(690,p 0xb96940949c89a314814a3122082),(345,p 0xd14a50a1082),(517,p 0x18c60a1082)] [])
theorem t28195_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,8,2,0,4,3] [] [] t28195 = true := by
  decide +kernel
def t28194 : CertTree := (.branch false t53165 [(1,t53166),(4,t53167),(6,t53168),(8,t53169)])
theorem t28194_ok : checkTreeNode 12 85 9 [1,0,6,5,0,8,0,2,0,4,3] [] [] t28194 = true := by
  dsimp only [t28194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53165_ok,t53166_ok,t53167_ok,t53168_ok,t53169_ok]
  decide +kernel
def t28193 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t28193_ok : checkTreeNode 12 85 9 [1,0,6,5,8,0,0,2,0,4,3] [] [] t28193 = true := by
  decide +kernel
def t28192 : CertTree := (.dual 10001 [(968,p 0xb96941344d18a40a51852882942),(645,p 0x1729282289a2948),(1290,p 0x89a294a),(1291,p 0x318c)] [])
theorem t28192_ok : checkTreeNode 12 85 9 [1,8,6,5,0,0,0,2,0,4,3] [] [] t28192 = true := by
  decide +kernel
def t28191 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t28191_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,0,2,0,4,3] [8] [] t28191 = true := by
  decide +kernel
def t28190 : CertTree := (.dual 10000 [(122,p 0x2e51cc44d1883122082),(488,p 0x2241cc3cd1883122082),(488,p 0x2241cc3cd10830e1882),(487,p 0x2241cc34d10830e1882),(610,p 0x2239cc34910830e1882)] [])
theorem t28190_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,0,2,8,4,3] [] [] t28190 = true := by
  decide +kernel
def t28189 : CertTree := (.branch false t53160 [(1,t53161),(3,t53162),(4,t53163),(8,t53164)])
theorem t28189_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,8,2,0,4,3] [] [] t28189 = true := by
  dsimp only [t28189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53160_ok,t53161_ok,t53162_ok,t53163_ok,t53164_ok]
  decide +kernel
def t28188 : CertTree := (.branch false t53155 [(1,t53156),(3,t53157),(6,t53158),(8,t53159)])
theorem t28188_ok : checkTreeNode 12 85 9 [1,0,5,0,8,6,0,2,0,4,3] [] [] t28188 = true := by
  dsimp only [t28188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53155_ok,t53156_ok,t53157_ok,t53158_ok,t53159_ok]
  decide +kernel
def t28187 : CertTree := (.branch false t53150 [(1,t53151),(4,t53152),(6,t53153),(8,t53154)])
theorem t28187_ok : checkTreeNode 12 85 9 [1,0,5,8,0,6,0,2,0,4,3] [] [] t28187 = true := by
  dsimp only [t28187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53150_ok,t53151_ok,t53152_ok,t53153_ok,t53154_ok]
  decide +kernel
def t28186 : CertTree := (.advance 0 2 t53149)
theorem t28186_ok : checkTreeNode 12 85 9 [1,8,5,0,0,6,0,2,0,4,3] [] [] t28186 = true := by
  dsimp only [t28186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53149_ok]
  decide +kernel
def t28185 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t28185_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,0,2,0,4,3] [8] [] t28185 = true := by
  decide +kernel
def t28184 : CertTree := (.dual 10001 [(196,p 0x2e990628f1883162882),(196,p 0x26890628d1483122082),(784,p 0x2688e628d1483122082),(197,p 0x2288e628b1483121882),(392,p 0x44d18c50e1882),(196,p 0x318c)] [])
theorem t28184_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,0,2,8,4,3] [] [] t28184 = true := by
  decide +kernel
def t28183 : CertTree := (.branch false t53144 [(1,t53145),(3,t53146),(5,t53147),(8,t53148)])
theorem t28183_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,8,2,0,4,3] [] [] t28183 = true := by
  dsimp only [t28183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53144_ok,t53145_ok,t53146_ok,t53147_ok,t53148_ok]
  decide +kernel
def t28182 : CertTree := (.branch false t53139 [(1,t53140),(3,t53141),(6,t53142),(8,t53143)])
theorem t28182_ok : checkTreeNode 12 85 9 [1,0,5,0,6,8,0,2,0,4,3] [] [] t28182 = true := by
  dsimp only [t28182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53139_ok,t53140_ok,t53141_ok,t53142_ok,t53143_ok]
  decide +kernel
def t28181 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t28181_ok : checkTreeNode 12 85 9 [1,0,5,8,6,0,0,2,0,4,3] [] [] t28181 = true := by
  decide +kernel
def t28180 : CertTree := (.advance 0 2 t53138)
theorem t28180_ok : checkTreeNode 12 85 9 [1,8,5,0,6,0,0,2,0,4,3] [] [] t28180 = true := by
  dsimp only [t28180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53138_ok]
  decide +kernel
def t28179 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t28179_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,0,2,0,4,3] [8] [] t28179 = true := by
  decide +kernel
def t28178 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t28178_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,0,2,8,4,3] [] [] t28178 = true := by
  decide +kernel
def t28177 : CertTree := (.dual 10000 [(517,p 0xb96940b49c9a2414818a3162882),(690,p 0xb96940949c89a314814a3122082),(345,p 0xd14a50a1082),(517,p 0x18c60a1082)] [])
theorem t28177_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,8,2,0,4,3] [] [] t28177 = true := by
  decide +kernel
def t28176 : CertTree := (.branch false t53133 [(1,t53134),(4,t53135),(6,t53136),(8,t53137)])
theorem t28176_ok : checkTreeNode 12 85 9 [1,0,5,6,0,8,0,2,0,4,3] [] [] t28176 = true := by
  dsimp only [t28176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53133_ok,t53134_ok,t53135_ok,t53136_ok,t53137_ok]
  decide +kernel
def t28175 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t28175_ok : checkTreeNode 12 85 9 [1,0,5,6,8,0,0,2,0,4,3] [] [] t28175 = true := by
  decide +kernel
def t28174 : CertTree := (.dual 10001 [(968,p 0xb96941344d18a40a51852882942),(645,p 0x1729282289a2948),(1290,p 0x89a294a),(1291,p 0x318c)] [])
theorem t28174_ok : checkTreeNode 12 85 9 [1,8,5,6,0,0,0,2,0,4,3] [] [] t28174 = true := by
  decide +kernel
def t28173 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t28173_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,0,2,0,4,3] [8] [] t28173 = true := by
  decide +kernel
def t14254 : CertTree := (.branch false t28203 [(1,t28204),(2,t28205),(4,t28206),(6,t28207),(8,t28208)])
theorem t14254_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,0,2,0,4,3] [] [] t14254 = true := by
  dsimp only [t14254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28203_ok,t28204_ok,t28205_ok,t28206_ok,t28207_ok,t28208_ok]
  decide +kernel
def t14253 : CertTree := (.branch false t28197 [(1,t28198),(2,t28199),(5,t28200),(6,t28201),(8,t28202)])
theorem t14253_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,0,2,0,4,3] [] [] t14253 = true := by
  dsimp only [t14253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28197_ok,t28198_ok,t28199_ok,t28200_ok,t28201_ok,t28202_ok]
  decide +kernel
def t14252 : CertTree := (.branch false t28191 [(1,t28192),(4,t28193),(5,t28194),(6,t28195),(8,t28196)])
theorem t14252_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,0,2,0,4,3] [] [] t14252 = true := by
  dsimp only [t14252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28191_ok,t28192_ok,t28193_ok,t28194_ok,t28195_ok,t28196_ok]
  decide +kernel
def t14251 : CertTree := (.branch false t28185 [(1,t28186),(3,t28187),(4,t28188),(6,t28189),(8,t28190)])
theorem t14251_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,0,2,0,4,3] [] [] t14251 = true := by
  dsimp only [t14251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28185_ok,t28186_ok,t28187_ok,t28188_ok,t28189_ok,t28190_ok]
  decide +kernel
def t14250 : CertTree := (.branch false t28179 [(1,t28180),(3,t28181),(5,t28182),(6,t28183),(8,t28184)])
theorem t14250_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,0,2,0,4,3] [] [] t14250 = true := by
  dsimp only [t14250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28179_ok,t28180_ok,t28181_ok,t28182_ok,t28183_ok,t28184_ok]
  decide +kernel
def t14249 : CertTree := (.branch false t28173 [(1,t28174),(4,t28175),(5,t28176),(6,t28177),(8,t28178)])
theorem t14249_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,0,2,0,4,3] [] [] t14249 = true := by
  dsimp only [t14249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28173_ok,t28174_ok,t28175_ok,t28176_ok,t28177_ok,t28178_ok]
  decide +kernel
def t6548 : CertTree := (.dual 48 [(2,p 0x5d34472906962882),(1,p 0x4d13c62905922082),(2,p 0x4513c62904922082),(3,p 0x44f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6548_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,0,2,6,4,3] [] [] t6548 = true := by
  decide +kernel
def t6547 : CertTree := (.dual 10004 [(741,p 0x172d281693934472906962882),(92,p 0x172d281693934472905922082),(186,p 0x172d281693913c62905922082),(648,p 0x631838a1082),(555,p 0xa1082)] [])
theorem t6547_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,6,2,0,4,3] [] [] t6547 = true := by
  decide +kernel
def t6546 : CertTree := (.advance 9 11 t14254)
theorem t6546_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,0,2,0,4,3] [] [] t6546 = true := by
  dsimp only [t6546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14254_ok]
  decide +kernel
def t6545 : CertTree := (.advance 9 11 t14253)
theorem t6545_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,0,2,0,4,3] [] [] t6545 = true := by
  dsimp only [t6545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14253_ok]
  decide +kernel
def t6544 : CertTree := (.advance 9 11 t14252)
theorem t6544_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,0,2,0,4,3] [] [] t6544 = true := by
  dsimp only [t6544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14252_ok]
  decide +kernel
def t6543 : CertTree := (.conflictDup 0 2 9 11)
theorem t6543_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,0,2,0,4,3] [] [] t6543 = true := by
  decide +kernel
def t6542 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6542_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,0,2,0,4,3] [6] [] t6542 = true := by
  decide +kernel
def t6541 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6541_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,0,2,6,4,3] [] [] t6541 = true := by
  decide +kernel
def t6540 : CertTree := (.dual 10000 [(179,p 0x172d281693954511883162882),(892,p 0x172d2816939144d1483122082),(1608,p 0x34b10840a1082)] [])
theorem t6540_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,6,2,0,4,3] [] [] t6540 = true := by
  decide +kernel
def t6539 : CertTree := (.advance 9 11 t14251)
theorem t6539_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,0,2,0,4,3] [] [] t6539 = true := by
  dsimp only [t6539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14251_ok]
  decide +kernel
def t6538 : CertTree := (.advance 9 11 t14250)
theorem t6538_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,0,2,0,4,3] [] [] t6538 = true := by
  dsimp only [t6538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14250_ok]
  decide +kernel
def t6537 : CertTree := (.advance 9 11 t14249)
theorem t6537_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,0,2,0,4,3] [] [] t6537 = true := by
  dsimp only [t6537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14249_ok]
  decide +kernel
def t6536 : CertTree := (.conflictDup 0 2 9 11)
theorem t6536_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,0,2,0,4,3] [] [] t6536 = true := by
  decide +kernel
def t6535 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6535_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,0,2,0,4,3] [6] [] t6535 = true := by
  decide +kernel
def t2459 : CertTree := (.branch false t6542 [(1,t6543),(2,t6544),(4,t6545),(5,t6546),(6,t6547),(8,t6548)])
theorem t2459_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,0,2,0,4,3] [] [] t2459 = true := by
  dsimp only [t2459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6542_ok,t6543_ok,t6544_ok,t6545_ok,t6546_ok,t6547_ok,t6548_ok]
  decide +kernel
def t2458 : CertTree := (.branch false t6535 [(1,t6536),(3,t6537),(4,t6538),(5,t6539),(6,t6540),(8,t6541)])
theorem t2458_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,0,2,0,4,3] [] [] t2458 = true := by
  dsimp only [t2458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6535_ok,t6536_ok,t6537_ok,t6538_ok,t6539_ok,t6540_ok,t6541_ok]
  decide +kernel
end Pure12L85
