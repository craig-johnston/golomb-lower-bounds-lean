import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210209 : CertTree := (.conflictDup 0 3 8 11)
theorem t210209_ok : checkTreeNode 12 85 17 [1,2,16,8,7,6,11,12,10,4,5] [] [] t210209 = true := by
  decide +kernel
def t210208 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210208_ok : checkTreeNode 12 85 17 [1,2,0,8,7,6,11,12,10,4,5] [16] [] t210208 = true := by
  decide +kernel
def t208176 : CertTree := (.branch false t210208 [(2,t210209)])
theorem t208176_ok : checkTreeNode 12 85 16 [1,2,0,8,7,6,11,12,10,4,5] [] [] t208176 = true := by
  dsimp only [t208176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210208_ok,t210209_ok]
  decide +kernel
def t208175 : CertTree := (.conflictDup 0 4 7 11)
theorem t208175_ok : checkTreeNode 12 85 16 [1,2,15,8,6,13,12,10,7,4,5] [] [] t208175 = true := by
  decide +kernel
def t208174 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208174_ok : checkTreeNode 12 85 16 [1,2,0,8,6,13,12,10,7,4,5] [15] [] t208174 = true := by
  decide +kernel
def t208173 : CertTree := (.conflictDup 2 5 7 11)
theorem t208173_ok : checkTreeNode 12 85 16 [1,2,15,8,6,12,10,13,7,4,5] [] [] t208173 = true := by
  decide +kernel
def t208172 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208172_ok : checkTreeNode 12 85 16 [1,2,0,8,6,12,10,13,7,4,5] [15] [] t208172 = true := by
  decide +kernel
def t201734 : CertTree := (.advance 3 5 t208176)
theorem t201734_ok : checkTreeNode 12 85 15 [1,2,0,8,7,6,11,12,10,4,5] [] [] t201734 = true := by
  dsimp only [t201734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208176_ok]
  decide +kernel
def t201733 : CertTree := (.branch false t208174 [(2,t208175)])
theorem t201733_ok : checkTreeNode 12 85 15 [1,2,0,8,6,13,12,10,7,4,5] [] [] t201733 = true := by
  dsimp only [t201733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208174_ok,t208175_ok]
  decide +kernel
def t201732 : CertTree := (.branch false t208172 [(2,t208173)])
theorem t201732_ok : checkTreeNode 12 85 15 [1,2,0,8,6,12,10,13,7,4,5] [] [] t201732 = true := by
  dsimp only [t201732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208172_ok,t208173_ok]
  decide +kernel
def t201731 : CertTree := (.conflictDup 4 7 7 10)
theorem t201731_ok : checkTreeNode 12 85 15 [1,2,10,0,6,11,8,7,14,4,5] [] [] t201731 = true := by
  decide +kernel
def t201730 : CertTree := (.conflictDup 1 4 5 8)
theorem t201730_ok : checkTreeNode 12 85 15 [1,2,10,14,6,11,8,7,0,4,5] [] [] t201730 = true := by
  decide +kernel
def t201729 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201729_ok : checkTreeNode 12 85 15 [1,2,10,0,6,11,8,7,0,4,5] [14] [] t201729 = true := by
  decide +kernel
def t186880 : CertTree := (.advance 8 10 t201734)
theorem t186880_ok : checkTreeNode 12 85 14 [1,2,0,8,7,6,11,12,10,4,5] [] [] t186880 = true := by
  dsimp only [t186880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201734_ok]
  decide +kernel
def t186879 : CertTree := (.conflictDup 4 6 7 9)
theorem t186879_ok : checkTreeNode 12 85 14 [1,2,0,7,13,6,10,11,8,4,5] [] [] t186879 = true := by
  decide +kernel
def t186878 : CertTree := (.conflictDup 0 4 7 10)
theorem t186878_ok : checkTreeNode 12 85 14 [1,2,13,7,0,6,10,11,8,4,5] [] [] t186878 = true := by
  decide +kernel
def t186877 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186877_ok : checkTreeNode 12 85 14 [1,2,0,7,0,6,10,11,8,4,5] [13] [] t186877 = true := by
  decide +kernel
def t186876 : CertTree := (.advance 3 5 t201733)
theorem t186876_ok : checkTreeNode 12 85 14 [1,2,0,8,6,13,12,10,7,4,5] [] [] t186876 = true := by
  dsimp only [t186876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201733_ok]
  decide +kernel
def t186875 : CertTree := (.conflictDup 0 3 8 11)
theorem t186875_ok : checkTreeNode 12 85 14 [1,2,13,8,6,0,12,10,7,4,5] [] [] t186875 = true := by
  decide +kernel
def t186874 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186874_ok : checkTreeNode 12 85 14 [1,2,0,8,6,0,12,10,7,4,5] [13] [] t186874 = true := by
  decide +kernel
def t186873 : CertTree := (.conflictDup 5 7 7 10)
theorem t186873_ok : checkTreeNode 12 85 14 [1,2,0,8,6,13,10,12,7,4,5] [] [] t186873 = true := by
  decide +kernel
def t186872 : CertTree := (.conflictDup 0 3 8 11)
theorem t186872_ok : checkTreeNode 12 85 14 [1,2,13,8,6,0,10,12,7,4,5] [] [] t186872 = true := by
  decide +kernel
def t186871 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186871_ok : checkTreeNode 12 85 14 [1,2,0,8,6,0,10,12,7,4,5] [13] [] t186871 = true := by
  decide +kernel
def t186870 : CertTree := (.advance 3 5 t201732)
theorem t186870_ok : checkTreeNode 12 85 14 [1,2,0,8,6,12,10,13,7,4,5] [] [] t186870 = true := by
  dsimp only [t186870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201732_ok]
  decide +kernel
def t186869 : CertTree := (.conflictDup 0 3 8 11)
theorem t186869_ok : checkTreeNode 12 85 14 [1,2,13,8,6,12,10,0,7,4,5] [] [] t186869 = true := by
  decide +kernel
def t186868 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186868_ok : checkTreeNode 12 85 14 [1,2,0,8,6,12,10,0,7,4,5] [13] [] t186868 = true := by
  decide +kernel
def t186867 : CertTree := (.branch false t201729 [(3,t201730),(8,t201731)])
theorem t186867_ok : checkTreeNode 12 85 14 [1,2,10,0,6,11,8,7,0,4,5] [] [] t186867 = true := by
  dsimp only [t186867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201729_ok,t201730_ok,t201731_ok]
  decide +kernel
def t158360 : CertTree := (.conflictDup 6 8 8 11)
theorem t158360_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,8,12,11,4,5] [] [] t158360 = true := by
  decide +kernel
def t158359 : CertTree := (.conflictDup 0 3 8 10)
theorem t158359_ok : checkTreeNode 12 85 13 [1,2,12,10,7,6,8,0,11,4,5] [] [] t158359 = true := by
  decide +kernel
def t158358 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158358_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,8,0,11,4,5] [12] [] t158358 = true := by
  decide +kernel
def t158357 : CertTree := (.conflictDup 4 7 8 11)
theorem t158357_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,8,11,12,4,5] [] [] t158357 = true := by
  decide +kernel
def t158356 : CertTree := (.conflictDup 0 4 5 8)
theorem t158356_ok : checkTreeNode 12 85 13 [1,2,12,10,7,6,8,11,0,4,5] [] [] t158356 = true := by
  decide +kernel
def t158355 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158355_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,8,11,0,4,5] [12] [] t158355 = true := by
  decide +kernel
def t158354 : CertTree := (.advance 4 6 t186880)
theorem t158354_ok : checkTreeNode 12 85 13 [1,2,0,8,7,6,11,12,10,4,5] [] [] t158354 = true := by
  dsimp only [t158354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186880_ok]
  decide +kernel
def t158353 : CertTree := (.conflictDup 1 3 8 10)
theorem t158353_ok : checkTreeNode 12 85 13 [1,2,12,8,7,6,11,0,10,4,5] [] [] t158353 = true := by
  decide +kernel
def t158352 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158352_ok : checkTreeNode 12 85 13 [1,2,0,8,7,6,11,0,10,4,5] [12] [] t158352 = true := by
  decide +kernel
def t158351 : CertTree := (.branch false t186877 [(2,t186878),(4,t186879)])
theorem t158351_ok : checkTreeNode 12 85 13 [1,2,0,7,0,6,10,11,8,4,5] [] [] t158351 = true := by
  dsimp only [t158351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186877_ok,t186878_ok,t186879_ok]
  decide +kernel
def t158350 : CertTree := (.conflictDup 4 7 7 11)
theorem t158350_ok : checkTreeNode 12 85 13 [1,2,0,7,12,6,10,8,11,4,5] [] [] t158350 = true := by
  decide +kernel
def t158349 : CertTree := (.conflictDup 0 3 8 10)
theorem t158349_ok : checkTreeNode 12 85 13 [1,2,12,7,0,6,10,8,11,4,5] [] [] t158349 = true := by
  decide +kernel
def t158348 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158348_ok : checkTreeNode 12 85 13 [1,2,0,7,0,6,10,8,11,4,5] [12] [] t158348 = true := by
  decide +kernel
def t158347 : CertTree := (.conflictDup 3 6 7 10)
theorem t158347_ok : checkTreeNode 12 85 13 [1,2,0,7,12,6,8,10,11,4,5] [] [] t158347 = true := by
  decide +kernel
def t158346 : CertTree := (.conflictDup 0 3 8 10)
theorem t158346_ok : checkTreeNode 12 85 13 [1,2,12,7,0,6,8,10,11,4,5] [] [] t158346 = true := by
  decide +kernel
def t158345 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158345_ok : checkTreeNode 12 85 13 [1,2,0,7,0,6,8,10,11,4,5] [12] [] t158345 = true := by
  decide +kernel
def t158344 : CertTree := (.conflictDup 6 8 8 11)
theorem t158344_ok : checkTreeNode 12 85 13 [1,2,0,7,10,6,8,12,11,4,5] [] [] t158344 = true := by
  decide +kernel
def t158343 : CertTree := (.conflictDup 0 3 8 10)
theorem t158343_ok : checkTreeNode 12 85 13 [1,2,12,7,10,6,8,0,11,4,5] [] [] t158343 = true := by
  decide +kernel
def t158342 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158342_ok : checkTreeNode 12 85 13 [1,2,0,7,10,6,8,0,11,4,5] [12] [] t158342 = true := by
  decide +kernel
def t158341 : CertTree := (.conflictDup 4 6 8 10)
theorem t158341_ok : checkTreeNode 12 85 13 [1,2,0,7,10,6,8,11,12,4,5] [] [] t158341 = true := by
  decide +kernel
def t158340 : CertTree := (.conflictDup 2 4 6 8)
theorem t158340_ok : checkTreeNode 12 85 13 [1,2,12,7,10,6,8,11,0,4,5] [] [] t158340 = true := by
  decide +kernel
def t158339 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158339_ok : checkTreeNode 12 85 13 [1,2,0,7,10,6,8,11,0,4,5] [12] [] t158339 = true := by
  decide +kernel
def t158338 : CertTree := (.branch false t186874 [(2,t186875),(5,t186876)])
theorem t158338_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,12,10,7,4,5] [] [] t158338 = true := by
  dsimp only [t158338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186874_ok,t186875_ok,t186876_ok]
  decide +kernel
def t158337 : CertTree := (.conflictDup 3 6 7 11)
theorem t158337_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,0,10,7,4,5] [] [] t158337 = true := by
  decide +kernel
def t158336 : CertTree := (.conflictDup 2 5 7 11)
theorem t158336_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,0,10,7,4,5] [] [] t158336 = true := by
  decide +kernel
def t158335 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t158335_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,0,10,7,4,5] [12] [] t158335 = true := by
  decide +kernel
def t158334 : CertTree := (.branch false t186871 [(2,t186872),(5,t186873)])
theorem t158334_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,10,12,7,4,5] [] [] t158334 = true := by
  dsimp only [t158334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186871_ok,t186872_ok,t186873_ok]
  decide +kernel
def t158333 : CertTree := (.branch false t186868 [(2,t186869),(7,t186870)])
theorem t158333_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,10,0,7,4,5] [] [] t158333 = true := by
  dsimp only [t158333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186868_ok,t186869_ok,t186870_ok]
  decide +kernel
def t158332 : CertTree := (.conflictDup 1 3 3 5)
theorem t158332_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,10,0,7,4,5] [] [] t158332 = true := by
  decide +kernel
def t158331 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158331_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,10,0,7,4,5] [12] [] t158331 = true := by
  decide +kernel
def t158330 : CertTree := (.conflictDup 4 6 8 10)
theorem t158330_ok : checkTreeNode 12 85 13 [1,2,0,11,6,10,8,7,12,4,5] [] [] t158330 = true := by
  decide +kernel
def t158329 : CertTree := (.conflictDup 0 3 6 8)
theorem t158329_ok : checkTreeNode 12 85 13 [1,2,12,11,6,10,8,7,0,4,5] [] [] t158329 = true := by
  decide +kernel
def t158328 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158328_ok : checkTreeNode 12 85 13 [1,2,0,11,6,10,8,7,0,4,5] [12] [] t158328 = true := by
  decide +kernel
def t158327 : CertTree := (.conflictDup 4 6 8 10)
theorem t158327_ok : checkTreeNode 12 85 13 [1,2,11,0,6,10,8,7,12,4,5] [] [] t158327 = true := by
  decide +kernel
def t158326 : CertTree := (.conflictDup 1 4 5 8)
theorem t158326_ok : checkTreeNode 12 85 13 [1,2,11,12,6,10,8,7,0,4,5] [] [] t158326 = true := by
  decide +kernel
def t158325 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t158325_ok : checkTreeNode 12 85 13 [1,2,11,0,6,10,8,7,0,4,5] [12] [] t158325 = true := by
  decide +kernel
def t158324 : CertTree := (.conflictDup 3 5 8 10)
theorem t158324_ok : checkTreeNode 12 85 13 [1,2,0,10,6,11,8,7,12,4,5] [] [] t158324 = true := by
  decide +kernel
def t158323 : CertTree := (.conflictDup 0 3 6 8)
theorem t158323_ok : checkTreeNode 12 85 13 [1,2,12,10,6,11,8,7,0,4,5] [] [] t158323 = true := by
  decide +kernel
def t158322 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158322_ok : checkTreeNode 12 85 13 [1,2,0,10,6,11,8,7,0,4,5] [12] [] t158322 = true := by
  decide +kernel
def t158321 : CertTree := (.conflictDup 2 4 8 11)
theorem t158321_ok : checkTreeNode 12 85 13 [1,2,11,10,6,0,8,7,12,4,5] [] [] t158321 = true := by
  decide +kernel
def t158320 : CertTree := (.conflictDup 2 5 5 8)
theorem t158320_ok : checkTreeNode 12 85 13 [1,2,11,10,6,12,8,7,0,4,5] [] [] t158320 = true := by
  decide +kernel
def t158319 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t158319_ok : checkTreeNode 12 85 13 [1,2,11,10,6,0,8,7,0,4,5] [12] [] t158319 = true := by
  decide +kernel
def t158318 : CertTree := (.advance 0 3 t186867)
theorem t158318_ok : checkTreeNode 12 85 13 [1,2,10,0,6,11,8,7,0,4,5] [] [] t158318 = true := by
  dsimp only [t158318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186867_ok]
  decide +kernel
def t158317 : CertTree := (.conflictDup 5 7 8 11)
theorem t158317_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,12,7,11,4,5] [] [] t158317 = true := by
  decide +kernel
def t158316 : CertTree := (.conflictDup 0 3 8 10)
theorem t158316_ok : checkTreeNode 12 85 13 [1,2,12,10,6,8,0,7,11,4,5] [] [] t158316 = true := by
  decide +kernel
def t158315 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158315_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,0,7,11,4,5] [12] [] t158315 = true := by
  decide +kernel
def t158314 : CertTree := (.conflictDup 3 5 8 10)
theorem t158314_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,11,7,12,4,5] [] [] t158314 = true := by
  decide +kernel
def t158313 : CertTree := (.conflictDup 0 4 4 7)
theorem t158313_ok : checkTreeNode 12 85 13 [1,2,12,10,6,8,11,7,0,4,5] [] [] t158313 = true := by
  decide +kernel
def t158312 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158312_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,11,7,0,4,5] [12] [] t158312 = true := by
  decide +kernel
def t158311 : CertTree := (.conflictDup 5 7 7 10)
theorem t158311_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,10,7,11,4,5] [] [] t158311 = true := by
  decide +kernel
def t158310 : CertTree := (.conflictDup 2 4 8 11)
theorem t158310_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,10,7,11,4,5] [] [] t158310 = true := by
  decide +kernel
def t158309 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158309_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,10,7,11,4,5] [12] [] t158309 = true := by
  decide +kernel
def t158308 : CertTree := (.conflictDup 5 7 7 10)
theorem t158308_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,12,7,11,4,5] [] [] t158308 = true := by
  decide +kernel
def t158307 : CertTree := (.conflictDup 2 4 8 11)
theorem t158307_ok : checkTreeNode 12 85 13 [1,2,12,8,6,10,0,7,11,4,5] [] [] t158307 = true := by
  decide +kernel
def t158306 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158306_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,0,7,11,4,5] [12] [] t158306 = true := by
  decide +kernel
def t158305 : CertTree := (.conflictDup 5 7 8 11)
theorem t158305_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,11,7,12,4,5] [] [] t158305 = true := by
  decide +kernel
def t158304 : CertTree := (.conflictDup 1 5 5 8)
theorem t158304_ok : checkTreeNode 12 85 13 [1,2,12,8,6,10,11,7,0,4,5] [] [] t158304 = true := by
  decide +kernel
def t158303 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158303_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,11,7,0,4,5] [12] [] t158303 = true := by
  decide +kernel
def t118968 : CertTree := (.conflictDup 5 7 8 11)
theorem t118968_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,11,10,8,4,5] [] [] t118968 = true := by
  decide +kernel
def t118967 : CertTree := (.conflictDup 3 5 7 9)
theorem t118967_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,0,10,8,4,5] [] [] t118967 = true := by
  decide +kernel
def t118966 : CertTree := (.conflictDup 1 3 4 6)
theorem t118966_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,0,10,8,4,5] [] [] t118966 = true := by
  decide +kernel
def t118965 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118965_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,0,10,8,4,5] [11] [] t118965 = true := by
  decide +kernel
def t118964 : CertTree := (.conflictDup 4 7 7 10)
theorem t118964_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,10,11,8,4,5] [] [] t118964 = true := by
  decide +kernel
def t118963 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t118963_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,10,0,8,4,5] [] [] t118963 = true := by
  decide +kernel
def t118962 : CertTree := (.conflictDup 1 3 4 6)
theorem t118962_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,10,0,8,4,5] [] [] t118962 = true := by
  decide +kernel
def t118961 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t118961_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,10,0,8,4,5] [11] [] t118961 = true := by
  decide +kernel
def t118960 : CertTree := (.conflictDup 6 8 8 11)
theorem t118960_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,11,8,10,4,5] [] [] t118960 = true := by
  decide +kernel
def t118959 : CertTree := (.conflictDup 3 5 7 9)
theorem t118959_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,0,8,10,4,5] [] [] t118959 = true := by
  decide +kernel
def t118958 : CertTree := (.conflictDup 0 3 8 10)
theorem t118958_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,0,8,10,4,5] [] [] t118958 = true := by
  decide +kernel
def t118957 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118957_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,0,8,10,4,5] [11] [] t118957 = true := by
  decide +kernel
def t118956 : CertTree := (.conflictDup 4 7 7 10)
theorem t118956_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,10,8,11,4,5] [] [] t118956 = true := by
  decide +kernel
def t118955 : CertTree := (.conflictDup 3 5 6 8)
theorem t118955_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,10,8,0,4,5] [] [] t118955 = true := by
  decide +kernel
def t118954 : CertTree := (.conflictDup 1 3 4 6)
theorem t118954_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,10,8,0,4,5] [] [] t118954 = true := by
  decide +kernel
def t118953 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118953_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,10,8,0,4,5] [11] [] t118953 = true := by
  decide +kernel
def t118952 : CertTree := (.conflictDup 3 6 7 10)
theorem t118952_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,0,8,11,4,5] [] [] t118952 = true := by
  decide +kernel
def t118951 : CertTree := (.conflictDup 3 5 5 7)
theorem t118951_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,11,8,0,4,5] [] [] t118951 = true := by
  decide +kernel
def t118950 : CertTree := (.conflictDup 1 3 4 6)
theorem t118950_ok : checkTreeNode 12 85 12 [1,2,11,10,7,6,0,8,0,4,5] [] [] t118950 = true := by
  decide +kernel
def t118949 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118949_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,0,8,0,4,5] [11] [] t118949 = true := by
  decide +kernel
def t118948 : CertTree := (.conflictDup 4 7 7 9)
theorem t118948_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,8,10,11,4,5] [] [] t118948 = true := by
  decide +kernel
def t118947 : CertTree := (.conflictDup 3 5 6 8)
theorem t118947_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,8,10,0,4,5] [] [] t118947 = true := by
  decide +kernel
def t118946 : CertTree := (.conflictDup 0 3 5 7)
theorem t118946_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,8,10,0,4,5] [] [] t118946 = true := by
  decide +kernel
def t118945 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118945_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,8,10,0,4,5] [11] [] t118945 = true := by
  decide +kernel
def t118944 : CertTree := (.branch false t158358 [(2,t158359),(7,t158360)])
theorem t118944_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,8,0,11,4,5] [] [] t118944 = true := by
  dsimp only [t118944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158358_ok,t158359_ok,t158360_ok]
  decide +kernel
def t118943 : CertTree := (.branch false t158355 [(2,t158356),(8,t158357)])
theorem t118943_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,8,11,0,4,5] [] [] t118943 = true := by
  dsimp only [t118943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158355_ok,t158356_ok,t158357_ok]
  decide +kernel
def t118942 : CertTree := (.conflictDup 0 3 5 7)
theorem t118942_ok : checkTreeNode 12 85 12 [1,2,11,10,7,6,8,0,0,4,5] [] [] t118942 = true := by
  decide +kernel
def t118941 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118941_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,8,0,0,4,5] [11] [] t118941 = true := by
  decide +kernel
def t118940 : CertTree := (.conflictDup 3 6 7 9)
theorem t118940_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,0,11,10,4,5] [] [] t118940 = true := by
  decide +kernel
def t118939 : CertTree := (.branch false t158352 [(2,t158353),(7,t158354)])
theorem t118939_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,11,0,10,4,5] [] [] t118939 = true := by
  dsimp only [t118939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158352_ok,t158353_ok,t158354_ok]
  decide +kernel
def t118938 : CertTree := (.conflictDup 2 4 8 11)
theorem t118938_ok : checkTreeNode 12 85 12 [1,2,11,8,7,6,0,0,10,4,5] [] [] t118938 = true := by
  decide +kernel
def t118937 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t118937_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,0,0,10,4,5] [11] [] t118937 = true := by
  decide +kernel
def t118936 : CertTree := (.conflictDup 3 5 8 10)
theorem t118936_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,0,10,11,4,5] [] [] t118936 = true := by
  decide +kernel
def t118935 : CertTree := (.conflictDup 3 6 6 8)
theorem t118935_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,11,10,0,4,5] [] [] t118935 = true := by
  decide +kernel
def t118934 : CertTree := (.conflictDup 1 3 4 6)
theorem t118934_ok : checkTreeNode 12 85 12 [1,2,11,8,7,6,0,10,0,4,5] [] [] t118934 = true := by
  decide +kernel
def t118933 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118933_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,0,10,0,4,5] [11] [] t118933 = true := by
  decide +kernel
def t118932 : CertTree := (.conflictDup 3 5 8 10)
theorem t118932_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,10,0,11,4,5] [] [] t118932 = true := by
  decide +kernel
def t118931 : CertTree := (.conflictDup 3 6 6 8)
theorem t118931_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,10,11,0,4,5] [] [] t118931 = true := by
  decide +kernel
def t118930 : CertTree := (.conflictDup 1 3 4 6)
theorem t118930_ok : checkTreeNode 12 85 12 [1,2,11,8,7,6,10,0,0,4,5] [] [] t118930 = true := by
  decide +kernel
def t118929 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118929_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,10,0,0,4,5] [11] [] t118929 = true := by
  decide +kernel
def t118928 : CertTree := (.conflictDup 5 7 8 11)
theorem t118928_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,11,10,8,4,5] [] [] t118928 = true := by
  decide +kernel
def t118927 : CertTree := (.conflictDup 4 6 8 11)
theorem t118927_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,0,10,8,4,5] [] [] t118927 = true := by
  decide +kernel
def t118926 : CertTree := (.conflictDup 2 4 7 9)
theorem t118926_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,0,10,8,4,5] [] [] t118926 = true := by
  decide +kernel
def t118925 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118925_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,0,10,8,4,5] [11] [] t118925 = true := by
  decide +kernel
def t118924 : CertTree := (.advance 8 10 t158351)
theorem t118924_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,10,11,8,4,5] [] [] t118924 = true := by
  dsimp only [t118924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158351_ok]
  decide +kernel
def t118923 : CertTree := (.conflictDup 4 6 8 11)
theorem t118923_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,10,0,8,4,5] [] [] t118923 = true := by
  decide +kernel
def t118922 : CertTree := (.dual 2 [(1,p 0x8420314a)] [])
theorem t118922_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,10,0,8,4,5] [] [] t118922 = true := by
  decide +kernel
def t118921 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118921_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,10,0,8,4,5] [11] [] t118921 = true := by
  decide +kernel
def t118920 : CertTree := (.conflictDup 6 8 8 11)
theorem t118920_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,11,8,10,4,5] [] [] t118920 = true := by
  decide +kernel
def t118919 : CertTree := (.conflictDup 3 5 7 9)
theorem t118919_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,0,8,10,4,5] [] [] t118919 = true := by
  decide +kernel
def t118918 : CertTree := (.conflictDup 0 3 8 10)
theorem t118918_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,0,8,10,4,5] [] [] t118918 = true := by
  decide +kernel
def t118917 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118917_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,0,8,10,4,5] [11] [] t118917 = true := by
  decide +kernel
def t118916 : CertTree := (.branch false t158348 [(2,t158349),(4,t158350)])
theorem t118916_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,10,8,11,4,5] [] [] t118916 = true := by
  dsimp only [t118916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158348_ok,t158349_ok,t158350_ok]
  decide +kernel
def t118915 : CertTree := (.conflictDup 3 5 6 8)
theorem t118915_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,10,8,0,4,5] [] [] t118915 = true := by
  decide +kernel
def t118914 : CertTree := (.conflictDup 2 4 6 8)
theorem t118914_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,10,8,0,4,5] [] [] t118914 = true := by
  decide +kernel
def t118913 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118913_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,10,8,0,4,5] [11] [] t118913 = true := by
  decide +kernel
def t118912 : CertTree := (.conflictDup 3 6 7 10)
theorem t118912_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,0,8,11,4,5] [] [] t118912 = true := by
  decide +kernel
def t118911 : CertTree := (.conflictDup 3 5 5 7)
theorem t118911_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,11,8,0,4,5] [] [] t118911 = true := by
  decide +kernel
def t118910 : CertTree := (.dual 3 [(1,p 0x1525282239cc)] [])
theorem t118910_ok : checkTreeNode 12 85 12 [1,2,11,7,10,6,0,8,0,4,5] [] [] t118910 = true := by
  decide +kernel
def t118909 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118909_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,0,8,0,4,5] [11] [] t118909 = true := by
  decide +kernel
def t118908 : CertTree := (.branch false t158345 [(2,t158346),(4,t158347)])
theorem t118908_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,8,10,11,4,5] [] [] t118908 = true := by
  dsimp only [t118908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158345_ok,t158346_ok,t158347_ok]
  decide +kernel
def t118907 : CertTree := (.conflictDup 3 5 6 8)
theorem t118907_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,8,10,0,4,5] [] [] t118907 = true := by
  decide +kernel
def t118906 : CertTree := (.conflictDup 2 4 6 8)
theorem t118906_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,8,10,0,4,5] [] [] t118906 = true := by
  decide +kernel
def t118905 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118905_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,8,10,0,4,5] [11] [] t118905 = true := by
  decide +kernel
def t118904 : CertTree := (.branch false t158342 [(2,t158343),(7,t158344)])
theorem t118904_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,8,0,11,4,5] [] [] t118904 = true := by
  dsimp only [t118904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158342_ok,t158343_ok,t158344_ok]
  decide +kernel
def t118903 : CertTree := (.branch false t158339 [(2,t158340),(8,t158341)])
theorem t118903_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,8,11,0,4,5] [] [] t118903 = true := by
  dsimp only [t118903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158339_ok,t158340_ok,t158341_ok]
  decide +kernel
def t118902 : CertTree := (.conflictDup 0 3 5 7)
theorem t118902_ok : checkTreeNode 12 85 12 [1,2,11,7,10,6,8,0,0,4,5] [] [] t118902 = true := by
  decide +kernel
def t118901 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118901_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,8,0,0,4,5] [11] [] t118901 = true := by
  decide +kernel
def t118900 : CertTree := (.conflictDup 3 5 8 10)
theorem t118900_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,0,10,11,4,5] [] [] t118900 = true := by
  decide +kernel
def t118899 : CertTree := (.conflictDup 3 6 6 8)
theorem t118899_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,11,10,0,4,5] [] [] t118899 = true := by
  decide +kernel
def t118898 : CertTree := (.conflictDup 0 3 4 6)
theorem t118898_ok : checkTreeNode 12 85 12 [1,2,11,7,8,6,0,10,0,4,5] [] [] t118898 = true := by
  decide +kernel
def t118897 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118897_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,0,10,0,4,5] [11] [] t118897 = true := by
  decide +kernel
def t118896 : CertTree := (.conflictDup 3 5 8 10)
theorem t118896_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,10,0,11,4,5] [] [] t118896 = true := by
  decide +kernel
def t118895 : CertTree := (.conflictDup 3 6 6 8)
theorem t118895_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,10,11,0,4,5] [] [] t118895 = true := by
  decide +kernel
def t118894 : CertTree := (.conflictDup 0 3 4 6)
theorem t118894_ok : checkTreeNode 12 85 12 [1,2,11,7,8,6,10,0,0,4,5] [] [] t118894 = true := by
  decide +kernel
def t118893 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118893_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,10,0,0,4,5] [11] [] t118893 = true := by
  decide +kernel
def t118892 : CertTree := (.branch false t158335 [(2,t158336),(5,t158337),(6,t158338)])
theorem t118892_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,0,10,7,4,5] [] [] t118892 = true := by
  dsimp only [t118892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158335_ok,t158336_ok,t158337_ok,t158338_ok]
  decide +kernel
def t118891 : CertTree := (.branch false t158331 [(2,t158332),(5,t158333),(7,t158334)])
theorem t118891_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,10,0,7,4,5] [] [] t118891 = true := by
  dsimp only [t118891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158331_ok,t158332_ok,t158333_ok,t158334_ok]
  decide +kernel
def t118890 : CertTree := (.conflictDup 5 7 8 11)
theorem t118890_ok : checkTreeNode 12 85 12 [1,2,0,0,6,11,8,7,10,4,5] [] [] t118890 = true := by
  decide +kernel
def t118889 : CertTree := (.conflictDup 3 5 7 9)
theorem t118889_ok : checkTreeNode 12 85 12 [1,2,0,11,6,0,8,7,10,4,5] [] [] t118889 = true := by
  decide +kernel
def t118888 : CertTree := (.conflictDup 0 3 8 10)
theorem t118888_ok : checkTreeNode 12 85 12 [1,2,11,0,6,0,8,7,10,4,5] [] [] t118888 = true := by
  decide +kernel
def t118887 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t118887_ok : checkTreeNode 12 85 12 [1,2,0,0,6,0,8,7,10,4,5] [11] [] t118887 = true := by
  decide +kernel
def t118886 : CertTree := (.conflictDup 6 8 8 10)
theorem t118886_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,8,7,11,4,5] [] [] t118886 = true := by
  decide +kernel
def t118885 : CertTree := (.branch false t158328 [(2,t158329),(8,t158330)])
theorem t118885_ok : checkTreeNode 12 85 12 [1,2,0,11,6,10,8,7,0,4,5] [] [] t118885 = true := by
  dsimp only [t118885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158328_ok,t158329_ok,t158330_ok]
  decide +kernel
def t118884 : CertTree := (.branch false t158325 [(3,t158326),(8,t158327)])
theorem t118884_ok : checkTreeNode 12 85 12 [1,2,11,0,6,10,8,7,0,4,5] [] [] t118884 = true := by
  dsimp only [t118884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158325_ok,t158326_ok,t158327_ok]
  decide +kernel
def t118883 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118883_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,8,7,0,4,5] [11] [] t118883 = true := by
  decide +kernel
def t118882 : CertTree := (.conflictDup 6 8 8 10)
theorem t118882_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,8,7,11,4,5] [] [] t118882 = true := by
  decide +kernel
def t118881 : CertTree := (.branch false t158322 [(2,t158323),(8,t158324)])
theorem t118881_ok : checkTreeNode 12 85 12 [1,2,0,10,6,11,8,7,0,4,5] [] [] t118881 = true := by
  dsimp only [t118881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158322_ok,t158323_ok,t158324_ok]
  decide +kernel
def t118880 : CertTree := (.branch false t158319 [(5,t158320),(8,t158321)])
theorem t118880_ok : checkTreeNode 12 85 12 [1,2,11,10,6,0,8,7,0,4,5] [] [] t118880 = true := by
  dsimp only [t118880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158319_ok,t158320_ok,t158321_ok]
  decide +kernel
def t118879 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118879_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,8,7,0,4,5] [11] [] t118879 = true := by
  decide +kernel
def t118878 : CertTree := (.conflictDup 6 8 8 10)
theorem t118878_ok : checkTreeNode 12 85 12 [1,2,10,0,6,0,8,7,11,4,5] [] [] t118878 = true := by
  decide +kernel
def t118877 : CertTree := (.advance 1 3 t158318)
theorem t118877_ok : checkTreeNode 12 85 12 [1,2,10,0,6,11,8,7,0,4,5] [] [] t118877 = true := by
  dsimp only [t118877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158318_ok]
  decide +kernel
def t118876 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t118876_ok : checkTreeNode 12 85 12 [1,2,10,11,6,0,8,7,0,4,5] [] [] t118876 = true := by
  decide +kernel
def t118875 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t118875_ok : checkTreeNode 12 85 12 [1,2,10,0,6,0,8,7,0,4,5] [11] [] t118875 = true := by
  decide +kernel
def t118874 : CertTree := (.conflictDup 5 7 7 9)
theorem t118874_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,10,7,11,4,5] [] [] t118874 = true := by
  decide +kernel
def t118873 : CertTree := (.conflictDup 3 5 6 8)
theorem t118873_ok : checkTreeNode 12 85 12 [1,2,0,11,6,8,10,7,0,4,5] [] [] t118873 = true := by
  decide +kernel
def t118872 : CertTree := (.conflictDup 0 3 4 6)
theorem t118872_ok : checkTreeNode 12 85 12 [1,2,11,0,6,8,10,7,0,4,5] [] [] t118872 = true := by
  decide +kernel
def t118871 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118871_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,10,7,0,4,5] [11] [] t118871 = true := by
  decide +kernel
def t118870 : CertTree := (.branch false t158315 [(2,t158316),(6,t158317)])
theorem t118870_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,0,7,11,4,5] [] [] t118870 = true := by
  dsimp only [t118870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158315_ok,t158316_ok,t158317_ok]
  decide +kernel
def t118869 : CertTree := (.branch false t158312 [(2,t158313),(8,t158314)])
theorem t118869_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,11,7,0,4,5] [] [] t118869 = true := by
  dsimp only [t118869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158312_ok,t158313_ok,t158314_ok]
  decide +kernel
def t118868 : CertTree := (.conflictDup 0 3 4 6)
theorem t118868_ok : checkTreeNode 12 85 12 [1,2,11,10,6,8,0,7,0,4,5] [] [] t118868 = true := by
  decide +kernel
def t118867 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118867_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,0,7,0,4,5] [11] [] t118867 = true := by
  decide +kernel
def t118866 : CertTree := (.branch false t158309 [(2,t158310),(5,t158311)])
theorem t118866_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,10,7,11,4,5] [] [] t118866 = true := by
  dsimp only [t118866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158309_ok,t158310_ok,t158311_ok]
  decide +kernel
def t118865 : CertTree := (.conflictDup 4 6 6 8)
theorem t118865_ok : checkTreeNode 12 85 12 [1,2,0,8,6,11,10,7,0,4,5] [] [] t118865 = true := by
  decide +kernel
def t118864 : CertTree := (.conflictDup 0 3 3 5)
theorem t118864_ok : checkTreeNode 12 85 12 [1,2,11,8,6,0,10,7,0,4,5] [] [] t118864 = true := by
  decide +kernel
def t118863 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118863_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,10,7,0,4,5] [11] [] t118863 = true := by
  decide +kernel
def t118862 : CertTree := (.branch false t158306 [(2,t158307),(6,t158308)])
theorem t118862_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,0,7,11,4,5] [] [] t118862 = true := by
  dsimp only [t118862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158306_ok,t158307_ok,t158308_ok]
  decide +kernel
def t118861 : CertTree := (.branch false t158303 [(2,t158304),(8,t158305)])
theorem t118861_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,11,7,0,4,5] [] [] t118861 = true := by
  dsimp only [t118861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158303_ok,t158304_ok,t158305_ok]
  decide +kernel
def t118860 : CertTree := (.conflictDup 0 3 3 5)
theorem t118860_ok : checkTreeNode 12 85 12 [1,2,11,8,6,10,0,7,0,4,5] [] [] t118860 = true := by
  decide +kernel
def t118859 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118859_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,0,7,0,4,5] [11] [] t118859 = true := by
  decide +kernel
def t81087 : CertTree := (.branch false t118965 [(2,t118966),(3,t118967),(6,t118968)])
theorem t81087_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,0,10,8,4,5] [] [] t81087 = true := by
  dsimp only [t81087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118965_ok,t118966_ok,t118967_ok,t118968_ok]
  decide +kernel
def t81086 : CertTree := (.branch false t118961 [(2,t118962),(3,t118963),(7,t118964)])
theorem t81086_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,10,0,8,4,5] [] [] t81086 = true := by
  dsimp only [t81086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118961_ok,t118962_ok,t118963_ok,t118964_ok]
  decide +kernel
def t81085 : CertTree := (.conflictDup 3 5 8 11)
theorem t81085_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,0,0,8,4,5] [] [] t81085 = true := by
  decide +kernel
def t81084 : CertTree := (.conflictDup 1 3 8 10)
theorem t81084_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,0,0,8,4,5] [] [] t81084 = true := by
  decide +kernel
def t81083 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t81083_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,0,0,8,4,5] [10] [] t81083 = true := by
  decide +kernel
def t81082 : CertTree := (.branch false t118957 [(2,t118958),(3,t118959),(6,t118960)])
theorem t81082_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,0,8,10,4,5] [] [] t81082 = true := by
  dsimp only [t81082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118957_ok,t118958_ok,t118959_ok,t118960_ok]
  decide +kernel
def t81081 : CertTree := (.branch false t118953 [(2,t118954),(3,t118955),(8,t118956)])
theorem t81081_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,10,8,0,4,5] [] [] t81081 = true := by
  dsimp only [t81081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118953_ok,t118954_ok,t118955_ok,t118956_ok]
  decide +kernel
def t81080 : CertTree := (.branch false t118949 [(2,t118950),(6,t118951),(8,t118952)])
theorem t81080_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,0,8,0,4,5] [] [] t81080 = true := by
  dsimp only [t81080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118949_ok,t118950_ok,t118951_ok,t118952_ok]
  decide +kernel
def t81079 : CertTree := (.conflictDup 0 3 4 6)
theorem t81079_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,0,8,0,4,5] [] [] t81079 = true := by
  decide +kernel
def t81078 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81078_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,0,8,0,4,5] [10] [] t81078 = true := by
  decide +kernel
def t81077 : CertTree := (.conflictDup 5 7 8 10)
theorem t81077_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,8,0,10,4,5] [] [] t81077 = true := by
  decide +kernel
def t81076 : CertTree := (.branch false t118945 [(2,t118946),(3,t118947),(8,t118948)])
theorem t81076_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,8,10,0,4,5] [] [] t81076 = true := by
  dsimp only [t81076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118945_ok,t118946_ok,t118947_ok,t118948_ok]
  decide +kernel
def t81075 : CertTree := (.branch false t118941 [(2,t118942),(7,t118943),(8,t118944)])
theorem t81075_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,8,0,0,4,5] [] [] t81075 = true := by
  dsimp only [t81075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118941_ok,t118942_ok,t118943_ok,t118944_ok]
  decide +kernel
def t81074 : CertTree := (.conflictDup 0 3 4 6)
theorem t81074_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,8,0,0,4,5] [] [] t81074 = true := by
  decide +kernel
def t81073 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t81073_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,8,0,0,4,5] [10] [] t81073 = true := by
  decide +kernel
def t81072 : CertTree := (.branch false t118937 [(2,t118938),(6,t118939),(7,t118940)])
theorem t81072_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,0,10,4,5] [] [] t81072 = true := by
  dsimp only [t81072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118937_ok,t118938_ok,t118939_ok,t118940_ok]
  decide +kernel
def t81071 : CertTree := (.branch false t118933 [(2,t118934),(6,t118935),(8,t118936)])
theorem t81071_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,10,0,4,5] [] [] t81071 = true := by
  dsimp only [t81071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118933_ok,t118934_ok,t118935_ok,t118936_ok]
  decide +kernel
def t81070 : CertTree := (.branch false t118929 [(2,t118930),(7,t118931),(8,t118932)])
theorem t81070_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,10,0,0,4,5] [] [] t81070 = true := by
  dsimp only [t81070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118929_ok,t118930_ok,t118931_ok,t118932_ok]
  decide +kernel
def t81069 : CertTree := (.conflictDup 0 3 4 6)
theorem t81069_ok : checkTreeNode 12 85 11 [1,2,10,8,7,6,0,0,0,4,5] [] [] t81069 = true := by
  decide +kernel
def t81068 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t81068_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,0,0,4,5] [10] [] t81068 = true := by
  decide +kernel
def t81067 : CertTree := (.branch false t118925 [(2,t118926),(4,t118927),(6,t118928)])
theorem t81067_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,10,8,4,5] [] [] t81067 = true := by
  dsimp only [t81067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118925_ok,t118926_ok,t118927_ok,t118928_ok]
  decide +kernel
def t81066 : CertTree := (.branch false t118921 [(2,t118922),(4,t118923),(7,t118924)])
theorem t81066_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,10,0,8,4,5] [] [] t81066 = true := by
  dsimp only [t81066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118921_ok,t118922_ok,t118923_ok,t118924_ok]
  decide +kernel
def t81065 : CertTree := (.conflictDup 3 5 8 11)
theorem t81065_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,0,0,8,4,5] [] [] t81065 = true := by
  decide +kernel
def t81064 : CertTree := (.conflictDup 2 4 8 11)
theorem t81064_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,0,0,8,4,5] [] [] t81064 = true := by
  decide +kernel
def t81063 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t81063_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,0,8,4,5] [10] [] t81063 = true := by
  decide +kernel
def t81062 : CertTree := (.branch false t118917 [(2,t118918),(4,t118919),(6,t118920)])
theorem t81062_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,8,10,4,5] [] [] t81062 = true := by
  dsimp only [t81062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118917_ok,t118918_ok,t118919_ok,t118920_ok]
  decide +kernel
def t81061 : CertTree := (.branch false t118913 [(2,t118914),(4,t118915),(8,t118916)])
theorem t81061_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,10,8,0,4,5] [] [] t81061 = true := by
  dsimp only [t81061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118913_ok,t118914_ok,t118915_ok,t118916_ok]
  decide +kernel
def t81060 : CertTree := (.branch false t118909 [(2,t118910),(6,t118911),(8,t118912)])
theorem t81060_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,0,8,0,4,5] [] [] t81060 = true := by
  dsimp only [t81060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118909_ok,t118910_ok,t118911_ok,t118912_ok]
  decide +kernel
def t81059 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t81059_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,0,8,0,4,5] [] [] t81059 = true := by
  decide +kernel
def t81058 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81058_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,8,0,4,5] [10] [] t81058 = true := by
  decide +kernel
def t81057 : CertTree := (.conflictDup 5 7 8 10)
theorem t81057_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,8,0,10,4,5] [] [] t81057 = true := by
  decide +kernel
def t81056 : CertTree := (.branch false t118905 [(2,t118906),(4,t118907),(8,t118908)])
theorem t81056_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,8,10,0,4,5] [] [] t81056 = true := by
  dsimp only [t81056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118905_ok,t118906_ok,t118907_ok,t118908_ok]
  decide +kernel
def t81055 : CertTree := (.branch false t118901 [(2,t118902),(7,t118903),(8,t118904)])
theorem t81055_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,8,0,0,4,5] [] [] t81055 = true := by
  dsimp only [t81055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118901_ok,t118902_ok,t118903_ok,t118904_ok]
  decide +kernel
def t81054 : CertTree := (.dual 10000 [(3333,p 0x548420314a),(3334,p 0x4c8420294a),(3333,p 0x4210)] [])
theorem t81054_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,8,0,0,4,5] [] [] t81054 = true := by
  decide +kernel
def t81053 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81053_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,8,0,0,4,5] [10] [] t81053 = true := by
  decide +kernel
def t81052 : CertTree := (.conflictDup 4 6 8 10)
theorem t81052_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,0,10,4,5] [] [] t81052 = true := by
  decide +kernel
def t81051 : CertTree := (.branch false t118897 [(2,t118898),(6,t118899),(8,t118900)])
theorem t81051_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,10,0,4,5] [] [] t81051 = true := by
  dsimp only [t81051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118897_ok,t118898_ok,t118899_ok,t118900_ok]
  decide +kernel
def t81050 : CertTree := (.branch false t118893 [(2,t118894),(7,t118895),(8,t118896)])
theorem t81050_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,10,0,0,4,5] [] [] t81050 = true := by
  dsimp only [t81050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118893_ok,t118894_ok,t118895_ok,t118896_ok]
  decide +kernel
def t81049 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t81049_ok : checkTreeNode 12 85 11 [1,2,10,7,8,6,0,0,0,4,5] [] [] t81049 = true := by
  decide +kernel
def t81048 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t81048_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,0,0,4,5] [10] [] t81048 = true := by
  decide +kernel
def t81047 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t81047_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,10,7,4,5] [] [] t81047 = true := by
  decide +kernel
def t81046 : CertTree := (.conflictDup 4 6 8 11)
theorem t81046_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,8,0,7,4,5] [] [] t81046 = true := by
  decide +kernel
def t81045 : CertTree := (.conflictDup 3 5 8 11)
theorem t81045_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,8,0,7,4,5] [] [] t81045 = true := by
  decide +kernel
def t81044 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t81044_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,8,0,7,4,5] [] [] t81044 = true := by
  decide +kernel
def t81043 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t81043_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,0,7,4,5] [10] [] t81043 = true := by
  decide +kernel
def t81042 : CertTree := (.advance 8 10 t118892)
theorem t81042_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,10,7,4,5] [] [] t81042 = true := by
  dsimp only [t81042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118892_ok]
  decide +kernel
def t81041 : CertTree := (.advance 8 10 t118891)
theorem t81041_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,10,0,7,4,5] [] [] t81041 = true := by
  dsimp only [t81041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118891_ok]
  decide +kernel
def t81040 : CertTree := (.conflictDup 4 6 8 11)
theorem t81040_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,0,0,7,4,5] [] [] t81040 = true := by
  decide +kernel
def t81039 : CertTree := (.dual 48 [(2,p 0xbae99062873103186),(1,p 0x5d34473143188),(2,p 0x5d14473143188),(3,p 0x2289e318a),(1,p 0x89e318c)] [])
theorem t81039_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,0,0,7,4,5] [] [] t81039 = true := by
  decide +kernel
def t81038 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t81038_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,0,7,4,5] [10] [] t81038 = true := by
  decide +kernel
def t81037 : CertTree := (.branch false t118887 [(2,t118888),(3,t118889),(5,t118890)])
theorem t81037_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,7,10,4,5] [] [] t81037 = true := by
  dsimp only [t81037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118887_ok,t118888_ok,t118889_ok,t118890_ok]
  decide +kernel
def t81036 : CertTree := (.branch false t118883 [(2,t118884),(3,t118885),(8,t118886)])
theorem t81036_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,8,7,0,4,5] [] [] t81036 = true := by
  dsimp only [t81036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118883_ok,t118884_ok,t118885_ok,t118886_ok]
  decide +kernel
def t81035 : CertTree := (.branch false t118879 [(2,t118880),(5,t118881),(8,t118882)])
theorem t81035_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,8,7,0,4,5] [] [] t81035 = true := by
  dsimp only [t81035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118879_ok,t118880_ok,t118881_ok,t118882_ok]
  decide +kernel
def t81034 : CertTree := (.branch false t118875 [(3,t118876),(5,t118877),(8,t118878)])
theorem t81034_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,8,7,0,4,5] [] [] t81034 = true := by
  dsimp only [t81034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118875_ok,t118876_ok,t118877_ok,t118878_ok]
  decide +kernel
def t81033 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81033_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,7,0,4,5] [10] [] t81033 = true := by
  decide +kernel
def t81032 : CertTree := (.conflictDup 4 6 8 10)
theorem t81032_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,0,7,10,4,5] [] [] t81032 = true := by
  decide +kernel
def t81031 : CertTree := (.branch false t118871 [(2,t118872),(3,t118873),(8,t118874)])
theorem t81031_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,10,7,0,4,5] [] [] t81031 = true := by
  dsimp only [t81031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118871_ok,t118872_ok,t118873_ok,t118874_ok]
  decide +kernel
def t81030 : CertTree := (.branch false t118867 [(2,t118868),(6,t118869),(8,t118870)])
theorem t81030_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,0,7,0,4,5] [] [] t81030 = true := by
  dsimp only [t81030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118867_ok,t118868_ok,t118869_ok,t118870_ok]
  decide +kernel
def t81029 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t81029_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,0,7,0,4,5] [] [] t81029 = true := by
  decide +kernel
def t81028 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81028_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,0,7,0,4,5] [10] [] t81028 = true := by
  decide +kernel
def t81027 : CertTree := (.conflictDup 3 5 8 10)
theorem t81027_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,7,10,4,5] [] [] t81027 = true := by
  decide +kernel
def t81026 : CertTree := (.branch false t118863 [(2,t118864),(5,t118865),(8,t118866)])
theorem t81026_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,10,7,0,4,5] [] [] t81026 = true := by
  dsimp only [t81026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118863_ok,t118864_ok,t118865_ok,t118866_ok]
  decide +kernel
def t81025 : CertTree := (.branch false t118859 [(2,t118860),(6,t118861),(8,t118862)])
theorem t81025_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,0,7,0,4,5] [] [] t81025 = true := by
  dsimp only [t81025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118859_ok,t118860_ok,t118861_ok,t118862_ok]
  decide +kernel
def t81024 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t81024_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,0,7,0,4,5] [] [] t81024 = true := by
  decide +kernel
def t81023 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81023_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,7,0,4,5] [10] [] t81023 = true := by
  decide +kernel
def t45413 : CertTree := (.branch false t81083 [(2,t81084),(3,t81085),(6,t81086),(7,t81087)])
theorem t45413_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,0,8,4,5] [] [] t45413 = true := by
  dsimp only [t45413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81083_ok,t81084_ok,t81085_ok,t81086_ok,t81087_ok]
  decide +kernel
def t45412 : CertTree := (.branch false t81078 [(2,t81079),(3,t81080),(6,t81081),(8,t81082)])
theorem t45412_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,8,0,4,5] [] [] t45412 = true := by
  dsimp only [t45412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81078_ok,t81079_ok,t81080_ok,t81081_ok,t81082_ok]
  decide +kernel
def t45411 : CertTree := (.branch false t81073 [(2,t81074),(3,t81075),(7,t81076),(8,t81077)])
theorem t45411_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,8,0,0,4,5] [] [] t45411 = true := by
  dsimp only [t45411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81073_ok,t81074_ok,t81075_ok,t81076_ok,t81077_ok]
  decide +kernel
def t45410 : CertTree := (.branch false t81068 [(2,t81069),(6,t81070),(7,t81071),(8,t81072)])
theorem t45410_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,0,0,4,5] [] [] t45410 = true := by
  dsimp only [t45410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81068_ok,t81069_ok,t81070_ok,t81071_ok,t81072_ok]
  decide +kernel
def t45409 : CertTree := (.branch false t81063 [(2,t81064),(4,t81065),(6,t81066),(7,t81067)])
theorem t45409_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,0,8,4,5] [] [] t45409 = true := by
  dsimp only [t45409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81063_ok,t81064_ok,t81065_ok,t81066_ok,t81067_ok]
  decide +kernel
def t45408 : CertTree := (.branch false t81058 [(2,t81059),(4,t81060),(6,t81061),(8,t81062)])
theorem t45408_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,8,0,4,5] [] [] t45408 = true := by
  dsimp only [t45408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81058_ok,t81059_ok,t81060_ok,t81061_ok,t81062_ok]
  decide +kernel
def t45407 : CertTree := (.branch false t81053 [(2,t81054),(4,t81055),(7,t81056),(8,t81057)])
theorem t45407_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,0,0,4,5] [] [] t45407 = true := by
  dsimp only [t45407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81053_ok,t81054_ok,t81055_ok,t81056_ok,t81057_ok]
  decide +kernel
def t45406 : CertTree := (.branch false t81048 [(2,t81049),(6,t81050),(7,t81051),(8,t81052)])
theorem t45406_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,0,0,4,5] [] [] t45406 = true := by
  dsimp only [t45406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81048_ok,t81049_ok,t81050_ok,t81051_ok,t81052_ok]
  decide +kernel
def t45405 : CertTree := (.branch false t81043 [(2,t81044),(3,t81045),(5,t81046),(7,t81047)])
theorem t45405_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,0,7,4,5] [] [] t45405 = true := by
  dsimp only [t45405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81043_ok,t81044_ok,t81045_ok,t81046_ok,t81047_ok]
  decide +kernel
def t45404 : CertTree := (.branch false t81038 [(2,t81039),(5,t81040),(6,t81041),(7,t81042)])
theorem t45404_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,0,7,4,5] [] [] t45404 = true := by
  dsimp only [t45404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81038_ok,t81039_ok,t81040_ok,t81041_ok,t81042_ok]
  decide +kernel
def t45403 : CertTree := (.branch false t81033 [(2,t81034),(3,t81035),(5,t81036),(8,t81037)])
theorem t45403_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,7,0,4,5] [] [] t45403 = true := by
  dsimp only [t45403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81033_ok,t81034_ok,t81035_ok,t81036_ok,t81037_ok]
  decide +kernel
def t45402 : CertTree := (.branch false t81028 [(2,t81029),(3,t81030),(6,t81031),(8,t81032)])
theorem t45402_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,7,0,4,5] [] [] t45402 = true := by
  dsimp only [t45402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81028_ok,t81029_ok,t81030_ok,t81031_ok,t81032_ok]
  decide +kernel
def t45401 : CertTree := (.branch false t81023 [(2,t81024),(5,t81025),(6,t81026),(8,t81027)])
theorem t45401_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,7,0,4,5] [] [] t45401 = true := by
  dsimp only [t45401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81023_ok,t81024_ok,t81025_ok,t81026_ok,t81027_ok]
  decide +kernel
def t23072 : CertTree := (.advance 9 11 t45413)
theorem t23072_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,0,8,4,5] [] [] t23072 = true := by
  dsimp only [t23072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45413_ok]
  decide +kernel
def t23071 : CertTree := (.advance 9 11 t45412)
theorem t23071_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,8,0,4,5] [] [] t23071 = true := by
  dsimp only [t23071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45412_ok]
  decide +kernel
def t23070 : CertTree := (.advance 9 11 t45411)
theorem t23070_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,8,0,0,4,5] [] [] t23070 = true := by
  dsimp only [t23070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45411_ok]
  decide +kernel
def t23069 : CertTree := (.advance 9 11 t45410)
theorem t23069_ok : checkTreeNode 12 85 9 [1,2,0,8,7,6,0,0,0,4,5] [] [] t23069 = true := by
  dsimp only [t23069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45410_ok]
  decide +kernel
def t23068 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t23068_ok : checkTreeNode 12 85 9 [1,2,8,0,7,6,0,0,0,4,5] [] [] t23068 = true := by
  decide +kernel
def t23067 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t23067_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,0,0,4,5] [8] [] t23067 = true := by
  decide +kernel
def t23066 : CertTree := (.advance 9 11 t45409)
theorem t23066_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,0,8,4,5] [] [] t23066 = true := by
  dsimp only [t23066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45409_ok]
  decide +kernel
def t23065 : CertTree := (.advance 9 11 t45408)
theorem t23065_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,8,0,4,5] [] [] t23065 = true := by
  dsimp only [t23065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45408_ok]
  decide +kernel
def t23064 : CertTree := (.advance 9 11 t45407)
theorem t23064_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,8,0,0,4,5] [] [] t23064 = true := by
  dsimp only [t23064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45407_ok]
  decide +kernel
def t23063 : CertTree := (.advance 9 11 t45406)
theorem t23063_ok : checkTreeNode 12 85 9 [1,2,0,7,8,6,0,0,0,4,5] [] [] t23063 = true := by
  dsimp only [t23063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45406_ok]
  decide +kernel
def t23062 : CertTree := (.dual 10001 [(909,p 0x2eba641cc3c62902946),(455,p 0x174d120e61a3148),(454,p 0x174511ce61a2948),(455,p 0x134511ce61a2948)] [])
theorem t23062_ok : checkTreeNode 12 85 9 [1,2,8,7,0,6,0,0,0,4,5] [] [] t23062 = true := by
  decide +kernel
def t23061 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t23061_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,0,0,4,5] [8] [] t23061 = true := by
  decide +kernel
def t23060 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t23060_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,8,7,4,5] [] [] t23060 = true := by
  decide +kernel
def t23059 : CertTree := (.advance 9 11 t45405)
theorem t23059_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,0,7,4,5] [] [] t23059 = true := by
  dsimp only [t23059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45405_ok]
  decide +kernel
def t23058 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t23058_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,0,7,4,5] [] [] t23058 = true := by
  decide +kernel
def t23057 : CertTree := (.advance 9 11 t45404)
theorem t23057_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,0,7,4,5] [] [] t23057 = true := by
  dsimp only [t23057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45404_ok]
  decide +kernel
def t23056 : CertTree := (.conflictDup 0 3 8 10)
theorem t23056_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,0,7,4,5] [] [] t23056 = true := by
  decide +kernel
def t23055 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t23055_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,0,7,4,5] [8] [] t23055 = true := by
  decide +kernel
def t23054 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t23054_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,7,8,4,5] [] [] t23054 = true := by
  decide +kernel
def t23053 : CertTree := (.advance 9 11 t45403)
theorem t23053_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,7,0,4,5] [] [] t23053 = true := by
  dsimp only [t23053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45403_ok]
  decide +kernel
def t23052 : CertTree := (.advance 9 11 t45402)
theorem t23052_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,7,0,4,5] [] [] t23052 = true := by
  dsimp only [t23052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45402_ok]
  decide +kernel
def t23051 : CertTree := (.advance 9 11 t45401)
theorem t23051_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,7,0,4,5] [] [] t23051 = true := by
  dsimp only [t23051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45401_ok]
  decide +kernel
def t23050 : CertTree := (.dual 9 [(1,p 0xb96941344831468a41852082902),(2,p 0x25291e318c)] [])
theorem t23050_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,7,0,4,5] [] [] t23050 = true := by
  decide +kernel
def t23049 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t23049_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,7,0,4,5] [8] [] t23049 = true := by
  decide +kernel
def t11186 : CertTree := (.branch false t23067 [(2,t23068),(3,t23069),(6,t23070),(7,t23071),(8,t23072)])
theorem t11186_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,0,0,0,4,5] [] [] t11186 = true := by
  dsimp only [t11186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23067_ok,t23068_ok,t23069_ok,t23070_ok,t23071_ok,t23072_ok]
  decide +kernel
def t11185 : CertTree := (.branch false t23061 [(2,t23062),(4,t23063),(6,t23064),(7,t23065),(8,t23066)])
theorem t11185_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,0,0,0,4,5] [] [] t11185 = true := by
  dsimp only [t11185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23061_ok,t23062_ok,t23063_ok,t23064_ok,t23065_ok,t23066_ok]
  decide +kernel
def t11184 : CertTree := (.conflictDup 1 3 9 11)
theorem t11184_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,0,0,0,4,5] [] [] t11184 = true := by
  decide +kernel
def t11183 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t11183_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,0,0,4,5] [7] [] t11183 = true := by
  decide +kernel
def t11182 : CertTree := (.branch false t23055 [(2,t23056),(3,t23057),(5,t23058),(6,t23059),(7,t23060)])
theorem t11182_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,7,4,5] [] [] t11182 = true := by
  dsimp only [t11182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23055_ok,t23056_ok,t23057_ok,t23058_ok,t23059_ok,t23060_ok]
  decide +kernel
def t11181 : CertTree := (.branch false t23049 [(2,t23050),(3,t23051),(5,t23052),(6,t23053),(8,t23054)])
theorem t11181_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,7,0,4,5] [] [] t11181 = true := by
  dsimp only [t11181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23049_ok,t23050_ok,t23051_ok,t23052_ok,t23053_ok,t23054_ok]
  decide +kernel
end Pure12L85
