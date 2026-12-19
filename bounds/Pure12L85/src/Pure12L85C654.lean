import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180448 : CertTree := (.conflictDup 4 7 7 9)
theorem t180448_ok : checkTreeNode 12 85 13 [2,1,0,10,6,9,5,8,12,7,4] [] [] t180448 = true := by
  decide +kernel
def t180447 : CertTree := (.conflictDup 1 3 6 8)
theorem t180447_ok : checkTreeNode 12 85 13 [2,1,12,10,6,9,5,8,0,7,4] [] [] t180447 = true := by
  decide +kernel
def t180446 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180446_ok : checkTreeNode 12 85 13 [2,1,0,10,6,9,5,8,0,7,4] [12] [] t180446 = true := by
  decide +kernel
def t180445 : CertTree := (.conflictDup 6 8 8 10)
theorem t180445_ok : checkTreeNode 12 85 13 [2,1,0,9,6,8,5,12,10,7,4] [] [] t180445 = true := by
  decide +kernel
def t180444 : CertTree := (.conflictDup 2 4 8 11)
theorem t180444_ok : checkTreeNode 12 85 13 [2,1,12,9,6,8,5,0,10,7,4] [] [] t180444 = true := by
  decide +kernel
def t180443 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180443_ok : checkTreeNode 12 85 13 [2,1,0,9,6,8,5,0,10,7,4] [12] [] t180443 = true := by
  decide +kernel
def t180442 : CertTree := (.conflictDup 6 8 8 10)
theorem t180442_ok : checkTreeNode 12 85 13 [2,1,8,0,6,0,5,12,7,10,4] [] [] t180442 = true := by
  decide +kernel
def t180441 : CertTree := (.conflictDup 5 7 8 10)
theorem t180441_ok : checkTreeNode 12 85 13 [2,1,8,0,6,12,5,0,7,10,4] [] [] t180441 = true := by
  decide +kernel
def t180440 : CertTree := (.conflictDup 1 4 8 11)
theorem t180440_ok : checkTreeNode 12 85 13 [2,1,8,12,6,0,5,0,7,10,4] [] [] t180440 = true := by
  decide +kernel
def t180439 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t180439_ok : checkTreeNode 12 85 13 [2,1,8,0,6,0,5,0,7,10,4] [12] [] t180439 = true := by
  decide +kernel
def t180438 : CertTree := (.conflictDup 4 6 9 11)
theorem t180438_ok : checkTreeNode 12 85 13 [2,1,8,0,6,10,5,0,7,12,4] [] [] t180438 = true := by
  decide +kernel
def t180437 : CertTree := (.dual 11 [(2,p 0x5cb52458841842082102),(1,p 0x5ca5242108)] [])
theorem t180437_ok : checkTreeNode 12 85 13 [2,1,8,0,6,10,5,12,7,0,4] [] [] t180437 = true := by
  decide +kernel
def t180436 : CertTree := (.conflictDup 1 4 4 7)
theorem t180436_ok : checkTreeNode 12 85 13 [2,1,8,12,6,10,5,0,7,0,4] [] [] t180436 = true := by
  decide +kernel
def t180435 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t180435_ok : checkTreeNode 12 85 13 [2,1,8,0,6,10,5,0,7,0,4] [12] [] t180435 = true := by
  decide +kernel
def t148909 : CertTree := (.branch false t180446 [(2,t180447),(8,t180448)])
theorem t148909_ok : checkTreeNode 12 85 12 [2,1,0,10,6,9,5,8,0,7,4] [] [] t148909 = true := by
  dsimp only [t148909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180446_ok,t180447_ok,t180448_ok]
  decide +kernel
def t148908 : CertTree := (.branch false t180443 [(2,t180444),(7,t180445)])
theorem t148908_ok : checkTreeNode 12 85 12 [2,1,0,9,6,8,5,0,10,7,4] [] [] t148908 = true := by
  dsimp only [t148908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180443_ok,t180444_ok,t180445_ok]
  decide +kernel
def t148907 : CertTree := (.branch false t180439 [(3,t180440),(5,t180441),(7,t180442)])
theorem t148907_ok : checkTreeNode 12 85 12 [2,1,8,0,6,0,5,0,7,10,4] [] [] t148907 = true := by
  dsimp only [t148907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180439_ok,t180440_ok,t180441_ok,t180442_ok]
  decide +kernel
def t148906 : CertTree := (.branch false t180435 [(3,t180436),(7,t180437),(9,t180438)])
theorem t148906_ok : checkTreeNode 12 85 12 [2,1,8,0,6,10,5,0,7,0,4] [] [] t148906 = true := by
  dsimp only [t148906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180435_ok,t180436_ok,t180437_ok,t180438_ok]
  decide +kernel
def t109482 : CertTree := (.conflictDup 5 7 8 10)
theorem t109482_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,5,9,8,7,4] [] [] t109482 = true := by
  decide +kernel
def t109481 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t109481_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,5,9,8,7,4] [] [] t109481 = true := by
  decide +kernel
def t109480 : CertTree := (.conflictDup 1 3 9 11)
theorem t109480_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,5,9,8,7,4] [] [] t109480 = true := by
  decide +kernel
def t109479 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109479_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,5,9,8,7,4] [10] [] t109479 = true := by
  decide +kernel
def t109478 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t109478_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,5,8,10,7,4] [] [] t109478 = true := by
  decide +kernel
def t109477 : CertTree := (.advance 9 11 t148909)
theorem t109477_ok : checkTreeNode 12 85 11 [2,1,0,10,6,9,5,8,0,7,4] [] [] t109477 = true := by
  dsimp only [t109477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148909_ok]
  decide +kernel
def t109476 : CertTree := (.conflictDup 1 3 9 11)
theorem t109476_ok : checkTreeNode 12 85 11 [2,1,10,0,6,9,5,8,0,7,4] [] [] t109476 = true := by
  decide +kernel
def t109475 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109475_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,5,8,0,7,4] [10] [] t109475 = true := by
  decide +kernel
def t109474 : CertTree := (.conflictDup 4 7 7 9)
theorem t109474_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,5,10,9,7,4] [] [] t109474 = true := by
  decide +kernel
def t109473 : CertTree := (.conflictDup 3 5 8 10)
theorem t109473_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,5,0,9,7,4] [] [] t109473 = true := by
  decide +kernel
def t109472 : CertTree := (.conflictDup 1 3 9 11)
theorem t109472_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,5,0,9,7,4] [] [] t109472 = true := by
  decide +kernel
def t109471 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t109471_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,5,0,9,7,4] [10] [] t109471 = true := by
  decide +kernel
def t109470 : CertTree := (.advance 9 11 t148908)
theorem t109470_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,5,0,10,7,4] [] [] t109470 = true := by
  dsimp only [t109470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148908_ok]
  decide +kernel
def t109469 : CertTree := (.conflictDup 3 5 6 8)
theorem t109469_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,5,10,0,7,4] [] [] t109469 = true := by
  decide +kernel
def t109468 : CertTree := (.conflictDup 1 3 9 11)
theorem t109468_ok : checkTreeNode 12 85 11 [2,1,10,9,6,8,5,0,0,7,4] [] [] t109468 = true := by
  decide +kernel
def t109467 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t109467_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,5,0,0,7,4] [10] [] t109467 = true := by
  decide +kernel
def t109466 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t109466_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,5,10,9,7,4] [] [] t109466 = true := by
  decide +kernel
def t109465 : CertTree := (.conflictDup 4 6 8 10)
theorem t109465_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,5,0,9,7,4] [] [] t109465 = true := by
  decide +kernel
def t109464 : CertTree := (.conflictDup 1 3 9 11)
theorem t109464_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,5,0,9,7,4] [] [] t109464 = true := by
  decide +kernel
def t109463 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109463_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,5,0,9,7,4] [10] [] t109463 = true := by
  decide +kernel
def t109462 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t109462_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,5,10,7,9,4] [] [] t109462 = true := by
  decide +kernel
def t109461 : CertTree := (.conflictDup 4 6 8 10)
theorem t109461_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,5,0,7,9,4] [] [] t109461 = true := by
  decide +kernel
def t109460 : CertTree := (.conflictDup 0 3 9 11)
theorem t109460_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,5,0,7,9,4] [] [] t109460 = true := by
  decide +kernel
def t109459 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109459_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,5,0,7,9,4] [10] [] t109459 = true := by
  decide +kernel
def t109458 : CertTree := (.advance 0 3 t148907)
theorem t109458_ok : checkTreeNode 12 85 11 [2,1,8,0,6,0,5,0,7,10,4] [] [] t109458 = true := by
  dsimp only [t109458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148907_ok]
  decide +kernel
def t109457 : CertTree := (.dual 9 [(1,p 0xb96a48b520528e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t109457_ok : checkTreeNode 12 85 11 [2,1,8,0,6,0,5,10,7,0,4] [] [] t109457 = true := by
  decide +kernel
def t109456 : CertTree := (.advance 0 3 t148906)
theorem t109456_ok : checkTreeNode 12 85 11 [2,1,8,0,6,10,5,0,7,0,4] [] [] t109456 = true := by
  dsimp only [t109456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148906_ok]
  decide +kernel
def t109455 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t109455_ok : checkTreeNode 12 85 11 [2,1,8,10,6,0,5,0,7,0,4] [] [] t109455 = true := by
  decide +kernel
def t109454 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t109454_ok : checkTreeNode 12 85 11 [2,1,8,0,6,0,5,0,7,0,4] [10] [] t109454 = true := by
  decide +kernel
def t109453 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t109453_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,5,10,9,8,4] [] [] t109453 = true := by
  decide +kernel
def t109452 : CertTree := (.conflictDup 4 7 8 11)
theorem t109452_ok : checkTreeNode 12 85 11 [2,1,0,7,6,10,5,0,9,8,4] [] [] t109452 = true := by
  decide +kernel
def t109451 : CertTree := (.conflictDup 2 4 8 10)
theorem t109451_ok : checkTreeNode 12 85 11 [2,1,10,7,6,0,5,0,9,8,4] [] [] t109451 = true := by
  decide +kernel
def t109450 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109450_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,5,0,9,8,4] [10] [] t109450 = true := by
  decide +kernel
def t109449 : CertTree := (.conflictDup 3 6 8 11)
theorem t109449_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,5,0,10,8,4] [] [] t109449 = true := by
  decide +kernel
def t109448 : CertTree := (.conflictDup 4 6 6 8)
theorem t109448_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,5,10,0,8,4] [] [] t109448 = true := by
  decide +kernel
def t109447 : CertTree := (.conflictDup 0 4 4 7)
theorem t109447_ok : checkTreeNode 12 85 11 [2,1,10,7,6,9,5,0,0,8,4] [] [] t109447 = true := by
  decide +kernel
def t109446 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t109446_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,5,0,0,8,4] [10] [] t109446 = true := by
  decide +kernel
def t71659 : CertTree := (.branch false t109479 [(2,t109480),(3,t109481),(5,t109482)])
theorem t71659_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,5,9,8,7,4] [] [] t71659 = true := by
  dsimp only [t71659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109479_ok,t109480_ok,t109481_ok,t109482_ok]
  decide +kernel
def t71658 : CertTree := (.conflictDup 4 6 8 10)
theorem t71658_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,5,0,8,7,4] [] [] t71658 = true := by
  decide +kernel
def t71657 : CertTree := (.conflictDup 3 5 8 10)
theorem t71657_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,5,0,8,7,4] [] [] t71657 = true := by
  decide +kernel
def t71656 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t71656_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,5,0,8,7,4] [] [] t71656 = true := by
  decide +kernel
def t71655 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71655_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,5,0,8,7,4] [9] [] t71655 = true := by
  decide +kernel
def t71654 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71654_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,5,8,9,7,4] [] [] t71654 = true := by
  decide +kernel
def t71653 : CertTree := (.branch false t109475 [(2,t109476),(3,t109477),(8,t109478)])
theorem t71653_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,5,8,0,7,4] [] [] t71653 = true := by
  dsimp only [t71653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109475_ok,t109476_ok,t109477_ok,t109478_ok]
  decide +kernel
def t71652 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t71652_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,5,8,0,7,4] [] [] t71652 = true := by
  decide +kernel
def t71651 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x4a523463142108),(1,p 0x94a4318c)] [])
theorem t71651_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,5,8,0,7,4] [] [] t71651 = true := by
  decide +kernel
def t71650 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71650_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,5,8,0,7,4] [9] [] t71650 = true := by
  decide +kernel
def t71649 : CertTree := (.branch false t109471 [(2,t109472),(3,t109473),(7,t109474)])
theorem t71649_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,5,0,9,7,4] [] [] t71649 = true := by
  dsimp only [t71649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109471_ok,t109472_ok,t109473_ok,t109474_ok]
  decide +kernel
def t71648 : CertTree := (.conflictDup 4 6 6 8)
theorem t71648_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,5,9,0,7,4] [] [] t71648 = true := by
  decide +kernel
def t71647 : CertTree := (.branch false t109467 [(2,t109468),(7,t109469),(8,t109470)])
theorem t71647_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,5,0,0,7,4] [] [] t71647 = true := by
  dsimp only [t71647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109467_ok,t109468_ok,t109469_ok,t109470_ok]
  decide +kernel
def t71646 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t71646_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,5,0,0,7,4] [] [] t71646 = true := by
  decide +kernel
def t71645 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t71645_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,5,0,0,7,4] [9] [] t71645 = true := by
  decide +kernel
def t71644 : CertTree := (.branch false t109463 [(2,t109464),(5,t109465),(7,t109466)])
theorem t71644_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,5,0,9,7,4] [] [] t71644 = true := by
  dsimp only [t71644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109463_ok,t109464_ok,t109465_ok,t109466_ok]
  decide +kernel
def t71643 : CertTree := (.conflictDup 3 5 6 8)
theorem t71643_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,5,9,0,7,4] [] [] t71643 = true := by
  decide +kernel
def t71642 : CertTree := (.conflictDup 3 5 5 7)
theorem t71642_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,5,0,0,7,4] [] [] t71642 = true := by
  decide +kernel
def t71641 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t71641_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,5,0,0,7,4] [] [] t71641 = true := by
  decide +kernel
def t71640 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t71640_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,5,0,0,7,4] [9] [] t71640 = true := by
  decide +kernel
def t71639 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71639_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,5,9,7,8,4] [] [] t71639 = true := by
  decide +kernel
def t71638 : CertTree := (.conflictDup 4 6 8 10)
theorem t71638_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,5,0,7,8,4] [] [] t71638 = true := by
  decide +kernel
def t71637 : CertTree := (.conflictDup 3 5 8 10)
theorem t71637_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,5,0,7,8,4] [] [] t71637 = true := by
  decide +kernel
def t71636 : CertTree := (.conflictDup 0 3 9 11)
theorem t71636_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,5,0,7,8,4] [] [] t71636 = true := by
  decide +kernel
def t71635 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71635_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,5,0,7,8,4] [9] [] t71635 = true := by
  decide +kernel
def t71634 : CertTree := (.conflictDup 5 7 9 11)
theorem t71634_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,5,0,7,9,4] [] [] t71634 = true := by
  decide +kernel
def t71633 : CertTree := (.conflictDup 4 6 6 8)
theorem t71633_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,5,9,7,0,4] [] [] t71633 = true := by
  decide +kernel
def t71632 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t71632_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,5,0,7,0,4] [] [] t71632 = true := by
  decide +kernel
def t71631 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t71631_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,5,0,7,0,4] [] [] t71631 = true := by
  decide +kernel
def t71630 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71630_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,5,0,7,0,4] [9] [] t71630 = true := by
  decide +kernel
def t71629 : CertTree := (.branch false t109459 [(2,t109460),(5,t109461),(7,t109462)])
theorem t71629_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,5,0,7,9,4] [] [] t71629 = true := by
  dsimp only [t71629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109459_ok,t109460_ok,t109461_ok,t109462_ok]
  decide +kernel
def t71628 : CertTree := (.conflictDup 3 5 6 8)
theorem t71628_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,5,9,7,0,4] [] [] t71628 = true := by
  decide +kernel
def t71627 : CertTree := (.conflictDup 3 5 5 7)
theorem t71627_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,5,0,7,0,4] [] [] t71627 = true := by
  decide +kernel
def t71626 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t71626_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,5,0,7,0,4] [] [] t71626 = true := by
  decide +kernel
def t71625 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t71625_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,5,0,7,0,4] [9] [] t71625 = true := by
  decide +kernel
def t71624 : CertTree := (.branch false t109454 [(3,t109455),(5,t109456),(7,t109457),(9,t109458)])
theorem t71624_ok : checkTreeNode 12 85 10 [2,1,8,0,6,0,5,0,7,0,4] [] [] t71624 = true := by
  dsimp only [t71624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109454_ok,t109455_ok,t109456_ok,t109457_ok,t109458_ok]
  decide +kernel
def t71623 : CertTree := (.conflictDup 4 6 9 11)
theorem t71623_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,5,0,8,9,4] [] [] t71623 = true := by
  decide +kernel
def t71622 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71622_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,5,9,8,0,4] [] [] t71622 = true := by
  decide +kernel
def t71621 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t71621_ok : checkTreeNode 12 85 10 [2,1,0,9,6,7,5,0,8,0,4] [] [] t71621 = true := by
  decide +kernel
def t71620 : CertTree := (.conflictDup 0 3 5 7)
theorem t71620_ok : checkTreeNode 12 85 10 [2,1,9,0,6,7,5,0,8,0,4] [] [] t71620 = true := by
  decide +kernel
def t71619 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71619_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,5,0,8,0,4] [9] [] t71619 = true := by
  decide +kernel
def t71618 : CertTree := (.branch false t109450 [(2,t109451),(5,t109452),(7,t109453)])
theorem t71618_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,5,0,9,8,4] [] [] t71618 = true := by
  dsimp only [t71618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109450_ok,t109451_ok,t109452_ok,t109453_ok]
  decide +kernel
def t71617 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t71617_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,5,9,0,8,4] [] [] t71617 = true := by
  decide +kernel
def t71616 : CertTree := (.branch false t109446 [(2,t109447),(7,t109448),(8,t109449)])
theorem t71616_ok : checkTreeNode 12 85 10 [2,1,0,7,6,9,5,0,0,8,4] [] [] t71616 = true := by
  dsimp only [t71616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109446_ok,t109447_ok,t109448_ok,t109449_ok]
  decide +kernel
def t71615 : CertTree := (.conflictDup 0 3 9 11)
theorem t71615_ok : checkTreeNode 12 85 10 [2,1,9,7,6,0,5,0,0,8,4] [] [] t71615 = true := by
  decide +kernel
def t71614 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t71614_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,5,0,0,8,4] [9] [] t71614 = true := by
  decide +kernel
def t71613 : CertTree := (.conflictDup 3 5 9 11)
theorem t71613_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,5,0,8,9,4] [] [] t71613 = true := by
  decide +kernel
def t71612 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t71612_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,5,9,8,0,4] [] [] t71612 = true := by
  decide +kernel
def t71611 : CertTree := (.dual 10000 [(741,p 0x5cb524b948389418420a2c518828c2),(370,p 0x2e5a925c941c420c2c518828c2)] [])
theorem t71611_ok : checkTreeNode 12 85 10 [2,1,0,7,6,9,5,0,8,0,4] [] [] t71611 = true := by
  decide +kernel
def t71610 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t71610_ok : checkTreeNode 12 85 10 [2,1,9,7,6,0,5,0,8,0,4] [] [] t71610 = true := by
  decide +kernel
def t71609 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t71609_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,5,0,8,0,4] [9] [] t71609 = true := by
  decide +kernel
def t38463 : CertTree := (.branch false t71655 [(2,t71656),(3,t71657),(5,t71658),(7,t71659)])
theorem t38463_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,0,8,7,4] [] [] t38463 = true := by
  dsimp only [t38463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71655_ok,t71656_ok,t71657_ok,t71658_ok,t71659_ok]
  decide +kernel
def t38462 : CertTree := (.branch false t71650 [(2,t71651),(3,t71652),(5,t71653),(8,t71654)])
theorem t38462_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,8,0,7,4] [] [] t38462 = true := by
  dsimp only [t38462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71650_ok,t71651_ok,t71652_ok,t71653_ok,t71654_ok]
  decide +kernel
def t38461 : CertTree := (.branch false t71645 [(2,t71646),(3,t71647),(7,t71648),(8,t71649)])
theorem t38461_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,5,0,0,7,4] [] [] t38461 = true := by
  dsimp only [t38461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71645_ok,t71646_ok,t71647_ok,t71648_ok,t71649_ok]
  decide +kernel
def t38460 : CertTree := (.branch false t71640 [(2,t71641),(5,t71642),(7,t71643),(8,t71644)])
theorem t38460_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,5,0,0,7,4] [] [] t38460 = true := by
  dsimp only [t38460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71640_ok,t71641_ok,t71642_ok,t71643_ok,t71644_ok]
  decide +kernel
def t38459 : CertTree := (.conflictDup 0 3 9 11)
theorem t38459_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,5,0,0,7,4] [] [] t38459 = true := by
  decide +kernel
def t38458 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t38458_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,0,0,7,4] [8] [] t38458 = true := by
  decide +kernel
def t38457 : CertTree := (.branch false t71635 [(2,t71636),(3,t71637),(5,t71638),(7,t71639)])
theorem t38457_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,0,7,8,4] [] [] t38457 = true := by
  dsimp only [t38457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71635_ok,t71636_ok,t71637_ok,t71638_ok,t71639_ok]
  decide +kernel
def t38456 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38456_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,8,7,0,4] [] [] t38456 = true := by
  decide +kernel
def t38455 : CertTree := (.branch false t71630 [(2,t71631),(3,t71632),(7,t71633),(9,t71634)])
theorem t38455_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,5,0,7,0,4] [] [] t38455 = true := by
  dsimp only [t38455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71630_ok,t71631_ok,t71632_ok,t71633_ok,t71634_ok]
  decide +kernel
def t38454 : CertTree := (.branch false t71625 [(2,t71626),(5,t71627),(7,t71628),(9,t71629)])
theorem t38454_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,5,0,7,0,4] [] [] t38454 = true := by
  dsimp only [t38454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71625_ok,t71626_ok,t71627_ok,t71628_ok,t71629_ok]
  decide +kernel
def t38453 : CertTree := (.advance 1 3 t71624)
theorem t38453_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,5,0,7,0,4] [] [] t38453 = true := by
  dsimp only [t38453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71624_ok]
  decide +kernel
def t38452 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t38452_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,0,7,0,4] [8] [] t38452 = true := by
  decide +kernel
def t38451 : CertTree := (.conflictDup 6 8 9 11)
theorem t38451_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,7,0,8,4] [] [] t38451 = true := by
  decide +kernel
def t38450 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38450_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,7,8,0,4] [] [] t38450 = true := by
  decide +kernel
def t38449 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38449_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,5,7,0,0,4] [] [] t38449 = true := by
  decide +kernel
def t38448 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38448_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,5,7,0,0,4] [] [] t38448 = true := by
  decide +kernel
def t38447 : CertTree := (.dual 10003 [(263,p 0x175cb4a0524e4c831468a41852082902),(790,p 0x175cb4a0524e44831468a41852082902),(526,p 0x2e4a523c63142108),(789,p 0x5c94a4318c)] [])
theorem t38447_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,5,7,0,0,4] [] [] t38447 = true := by
  decide +kernel
def t38446 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t38446_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,5,7,0,0,4] [8] [] t38446 = true := by
  decide +kernel
def t38445 : CertTree := (.conflictDup 5 7 9 11)
theorem t38445_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,5,0,0,8,4] [] [] t38445 = true := by
  decide +kernel
def t38444 : CertTree := (.branch false t71619 [(2,t71620),(3,t71621),(7,t71622),(9,t71623)])
theorem t38444_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,5,0,8,0,4] [] [] t38444 = true := by
  dsimp only [t38444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71619_ok,t71620_ok,t71621_ok,t71622_ok,t71623_ok]
  decide +kernel
def t38443 : CertTree := (.conflictDup 4 6 6 8)
theorem t38443_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,5,8,0,0,4] [] [] t38443 = true := by
  decide +kernel
def t38442 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38442_ok : checkTreeNode 12 85 9 [2,1,0,8,6,7,5,0,0,0,4] [] [] t38442 = true := by
  decide +kernel
def t38441 : CertTree := (.dual 16 [(1,p 0x175d3250710830841478a41852082902),(1,p 0x5d744841c2908),(4,p 0x5d344841c2108)] [])
theorem t38441_ok : checkTreeNode 12 85 9 [2,1,8,0,6,7,5,0,0,0,4] [] [] t38441 = true := by
  decide +kernel
def t38440 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t38440_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,5,0,0,0,4] [8] [] t38440 = true := by
  decide +kernel
def t38439 : CertTree := (.branch false t71614 [(2,t71615),(5,t71616),(7,t71617),(8,t71618)])
theorem t38439_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,5,0,0,8,4] [] [] t38439 = true := by
  dsimp only [t38439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71614_ok,t71615_ok,t71616_ok,t71617_ok,t71618_ok]
  decide +kernel
def t38438 : CertTree := (.branch false t71609 [(2,t71610),(5,t71611),(7,t71612),(9,t71613)])
theorem t38438_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,5,0,8,0,4] [] [] t38438 = true := by
  dsimp only [t38438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71609_ok,t71610_ok,t71611_ok,t71612_ok,t71613_ok]
  decide +kernel
def t38437 : CertTree := (.conflictDup 3 5 6 8)
theorem t38437_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,5,8,0,0,4] [] [] t38437 = true := by
  decide +kernel
def t38436 : CertTree := (.conflictDup 3 5 5 7)
theorem t38436_ok : checkTreeNode 12 85 9 [2,1,0,7,6,8,5,0,0,0,4] [] [] t38436 = true := by
  decide +kernel
def t38435 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t38435_ok : checkTreeNode 12 85 9 [2,1,8,7,6,0,5,0,0,0,4] [] [] t38435 = true := by
  decide +kernel
def t38434 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t38434_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,5,0,0,0,4] [8] [] t38434 = true := by
  decide +kernel
def t19182 : CertTree := (.branch false t38458 [(2,t38459),(3,t38460),(5,t38461),(7,t38462),(8,t38463)])
theorem t19182_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,5,0,0,7,4] [] [] t19182 = true := by
  dsimp only [t19182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38458_ok,t38459_ok,t38460_ok,t38461_ok,t38462_ok,t38463_ok]
  decide +kernel
def t19181 : CertTree := (.branch false t38452 [(2,t38453),(3,t38454),(5,t38455),(7,t38456),(9,t38457)])
theorem t19181_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,5,0,7,0,4] [] [] t19181 = true := by
  dsimp only [t19181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38452_ok,t38453_ok,t38454_ok,t38455_ok,t38456_ok,t38457_ok]
  decide +kernel
def t19180 : CertTree := (.branch false t38446 [(2,t38447),(3,t38448),(5,t38449),(8,t38450),(9,t38451)])
theorem t19180_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,5,7,0,0,4] [] [] t19180 = true := by
  dsimp only [t19180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38446_ok,t38447_ok,t38448_ok,t38449_ok,t38450_ok,t38451_ok]
  decide +kernel
def t19179 : CertTree := (.branch false t38440 [(2,t38441),(3,t38442),(7,t38443),(8,t38444),(9,t38445)])
theorem t19179_ok : checkTreeNode 12 85 8 [2,1,0,0,6,7,5,0,0,0,4] [] [] t19179 = true := by
  dsimp only [t19179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38440_ok,t38441_ok,t38442_ok,t38443_ok,t38444_ok,t38445_ok]
  decide +kernel
def t19178 : CertTree := (.branch false t38434 [(2,t38435),(5,t38436),(7,t38437),(8,t38438),(9,t38439)])
theorem t19178_ok : checkTreeNode 12 85 8 [2,1,0,7,6,0,5,0,0,0,4] [] [] t19178 = true := by
  dsimp only [t19178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38434_ok,t38435_ok,t38436_ok,t38437_ok,t38438_ok,t38439_ok]
  decide +kernel
def t19177 : CertTree := (.dual 9999 [(345,p 0x2ebaa4a0e44831468a41852082902),(345,p 0x2ebaa4a0e44731468a41852082902),(344,p 0x2eba64a0e3c731458a41852082902),(1035,p 0x2e99084063182108),(3103,p 0x154c8420318c)] [])
theorem t19177_ok : checkTreeNode 12 85 8 [2,1,7,0,6,0,5,0,0,0,4] [] [] t19177 = true := by
  decide +kernel
def t19176 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t19176_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,5,0,0,0,4] [7] [] t19176 = true := by
  decide +kernel
def t8871 : CertTree := (.branch false t19176 [(2,t19177),(3,t19178),(5,t19179),(7,t19180),(8,t19181),(9,t19182)])
theorem t8871_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,5,0,0,0,4] [] [] t8871 = true := by
  dsimp only [t8871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19176_ok,t19177_ok,t19178_ok,t19179_ok,t19180_ok,t19181_ok,t19182_ok]
  decide +kernel
end Pure12L85
