import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200458 : CertTree := (.conflictDup 5 7 8 10)
theorem t200458_ok : checkTreeNode 12 85 14 [4,1,10,0,3,13,6,8,12,7,2] [] [] t200458 = true := by
  decide +kernel
def t200457 : CertTree := (.conflictDup 1 5 7 10)
theorem t200457_ok : checkTreeNode 12 85 14 [4,1,10,13,3,0,6,8,12,7,2] [] [] t200457 = true := by
  decide +kernel
def t200456 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t200456_ok : checkTreeNode 12 85 14 [4,1,10,0,3,0,6,8,12,7,2] [13] [] t200456 = true := by
  decide +kernel
def t200455 : CertTree := (.conflictDup 6 8 8 11)
theorem t200455_ok : checkTreeNode 12 85 14 [4,1,0,8,3,12,6,13,10,7,2] [] [] t200455 = true := by
  decide +kernel
def t200454 : CertTree := (.conflictDup 0 3 5 7)
theorem t200454_ok : checkTreeNode 12 85 14 [4,1,13,8,3,12,6,0,10,7,2] [] [] t200454 = true := by
  decide +kernel
def t200453 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200453_ok : checkTreeNode 12 85 14 [4,1,0,8,3,12,6,0,10,7,2] [13] [] t200453 = true := by
  decide +kernel
def t184101 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t184101_ok : checkTreeNode 12 85 13 [4,1,0,11,3,10,6,12,8,7,2] [] [] t184101 = true := by
  decide +kernel
def t184100 : CertTree := (.conflictDup 0 3 8 11)
theorem t184100_ok : checkTreeNode 12 85 13 [4,1,12,11,3,10,6,0,8,7,2] [] [] t184100 = true := by
  decide +kernel
def t184099 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184099_ok : checkTreeNode 12 85 13 [4,1,0,11,3,10,6,0,8,7,2] [12] [] t184099 = true := by
  decide +kernel
def t184098 : CertTree := (.branch false t200456 [(3,t200457),(5,t200458)])
theorem t184098_ok : checkTreeNode 12 85 13 [4,1,10,0,3,0,6,8,12,7,2] [] [] t184098 = true := by
  dsimp only [t184098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200456_ok,t200457_ok,t200458_ok]
  decide +kernel
def t184097 : CertTree := (.conflictDup 0 3 4 6)
theorem t184097_ok : checkTreeNode 12 85 13 [4,1,10,0,3,12,6,8,0,7,2] [] [] t184097 = true := by
  decide +kernel
def t184096 : CertTree := (.conflictDup 0 3 3 5)
theorem t184096_ok : checkTreeNode 12 85 13 [4,1,10,12,3,0,6,8,0,7,2] [] [] t184096 = true := by
  decide +kernel
def t184095 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184095_ok : checkTreeNode 12 85 13 [4,1,10,0,3,0,6,8,0,7,2] [12] [] t184095 = true := by
  decide +kernel
def t184094 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t184094_ok : checkTreeNode 12 85 13 [4,1,0,0,3,8,6,10,12,7,2] [] [] t184094 = true := by
  decide +kernel
def t184093 : CertTree := (.dual 16 [(1,p 0x172d2816938b4985a4a3c718830c2),(1,p 0x25290e18c4)] [])
theorem t184093_ok : checkTreeNode 12 85 13 [4,1,0,12,3,8,6,10,0,7,2] [] [] t184093 = true := by
  decide +kernel
def t184092 : CertTree := (.conflictDup 0 3 4 7)
theorem t184092_ok : checkTreeNode 12 85 13 [4,1,12,0,3,8,6,10,0,7,2] [] [] t184092 = true := by
  decide +kernel
def t184091 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184091_ok : checkTreeNode 12 85 13 [4,1,0,0,3,8,6,10,0,7,2] [12] [] t184091 = true := by
  decide +kernel
def t184090 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t184090_ok : checkTreeNode 12 85 13 [4,1,0,8,3,0,6,12,10,7,2] [] [] t184090 = true := by
  decide +kernel
def t184089 : CertTree := (.branch false t200453 [(2,t200454),(7,t200455)])
theorem t184089_ok : checkTreeNode 12 85 13 [4,1,0,8,3,12,6,0,10,7,2] [] [] t184089 = true := by
  dsimp only [t184089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200453_ok,t200454_ok,t200455_ok]
  decide +kernel
def t184088 : CertTree := (.conflictDup 0 3 8 10)
theorem t184088_ok : checkTreeNode 12 85 13 [4,1,12,8,3,0,6,0,10,7,2] [] [] t184088 = true := by
  decide +kernel
def t184087 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184087_ok : checkTreeNode 12 85 13 [4,1,0,8,3,0,6,0,10,7,2] [12] [] t184087 = true := by
  decide +kernel
def t154509 : CertTree := (.conflictDup 5 7 8 11)
theorem t154509_ok : checkTreeNode 12 85 12 [4,1,0,0,3,11,6,10,8,7,2] [] [] t154509 = true := by
  decide +kernel
def t154508 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t154508_ok : checkTreeNode 12 85 12 [4,1,0,11,3,0,6,10,8,7,2] [] [] t154508 = true := by
  decide +kernel
def t154507 : CertTree := (.conflictDup 0 3 6 8)
theorem t154507_ok : checkTreeNode 12 85 12 [4,1,11,0,3,0,6,10,8,7,2] [] [] t154507 = true := by
  decide +kernel
def t154506 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t154506_ok : checkTreeNode 12 85 12 [4,1,0,0,3,0,6,10,8,7,2] [11] [] t154506 = true := by
  decide +kernel
def t154505 : CertTree := (.conflictDup 6 8 8 11)
theorem t154505_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,6,11,8,7,2] [] [] t154505 = true := by
  decide +kernel
def t154504 : CertTree := (.branch false t184099 [(2,t184100),(7,t184101)])
theorem t154504_ok : checkTreeNode 12 85 12 [4,1,0,11,3,10,6,0,8,7,2] [] [] t154504 = true := by
  dsimp only [t154504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184099_ok,t184100_ok,t184101_ok]
  decide +kernel
def t154503 : CertTree := (.conflictDup 0 3 5 7)
theorem t154503_ok : checkTreeNode 12 85 12 [4,1,11,0,3,10,6,0,8,7,2] [] [] t154503 = true := by
  decide +kernel
def t154502 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t154502_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,6,0,8,7,2] [11] [] t154502 = true := by
  decide +kernel
def t154501 : CertTree := (.conflictDup 6 8 8 11)
theorem t154501_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,6,11,8,7,2] [] [] t154501 = true := by
  decide +kernel
def t154500 : CertTree := (.conflictDup 5 7 8 11)
theorem t154500_ok : checkTreeNode 12 85 12 [4,1,0,10,3,11,6,0,8,7,2] [] [] t154500 = true := by
  decide +kernel
def t154499 : CertTree := (.dual 8 [(1,p 0x2e4a0e3c73143188),(1,p 0x25081e318a)] [])
theorem t154499_ok : checkTreeNode 12 85 12 [4,1,11,10,3,0,6,0,8,7,2] [] [] t154499 = true := by
  decide +kernel
def t154498 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154498_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,6,0,8,7,2] [11] [] t154498 = true := by
  decide +kernel
def t154497 : CertTree := (.conflictDup 5 7 8 10)
theorem t154497_ok : checkTreeNode 12 85 12 [4,1,0,0,3,11,6,8,10,7,2] [] [] t154497 = true := by
  decide +kernel
def t154496 : CertTree := (.conflictDup 3 5 6 8)
theorem t154496_ok : checkTreeNode 12 85 12 [4,1,0,11,3,0,6,8,10,7,2] [] [] t154496 = true := by
  decide +kernel
def t154495 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t154495_ok : checkTreeNode 12 85 12 [4,1,11,0,3,0,6,8,10,7,2] [] [] t154495 = true := by
  decide +kernel
def t154494 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t154494_ok : checkTreeNode 12 85 12 [4,1,0,0,3,0,6,8,10,7,2] [11] [] t154494 = true := by
  decide +kernel
def t154493 : CertTree := (.conflictDup 4 7 7 9)
theorem t154493_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,6,8,11,7,2] [] [] t154493 = true := by
  decide +kernel
def t154492 : CertTree := (.conflictDup 3 5 6 8)
theorem t154492_ok : checkTreeNode 12 85 12 [4,1,0,11,3,10,6,8,0,7,2] [] [] t154492 = true := by
  decide +kernel
def t154491 : CertTree := (.conflictDup 0 3 5 7)
theorem t154491_ok : checkTreeNode 12 85 12 [4,1,11,0,3,10,6,8,0,7,2] [] [] t154491 = true := by
  decide +kernel
def t154490 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154490_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,6,8,0,7,2] [11] [] t154490 = true := by
  decide +kernel
def t154489 : CertTree := (.branch false t184095 [(3,t184096),(5,t184097),(8,t184098)])
theorem t154489_ok : checkTreeNode 12 85 12 [4,1,10,0,3,0,6,8,0,7,2] [] [] t154489 = true := by
  dsimp only [t154489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184095_ok,t184096_ok,t184097_ok,t184098_ok]
  decide +kernel
def t154488 : CertTree := (.branch false t184091 [(2,t184092),(3,t184093),(8,t184094)])
theorem t154488_ok : checkTreeNode 12 85 12 [4,1,0,0,3,8,6,10,0,7,2] [] [] t154488 = true := by
  dsimp only [t154488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184091_ok,t184092_ok,t184093_ok,t184094_ok]
  decide +kernel
def t154487 : CertTree := (.branch false t184087 [(2,t184088),(5,t184089),(7,t184090)])
theorem t154487_ok : checkTreeNode 12 85 12 [4,1,0,8,3,0,6,0,10,7,2] [] [] t154487 = true := by
  dsimp only [t154487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184087_ok,t184088_ok,t184089_ok,t184090_ok]
  decide +kernel
def t154486 : CertTree := (.conflictDup 6 8 8 11)
theorem t154486_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,6,11,7,8,2] [] [] t154486 = true := by
  decide +kernel
def t154485 : CertTree := (.conflictDup 5 7 8 11)
theorem t154485_ok : checkTreeNode 12 85 12 [4,1,0,9,3,11,6,0,7,8,2] [] [] t154485 = true := by
  decide +kernel
def t154484 : CertTree := (.conflictDup 1 3 3 5)
theorem t154484_ok : checkTreeNode 12 85 12 [4,1,11,9,3,0,6,0,7,8,2] [] [] t154484 = true := by
  decide +kernel
def t154483 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154483_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,6,0,7,8,2] [11] [] t154483 = true := by
  decide +kernel
def t154482 : CertTree := (.conflictDup 6 8 8 10)
theorem t154482_ok : checkTreeNode 12 85 12 [4,1,8,0,3,0,6,11,7,10,2] [] [] t154482 = true := by
  decide +kernel
def t154481 : CertTree := (.conflictDup 5 7 8 10)
theorem t154481_ok : checkTreeNode 12 85 12 [4,1,8,0,3,11,6,0,7,10,2] [] [] t154481 = true := by
  decide +kernel
def t154480 : CertTree := (.conflictDup 2 4 8 11)
theorem t154480_ok : checkTreeNode 12 85 12 [4,1,8,11,3,0,6,0,7,10,2] [] [] t154480 = true := by
  decide +kernel
def t154479 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t154479_ok : checkTreeNode 12 85 12 [4,1,8,0,3,0,6,0,7,10,2] [11] [] t154479 = true := by
  decide +kernel
def t114594 : CertTree := (.branch false t154506 [(2,t154507),(3,t154508),(5,t154509)])
theorem t114594_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,6,10,8,7,2] [] [] t114594 = true := by
  dsimp only [t114594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154506_ok,t154507_ok,t154508_ok,t154509_ok]
  decide +kernel
def t114593 : CertTree := (.branch false t154502 [(2,t154503),(3,t154504),(7,t154505)])
theorem t114593_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,6,0,8,7,2] [] [] t114593 = true := by
  dsimp only [t114593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154502_ok,t154503_ok,t154504_ok,t154505_ok]
  decide +kernel
def t114592 : CertTree := (.branch false t154498 [(2,t154499),(5,t154500),(7,t154501)])
theorem t114592_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,6,0,8,7,2] [] [] t114592 = true := by
  dsimp only [t114592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154498_ok,t154499_ok,t154500_ok,t154501_ok]
  decide +kernel
def t114591 : CertTree := (.conflictDup 0 3 8 10)
theorem t114591_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,6,0,8,7,2] [] [] t114591 = true := by
  decide +kernel
def t114590 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114590_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,6,0,8,7,2] [10] [] t114590 = true := by
  decide +kernel
def t114589 : CertTree := (.branch false t154494 [(2,t154495),(3,t154496),(5,t154497)])
theorem t114589_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,6,8,10,7,2] [] [] t114589 = true := by
  dsimp only [t114589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154494_ok,t154495_ok,t154496_ok,t154497_ok]
  decide +kernel
def t114588 : CertTree := (.branch false t154490 [(2,t154491),(3,t154492),(8,t154493)])
theorem t114588_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,6,8,0,7,2] [] [] t114588 = true := by
  dsimp only [t114588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154490_ok,t154491_ok,t154492_ok,t154493_ok]
  decide +kernel
def t114587 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114587_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,6,8,0,7,2] [] [] t114587 = true := by
  decide +kernel
def t114586 : CertTree := (.advance 1 3 t154489)
theorem t114586_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,6,8,0,7,2] [] [] t114586 = true := by
  dsimp only [t114586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154489_ok]
  decide +kernel
def t114585 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114585_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,6,8,0,7,2] [10] [] t114585 = true := by
  decide +kernel
def t114584 : CertTree := (.conflictDup 4 7 8 10)
theorem t114584_ok : checkTreeNode 12 85 11 [4,1,0,0,3,8,6,0,10,7,2] [] [] t114584 = true := by
  decide +kernel
def t114583 : CertTree := (.advance 4 6 t154488)
theorem t114583_ok : checkTreeNode 12 85 11 [4,1,0,0,3,8,6,10,0,7,2] [] [] t114583 = true := by
  dsimp only [t114583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154488_ok]
  decide +kernel
def t114582 : CertTree := (.dual 5 [(1,p 0xba2420e1c318818c2),(1,p 0x4d121070e18c4),(1,p 0x264210)] [])
theorem t114582_ok : checkTreeNode 12 85 11 [4,1,0,10,3,8,6,0,0,7,2] [] [] t114582 = true := by
  decide +kernel
def t114581 : CertTree := (.conflictDup 1 3 4 6)
theorem t114581_ok : checkTreeNode 12 85 11 [4,1,10,0,3,8,6,0,0,7,2] [] [] t114581 = true := by
  decide +kernel
def t114580 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114580_ok : checkTreeNode 12 85 11 [4,1,0,0,3,8,6,0,0,7,2] [10] [] t114580 = true := by
  decide +kernel
def t114579 : CertTree := (.advance 3 5 t154487)
theorem t114579_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,6,0,10,7,2] [] [] t114579 = true := by
  dsimp only [t114579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154487_ok]
  decide +kernel
def t114578 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114578_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,6,10,0,7,2] [] [] t114578 = true := by
  decide +kernel
def t114577 : CertTree := (.dual 9 [(1,p 0x2eb928388418420a2c518828c2),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t114577_ok : checkTreeNode 12 85 11 [4,1,0,8,3,10,6,0,0,7,2] [] [] t114577 = true := by
  decide +kernel
def t114576 : CertTree := (.conflictDup 1 3 3 5)
theorem t114576_ok : checkTreeNode 12 85 11 [4,1,10,8,3,0,6,0,0,7,2] [] [] t114576 = true := by
  decide +kernel
def t114575 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114575_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,6,0,0,7,2] [10] [] t114575 = true := by
  decide +kernel
def t114574 : CertTree := (.branch false t154483 [(2,t154484),(5,t154485),(7,t154486)])
theorem t114574_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,6,0,7,8,2] [] [] t114574 = true := by
  dsimp only [t114574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154483_ok,t154484_ok,t154485_ok,t154486_ok]
  decide +kernel
def t114573 : CertTree := (.branch false t154479 [(3,t154480),(5,t154481),(7,t154482)])
theorem t114573_ok : checkTreeNode 12 85 11 [4,1,8,0,3,0,6,0,7,10,2] [] [] t114573 = true := by
  dsimp only [t114573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154479_ok,t154480_ok,t154481_ok,t154482_ok]
  decide +kernel
def t114572 : CertTree := (.dual 10004 [(938,p 0xb96a48b5205a8e4c831468a41852082902),(312,p 0x172d4922398a2c420c2104),(313,p 0x2e5a923c63142108)] [])
theorem t114572_ok : checkTreeNode 12 85 11 [4,1,8,0,3,0,6,10,7,0,2] [] [] t114572 = true := by
  decide +kernel
def t114571 : CertTree := (.conflictDup 0 3 4 6)
theorem t114571_ok : checkTreeNode 12 85 11 [4,1,8,0,3,10,6,0,7,0,2] [] [] t114571 = true := by
  decide +kernel
def t114570 : CertTree := (.conflictDup 0 3 3 5)
theorem t114570_ok : checkTreeNode 12 85 11 [4,1,8,10,3,0,6,0,7,0,2] [] [] t114570 = true := by
  decide +kernel
def t114569 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t114569_ok : checkTreeNode 12 85 11 [4,1,8,0,3,0,6,0,7,0,2] [10] [] t114569 = true := by
  decide +kernel
def t114568 : CertTree := (.conflictDup 0 3 9 11)
theorem t114568_ok : checkTreeNode 12 85 11 [4,1,7,0,3,0,6,0,9,10,2] [] [] t114568 = true := by
  decide +kernel
def t114567 : CertTree := (.dual 10000 [(1111,p 0x5cb5245a9044831468a41852082902),(556,p 0x2d4a1a318a),(1111,p 0xb528318c)] [])
theorem t114567_ok : checkTreeNode 12 85 11 [4,1,7,0,3,0,6,10,9,0,2] [] [] t114567 = true := by
  decide +kernel
def t114566 : CertTree := (.dual 10006 [(455,p 0xb96a4972d0712830941478e41872083102),(3181,p 0x16a5084202108)] [])
theorem t114566_ok : checkTreeNode 12 85 11 [4,1,7,0,3,10,6,0,9,0,2] [] [] t114566 = true := by
  decide +kernel
def t114565 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t114565_ok : checkTreeNode 12 85 11 [4,1,7,10,3,0,6,0,9,0,2] [] [] t114565 = true := by
  decide +kernel
def t114564 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t114564_ok : checkTreeNode 12 85 11 [4,1,7,0,3,0,6,0,9,0,2] [10] [] t114564 = true := by
  decide +kernel
def t75408 : CertTree := (.branch false t114590 [(2,t114591),(3,t114592),(5,t114593),(7,t114594)])
theorem t75408_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,6,0,8,7,2] [] [] t75408 = true := by
  dsimp only [t75408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114590_ok,t114591_ok,t114592_ok,t114593_ok,t114594_ok]
  decide +kernel
def t75407 : CertTree := (.branch false t114585 [(2,t114586),(3,t114587),(5,t114588),(8,t114589)])
theorem t75407_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,6,8,0,7,2] [] [] t75407 = true := by
  dsimp only [t75407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114585_ok,t114586_ok,t114587_ok,t114588_ok,t114589_ok]
  decide +kernel
def t75406 : CertTree := (.branch false t114580 [(2,t114581),(3,t114582),(7,t114583),(8,t114584)])
theorem t75406_ok : checkTreeNode 12 85 10 [4,1,0,0,3,8,6,0,0,7,2] [] [] t75406 = true := by
  dsimp only [t75406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114580_ok,t114581_ok,t114582_ok,t114583_ok,t114584_ok]
  decide +kernel
def t75405 : CertTree := (.branch false t114575 [(2,t114576),(5,t114577),(7,t114578),(8,t114579)])
theorem t75405_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,6,0,0,7,2] [] [] t75405 = true := by
  dsimp only [t75405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114575_ok,t114576_ok,t114577_ok,t114578_ok,t114579_ok]
  decide +kernel
def t75404 : CertTree := (.conflictDup 6 8 8 10)
theorem t75404_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,6,9,7,8,2] [] [] t75404 = true := by
  decide +kernel
def t75403 : CertTree := (.conflictDup 5 7 8 10)
theorem t75403_ok : checkTreeNode 12 85 10 [4,1,0,0,3,9,6,0,7,8,2] [] [] t75403 = true := by
  decide +kernel
def t75402 : CertTree := (.advance 9 11 t114574)
theorem t75402_ok : checkTreeNode 12 85 10 [4,1,0,9,3,0,6,0,7,8,2] [] [] t75402 = true := by
  dsimp only [t75402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114574_ok]
  decide +kernel
def t75401 : CertTree := (.conflictDup 1 3 9 11)
theorem t75401_ok : checkTreeNode 12 85 10 [4,1,9,0,3,0,6,0,7,8,2] [] [] t75401 = true := by
  decide +kernel
def t75400 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75400_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,6,0,7,8,2] [9] [] t75400 = true := by
  decide +kernel
def t75399 : CertTree := (.conflictDup 3 5 9 11)
theorem t75399_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,6,0,7,9,2] [] [] t75399 = true := by
  decide +kernel
def t75398 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75398_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,6,9,7,0,2] [] [] t75398 = true := by
  decide +kernel
def t75397 : CertTree := (.dual 10002 [(667,p 0xb96a4972d07128308414420834618828c2),(333,p 0x2e5a9254941c420c2c518820c2)] [])
theorem t75397_ok : checkTreeNode 12 85 10 [4,1,0,8,3,9,6,0,7,0,2] [] [] t75397 = true := by
  decide +kernel
def t75396 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t75396_ok : checkTreeNode 12 85 10 [4,1,9,8,3,0,6,0,7,0,2] [] [] t75396 = true := by
  decide +kernel
def t75395 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75395_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,6,0,7,0,2] [9] [] t75395 = true := by
  decide +kernel
def t75394 : CertTree := (.branch false t114569 [(3,t114570),(5,t114571),(7,t114572),(9,t114573)])
theorem t75394_ok : checkTreeNode 12 85 10 [4,1,8,0,3,0,6,0,7,0,2] [] [] t75394 = true := by
  dsimp only [t75394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114569_ok,t114570_ok,t114571_ok,t114572_ok,t114573_ok]
  decide +kernel
def t75393 : CertTree := (.dual 8 [(1,p 0x990628d2c518820c2)] [])
theorem t75393_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,6,7,9,8,2] [] [] t75393 = true := by
  decide +kernel
def t75392 : CertTree := (.dual 9999 [(588,p 0x5cb4a05a4e252612929134618828c2),(1177,p 0xa92940b1c318818c2)] [])
theorem t75392_ok : checkTreeNode 12 85 10 [4,1,0,0,3,9,6,7,0,8,2] [] [] t75392 = true := by
  decide +kernel
def t75391 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t75391_ok : checkTreeNode 12 85 10 [4,1,0,9,3,0,6,7,0,8,2] [] [] t75391 = true := by
  decide +kernel
def t75390 : CertTree := (.conflictDup 1 3 9 11)
theorem t75390_ok : checkTreeNode 12 85 10 [4,1,9,0,3,0,6,7,0,8,2] [] [] t75390 = true := by
  decide +kernel
def t75389 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75389_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,6,7,0,8,2] [9] [] t75389 = true := by
  decide +kernel
def t75388 : CertTree := (.dual 9999 [(588,p 0xbae4a0e44831468a41852082902),(588,p 0xba64a0e3c731458a41852082102),(589,p 0x2642103463142108),(2353,p 0x4c8420318c)] [])
theorem t75388_ok : checkTreeNode 12 85 10 [4,1,7,0,3,0,6,0,0,9,2] [] [] t75388 = true := by
  decide +kernel
def t75387 : CertTree := (.branch false t114564 [(3,t114565),(5,t114566),(7,t114567),(9,t114568)])
theorem t75387_ok : checkTreeNode 12 85 10 [4,1,7,0,3,0,6,0,9,0,2] [] [] t75387 = true := by
  dsimp only [t75387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114564_ok,t114565_ok,t114566_ok,t114567_ok,t114568_ok]
  decide +kernel
def t75386 : CertTree := (.dual 9 [(1,p 0x175cb4a04a4e44831468a41852082902),(1,p 0x1725291a318a)] [])
theorem t75386_ok : checkTreeNode 12 85 10 [4,1,7,0,3,0,6,9,0,0,2] [] [] t75386 = true := by
  decide +kernel
def t75385 : CertTree := (.conflictDup 0 3 4 6)
theorem t75385_ok : checkTreeNode 12 85 10 [4,1,7,0,3,9,6,0,0,0,2] [] [] t75385 = true := by
  decide +kernel
def t75384 : CertTree := (.conflictDup 0 3 3 5)
theorem t75384_ok : checkTreeNode 12 85 10 [4,1,7,9,3,0,6,0,0,0,2] [] [] t75384 = true := by
  decide +kernel
def t75383 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t75383_ok : checkTreeNode 12 85 10 [4,1,7,0,3,0,6,0,0,0,2] [9] [] t75383 = true := by
  decide +kernel
def t40560 : CertTree := (.advance 9 11 t75408)
theorem t40560_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,0,8,7,2] [] [] t40560 = true := by
  dsimp only [t40560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75408_ok]
  decide +kernel
def t40559 : CertTree := (.advance 9 11 t75407)
theorem t40559_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,8,0,7,2] [] [] t40559 = true := by
  dsimp only [t40559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75407_ok]
  decide +kernel
def t40558 : CertTree := (.advance 9 11 t75406)
theorem t40558_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,6,0,0,7,2] [] [] t40558 = true := by
  dsimp only [t40558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75406_ok]
  decide +kernel
def t40557 : CertTree := (.advance 9 11 t75405)
theorem t40557_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,6,0,0,7,2] [] [] t40557 = true := by
  dsimp only [t40557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75405_ok]
  decide +kernel
def t40556 : CertTree := (.conflictDup 1 3 9 11)
theorem t40556_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,6,0,0,7,2] [] [] t40556 = true := by
  decide +kernel
def t40555 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t40555_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,0,0,7,2] [8] [] t40555 = true := by
  decide +kernel
def t40554 : CertTree := (.branch false t75400 [(2,t75401),(3,t75402),(5,t75403),(7,t75404)])
theorem t40554_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,0,7,8,2] [] [] t40554 = true := by
  dsimp only [t40554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75400_ok,t75401_ok,t75402_ok,t75403_ok,t75404_ok]
  decide +kernel
def t40553 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40553_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,8,7,0,2] [] [] t40553 = true := by
  decide +kernel
def t40552 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t40552_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,6,0,7,0,2] [] [] t40552 = true := by
  decide +kernel
def t40551 : CertTree := (.branch false t75395 [(2,t75396),(5,t75397),(7,t75398),(9,t75399)])
theorem t40551_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,6,0,7,0,2] [] [] t40551 = true := by
  dsimp only [t40551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75395_ok,t75396_ok,t75397_ok,t75398_ok,t75399_ok]
  decide +kernel
def t40550 : CertTree := (.advance 1 3 t75394)
theorem t40550_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,6,0,7,0,2] [] [] t40550 = true := by
  dsimp only [t40550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75394_ok]
  decide +kernel
def t40549 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40549_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,0,7,0,2] [8] [] t40549 = true := by
  decide +kernel
def t40548 : CertTree := (.branch false t75389 [(2,t75390),(3,t75391),(5,t75392),(8,t75393)])
theorem t40548_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,7,0,8,2] [] [] t40548 = true := by
  dsimp only [t40548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75389_ok,t75390_ok,t75391_ok,t75392_ok,t75393_ok]
  decide +kernel
def t40547 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40547_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,7,8,0,2] [] [] t40547 = true := by
  decide +kernel
def t40546 : CertTree := (.dual 9998 [(476,p 0x175cb4a05a4e2d2612929134618828c2),(794,p 0x2ea92940b1c318818c2),(793,p 0xb92948b1c318818c2),(635,p 0x5c94a42108)] [])
theorem t40546_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,6,7,0,0,2] [] [] t40546 = true := by
  decide +kernel
def t40545 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40545_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,6,7,0,0,2] [] [] t40545 = true := by
  decide +kernel
def t40544 : CertTree := (.conflictDup 0 3 6 8)
theorem t40544_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,6,7,0,0,2] [] [] t40544 = true := by
  decide +kernel
def t40543 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40543_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,6,7,0,0,2] [8] [] t40543 = true := by
  decide +kernel
def t40542 : CertTree := (.branch false t75383 [(3,t75384),(5,t75385),(7,t75386),(8,t75387),(9,t75388)])
theorem t40542_ok : checkTreeNode 12 85 9 [4,1,7,0,3,0,6,0,0,0,2] [] [] t40542 = true := by
  dsimp only [t40542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75383_ok,t75384_ok,t75385_ok,t75386_ok,t75387_ok,t75388_ok]
  decide +kernel
def t19935 : CertTree := (.branch false t40555 [(2,t40556),(3,t40557),(5,t40558),(7,t40559),(8,t40560)])
theorem t19935_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,6,0,0,7,2] [] [] t19935 = true := by
  dsimp only [t19935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40555_ok,t40556_ok,t40557_ok,t40558_ok,t40559_ok,t40560_ok]
  decide +kernel
def t19934 : CertTree := (.branch false t40549 [(2,t40550),(3,t40551),(5,t40552),(7,t40553),(9,t40554)])
theorem t19934_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,6,0,7,0,2] [] [] t19934 = true := by
  dsimp only [t19934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40549_ok,t40550_ok,t40551_ok,t40552_ok,t40553_ok,t40554_ok]
  decide +kernel
def t19933 : CertTree := (.branch false t40543 [(2,t40544),(3,t40545),(5,t40546),(8,t40547),(9,t40548)])
theorem t19933_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,6,7,0,0,2] [] [] t19933 = true := by
  dsimp only [t19933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40543_ok,t40544_ok,t40545_ok,t40546_ok,t40547_ok,t40548_ok]
  decide +kernel
def t19932 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t19932_ok : checkTreeNode 12 85 8 [4,1,0,0,3,7,6,0,0,0,2] [] [] t19932 = true := by
  decide +kernel
def t19931 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5c94a4318c)] [])
theorem t19931_ok : checkTreeNode 12 85 8 [4,1,0,7,3,0,6,0,0,0,2] [] [] t19931 = true := by
  decide +kernel
def t19930 : CertTree := (.advance 1 3 t40542)
theorem t19930_ok : checkTreeNode 12 85 8 [4,1,7,0,3,0,6,0,0,0,2] [] [] t19930 = true := by
  dsimp only [t19930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40542_ok]
  decide +kernel
def t19929 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t19929_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,6,0,0,0,2] [7] [] t19929 = true := by
  decide +kernel
def t9120 : CertTree := (.branch false t19929 [(2,t19930),(3,t19931),(5,t19932),(7,t19933),(8,t19934),(9,t19935)])
theorem t9120_ok : checkTreeNode 12 85 7 [4,1,0,0,3,0,6,0,0,0,2] [] [] t9120 = true := by
  dsimp only [t9120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19929_ok,t19930_ok,t19931_ok,t19932_ok,t19933_ok,t19934_ok,t19935_ok]
  decide +kernel
end Pure12L85
