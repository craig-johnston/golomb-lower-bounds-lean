import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208551 : CertTree := (.conflictDup 6 8 8 11)
theorem t208551_ok : checkTreeNode 12 85 16 [1,6,0,4,10,11,2,15,9,3,5] [] [] t208551 = true := by
  decide +kernel
def t208550 : CertTree := (.conflictDup 1 3 4 6)
theorem t208550_ok : checkTreeNode 12 85 16 [1,6,15,4,10,11,2,0,9,3,5] [] [] t208550 = true := by
  decide +kernel
def t208549 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208549_ok : checkTreeNode 12 85 16 [1,6,0,4,10,11,2,0,9,3,5] [15] [] t208549 = true := by
  decide +kernel
def t202592 : CertTree := (.branch false t208549 [(2,t208550),(7,t208551)])
theorem t202592_ok : checkTreeNode 12 85 15 [1,6,0,4,10,11,2,0,9,3,5] [] [] t202592 = true := by
  dsimp only [t202592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208549_ok,t208550_ok,t208551_ok]
  decide +kernel
def t202591 : CertTree := (.conflictDup 3 7 7 10)
theorem t202591_ok : checkTreeNode 12 85 15 [1,6,0,4,12,9,2,14,10,3,5] [] [] t202591 = true := by
  decide +kernel
def t202590 : CertTree := (.conflictDup 2 4 8 11)
theorem t202590_ok : checkTreeNode 12 85 15 [1,6,14,4,12,9,2,0,10,3,5] [] [] t202590 = true := by
  decide +kernel
def t202589 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202589_ok : checkTreeNode 12 85 15 [1,6,0,4,12,9,2,0,10,3,5] [14] [] t202589 = true := by
  decide +kernel
def t202588 : CertTree := (.conflictDup 2 4 8 10)
theorem t202588_ok : checkTreeNode 12 85 15 [1,6,13,4,0,9,2,10,14,3,5] [] [] t202588 = true := by
  decide +kernel
def t202587 : CertTree := (.conflictDup 1 4 4 6)
theorem t202587_ok : checkTreeNode 12 85 15 [1,6,13,4,14,9,2,10,0,3,5] [] [] t202587 = true := by
  decide +kernel
def t202586 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202586_ok : checkTreeNode 12 85 15 [1,6,13,4,0,9,2,10,0,3,5] [14] [] t202586 = true := by
  decide +kernel
def t189052 : CertTree := (.advance 3 5 t202592)
theorem t189052_ok : checkTreeNode 12 85 14 [1,6,0,4,10,11,2,0,9,3,5] [] [] t189052 = true := by
  dsimp only [t189052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202592_ok]
  decide +kernel
def t189051 : CertTree := (.branch false t202589 [(2,t202590),(7,t202591)])
theorem t189051_ok : checkTreeNode 12 85 14 [1,6,0,4,12,9,2,0,10,3,5] [] [] t189051 = true := by
  dsimp only [t189051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202589_ok,t202590_ok,t202591_ok]
  decide +kernel
def t189050 : CertTree := (.conflictDup 5 8 8 11)
theorem t189050_ok : checkTreeNode 12 85 14 [1,6,0,4,0,9,2,10,13,3,5] [] [] t189050 = true := by
  decide +kernel
def t189049 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t189049_ok : checkTreeNode 12 85 14 [1,6,0,4,13,9,2,10,0,3,5] [] [] t189049 = true := by
  decide +kernel
def t189048 : CertTree := (.branch false t202586 [(4,t202587),(8,t202588)])
theorem t189048_ok : checkTreeNode 12 85 14 [1,6,13,4,0,9,2,10,0,3,5] [] [] t189048 = true := by
  dsimp only [t189048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202586_ok,t202587_ok,t202588_ok]
  decide +kernel
def t189047 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189047_ok : checkTreeNode 12 85 14 [1,6,0,4,0,9,2,10,0,3,5] [13] [] t189047 = true := by
  decide +kernel
def t189046 : CertTree := (.conflictDup 6 8 8 10)
theorem t189046_ok : checkTreeNode 12 85 14 [1,6,0,4,10,9,2,13,12,3,5] [] [] t189046 = true := by
  decide +kernel
def t189045 : CertTree := (.conflictDup 0 3 8 11)
theorem t189045_ok : checkTreeNode 12 85 14 [1,6,13,4,10,9,2,0,12,3,5] [] [] t189045 = true := by
  decide +kernel
def t189044 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189044_ok : checkTreeNode 12 85 14 [1,6,0,4,10,9,2,0,12,3,5] [13] [] t189044 = true := by
  decide +kernel
def t162488 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t162488_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,2,9,12,3,5] [] [] t162488 = true := by
  decide +kernel
def t162487 : CertTree := (.conflictDup 1 3 4 6)
theorem t162487_ok : checkTreeNode 12 85 13 [1,6,10,0,4,12,2,9,0,3,5] [] [] t162487 = true := by
  decide +kernel
def t162486 : CertTree := (.conflictDup 1 3 3 5)
theorem t162486_ok : checkTreeNode 12 85 13 [1,6,10,12,4,0,2,9,0,3,5] [] [] t162486 = true := by
  decide +kernel
def t162485 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162485_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,2,9,0,3,5] [12] [] t162485 = true := by
  decide +kernel
def t162484 : CertTree := (.advance 5 7 t189052)
theorem t162484_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,2,0,9,3,5] [] [] t162484 = true := by
  dsimp only [t162484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189052_ok]
  decide +kernel
def t162483 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t162483_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,2,12,10,3,5] [] [] t162483 = true := by
  decide +kernel
def t162482 : CertTree := (.advance 8 10 t189051)
theorem t162482_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,2,0,10,3,5] [] [] t162482 = true := by
  dsimp only [t162482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189051_ok]
  decide +kernel
def t162481 : CertTree := (.conflictDup 1 3 8 11)
theorem t162481_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,2,0,10,3,5] [] [] t162481 = true := by
  decide +kernel
def t162480 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162480_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,2,0,10,3,5] [12] [] t162480 = true := by
  decide +kernel
def t162479 : CertTree := (.branch false t189047 [(2,t189048),(4,t189049),(8,t189050)])
theorem t162479_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,2,10,0,3,5] [] [] t162479 = true := by
  dsimp only [t162479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189047_ok,t189048_ok,t189049_ok,t189050_ok]
  decide +kernel
def t162478 : CertTree := (.branch false t189044 [(2,t189045),(7,t189046)])
theorem t162478_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,2,0,12,3,5] [] [] t162478 = true := by
  dsimp only [t162478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189044_ok,t189045_ok,t189046_ok]
  decide +kernel
def t162477 : CertTree := (.conflictDup 3 5 6 8)
theorem t162477_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,2,12,0,3,5] [] [] t162477 = true := by
  decide +kernel
def t162476 : CertTree := (.conflictDup 0 3 4 6)
theorem t162476_ok : checkTreeNode 12 85 13 [1,6,12,4,10,9,2,0,0,3,5] [] [] t162476 = true := by
  decide +kernel
def t162475 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162475_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,2,0,0,3,5] [12] [] t162475 = true := by
  decide +kernel
def t124537 : CertTree := (.dual 10 [(1,p 0x4c8314398834518828c2)] [])
theorem t124537_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,2,11,9,3,5] [] [] t124537 = true := by
  decide +kernel
def t124536 : CertTree := (.conflictDup 4 7 8 11)
theorem t124536_ok : checkTreeNode 12 85 12 [1,6,0,10,4,11,2,0,9,3,5] [] [] t124536 = true := by
  decide +kernel
def t124535 : CertTree := (.conflictDup 1 3 8 11)
theorem t124535_ok : checkTreeNode 12 85 12 [1,6,11,10,4,0,2,0,9,3,5] [] [] t124535 = true := by
  decide +kernel
def t124534 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124534_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,2,0,9,3,5] [11] [] t124534 = true := by
  decide +kernel
def t124533 : CertTree := (.branch false t162485 [(3,t162486),(5,t162487),(8,t162488)])
theorem t124533_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,2,9,0,3,5] [] [] t124533 = true := by
  dsimp only [t124533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162485_ok,t162486_ok,t162487_ok,t162488_ok]
  decide +kernel
def t124532 : CertTree := (.conflictDup 6 8 8 10)
theorem t124532_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,2,11,10,3,5] [] [] t124532 = true := by
  decide +kernel
def t124531 : CertTree := (.conflictDup 5 7 8 10)
theorem t124531_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,2,0,10,3,5] [] [] t124531 = true := by
  decide +kernel
def t124530 : CertTree := (.conflictDup 1 3 3 5)
theorem t124530_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,2,0,10,3,5] [] [] t124530 = true := by
  decide +kernel
def t124529 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124529_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,2,0,10,3,5] [11] [] t124529 = true := by
  decide +kernel
def t124528 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t124528_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,2,10,11,3,5] [] [] t124528 = true := by
  decide +kernel
def t124527 : CertTree := (.conflictDup 1 3 4 6)
theorem t124527_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,2,10,0,3,5] [] [] t124527 = true := by
  decide +kernel
def t124526 : CertTree := (.conflictDup 1 3 3 5)
theorem t124526_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,2,10,0,3,5] [] [] t124526 = true := by
  decide +kernel
def t124525 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124525_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,2,10,0,3,5] [11] [] t124525 = true := by
  decide +kernel
def t124524 : CertTree := (.dual 10 [(1,p 0x4c8314398834518828c2)] [])
theorem t124524_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,2,11,9,3,5] [] [] t124524 = true := by
  decide +kernel
def t124523 : CertTree := (.advance 8 10 t162484)
theorem t124523_ok : checkTreeNode 12 85 12 [1,6,0,4,10,11,2,0,9,3,5] [] [] t124523 = true := by
  dsimp only [t124523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162484_ok]
  decide +kernel
def t124522 : CertTree := (.conflictDup 1 3 8 11)
theorem t124522_ok : checkTreeNode 12 85 12 [1,6,11,4,10,0,2,0,9,3,5] [] [] t124522 = true := by
  decide +kernel
def t124521 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124521_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,2,0,9,3,5] [11] [] t124521 = true := by
  decide +kernel
def t124520 : CertTree := (.branch false t162480 [(2,t162481),(4,t162482),(7,t162483)])
theorem t124520_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,2,0,10,3,5] [] [] t124520 = true := by
  dsimp only [t124520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162480_ok,t162481_ok,t162482_ok,t162483_ok]
  decide +kernel
def t124519 : CertTree := (.advance 6 8 t162479)
theorem t124519_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,2,10,0,3,5] [] [] t124519 = true := by
  dsimp only [t124519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162479_ok]
  decide +kernel
def t124518 : CertTree := (.branch false t162475 [(2,t162476),(7,t162477),(8,t162478)])
theorem t124518_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,2,0,0,3,5] [] [] t124518 = true := by
  dsimp only [t124518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162475_ok,t162476_ok,t162477_ok,t162478_ok]
  decide +kernel
def t124517 : CertTree := (.conflictDup 4 6 8 11)
theorem t124517_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,2,0,11,3,5] [] [] t124517 = true := by
  decide +kernel
def t124516 : CertTree := (.conflictDup 3 5 6 8)
theorem t124516_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,2,11,0,3,5] [] [] t124516 = true := by
  decide +kernel
def t124515 : CertTree := (.conflictDup 1 4 4 7)
theorem t124515_ok : checkTreeNode 12 85 12 [1,6,11,4,9,10,2,0,0,3,5] [] [] t124515 = true := by
  decide +kernel
def t124514 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124514_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,2,0,0,3,5] [11] [] t124514 = true := by
  decide +kernel
def t87591 : CertTree := (.conflictDup 6 8 8 10)
theorem t87591_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,2,10,9,3,5] [] [] t87591 = true := by
  decide +kernel
def t87590 : CertTree := (.conflictDup 5 7 8 10)
theorem t87590_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,2,0,9,3,5] [] [] t87590 = true := by
  decide +kernel
def t87589 : CertTree := (.branch false t124534 [(2,t124535),(5,t124536),(7,t124537)])
theorem t87589_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,2,0,9,3,5] [] [] t87589 = true := by
  dsimp only [t87589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124534_ok,t124535_ok,t124536_ok,t124537_ok]
  decide +kernel
def t87588 : CertTree := (.conflictDup 0 3 8 11)
theorem t87588_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,2,0,9,3,5] [] [] t87588 = true := by
  decide +kernel
def t87587 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87587_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,2,0,9,3,5] [10] [] t87587 = true := by
  decide +kernel
def t87586 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87586_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,2,9,10,3,5] [] [] t87586 = true := by
  decide +kernel
def t87585 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t87585_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,2,9,0,3,5] [] [] t87585 = true := by
  decide +kernel
def t87584 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87584_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,2,9,0,3,5] [] [] t87584 = true := by
  decide +kernel
def t87583 : CertTree := (.advance 6 8 t124533)
theorem t87583_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,2,9,0,3,5] [] [] t87583 = true := by
  dsimp only [t87583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124533_ok]
  decide +kernel
def t87582 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87582_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,2,9,0,3,5] [10] [] t87582 = true := by
  decide +kernel
def t87581 : CertTree := (.conflictDup 3 5 8 10)
theorem t87581_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,2,0,10,3,5] [] [] t87581 = true := by
  decide +kernel
def t87580 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87580_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,2,10,0,3,5] [] [] t87580 = true := by
  decide +kernel
def t87579 : CertTree := (.dual 10001 [(397,p 0x5d72d0716830b4144a083c718838c2),(79,p 0x5d72d0712830841442083c718838c2),(953,p 0xba2420e1c318818c2)] [])
theorem t87579_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,2,0,0,3,5] [] [] t87579 = true := by
  decide +kernel
def t87578 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t87578_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,2,0,0,3,5] [] [] t87578 = true := by
  decide +kernel
def t87577 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87577_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,2,0,0,3,5] [10] [] t87577 = true := by
  decide +kernel
def t87576 : CertTree := (.branch false t124529 [(3,t124530),(5,t124531),(7,t124532)])
theorem t87576_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,2,0,10,3,5] [] [] t87576 = true := by
  dsimp only [t87576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124529_ok,t124530_ok,t124531_ok,t124532_ok]
  decide +kernel
def t87575 : CertTree := (.branch false t124525 [(3,t124526),(5,t124527),(8,t124528)])
theorem t87575_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,2,10,0,3,5] [] [] t87575 = true := by
  dsimp only [t87575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124525_ok,t124526_ok,t124527_ok,t124528_ok]
  decide +kernel
def t87574 : CertTree := (.conflictDup 0 3 4 7)
theorem t87574_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,2,0,0,3,5] [] [] t87574 = true := by
  decide +kernel
def t87573 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t87573_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,2,0,0,3,5] [] [] t87573 = true := by
  decide +kernel
def t87572 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87572_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,2,0,0,3,5] [10] [] t87572 = true := by
  decide +kernel
def t87571 : CertTree := (.conflictDup 6 8 8 10)
theorem t87571_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,2,10,9,3,5] [] [] t87571 = true := by
  decide +kernel
def t87570 : CertTree := (.conflictDup 5 7 8 10)
theorem t87570_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,2,0,9,3,5] [] [] t87570 = true := by
  decide +kernel
def t87569 : CertTree := (.branch false t124521 [(2,t124522),(5,t124523),(7,t124524)])
theorem t87569_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,2,0,9,3,5] [] [] t87569 = true := by
  dsimp only [t87569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124521_ok,t124522_ok,t124523_ok,t124524_ok]
  decide +kernel
def t87568 : CertTree := (.conflictDup 0 3 8 11)
theorem t87568_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,2,0,9,3,5] [] [] t87568 = true := by
  decide +kernel
def t87567 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87567_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,2,0,9,3,5] [10] [] t87567 = true := by
  decide +kernel
def t87566 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87566_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,2,9,10,3,5] [] [] t87566 = true := by
  decide +kernel
def t87565 : CertTree := (.dual 10002 [(645,p 0x5cb4a05a4e292622414834518828c2),(323,p 0x2e5a502d271e39482c418820c2),(1290,p 0x18c6)] [])
theorem t87565_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,2,9,0,3,5] [] [] t87565 = true := by
  decide +kernel
def t87564 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87564_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,2,9,0,3,5] [] [] t87564 = true := by
  decide +kernel
def t87563 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t87563_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,2,9,0,3,5] [] [] t87563 = true := by
  decide +kernel
def t87562 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87562_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,2,9,0,3,5] [10] [] t87562 = true := by
  decide +kernel
def t87561 : CertTree := (.advance 5 7 t124520)
theorem t87561_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,2,0,10,3,5] [] [] t87561 = true := by
  dsimp only [t87561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124520_ok]
  decide +kernel
def t87560 : CertTree := (.advance 5 7 t124519)
theorem t87560_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,2,10,0,3,5] [] [] t87560 = true := by
  dsimp only [t87560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124519_ok]
  decide +kernel
def t87559 : CertTree := (.advance 5 7 t124518)
theorem t87559_ok : checkTreeNode 12 85 11 [1,6,0,4,10,9,2,0,0,3,5] [] [] t87559 = true := by
  dsimp only [t87559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124518_ok]
  decide +kernel
def t87558 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t87558_ok : checkTreeNode 12 85 11 [1,6,10,4,0,9,2,0,0,3,5] [] [] t87558 = true := by
  decide +kernel
def t87557 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87557_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,2,0,0,3,5] [10] [] t87557 = true := by
  decide +kernel
def t87556 : CertTree := (.conflictDup 3 5 8 10)
theorem t87556_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,2,0,10,3,5] [] [] t87556 = true := by
  decide +kernel
def t87555 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87555_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,2,10,0,3,5] [] [] t87555 = true := by
  decide +kernel
def t87554 : CertTree := (.branch false t124514 [(2,t124515),(7,t124516),(8,t124517)])
theorem t87554_ok : checkTreeNode 12 85 11 [1,6,0,4,9,10,2,0,0,3,5] [] [] t87554 = true := by
  dsimp only [t87554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124514_ok,t124515_ok,t124516_ok,t124517_ok]
  decide +kernel
def t87553 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t87553_ok : checkTreeNode 12 85 11 [1,6,10,4,9,0,2,0,0,3,5] [] [] t87553 = true := by
  decide +kernel
def t87552 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87552_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,2,0,0,3,5] [10] [] t87552 = true := by
  decide +kernel
def t51656 : CertTree := (.branch false t87587 [(2,t87588),(3,t87589),(5,t87590),(7,t87591)])
theorem t51656_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,2,0,9,3,5] [] [] t51656 = true := by
  dsimp only [t51656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87587_ok,t87588_ok,t87589_ok,t87590_ok,t87591_ok]
  decide +kernel
def t51655 : CertTree := (.branch false t87582 [(2,t87583),(3,t87584),(5,t87585),(8,t87586)])
theorem t51655_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,2,9,0,3,5] [] [] t51655 = true := by
  dsimp only [t51655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87582_ok,t87583_ok,t87584_ok,t87585_ok,t87586_ok]
  decide +kernel
def t51654 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061482913c718838c2),(476,p 0x5d1210710830b1c318818c2),(477,p 0x2e890838b1c318818c2)] [])
theorem t51654_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,2,0,0,3,5] [] [] t51654 = true := by
  decide +kernel
def t51653 : CertTree := (.branch false t87577 [(2,t87578),(5,t87579),(7,t87580),(8,t87581)])
theorem t51653_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,2,0,0,3,5] [] [] t51653 = true := by
  dsimp only [t51653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87577_ok,t87578_ok,t87579_ok,t87580_ok,t87581_ok]
  decide +kernel
def t51652 : CertTree := (.branch false t87572 [(3,t87573),(5,t87574),(7,t87575),(8,t87576)])
theorem t51652_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,2,0,0,3,5] [] [] t51652 = true := by
  dsimp only [t51652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87572_ok,t87573_ok,t87574_ok,t87575_ok,t87576_ok]
  decide +kernel
def t51651 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51651_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,2,0,0,3,5] [9] [] t51651 = true := by
  decide +kernel
def t51650 : CertTree := (.branch false t87567 [(2,t87568),(4,t87569),(5,t87570),(7,t87571)])
theorem t51650_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,2,0,9,3,5] [] [] t51650 = true := by
  dsimp only [t51650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87567_ok,t87568_ok,t87569_ok,t87570_ok,t87571_ok]
  decide +kernel
def t51649 : CertTree := (.branch false t87562 [(2,t87563),(4,t87564),(5,t87565),(8,t87566)])
theorem t51649_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,2,9,0,3,5] [] [] t51649 = true := by
  dsimp only [t51649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87562_ok,t87563_ok,t87564_ok,t87565_ok,t87566_ok]
  decide +kernel
def t51648 : CertTree := (.branch false t87557 [(2,t87558),(4,t87559),(7,t87560),(8,t87561)])
theorem t51648_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,2,0,0,3,5] [] [] t51648 = true := by
  dsimp only [t51648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87557_ok,t87558_ok,t87559_ok,t87560_ok,t87561_ok]
  decide +kernel
def t51647 : CertTree := (.branch false t87552 [(2,t87553),(5,t87554),(7,t87555),(8,t87556)])
theorem t51647_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,2,0,0,3,5] [] [] t51647 = true := by
  dsimp only [t51647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87552_ok,t87553_ok,t87554_ok,t87555_ok,t87556_ok]
  decide +kernel
def t51646 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t51646_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,2,0,0,3,5] [] [] t51646 = true := by
  decide +kernel
def t51645 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51645_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,2,0,0,3,5] [9] [] t51645 = true := by
  decide +kernel
def t27136 : CertTree := (.branch false t51651 [(2,t51652),(3,t51653),(5,t51654),(7,t51655),(8,t51656)])
theorem t27136_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,2,0,0,3,5] [] [] t27136 = true := by
  dsimp only [t27136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51651_ok,t51652_ok,t51653_ok,t51654_ok,t51655_ok,t51656_ok]
  decide +kernel
def t27135 : CertTree := (.branch false t51645 [(2,t51646),(4,t51647),(5,t51648),(7,t51649),(8,t51650)])
theorem t27135_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,2,0,0,3,5] [] [] t27135 = true := by
  dsimp only [t27135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51645_ok,t51646_ok,t51647_ok,t51648_ok,t51649_ok,t51650_ok]
  decide +kernel
def t13609 : CertTree := (.conflictDup 6 8 8 10)
theorem t13609_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,2,7,6,3,5] [] [] t13609 = true := by
  decide +kernel
def t13608 : CertTree := (.conflictDup 5 7 8 10)
theorem t13608_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,2,0,6,3,5] [] [] t13608 = true := by
  decide +kernel
def t13607 : CertTree := (.dual 10002 [(968,p 0x5cb41c89062873106962882),(322,p 0x42103c731438a1082),(807,p 0xa1082)] [])
theorem t13607_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,2,0,6,3,5] [] [] t13607 = true := by
  decide +kernel
def t13606 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13606_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,2,0,6,3,5] [] [] t13606 = true := by
  decide +kernel
def t13605 : CertTree := (.conflictDup 0 2 9 11)
theorem t13605_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,2,0,6,3,5] [] [] t13605 = true := by
  decide +kernel
def t13604 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13604_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,2,0,6,3,5] [7] [] t13604 = true := by
  decide +kernel
def t13603 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13603_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,2,0,7,3,5] [] [] t13603 = true := by
  decide +kernel
def t13602 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t13602_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,2,7,0,3,5] [] [] t13602 = true := by
  decide +kernel
def t13601 : CertTree := (.dual 10006 [(385,p 0xbae5a0e2d061682951c831e3882),(1153,p 0xba2420e14840e1882),(385,p 0x421010840a1082)] [])
theorem t13601_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,2,0,0,3,5] [] [] t13601 = true := by
  decide +kernel
def t13600 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t13600_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,2,0,0,3,5] [] [] t13600 = true := by
  decide +kernel
def t13599 : CertTree := (.conflictDup 0 2 9 11)
theorem t13599_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,2,0,0,3,5] [] [] t13599 = true := by
  decide +kernel
def t13598 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13598_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,2,0,0,3,5] [7] [] t13598 = true := by
  decide +kernel
def t13597 : CertTree := (.advance 9 11 t27136)
theorem t13597_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,2,0,0,3,5] [] [] t13597 = true := by
  dsimp only [t13597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27136_ok]
  decide +kernel
def t13596 : CertTree := (.advance 9 11 t27135)
theorem t13596_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,2,0,0,3,5] [] [] t13596 = true := by
  dsimp only [t13596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27135_ok]
  decide +kernel
def t6122 : CertTree := (.branch false t13604 [(1,t13605),(2,t13606),(3,t13607),(5,t13608),(7,t13609)])
theorem t6122_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,0,6,3,5] [] [] t6122 = true := by
  dsimp only [t6122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13604_ok,t13605_ok,t13606_ok,t13607_ok,t13608_ok,t13609_ok]
  decide +kernel
def t6121 : CertTree := (.conflictDup 6 8 9 11)
theorem t6121_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,6,0,3,5] [] [] t6121 = true := by
  decide +kernel
def t6120 : CertTree := (.conflictDup 5 7 9 11)
theorem t6120_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,2,0,0,3,5] [] [] t6120 = true := by
  decide +kernel
def t6119 : CertTree := (.dual 10 [(1,p 0x175cb41c89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t6119_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,2,0,0,3,5] [] [] t6119 = true := by
  decide +kernel
def t6118 : CertTree := (.branch false t13598 [(1,t13599),(3,t13600),(5,t13601),(7,t13602),(8,t13603)])
theorem t6118_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,2,0,0,3,5] [] [] t6118 = true := by
  dsimp only [t6118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13598_ok,t13599_ok,t13600_ok,t13601_ok,t13602_ok,t13603_ok]
  decide +kernel
def t6117 : CertTree := (.advance 0 2 t13597)
theorem t6117_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,2,0,0,3,5] [] [] t6117 = true := by
  dsimp only [t6117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13597_ok]
  decide +kernel
def t6116 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t6116_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,0,0,3,5] [6] [] t6116 = true := by
  decide +kernel
def t6115 : CertTree := (.dual 20 [(1,p 0xb9683933c72905962882),(1,p 0xb9683933c72905922082),(1,p 0xf2c529048a1082),(2,p 0x34529438a1082)] [])
theorem t6115_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,0,6,3,5] [] [] t6115 = true := by
  decide +kernel
def t6114 : CertTree := (.conflictDup 6 8 9 11)
theorem t6114_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,6,0,3,5] [] [] t6114 = true := by
  decide +kernel
def t6113 : CertTree := (.conflictDup 5 7 9 11)
theorem t6113_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,2,0,0,3,5] [] [] t6113 = true := by
  decide +kernel
def t6112 : CertTree := (.dual 10 [(1,p 0x175cb41c89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t6112_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,2,0,0,3,5] [] [] t6112 = true := by
  decide +kernel
def t6111 : CertTree := (.dual 50 [(1,p 0x175cb41caa239481ca3162882),(2,p 0x175cb41c9a239481ca3162882),(1,p 0x175cb41c99e39481ca3162882),(3,p 0x2e890838f14a5122082)] [])
theorem t6111_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,2,0,0,3,5] [] [] t6111 = true := by
  decide +kernel
def t6110 : CertTree := (.advance 0 2 t13596)
theorem t6110_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,2,0,0,3,5] [] [] t6110 = true := by
  dsimp only [t6110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13596_ok]
  decide +kernel
def t6109 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t6109_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,0,0,3,5] [6] [] t6109 = true := by
  decide +kernel
def t2275 : CertTree := (.branch false t6116 [(1,t6117),(2,t6118),(3,t6119),(5,t6120),(7,t6121),(8,t6122)])
theorem t2275_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,2,0,0,3,5] [] [] t2275 = true := by
  dsimp only [t2275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6116_ok,t6117_ok,t6118_ok,t6119_ok,t6120_ok,t6121_ok,t6122_ok]
  decide +kernel
def t2274 : CertTree := (.dual 9999 [(288,p 0xb96b50b5a4b96839320c51e6962882),(385,p 0xb96b50b5a4b9683931cc51e5962882),(385,p 0xb96b50b5a4992838f1cc51648e1882),(480,p 0xb96b50b5a4990838f1cc51648e1882),(193,p 0x172d6a16b48f18c51638a1082),(384,p 0x2d6b0a1082)] [])
theorem t2274_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,2,0,5,3,0] [] [] t2274 = true := by
  decide +kernel
def t2273 : CertTree := (.dual 9999 [(165,p 0xb96b5172d2816939520c5226962882),(331,p 0xb96b5172d2816939120c51e5962882),(578,p 0xb96b5172d2816939120c51a5922082),(83,p 0x2e5ad41cc61238e1082),(579,p 0x2e5ad418c61238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t2273_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,2,5,0,3,0] [] [] t2273 = true := by
  decide +kernel
def t2272 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c21051e7962882),(223,p 0xb96b5175cb41c520c21051e6922082),(1000,p 0x5cb5a8ba2420e21061648e1882),(555,p 0x2e5ad425291238a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t2272_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,2,0,0,3,0] [] [] t2272 = true := by
  decide +kernel
def t2271 : CertTree := (.dual 10000 [(837,p 0xb96b5175cb41c99062873106962882),(44,p 0xb96b51754a41c78e62873105962882),(176,p 0xb96b5174c841c78e62873105922082),(309,p 0x5cb5a8525218c60a1082)] [])
theorem t2271_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,2,0,0,3,0] [] [] t2271 = true := by
  decide +kernel
def t2270 : CertTree := (.dual 10002 [(349,p 0xb96b5175cb41c990628f1883162882),(349,p 0xb96b5175cb41c890628d1483162882),(116,p 0xb96b51754a41c88e628b1483122082),(698,p 0xb96b51744841c78e628b10830e1882),(232,p 0x2e5ad455121071e318a10840e1882)] [])
theorem t2270_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,2,0,0,3,0] [] [] t2270 = true := by
  decide +kernel
def t2269 : CertTree := (.dual 9999 [(769,p 0xb96b5175cb41c990628f34518828c2),(769,p 0xb96b51744841c78c628b1c318818c2),(3847,p 0x5ad6)] [])
theorem t2269_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,2,0,0,3,0] [] [] t2269 = true := by
  decide +kernel
def t2268 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839320c51e6962882),(1,p 0x172d6a2eb9283911cc51a5922082),(2,p 0x172d6a2eb9083911cc51a4922082),(3,p 0x172d6a2e890838f18c51638e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t2268_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,2,0,0,3,0] [5] [] t2268 = true := by
  decide +kernel
def t2267 : CertTree := (.branch false t6109 [(1,t6110),(2,t6111),(4,t6112),(5,t6113),(7,t6114),(8,t6115)])
theorem t2267_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,2,0,0,3,5] [] [] t2267 = true := by
  dsimp only [t2267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6109_ok,t6110_ok,t6111_ok,t6112_ok,t6113_ok,t6114_ok,t6115_ok]
  decide +kernel
def t2266 : CertTree := (.dual 10002 [(213,p 0xb96b50b5a4b9683933c72905962882),(425,p 0xb96b50b5a4b9683913c72905962882),(213,p 0xb96b50b5a4b9683913c72905962082),(426,p 0xb96b50b5a499283913c72904922082),(425,p 0x2e5ad41cc60a1082),(3404,p 0x5ad6)] [])
theorem t2266_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,2,0,5,3,0] [] [] t2266 = true := by
  decide +kernel
def t2265 : CertTree := (.dual 9999 [(165,p 0xb96b5172d281693954482906962882),(331,p 0xb96b5172d281693914472905962882),(578,p 0xb96b5172d281693914462905922082),(83,p 0x2e5ad43c529438e1082),(579,p 0x2e5ad434529438a1082),(578,p 0xb96b50631838a1082)] [])
theorem t2265_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,2,5,0,3,0] [] [] t2265 = true := by
  decide +kernel
def t2264 : CertTree := (.dual 10002 [(278,p 0xb96b5175cb41c520c4472905922082),(1111,p 0xb96b51754941c420c3c72905922082),(139,p 0xb96b50a4a438a1082),(694,p 0x172d6a0a1082)] [])
theorem t2264_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,2,0,0,3,0] [] [] t2264 = true := by
  decide +kernel
def t2263 : CertTree := (.dual 10002 [(213,p 0xb96b5175cb41c98e62873105962882),(425,p 0xb96b5175cb41c88e62873105962882),(213,p 0xb96b5175cb41c88e62873105962082),(426,p 0xb96b5174c941c88e62873104922082),(425,p 0x2e5ad41cc60a1082),(3404,p 0x5ad6)] [])
theorem t2263_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,2,0,0,3,0] [] [] t2263 = true := by
  decide +kernel
def t2262 : CertTree := (.dual 10001 [(60,p 0xb96b5175c941c89e39481ca3162882),(181,p 0xb96b5175c941c89e39481ca3122082),(964,p 0xb96b5175c941c89e314814a3122082),(60,p 0xb96b51754941c89e314814a3122082),(181,p 0xb96b5174c841c89e314814a3122082),(120,p 0x5cb5a8ba2420e3cd14a4122082),(121,p 0x172d6a26890838f14a50e1882)] [])
theorem t2262_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,2,0,0,3,0] [] [] t2262 = true := by
  decide +kernel
def t2261 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t2261_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,2,0,0,3,0] [] [] t2261 = true := by
  decide +kernel
def t2260 : CertTree := (.dual 48 [(2,p 0x172d6a2eb9683934472906962882),(1,p 0x172d6a2eb9283913c62905922082),(2,p 0x172d6a2eb9083913c62904922082),(3,p 0x172d6a2e890838f34529038e1882),(1,p 0x172d6a10840d14a50a1082),(15,p 0x5ad6)] [])
theorem t2260_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,2,0,0,3,0] [5] [] t2260 = true := by
  decide +kernel
def t673 : CertTree := (.dual 48 [(2,p 0x175d72d072689e6962882),(1,p 0x175d725072279a5922082),(2,p 0x175d721072279a4922082),(3,p 0x175d121071e69638e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t673_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,0,0,0,3] [4] [] t673 = true := by
  decide +kernel
def t671 : CertTree := (.dual 10001 [(143,p 0x172d6a16b4972d072e99e7962882),(143,p 0x172d6a16b4972d072e79e7962882),(285,p 0x172d6a16b4972d072679e5922082),(143,p 0x172d6a16b49529071e7965922082),(429,p 0x172d6a16b49529071e79658e1882),(1714,p 0x2e5ad42d691a59238a1082)] [])
theorem t671_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,0,4,3,0] [] [] t671 = true := by
  decide +kernel
def t670 : CertTree := (.dual 9998 [(526,p 0x172d6a2e5a502d272689e6962882),(181,p 0x172d6a2e5a502d27268965962882),(115,p 0x172d6a2e5a502d27268965922082),(181,p 0x172d6a2e5a502d27228965922082),(148,p 0x2e5ad425292259248e1882),(148,p 0x172d6a2259238e1882),(543,p 0x2e5ad434b10840a1082),(148,p 0xb96b50d14a50a1082)] [])
theorem t670_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,4,0,3,0] [] [] t670 = true := by
  decide +kernel
def t669 : CertTree := (.dual 10005 [(333,p 0x172d6a2eb96838b41889e7962882),(223,p 0x172d6a2eb96838a41889e6922082),(1000,p 0x172d6a2e890838841879648e1882),(555,p 0x2e5ad425291238a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t669_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,2,0,0,3,0] [] [] t669 = true := by
  decide +kernel
def t668 : CertTree := (.branch false t2268 [(1,t2269),(2,t2270),(3,t2271),(5,t2272),(7,t2273),(8,t2274),(10,t2275)])
theorem t668_ok : checkTreeNode 12 85 5 [1,0,0,0,4,0,2,0,0,3,0] [] [] t668 = true := by
  dsimp only [t668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2268_ok,t2269_ok,t2270_ok,t2271_ok,t2272_ok,t2273_ok,t2274_ok,t2275_ok]
  decide +kernel
def t667 : CertTree := (.branch false t2260 [(1,t2261),(2,t2262),(4,t2263),(5,t2264),(7,t2265),(8,t2266),(10,t2267)])
theorem t667_ok : checkTreeNode 12 85 5 [1,0,0,4,0,0,2,0,0,3,0] [] [] t667 = true := by
  dsimp only [t667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2260_ok,t2261_ok,t2262_ok,t2263_ok,t2264_ok,t2265_ok,t2266_ok,t2267_ok]
  decide +kernel
end Pure12L85
