import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189660 : CertTree := (.conflictDup 2 4 7 11)
theorem t189660_ok : checkTreeNode 12 85 14 [1,8,10,12,5,6,0,2,13,3,4] [] [] t189660 = true := by
  decide +kernel
def t189659 : CertTree := (.conflictDup 0 3 5 7)
theorem t189659_ok : checkTreeNode 12 85 14 [1,8,10,12,5,6,13,2,0,3,4] [] [] t189659 = true := by
  decide +kernel
def t189658 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t189658_ok : checkTreeNode 12 85 14 [1,8,10,12,5,6,0,2,0,3,4] [13] [] t189658 = true := by
  decide +kernel
def t189657 : CertTree := (.conflictDup 4 6 8 10)
theorem t189657_ok : checkTreeNode 12 85 14 [1,8,6,0,5,11,10,2,13,3,4] [] [] t189657 = true := by
  decide +kernel
def t189656 : CertTree := (.conflictDup 0 4 4 8)
theorem t189656_ok : checkTreeNode 12 85 14 [1,8,6,13,5,11,10,2,0,3,4] [] [] t189656 = true := by
  decide +kernel
def t189655 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189655_ok : checkTreeNode 12 85 14 [1,8,6,0,5,11,10,2,0,3,4] [13] [] t189655 = true := by
  decide +kernel
def t163404 : CertTree := (.conflictDup 3 6 8 11)
theorem t163404_ok : checkTreeNode 12 85 13 [1,9,0,8,5,6,0,2,12,3,4] [] [] t163404 = true := by
  decide +kernel
def t163403 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163403_ok : checkTreeNode 12 85 13 [1,9,0,8,5,6,12,2,0,3,4] [] [] t163403 = true := by
  decide +kernel
def t163402 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t163402_ok : checkTreeNode 12 85 13 [1,9,12,8,5,6,0,2,0,3,4] [] [] t163402 = true := by
  decide +kernel
def t163401 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163401_ok : checkTreeNode 12 85 13 [1,9,0,8,5,6,0,2,0,3,4] [12] [] t163401 = true := by
  decide +kernel
def t163400 : CertTree := (.conflictDup 1 3 7 10)
theorem t163400_ok : checkTreeNode 12 85 13 [1,9,8,0,5,6,0,2,12,3,4] [] [] t163400 = true := by
  decide +kernel
def t163399 : CertTree := (.conflictDup 0 3 5 7)
theorem t163399_ok : checkTreeNode 12 85 13 [1,9,8,0,5,6,12,2,0,3,4] [] [] t163399 = true := by
  decide +kernel
def t163398 : CertTree := (.conflictDup 1 3 3 5)
theorem t163398_ok : checkTreeNode 12 85 13 [1,9,8,12,5,6,0,2,0,3,4] [] [] t163398 = true := by
  decide +kernel
def t163397 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163397_ok : checkTreeNode 12 85 13 [1,9,8,0,5,6,0,2,0,3,4] [12] [] t163397 = true := by
  decide +kernel
def t163396 : CertTree := (.conflictDup 3 5 8 10)
theorem t163396_ok : checkTreeNode 12 85 13 [1,8,0,10,5,6,0,2,12,3,4] [] [] t163396 = true := by
  decide +kernel
def t163395 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163395_ok : checkTreeNode 12 85 13 [1,8,0,10,5,6,12,2,0,3,4] [] [] t163395 = true := by
  decide +kernel
def t163394 : CertTree := (.conflictDup 0 3 3 6)
theorem t163394_ok : checkTreeNode 12 85 13 [1,8,12,10,5,6,0,2,0,3,4] [] [] t163394 = true := by
  decide +kernel
def t163393 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163393_ok : checkTreeNode 12 85 13 [1,8,0,10,5,6,0,2,0,3,4] [12] [] t163393 = true := by
  decide +kernel
def t163392 : CertTree := (.conflictDup 0 3 8 11)
theorem t163392_ok : checkTreeNode 12 85 13 [1,8,10,0,5,6,0,2,12,3,4] [] [] t163392 = true := by
  decide +kernel
def t163391 : CertTree := (.conflictDup 1 3 5 7)
theorem t163391_ok : checkTreeNode 12 85 13 [1,8,10,0,5,6,12,2,0,3,4] [] [] t163391 = true := by
  decide +kernel
def t163390 : CertTree := (.branch false t189658 [(6,t189659),(8,t189660)])
theorem t163390_ok : checkTreeNode 12 85 13 [1,8,10,12,5,6,0,2,0,3,4] [] [] t163390 = true := by
  dsimp only [t163390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189658_ok,t189659_ok,t189660_ok]
  decide +kernel
def t163389 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163389_ok : checkTreeNode 12 85 13 [1,8,10,0,5,6,0,2,0,3,4] [12] [] t163389 = true := by
  decide +kernel
def t163388 : CertTree := (.conflictDup 4 6 8 10)
theorem t163388_ok : checkTreeNode 12 85 13 [1,8,0,6,5,10,0,2,12,3,4] [] [] t163388 = true := by
  decide +kernel
def t163387 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163387_ok : checkTreeNode 12 85 13 [1,8,0,6,5,10,12,2,0,3,4] [] [] t163387 = true := by
  decide +kernel
def t163386 : CertTree := (.conflictDup 0 3 3 6)
theorem t163386_ok : checkTreeNode 12 85 13 [1,8,12,6,5,10,0,2,0,3,4] [] [] t163386 = true := by
  decide +kernel
def t163385 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163385_ok : checkTreeNode 12 85 13 [1,8,0,6,5,10,0,2,0,3,4] [12] [] t163385 = true := by
  decide +kernel
def t163384 : CertTree := (.branch false t189655 [(3,t189656),(8,t189657)])
theorem t163384_ok : checkTreeNode 12 85 13 [1,8,6,0,5,11,10,2,0,3,4] [] [] t163384 = true := by
  dsimp only [t163384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189655_ok,t189656_ok,t189657_ok]
  decide +kernel
def t163383 : CertTree := (.conflictDup 3 6 7 11)
theorem t163383_ok : checkTreeNode 12 85 13 [1,8,0,5,6,10,0,2,12,3,4] [] [] t163383 = true := by
  decide +kernel
def t163382 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163382_ok : checkTreeNode 12 85 13 [1,8,0,5,6,10,12,2,0,3,4] [] [] t163382 = true := by
  decide +kernel
def t163381 : CertTree := (.conflictDup 0 3 3 6)
theorem t163381_ok : checkTreeNode 12 85 13 [1,8,12,5,6,10,0,2,0,3,4] [] [] t163381 = true := by
  decide +kernel
def t163380 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163380_ok : checkTreeNode 12 85 13 [1,8,0,5,6,10,0,2,0,3,4] [12] [] t163380 = true := by
  decide +kernel
def t125642 : CertTree := (.branch false t163401 [(2,t163402),(6,t163403),(8,t163404)])
theorem t125642_ok : checkTreeNode 12 85 12 [1,9,0,8,5,6,0,2,0,3,4] [] [] t125642 = true := by
  dsimp only [t125642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163401_ok,t163402_ok,t163403_ok,t163404_ok]
  decide +kernel
def t125641 : CertTree := (.branch false t163397 [(3,t163398),(6,t163399),(8,t163400)])
theorem t125641_ok : checkTreeNode 12 85 12 [1,9,8,0,5,6,0,2,0,3,4] [] [] t125641 = true := by
  dsimp only [t125641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163397_ok,t163398_ok,t163399_ok,t163400_ok]
  decide +kernel
def t125640 : CertTree := (.branch false t163393 [(2,t163394),(6,t163395),(8,t163396)])
theorem t125640_ok : checkTreeNode 12 85 12 [1,8,0,10,5,6,0,2,0,3,4] [] [] t125640 = true := by
  dsimp only [t125640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163393_ok,t163394_ok,t163395_ok,t163396_ok]
  decide +kernel
def t125639 : CertTree := (.branch false t163389 [(3,t163390),(6,t163391),(8,t163392)])
theorem t125639_ok : checkTreeNode 12 85 12 [1,8,10,0,5,6,0,2,0,3,4] [] [] t125639 = true := by
  dsimp only [t125639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163389_ok,t163390_ok,t163391_ok,t163392_ok]
  decide +kernel
def t125638 : CertTree := (.branch false t163385 [(2,t163386),(6,t163387),(8,t163388)])
theorem t125638_ok : checkTreeNode 12 85 12 [1,8,0,6,5,10,0,2,0,3,4] [] [] t125638 = true := by
  dsimp only [t125638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163385_ok,t163386_ok,t163387_ok,t163388_ok]
  decide +kernel
def t125637 : CertTree := (.conflictDup 0 3 7 10)
theorem t125637_ok : checkTreeNode 12 85 12 [1,9,6,0,5,8,0,2,11,3,4] [] [] t125637 = true := by
  decide +kernel
def t125636 : CertTree := (.conflictDup 4 6 6 8)
theorem t125636_ok : checkTreeNode 12 85 12 [1,9,6,0,5,8,11,2,0,3,4] [] [] t125636 = true := by
  decide +kernel
def t125635 : CertTree := (.conflictDup 0 3 3 5)
theorem t125635_ok : checkTreeNode 12 85 12 [1,9,6,11,5,8,0,2,0,3,4] [] [] t125635 = true := by
  decide +kernel
def t125634 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125634_ok : checkTreeNode 12 85 12 [1,9,6,0,5,8,0,2,0,3,4] [11] [] t125634 = true := by
  decide +kernel
def t125633 : CertTree := (.conflictDup 1 3 8 10)
theorem t125633_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,10,2,11,3,4] [] [] t125633 = true := by
  decide +kernel
def t125632 : CertTree := (.advance 6 8 t163384)
theorem t125632_ok : checkTreeNode 12 85 12 [1,8,6,0,5,11,10,2,0,3,4] [] [] t125632 = true := by
  dsimp only [t125632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163384_ok]
  decide +kernel
def t125631 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062873103986),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t125631_ok : checkTreeNode 12 85 12 [1,8,6,11,5,0,10,2,0,3,4] [] [] t125631 = true := by
  decide +kernel
def t125630 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125630_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,10,2,0,3,4] [11] [] t125630 = true := by
  decide +kernel
def t125629 : CertTree := (.conflictDup 4 6 8 10)
theorem t125629_ok : checkTreeNode 12 85 12 [1,9,0,5,8,6,0,2,11,3,4] [] [] t125629 = true := by
  decide +kernel
def t125628 : CertTree := (.conflictDup 3 5 6 8)
theorem t125628_ok : checkTreeNode 12 85 12 [1,9,0,5,8,6,11,2,0,3,4] [] [] t125628 = true := by
  decide +kernel
def t125627 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125627_ok : checkTreeNode 12 85 12 [1,9,11,5,8,6,0,2,0,3,4] [] [] t125627 = true := by
  decide +kernel
def t125626 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125626_ok : checkTreeNode 12 85 12 [1,9,0,5,8,6,0,2,0,3,4] [11] [] t125626 = true := by
  decide +kernel
def t125625 : CertTree := (.conflictDup 5 8 8 11)
theorem t125625_ok : checkTreeNode 12 85 12 [1,8,0,5,0,6,10,2,11,3,4] [] [] t125625 = true := by
  decide +kernel
def t125624 : CertTree := (.conflictDup 3 5 5 7)
theorem t125624_ok : checkTreeNode 12 85 12 [1,8,0,5,11,6,10,2,0,3,4] [] [] t125624 = true := by
  decide +kernel
def t125623 : CertTree := (.conflictDup 2 4 5 7)
theorem t125623_ok : checkTreeNode 12 85 12 [1,8,11,5,0,6,10,2,0,3,4] [] [] t125623 = true := by
  decide +kernel
def t125622 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125622_ok : checkTreeNode 12 85 12 [1,8,0,5,0,6,10,2,0,3,4] [11] [] t125622 = true := by
  decide +kernel
def t125621 : CertTree := (.conflictDup 4 6 7 10)
theorem t125621_ok : checkTreeNode 12 85 12 [1,8,0,5,10,6,0,2,11,3,4] [] [] t125621 = true := by
  decide +kernel
def t125620 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t125620_ok : checkTreeNode 12 85 12 [1,8,0,5,10,6,11,2,0,3,4] [] [] t125620 = true := by
  decide +kernel
def t125619 : CertTree := (.conflictDup 2 4 4 6)
theorem t125619_ok : checkTreeNode 12 85 12 [1,8,11,5,10,6,0,2,0,3,4] [] [] t125619 = true := by
  decide +kernel
def t125618 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125618_ok : checkTreeNode 12 85 12 [1,8,0,5,10,6,0,2,0,3,4] [11] [] t125618 = true := by
  decide +kernel
def t125617 : CertTree := (.conflictDup 1 3 8 11)
theorem t125617_ok : checkTreeNode 12 85 12 [1,8,10,5,0,6,0,2,11,3,4] [] [] t125617 = true := by
  decide +kernel
def t125616 : CertTree := (.conflictDup 0 3 5 8)
theorem t125616_ok : checkTreeNode 12 85 12 [1,8,10,5,0,6,11,2,0,3,4] [] [] t125616 = true := by
  decide +kernel
def t125615 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t125615_ok : checkTreeNode 12 85 12 [1,8,10,5,11,6,0,2,0,3,4] [] [] t125615 = true := by
  decide +kernel
def t125614 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125614_ok : checkTreeNode 12 85 12 [1,8,10,5,0,6,0,2,0,3,4] [11] [] t125614 = true := by
  decide +kernel
def t125613 : CertTree := (.branch false t163380 [(2,t163381),(6,t163382),(8,t163383)])
theorem t125613_ok : checkTreeNode 12 85 12 [1,8,0,5,6,10,0,2,0,3,4] [] [] t125613 = true := by
  dsimp only [t125613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163380_ok,t163381_ok,t163382_ok,t163383_ok]
  decide +kernel
def t88703 : CertTree := (.advance 4 6 t125642)
theorem t88703_ok : checkTreeNode 12 85 11 [1,9,0,8,5,6,0,2,0,3,4] [] [] t88703 = true := by
  dsimp only [t88703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125642_ok]
  decide +kernel
def t88702 : CertTree := (.advance 4 6 t125641)
theorem t88702_ok : checkTreeNode 12 85 11 [1,9,8,0,5,6,0,2,0,3,4] [] [] t88702 = true := by
  dsimp only [t88702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125641_ok]
  decide +kernel
def t88701 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t88701_ok : checkTreeNode 12 85 11 [1,8,0,0,5,6,0,2,10,3,4] [] [] t88701 = true := by
  decide +kernel
def t88700 : CertTree := (.dual 10003 [(1429,p 0x172d2812938d24318818c2),(4285,p 0x1218c6)] [])
theorem t88700_ok : checkTreeNode 12 85 11 [1,8,0,0,5,6,10,2,0,3,4] [] [] t88700 = true := by
  decide +kernel
def t88699 : CertTree := (.advance 4 6 t125640)
theorem t88699_ok : checkTreeNode 12 85 11 [1,8,0,10,5,6,0,2,0,3,4] [] [] t88699 = true := by
  dsimp only [t88699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125640_ok]
  decide +kernel
def t88698 : CertTree := (.advance 4 6 t125639)
theorem t88698_ok : checkTreeNode 12 85 11 [1,8,10,0,5,6,0,2,0,3,4] [] [] t88698 = true := by
  dsimp only [t88698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125639_ok]
  decide +kernel
def t88697 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88697_ok : checkTreeNode 12 85 11 [1,8,0,0,5,6,0,2,0,3,4] [10] [] t88697 = true := by
  decide +kernel
def t88696 : CertTree := (.dual 16 [(1,p 0x1544831431882c518828c2),(1,p 0x11346314318824318818c2),(3,p 0x1134631418c6)] [])
theorem t88696_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,0,2,10,3,4] [] [] t88696 = true := by
  decide +kernel
def t88695 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88695_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,10,2,0,3,4] [] [] t88695 = true := by
  decide +kernel
def t88694 : CertTree := (.advance 3 5 t125638)
theorem t88694_ok : checkTreeNode 12 85 11 [1,8,0,6,5,10,0,2,0,3,4] [] [] t88694 = true := by
  dsimp only [t88694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125638_ok]
  decide +kernel
def t88693 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88693_ok : checkTreeNode 12 85 11 [1,8,10,6,5,0,0,2,0,3,4] [] [] t88693 = true := by
  decide +kernel
def t88692 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88692_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,0,2,0,3,4] [10] [] t88692 = true := by
  decide +kernel
def t88691 : CertTree := (.branch false t125634 [(3,t125635),(6,t125636),(8,t125637)])
theorem t88691_ok : checkTreeNode 12 85 11 [1,9,6,0,5,8,0,2,0,3,4] [] [] t88691 = true := by
  dsimp only [t88691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125634_ok,t125635_ok,t125636_ok,t125637_ok]
  decide +kernel
def t88690 : CertTree := (.conflictDup 0 3 7 10)
theorem t88690_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,0,2,10,3,4] [] [] t88690 = true := by
  decide +kernel
def t88689 : CertTree := (.branch false t125630 [(3,t125631),(5,t125632),(8,t125633)])
theorem t88689_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,10,2,0,3,4] [] [] t88689 = true := by
  dsimp only [t88689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125630_ok,t125631_ok,t125632_ok,t125633_ok]
  decide +kernel
def t88688 : CertTree := (.conflictDup 0 3 4 6)
theorem t88688_ok : checkTreeNode 12 85 11 [1,8,6,0,5,10,0,2,0,3,4] [] [] t88688 = true := by
  decide +kernel
def t88687 : CertTree := (.conflictDup 0 3 3 5)
theorem t88687_ok : checkTreeNode 12 85 11 [1,8,6,10,5,0,0,2,0,3,4] [] [] t88687 = true := by
  decide +kernel
def t88686 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88686_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,0,2,0,3,4] [10] [] t88686 = true := by
  decide +kernel
def t88685 : CertTree := (.branch false t125626 [(2,t125627),(6,t125628),(8,t125629)])
theorem t88685_ok : checkTreeNode 12 85 11 [1,9,0,5,8,6,0,2,0,3,4] [] [] t88685 = true := by
  dsimp only [t88685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125626_ok,t125627_ok,t125628_ok,t125629_ok]
  decide +kernel
def t88684 : CertTree := (.dual 8 [(1,p 0x1120e61a314824418820c2),(1,p 0x2241cc34629020c6)] [])
theorem t88684_ok : checkTreeNode 12 85 11 [1,8,0,5,0,6,0,2,10,3,4] [] [] t88684 = true := by
  decide +kernel
def t88683 : CertTree := (.branch false t125622 [(2,t125623),(4,t125624),(8,t125625)])
theorem t88683_ok : checkTreeNode 12 85 11 [1,8,0,5,0,6,10,2,0,3,4] [] [] t88683 = true := by
  dsimp only [t88683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125622_ok,t125623_ok,t125624_ok,t125625_ok]
  decide +kernel
def t88682 : CertTree := (.branch false t125618 [(2,t125619),(6,t125620),(8,t125621)])
theorem t88682_ok : checkTreeNode 12 85 11 [1,8,0,5,10,6,0,2,0,3,4] [] [] t88682 = true := by
  dsimp only [t88682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125618_ok,t125619_ok,t125620_ok,t125621_ok]
  decide +kernel
def t88681 : CertTree := (.branch false t125614 [(4,t125615),(6,t125616),(8,t125617)])
theorem t88681_ok : checkTreeNode 12 85 11 [1,8,10,5,0,6,0,2,0,3,4] [] [] t88681 = true := by
  dsimp only [t88681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125614_ok,t125615_ok,t125616_ok,t125617_ok]
  decide +kernel
def t88680 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88680_ok : checkTreeNode 12 85 11 [1,8,0,5,0,6,0,2,0,3,4] [10] [] t88680 = true := by
  decide +kernel
def t88679 : CertTree := (.dual 16 [(1,p 0x1544831431882c518828c2),(1,p 0x11346314318824318818c2),(3,p 0x1134631418c6)] [])
theorem t88679_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,0,2,10,3,4] [] [] t88679 = true := by
  decide +kernel
def t88678 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88678_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,10,2,0,3,4] [] [] t88678 = true := by
  decide +kernel
def t88677 : CertTree := (.advance 3 5 t125613)
theorem t88677_ok : checkTreeNode 12 85 11 [1,8,0,5,6,10,0,2,0,3,4] [] [] t88677 = true := by
  dsimp only [t88677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125613_ok]
  decide +kernel
def t88676 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88676_ok : checkTreeNode 12 85 11 [1,8,10,5,6,0,0,2,0,3,4] [] [] t88676 = true := by
  decide +kernel
def t88675 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88675_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,0,2,0,3,4] [10] [] t88675 = true := by
  decide +kernel
def t52663 : CertTree := (.conflictDup 4 6 7 9)
theorem t52663_ok : checkTreeNode 12 85 10 [1,0,0,8,5,6,0,2,9,3,4] [] [] t52663 = true := by
  decide +kernel
def t52662 : CertTree := (.conflictDup 4 6 6 8)
theorem t52662_ok : checkTreeNode 12 85 10 [1,0,0,8,5,6,9,2,0,3,4] [] [] t52662 = true := by
  decide +kernel
def t52661 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t52661_ok : checkTreeNode 12 85 10 [1,0,9,8,5,6,0,2,0,3,4] [] [] t52661 = true := by
  decide +kernel
def t52660 : CertTree := (.advance 0 2 t88703)
theorem t52660_ok : checkTreeNode 12 85 10 [1,9,0,8,5,6,0,2,0,3,4] [] [] t52660 = true := by
  dsimp only [t52660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88703_ok]
  decide +kernel
def t52659 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t52659_ok : checkTreeNode 12 85 10 [1,0,0,8,5,6,0,2,0,3,4] [9] [] t52659 = true := by
  decide +kernel
def t52658 : CertTree := (.conflictDup 4 6 7 9)
theorem t52658_ok : checkTreeNode 12 85 10 [1,0,8,0,5,6,0,2,9,3,4] [] [] t52658 = true := by
  decide +kernel
def t52657 : CertTree := (.conflictDup 4 6 6 8)
theorem t52657_ok : checkTreeNode 12 85 10 [1,0,8,0,5,6,9,2,0,3,4] [] [] t52657 = true := by
  decide +kernel
def t52656 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t52656_ok : checkTreeNode 12 85 10 [1,0,8,9,5,6,0,2,0,3,4] [] [] t52656 = true := by
  decide +kernel
def t52655 : CertTree := (.advance 0 2 t88702)
theorem t52655_ok : checkTreeNode 12 85 10 [1,9,8,0,5,6,0,2,0,3,4] [] [] t52655 = true := by
  dsimp only [t52655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88702_ok]
  decide +kernel
def t52654 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52654_ok : checkTreeNode 12 85 10 [1,0,8,0,5,6,0,2,0,3,4] [9] [] t52654 = true := by
  decide +kernel
def t52653 : CertTree := (.branch false t88697 [(2,t88698),(3,t88699),(6,t88700),(8,t88701)])
theorem t52653_ok : checkTreeNode 12 85 10 [1,8,0,0,5,6,0,2,0,3,4] [] [] t52653 = true := by
  dsimp only [t52653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88697_ok,t88698_ok,t88699_ok,t88700_ok,t88701_ok]
  decide +kernel
def t52652 : CertTree := (.branch false t88692 [(2,t88693),(5,t88694),(6,t88695),(8,t88696)])
theorem t52652_ok : checkTreeNode 12 85 10 [1,8,0,6,5,0,0,2,0,3,4] [] [] t52652 = true := by
  dsimp only [t52652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88692_ok,t88693_ok,t88694_ok,t88695_ok,t88696_ok]
  decide +kernel
def t52651 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52651_ok : checkTreeNode 12 85 10 [1,0,6,0,5,8,0,2,9,3,4] [] [] t52651 = true := by
  decide +kernel
def t52650 : CertTree := (.dual 9998 [(333,p 0x5cb4a05a4e2d2614929120831a3082),(667,p 0x172d2814938d1483122082),(1333,p 0xa1082)] [])
theorem t52650_ok : checkTreeNode 12 85 10 [1,0,6,0,5,8,9,2,0,3,4] [] [] t52650 = true := by
  decide +kernel
def t52649 : CertTree := (.dual 10002 [(833,p 0x172d282241cc20e5122082),(834,p 0x172d282241cc20e50e1882)] [])
theorem t52649_ok : checkTreeNode 12 85 10 [1,0,6,9,5,8,0,2,0,3,4] [] [] t52649 = true := by
  decide +kernel
def t52648 : CertTree := (.advance 0 2 t88691)
theorem t52648_ok : checkTreeNode 12 85 10 [1,9,6,0,5,8,0,2,0,3,4] [] [] t52648 = true := by
  dsimp only [t52648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88691_ok]
  decide +kernel
def t52647 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52647_ok : checkTreeNode 12 85 10 [1,0,6,0,5,8,0,2,0,3,4] [9] [] t52647 = true := by
  decide +kernel
def t52646 : CertTree := (.branch false t88686 [(3,t88687),(5,t88688),(6,t88689),(8,t88690)])
theorem t52646_ok : checkTreeNode 12 85 10 [1,8,6,0,5,0,0,2,0,3,4] [] [] t52646 = true := by
  dsimp only [t52646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88686_ok,t88687_ok,t88688_ok,t88689_ok,t88690_ok]
  decide +kernel
def t52645 : CertTree := (.conflictDup 4 6 7 10)
theorem t52645_ok : checkTreeNode 12 85 10 [1,0,0,5,8,6,0,2,9,3,4] [] [] t52645 = true := by
  decide +kernel
def t52644 : CertTree := (.dual 33 [(1,p 0x5cb4a05a4e2d2614928949079e3882),(2,p 0xb94940949c5922082),(2,p 0xb4a448a1082)] [])
theorem t52644_ok : checkTreeNode 12 85 10 [1,0,0,5,8,6,9,2,0,3,4] [] [] t52644 = true := by
  decide +kernel
def t52643 : CertTree := (.conflictDup 2 4 4 6)
theorem t52643_ok : checkTreeNode 12 85 10 [1,0,9,5,8,6,0,2,0,3,4] [] [] t52643 = true := by
  decide +kernel
def t52642 : CertTree := (.advance 0 2 t88685)
theorem t52642_ok : checkTreeNode 12 85 10 [1,9,0,5,8,6,0,2,0,3,4] [] [] t52642 = true := by
  dsimp only [t52642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88685_ok]
  decide +kernel
def t52641 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t52641_ok : checkTreeNode 12 85 10 [1,0,0,5,8,6,0,2,0,3,4] [9] [] t52641 = true := by
  decide +kernel
def t52640 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52640_ok : checkTreeNode 12 85 10 [1,0,8,5,0,6,0,2,9,3,4] [] [] t52640 = true := by
  decide +kernel
def t52639 : CertTree := (.dual 10002 [(526,p 0x5cb4a05a4e292622414818a3162882),(527,p 0x2e5a50292722314814a3122082),(1315,p 0xa1082)] [])
theorem t52639_ok : checkTreeNode 12 85 10 [1,0,8,5,0,6,9,2,0,3,4] [] [] t52639 = true := by
  decide +kernel
def t52638 : CertTree := (.dual 9998 [(333,p 0x2e5a505c939841ca1ce4162882),(667,p 0x172d282641cc1ce5122082),(333,p 0x172d282241cc1ce5122082),(667,p 0x1ce70a1082)] [])
theorem t52638_ok : checkTreeNode 12 85 10 [1,0,8,5,9,6,0,2,0,3,4] [] [] t52638 = true := by
  decide +kernel
def t52637 : CertTree := (.dual 10003 [(278,p 0x5cb4a0b96731120a41051862883142),(1111,p 0x172d282241cc3462902946),(1111,p 0x39ce)] [])
theorem t52637_ok : checkTreeNode 12 85 10 [1,9,8,5,0,6,0,2,0,3,4] [] [] t52637 = true := by
  decide +kernel
def t52636 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52636_ok : checkTreeNode 12 85 10 [1,0,8,5,0,6,0,2,0,3,4] [9] [] t52636 = true := by
  decide +kernel
def t52635 : CertTree := (.branch false t88680 [(2,t88681),(4,t88682),(6,t88683),(8,t88684)])
theorem t52635_ok : checkTreeNode 12 85 10 [1,8,0,5,0,6,0,2,0,3,4] [] [] t52635 = true := by
  dsimp only [t52635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88680_ok,t88681_ok,t88682_ok,t88683_ok,t88684_ok]
  decide +kernel
def t52634 : CertTree := (.branch false t88675 [(2,t88676),(5,t88677),(6,t88678),(8,t88679)])
theorem t52634_ok : checkTreeNode 12 85 10 [1,8,0,5,6,0,0,2,0,3,4] [] [] t52634 = true := by
  dsimp only [t52634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88675_ok,t88676_ok,t88677_ok,t88678_ok,t88679_ok]
  decide +kernel
def t27834 : CertTree := (.conflictDup 4 6 8 10)
theorem t27834_ok : checkTreeNode 12 85 9 [1,0,0,0,5,6,0,2,8,3,4] [] [] t27834 = true := by
  decide +kernel
def t27833 : CertTree := (.dual 10005 [(429,p 0xb96940b49c5a4c2d252289a3082),(238,p 0xb96940b49c5a4c2d25226962882),(285,p 0x1238a1082),(1334,p 0x38a1082),(285,p 0xa1082)] [])
theorem t27833_ok : checkTreeNode 12 85 9 [1,0,0,0,5,6,8,2,0,3,4] [] [] t27833 = true := by
  decide +kernel
def t27832 : CertTree := (.branch false t52659 [(1,t52660),(2,t52661),(6,t52662),(8,t52663)])
theorem t27832_ok : checkTreeNode 12 85 9 [1,0,0,8,5,6,0,2,0,3,4] [] [] t27832 = true := by
  dsimp only [t27832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52659_ok,t52660_ok,t52661_ok,t52662_ok,t52663_ok]
  decide +kernel
def t27831 : CertTree := (.branch false t52654 [(1,t52655),(3,t52656),(6,t52657),(8,t52658)])
theorem t27831_ok : checkTreeNode 12 85 9 [1,0,8,0,5,6,0,2,0,3,4] [] [] t27831 = true := by
  dsimp only [t27831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52654_ok,t52655_ok,t52656_ok,t52657_ok,t52658_ok]
  decide +kernel
def t27830 : CertTree := (.advance 0 2 t52653)
theorem t27830_ok : checkTreeNode 12 85 9 [1,8,0,0,5,6,0,2,0,3,4] [] [] t27830 = true := by
  dsimp only [t27830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52653_ok]
  decide +kernel
def t27829 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t27829_ok : checkTreeNode 12 85 9 [1,0,0,0,5,6,0,2,0,3,4] [8] [] t27829 = true := by
  decide +kernel
def t27828 : CertTree := (.conflictDup 3 5 8 10)
theorem t27828_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,0,2,8,3,4] [] [] t27828 = true := by
  decide +kernel
def t27827 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t27827_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,8,2,0,3,4] [] [] t27827 = true := by
  decide +kernel
def t27826 : CertTree := (.dual 5001 [(278,p 0xb96941724e61072883906962882),(111,p 0xb96941520e61072873906962882),(222,p 0x2e5a5044739858e1882)] [])
theorem t27826_ok : checkTreeNode 12 85 9 [1,0,0,6,5,8,0,2,0,3,4] [] [] t27826 = true := by
  decide +kernel
def t27825 : CertTree := (.dual 16 [(1,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a08a2398a18c4122082)] [])
theorem t27825_ok : checkTreeNode 12 85 9 [1,0,8,6,5,0,0,2,0,3,4] [] [] t27825 = true := by
  decide +kernel
def t27824 : CertTree := (.advance 0 2 t52652)
theorem t27824_ok : checkTreeNode 12 85 9 [1,8,0,6,5,0,0,2,0,3,4] [] [] t27824 = true := by
  dsimp only [t27824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52652_ok]
  decide +kernel
def t27823 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t27823_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,0,2,0,3,4] [8] [] t27823 = true := by
  decide +kernel
def t27822 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t27822_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,0,2,8,3,4] [] [] t27822 = true := by
  decide +kernel
def t27821 : CertTree := (.dual 10001 [(192,p 0xb96940b49c990628f1883162882),(385,p 0xb96940b49c890628d1883162882),(577,p 0xb96940a49c890628d1483122082),(961,p 0x18c60a1082)] [])
theorem t27821_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,8,2,0,3,4] [] [] t27821 = true := by
  decide +kernel
def t27820 : CertTree := (.branch false t52647 [(1,t52648),(3,t52649),(6,t52650),(8,t52651)])
theorem t27820_ok : checkTreeNode 12 85 9 [1,0,6,0,5,8,0,2,0,3,4] [] [] t27820 = true := by
  dsimp only [t27820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52647_ok,t52648_ok,t52649_ok,t52650_ok,t52651_ok]
  decide +kernel
def t27819 : CertTree := (.dual 16 [(1,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a08a2398a18c4122082)] [])
theorem t27819_ok : checkTreeNode 12 85 9 [1,0,6,8,5,0,0,2,0,3,4] [] [] t27819 = true := by
  decide +kernel
def t27818 : CertTree := (.advance 0 2 t52646)
theorem t27818_ok : checkTreeNode 12 85 9 [1,8,6,0,5,0,0,2,0,3,4] [] [] t27818 = true := by
  dsimp only [t27818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52646_ok]
  decide +kernel
def t27817 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t27817_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,0,2,0,3,4] [8] [] t27817 = true := by
  decide +kernel
def t27816 : CertTree := (.dual 10002 [(1429,p 0x2241cc3c62904922082),(714,p 0x2241cc34629048a1082)] [])
theorem t27816_ok : checkTreeNode 12 85 9 [1,0,0,5,0,6,0,2,8,3,4] [] [] t27816 = true := by
  decide +kernel
def t27815 : CertTree := (.dual 9996 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t27815_ok : checkTreeNode 12 85 9 [1,0,0,5,0,6,8,2,0,3,4] [] [] t27815 = true := by
  decide +kernel
def t27814 : CertTree := (.branch false t52641 [(1,t52642),(2,t52643),(6,t52644),(8,t52645)])
theorem t27814_ok : checkTreeNode 12 85 9 [1,0,0,5,8,6,0,2,0,3,4] [] [] t27814 = true := by
  dsimp only [t27814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52641_ok,t52642_ok,t52643_ok,t52644_ok,t52645_ok]
  decide +kernel
def t27813 : CertTree := (.branch false t52636 [(1,t52637),(4,t52638),(6,t52639),(8,t52640)])
theorem t27813_ok : checkTreeNode 12 85 9 [1,0,8,5,0,6,0,2,0,3,4] [] [] t27813 = true := by
  dsimp only [t27813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52636_ok,t52637_ok,t52638_ok,t52639_ok,t52640_ok]
  decide +kernel
def t27812 : CertTree := (.advance 0 2 t52635)
theorem t27812_ok : checkTreeNode 12 85 9 [1,8,0,5,0,6,0,2,0,3,4] [] [] t27812 = true := by
  dsimp only [t27812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52635_ok]
  decide +kernel
def t27811 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t27811_ok : checkTreeNode 12 85 9 [1,0,0,5,0,6,0,2,0,3,4] [8] [] t27811 = true := by
  decide +kernel
def t27810 : CertTree := (.conflictDup 3 5 8 10)
theorem t27810_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,0,2,8,3,4] [] [] t27810 = true := by
  decide +kernel
def t27809 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t27809_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,8,2,0,3,4] [] [] t27809 = true := by
  decide +kernel
def t27808 : CertTree := (.dual 10000 [(625,p 0xb96941724e61072883906962882),(312,p 0x2e5a504483985922082),(313,p 0x2e5a5044839858e1882)] [])
theorem t27808_ok : checkTreeNode 12 85 9 [1,0,0,5,6,8,0,2,0,3,4] [] [] t27808 = true := by
  decide +kernel
def t27807 : CertTree := (.dual 16 [(1,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a08a2398a18c4122082)] [])
theorem t27807_ok : checkTreeNode 12 85 9 [1,0,8,5,6,0,0,2,0,3,4] [] [] t27807 = true := by
  decide +kernel
def t27806 : CertTree := (.advance 0 2 t52634)
theorem t27806_ok : checkTreeNode 12 85 9 [1,8,0,5,6,0,0,2,0,3,4] [] [] t27806 = true := by
  dsimp only [t27806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52634_ok]
  decide +kernel
def t27805 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t27805_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,0,2,0,3,4] [8] [] t27805 = true := by
  decide +kernel
def t14033 : CertTree := (.branch false t27829 [(1,t27830),(2,t27831),(3,t27832),(6,t27833),(8,t27834)])
theorem t14033_ok : checkTreeNode 12 85 8 [1,0,0,0,5,6,0,2,0,3,4] [] [] t14033 = true := by
  dsimp only [t14033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27829_ok,t27830_ok,t27831_ok,t27832_ok,t27833_ok,t27834_ok]
  decide +kernel
def t14032 : CertTree := (.branch false t27823 [(1,t27824),(2,t27825),(5,t27826),(6,t27827),(8,t27828)])
theorem t14032_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,0,2,0,3,4] [] [] t14032 = true := by
  dsimp only [t14032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27823_ok,t27824_ok,t27825_ok,t27826_ok,t27827_ok,t27828_ok]
  decide +kernel
def t14031 : CertTree := (.branch false t27817 [(1,t27818),(3,t27819),(5,t27820),(6,t27821),(8,t27822)])
theorem t14031_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,0,2,0,3,4] [] [] t14031 = true := by
  dsimp only [t14031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27817_ok,t27818_ok,t27819_ok,t27820_ok,t27821_ok,t27822_ok]
  decide +kernel
def t14030 : CertTree := (.branch false t27811 [(1,t27812),(2,t27813),(4,t27814),(6,t27815),(8,t27816)])
theorem t14030_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,0,2,0,3,4] [] [] t14030 = true := by
  dsimp only [t14030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27811_ok,t27812_ok,t27813_ok,t27814_ok,t27815_ok,t27816_ok]
  decide +kernel
def t14029 : CertTree := (.branch false t27805 [(1,t27806),(2,t27807),(5,t27808),(6,t27809),(8,t27810)])
theorem t14029_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,0,2,0,3,4] [] [] t14029 = true := by
  dsimp only [t14029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27805_ok,t27806_ok,t27807_ok,t27808_ok,t27809_ok,t27810_ok]
  decide +kernel
def t6431 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6431_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,0,2,6,3,4] [] [] t6431 = true := by
  decide +kernel
def t6430 : CertTree := (.dual 10002 [(57,p 0x172d281693972cc52289e3882),(125,p 0x172d281693972cc5227962882),(727,p 0x172d2816939320c51e5962882),(80,p 0x18c61238a1082),(1091,p 0x38a1082),(79,p 0xa1082)] [])
theorem t6430_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,6,2,0,3,4] [] [] t6430 = true := by
  decide +kernel
def t6429 : CertTree := (.advance 9 11 t14033)
theorem t6429_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,0,2,0,3,4] [] [] t6429 = true := by
  dsimp only [t6429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14033_ok]
  decide +kernel
def t6428 : CertTree := (.advance 9 11 t14032)
theorem t6428_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,0,2,0,3,4] [] [] t6428 = true := by
  dsimp only [t6428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14032_ok]
  decide +kernel
def t6427 : CertTree := (.advance 9 11 t14031)
theorem t6427_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,0,2,0,3,4] [] [] t6427 = true := by
  dsimp only [t6427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14031_ok]
  decide +kernel
def t6426 : CertTree := (.conflictDup 0 2 9 11)
theorem t6426_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,0,2,0,3,4] [] [] t6426 = true := by
  decide +kernel
def t6425 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6425_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,0,2,0,3,4] [6] [] t6425 = true := by
  decide +kernel
def t6424 : CertTree := (.dual 48 [(2,p 0x5d34472906962882),(1,p 0x4d13c62905922082),(2,p 0x4513c62904922082),(3,p 0x44f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6424_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,0,2,6,3,4] [] [] t6424 = true := by
  decide +kernel
def t6423 : CertTree := (.dual 10005 [(280,p 0x172d281693974482907962882),(124,p 0x172d281693954472905962882),(403,p 0x172d281693934472905962882),(125,p 0x172d281693934472905922082),(93,p 0x34529438a1082),(1211,p 0x38a1082),(93,p 0xa1082)] [])
theorem t6423_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,6,2,0,3,4] [] [] t6423 = true := by
  decide +kernel
def t6422 : CertTree := (.advance 9 11 t14030)
theorem t6422_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,0,2,0,3,4] [] [] t6422 = true := by
  dsimp only [t6422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14030_ok]
  decide +kernel
def t6421 : CertTree := (.advance 9 11 t14029)
theorem t6421_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,0,2,0,3,4] [] [] t6421 = true := by
  dsimp only [t6421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14029_ok]
  decide +kernel
def t6420 : CertTree := (.dual 9999 [(161,p 0x172d282eaa2414820a31a3082),(1089,p 0x172d282689e314814a3122082),(121,p 0x1729282289a314814a3122082),(282,p 0x44d14a50e1882)] [])
theorem t6420_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,0,2,0,3,4] [] [] t6420 = true := by
  decide +kernel
def t6419 : CertTree := (.conflictDup 0 2 9 11)
theorem t6419_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,0,2,0,3,4] [] [] t6419 = true := by
  decide +kernel
def t6418 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6418_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,0,2,0,3,4] [6] [] t6418 = true := by
  decide +kernel
def t2419 : CertTree := (.branch false t6425 [(1,t6426),(2,t6427),(3,t6428),(5,t6429),(6,t6430),(8,t6431)])
theorem t2419_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,0,2,0,3,4] [] [] t2419 = true := by
  dsimp only [t2419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6425_ok,t6426_ok,t6427_ok,t6428_ok,t6429_ok,t6430_ok,t6431_ok]
  decide +kernel
def t2418 : CertTree := (.branch false t6418 [(1,t6419),(2,t6420),(4,t6421),(5,t6422),(6,t6423),(8,t6424)])
theorem t2418_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,0,2,0,3,4] [] [] t2418 = true := by
  dsimp only [t2418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6418_ok,t6419_ok,t6420_ok,t6421_ok,t6422_ok,t6423_ok,t6424_ok]
  decide +kernel
end Pure12L85
