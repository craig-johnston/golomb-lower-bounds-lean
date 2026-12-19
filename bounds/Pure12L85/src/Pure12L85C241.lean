import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210378 : CertTree := (.conflictDup 2 4 8 11)
theorem t210378_ok : checkTreeNode 12 85 17 [1,8,5,16,3,7,12,11,15,2,4] [] [] t210378 = true := by
  decide +kernel
def t210377 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210377_ok : checkTreeNode 12 85 17 [1,8,5,0,3,7,12,11,15,2,4] [16] [] t210377 = true := by
  decide +kernel
def t210376 : CertTree := (.conflictDup 2 4 8 11)
theorem t210376_ok : checkTreeNode 12 85 17 [1,7,5,16,3,11,9,10,15,2,4] [] [] t210376 = true := by
  decide +kernel
def t210375 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210375_ok : checkTreeNode 12 85 17 [1,7,5,0,3,11,9,10,15,2,4] [16] [] t210375 = true := by
  decide +kernel
def t208792 : CertTree := (.conflictDup 4 6 6 8)
theorem t208792_ok : checkTreeNode 12 85 16 [1,8,5,0,3,15,7,11,10,2,4] [] [] t208792 = true := by
  decide +kernel
def t208791 : CertTree := (.conflictDup 2 5 7 10)
theorem t208791_ok : checkTreeNode 12 85 16 [1,8,5,15,3,0,7,11,10,2,4] [] [] t208791 = true := by
  decide +kernel
def t208790 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208790_ok : checkTreeNode 12 85 16 [1,8,5,0,3,0,7,11,10,2,4] [15] [] t208790 = true := by
  decide +kernel
def t208789 : CertTree := (.branch false t210377 [(3,t210378)])
theorem t208789_ok : checkTreeNode 12 85 16 [1,8,5,0,3,7,12,11,15,2,4] [] [] t208789 = true := by
  dsimp only [t208789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210377_ok,t210378_ok]
  decide +kernel
def t208788 : CertTree := (.conflictDup 2 5 6 8)
theorem t208788_ok : checkTreeNode 12 85 16 [1,8,5,15,3,7,12,11,0,2,4] [] [] t208788 = true := by
  decide +kernel
def t208787 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208787_ok : checkTreeNode 12 85 16 [1,8,5,0,3,7,12,11,0,2,4] [15] [] t208787 = true := by
  decide +kernel
def t208786 : CertTree := (.conflictDup 4 7 8 11)
theorem t208786_ok : checkTreeNode 12 85 16 [1,8,5,0,3,7,11,12,15,2,4] [] [] t208786 = true := by
  decide +kernel
def t208785 : CertTree := (.conflictDup 2 5 6 8)
theorem t208785_ok : checkTreeNode 12 85 16 [1,8,5,15,3,7,11,12,0,2,4] [] [] t208785 = true := by
  decide +kernel
def t208784 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208784_ok : checkTreeNode 12 85 16 [1,8,5,0,3,7,11,12,0,2,4] [15] [] t208784 = true := by
  decide +kernel
def t208783 : CertTree := (.conflictDup 5 7 8 11)
theorem t208783_ok : checkTreeNode 12 85 16 [1,7,5,0,3,11,10,9,15,2,4] [] [] t208783 = true := by
  decide +kernel
def t208782 : CertTree := (.conflictDup 1 5 5 8)
theorem t208782_ok : checkTreeNode 12 85 16 [1,7,5,15,3,11,10,9,0,2,4] [] [] t208782 = true := by
  decide +kernel
def t208781 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208781_ok : checkTreeNode 12 85 16 [1,7,5,0,3,11,10,9,0,2,4] [15] [] t208781 = true := by
  decide +kernel
def t208780 : CertTree := (.branch false t210375 [(3,t210376)])
theorem t208780_ok : checkTreeNode 12 85 16 [1,7,5,0,3,11,9,10,15,2,4] [] [] t208780 = true := by
  dsimp only [t208780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210375_ok,t210376_ok]
  decide +kernel
def t208779 : CertTree := (.conflictDup 1 5 5 8)
theorem t208779_ok : checkTreeNode 12 85 16 [1,7,5,15,3,11,9,10,0,2,4] [] [] t208779 = true := by
  decide +kernel
def t208778 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208778_ok : checkTreeNode 12 85 16 [1,7,5,0,3,11,9,10,0,2,4] [15] [] t208778 = true := by
  decide +kernel
def t203342 : CertTree := (.branch false t208790 [(3,t208791),(5,t208792)])
theorem t203342_ok : checkTreeNode 12 85 15 [1,8,5,0,3,0,7,11,10,2,4] [] [] t203342 = true := by
  dsimp only [t203342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208790_ok,t208791_ok,t208792_ok]
  decide +kernel
def t203341 : CertTree := (.branch false t208787 [(3,t208788),(8,t208789)])
theorem t203341_ok : checkTreeNode 12 85 15 [1,8,5,0,3,7,12,11,0,2,4] [] [] t203341 = true := by
  dsimp only [t203341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208787_ok,t208788_ok,t208789_ok]
  decide +kernel
def t203340 : CertTree := (.branch false t208784 [(3,t208785),(8,t208786)])
theorem t203340_ok : checkTreeNode 12 85 15 [1,8,5,0,3,7,11,12,0,2,4] [] [] t203340 = true := by
  dsimp only [t203340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208784_ok,t208785_ok,t208786_ok]
  decide +kernel
def t203339 : CertTree := (.branch false t208781 [(3,t208782),(8,t208783)])
theorem t203339_ok : checkTreeNode 12 85 15 [1,7,5,0,3,11,10,9,0,2,4] [] [] t203339 = true := by
  dsimp only [t203339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208781_ok,t208782_ok,t208783_ok]
  decide +kernel
def t203338 : CertTree := (.branch false t208778 [(3,t208779),(8,t208780)])
theorem t203338_ok : checkTreeNode 12 85 15 [1,7,5,0,3,11,9,10,0,2,4] [] [] t203338 = true := by
  dsimp only [t203338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208778_ok,t208779_ok,t208780_ok]
  decide +kernel
def t190624 : CertTree := (.conflictDup 3 6 8 11)
theorem t190624_ok : checkTreeNode 12 85 14 [1,9,12,11,3,5,0,7,13,2,4] [] [] t190624 = true := by
  decide +kernel
def t190623 : CertTree := (.conflictDup 1 3 4 7)
theorem t190623_ok : checkTreeNode 12 85 14 [1,9,12,11,3,5,13,7,0,2,4] [] [] t190623 = true := by
  decide +kernel
def t190622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190622_ok : checkTreeNode 12 85 14 [1,9,12,11,3,5,0,7,0,2,4] [13] [] t190622 = true := by
  decide +kernel
def t190621 : CertTree := (.conflictDup 5 7 8 11)
theorem t190621_ok : checkTreeNode 12 85 14 [1,9,7,0,3,5,13,11,12,2,4] [] [] t190621 = true := by
  decide +kernel
def t190620 : CertTree := (.conflictDup 1 4 7 11)
theorem t190620_ok : checkTreeNode 12 85 14 [1,9,7,13,3,5,0,11,12,2,4] [] [] t190620 = true := by
  decide +kernel
def t190619 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t190619_ok : checkTreeNode 12 85 14 [1,9,7,0,3,5,0,11,12,2,4] [13] [] t190619 = true := by
  decide +kernel
def t190618 : CertTree := (.conflictDup 6 8 8 11)
theorem t190618_ok : checkTreeNode 12 85 14 [1,9,5,0,3,8,12,7,13,2,4] [] [] t190618 = true := by
  decide +kernel
def t190617 : CertTree := (.conflictDup 1 4 5 8)
theorem t190617_ok : checkTreeNode 12 85 14 [1,9,5,13,3,8,12,7,0,2,4] [] [] t190617 = true := by
  decide +kernel
def t190616 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190616_ok : checkTreeNode 12 85 14 [1,9,5,0,3,8,12,7,0,2,4] [13] [] t190616 = true := by
  decide +kernel
def t190615 : CertTree := (.advance 0 3 t203342)
theorem t190615_ok : checkTreeNode 12 85 14 [1,8,5,0,3,0,7,11,10,2,4] [] [] t190615 = true := by
  dsimp only [t190615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203342_ok]
  decide +kernel
def t190614 : CertTree := (.advance 0 3 t203341)
theorem t190614_ok : checkTreeNode 12 85 14 [1,8,5,0,3,7,12,11,0,2,4] [] [] t190614 = true := by
  dsimp only [t190614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203341_ok]
  decide +kernel
def t190613 : CertTree := (.advance 0 3 t203340)
theorem t190613_ok : checkTreeNode 12 85 14 [1,8,5,0,3,7,11,12,0,2,4] [] [] t190613 = true := by
  dsimp only [t190613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203340_ok]
  decide +kernel
def t190612 : CertTree := (.advance 4 6 t203339)
theorem t190612_ok : checkTreeNode 12 85 14 [1,7,5,0,3,11,10,9,0,2,4] [] [] t190612 = true := by
  dsimp only [t190612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203339_ok]
  decide +kernel
def t190611 : CertTree := (.advance 4 6 t203338)
theorem t190611_ok : checkTreeNode 12 85 14 [1,7,5,0,3,11,9,10,0,2,4] [] [] t190611 = true := by
  dsimp only [t190611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203338_ok]
  decide +kernel
def t165407 : CertTree := (.conflictDup 1 3 7 9)
theorem t165407_ok : checkTreeNode 12 85 13 [1,10,9,0,3,5,0,7,12,2,4] [] [] t165407 = true := by
  decide +kernel
def t165406 : CertTree := (.conflictDup 1 3 6 8)
theorem t165406_ok : checkTreeNode 12 85 13 [1,10,9,0,3,5,12,7,0,2,4] [] [] t165406 = true := by
  decide +kernel
def t165405 : CertTree := (.conflictDup 0 3 3 6)
theorem t165405_ok : checkTreeNode 12 85 13 [1,10,9,12,3,5,0,7,0,2,4] [] [] t165405 = true := by
  decide +kernel
def t165404 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165404_ok : checkTreeNode 12 85 13 [1,10,9,0,3,5,0,7,0,2,4] [12] [] t165404 = true := by
  decide +kernel
def t165403 : CertTree := (.conflictDup 3 5 8 10)
theorem t165403_ok : checkTreeNode 12 85 13 [1,9,0,11,3,5,0,7,12,2,4] [] [] t165403 = true := by
  decide +kernel
def t165402 : CertTree := (.conflictDup 3 6 6 8)
theorem t165402_ok : checkTreeNode 12 85 13 [1,9,0,11,3,5,12,7,0,2,4] [] [] t165402 = true := by
  decide +kernel
def t165401 : CertTree := (.branch false t190622 [(6,t190623),(8,t190624)])
theorem t165401_ok : checkTreeNode 12 85 13 [1,9,12,11,3,5,0,7,0,2,4] [] [] t165401 = true := by
  dsimp only [t165401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190622_ok,t190623_ok,t190624_ok]
  decide +kernel
def t165400 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165400_ok : checkTreeNode 12 85 13 [1,9,0,11,3,5,0,7,0,2,4] [12] [] t165400 = true := by
  decide +kernel
def t165399 : CertTree := (.conflictDup 0 3 7 10)
theorem t165399_ok : checkTreeNode 12 85 13 [1,9,11,0,3,5,0,7,12,2,4] [] [] t165399 = true := by
  decide +kernel
def t165398 : CertTree := (.conflictDup 1 3 4 7)
theorem t165398_ok : checkTreeNode 12 85 13 [1,9,11,0,3,5,12,7,0,2,4] [] [] t165398 = true := by
  decide +kernel
def t165397 : CertTree := (.conflictDup 1 3 3 6)
theorem t165397_ok : checkTreeNode 12 85 13 [1,9,11,12,3,5,0,7,0,2,4] [] [] t165397 = true := by
  decide +kernel
def t165396 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165396_ok : checkTreeNode 12 85 13 [1,9,11,0,3,5,0,7,0,2,4] [12] [] t165396 = true := by
  decide +kernel
def t165395 : CertTree := (.conflictDup 0 3 8 11)
theorem t165395_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,0,9,12,2,4] [] [] t165395 = true := by
  decide +kernel
def t165394 : CertTree := (.conflictDup 1 3 5 7)
theorem t165394_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,12,9,0,2,4] [] [] t165394 = true := by
  decide +kernel
def t165393 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t165393_ok : checkTreeNode 12 85 13 [1,10,7,12,3,5,0,9,0,2,4] [] [] t165393 = true := by
  decide +kernel
def t165392 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165392_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,0,9,0,2,4] [12] [] t165392 = true := by
  decide +kernel
def t165391 : CertTree := (.branch false t190619 [(3,t190620),(6,t190621)])
theorem t165391_ok : checkTreeNode 12 85 13 [1,9,7,0,3,5,0,11,12,2,4] [] [] t165391 = true := by
  dsimp only [t165391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190619_ok,t190620_ok,t190621_ok]
  decide +kernel
def t165390 : CertTree := (.conflictDup 0 3 5 7)
theorem t165390_ok : checkTreeNode 12 85 13 [1,9,7,0,3,5,12,11,0,2,4] [] [] t165390 = true := by
  decide +kernel
def t165389 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165389_ok : checkTreeNode 12 85 13 [1,9,7,12,3,5,0,11,0,2,4] [] [] t165389 = true := by
  decide +kernel
def t165388 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165388_ok : checkTreeNode 12 85 13 [1,9,7,0,3,5,0,11,0,2,4] [12] [] t165388 = true := by
  decide +kernel
def t165387 : CertTree := (.conflictDup 1 3 8 10)
theorem t165387_ok : checkTreeNode 12 85 13 [1,9,5,0,3,8,0,7,12,2,4] [] [] t165387 = true := by
  decide +kernel
def t165386 : CertTree := (.branch false t190616 [(3,t190617),(8,t190618)])
theorem t165386_ok : checkTreeNode 12 85 13 [1,9,5,0,3,8,12,7,0,2,4] [] [] t165386 = true := by
  dsimp only [t165386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190616_ok,t190617_ok,t190618_ok]
  decide +kernel
def t165385 : CertTree := (.conflictDup 0 3 3 5)
theorem t165385_ok : checkTreeNode 12 85 13 [1,9,5,12,3,8,0,7,0,2,4] [] [] t165385 = true := by
  decide +kernel
def t165384 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165384_ok : checkTreeNode 12 85 13 [1,9,5,0,3,8,0,7,0,2,4] [12] [] t165384 = true := by
  decide +kernel
def t165383 : CertTree := (.advance 1 3 t190615)
theorem t165383_ok : checkTreeNode 12 85 13 [1,8,5,0,3,0,7,11,10,2,4] [] [] t165383 = true := by
  dsimp only [t165383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190615_ok]
  decide +kernel
def t165382 : CertTree := (.conflictDup 0 3 8 10)
theorem t165382_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,0,11,12,2,4] [] [] t165382 = true := by
  decide +kernel
def t165381 : CertTree := (.advance 1 3 t190614)
theorem t165381_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,12,11,0,2,4] [] [] t165381 = true := by
  dsimp only [t165381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190614_ok]
  decide +kernel
def t165380 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165380_ok : checkTreeNode 12 85 13 [1,8,5,12,3,7,0,11,0,2,4] [] [] t165380 = true := by
  decide +kernel
def t165379 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165379_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,0,11,0,2,4] [12] [] t165379 = true := by
  decide +kernel
def t165378 : CertTree := (.conflictDup 5 7 8 11)
theorem t165378_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,11,0,12,2,4] [] [] t165378 = true := by
  decide +kernel
def t165377 : CertTree := (.advance 1 3 t190613)
theorem t165377_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,11,12,0,2,4] [] [] t165377 = true := by
  dsimp only [t165377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190613_ok]
  decide +kernel
def t165376 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t165376_ok : checkTreeNode 12 85 13 [1,8,5,12,3,7,11,0,0,2,4] [] [] t165376 = true := by
  decide +kernel
def t165375 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t165375_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,11,0,0,2,4] [12] [] t165375 = true := by
  decide +kernel
def t165374 : CertTree := (.advance 0 3 t190612)
theorem t165374_ok : checkTreeNode 12 85 13 [1,7,5,0,3,11,10,9,0,2,4] [] [] t165374 = true := by
  dsimp only [t165374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190612_ok]
  decide +kernel
def t165373 : CertTree := (.advance 0 3 t190611)
theorem t165373_ok : checkTreeNode 12 85 13 [1,7,5,0,3,11,9,10,0,2,4] [] [] t165373 = true := by
  dsimp only [t165373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190611_ok]
  decide +kernel
def t128832 : CertTree := (.branch false t165404 [(3,t165405),(6,t165406),(8,t165407)])
theorem t128832_ok : checkTreeNode 12 85 12 [1,10,9,0,3,5,0,7,0,2,4] [] [] t128832 = true := by
  dsimp only [t128832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165404_ok,t165405_ok,t165406_ok,t165407_ok]
  decide +kernel
def t128831 : CertTree := (.dual 10001 [(714,p 0x1120e610728d2c318818c2),(715,p 0x111ce60e728d2c318818c2),(714,p 0x111ce60e728d24318818c2)] [])
theorem t128831_ok : checkTreeNode 12 85 12 [1,9,0,0,3,5,0,7,11,2,4] [] [] t128831 = true := by
  decide +kernel
def t128830 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t128830_ok : checkTreeNode 12 85 12 [1,9,0,0,3,5,11,7,0,2,4] [] [] t128830 = true := by
  decide +kernel
def t128829 : CertTree := (.branch false t165400 [(2,t165401),(6,t165402),(8,t165403)])
theorem t128829_ok : checkTreeNode 12 85 12 [1,9,0,11,3,5,0,7,0,2,4] [] [] t128829 = true := by
  dsimp only [t128829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165400_ok,t165401_ok,t165402_ok,t165403_ok]
  decide +kernel
def t128828 : CertTree := (.branch false t165396 [(3,t165397),(6,t165398),(8,t165399)])
theorem t128828_ok : checkTreeNode 12 85 12 [1,9,11,0,3,5,0,7,0,2,4] [] [] t128828 = true := by
  dsimp only [t128828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165396_ok,t165397_ok,t165398_ok,t165399_ok]
  decide +kernel
def t128827 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t128827_ok : checkTreeNode 12 85 12 [1,9,0,0,3,5,0,7,0,2,4] [11] [] t128827 = true := by
  decide +kernel
def t128826 : CertTree := (.branch false t165392 [(3,t165393),(6,t165394),(8,t165395)])
theorem t128826_ok : checkTreeNode 12 85 12 [1,10,7,0,3,5,0,9,0,2,4] [] [] t128826 = true := by
  dsimp only [t128826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165392_ok,t165393_ok,t165394_ok,t165395_ok]
  decide +kernel
def t128825 : CertTree := (.conflictDup 0 3 8 11)
theorem t128825_ok : checkTreeNode 12 85 12 [1,9,7,0,3,5,0,0,11,2,4] [] [] t128825 = true := by
  decide +kernel
def t128824 : CertTree := (.branch false t165388 [(3,t165389),(6,t165390),(8,t165391)])
theorem t128824_ok : checkTreeNode 12 85 12 [1,9,7,0,3,5,0,11,0,2,4] [] [] t128824 = true := by
  dsimp only [t128824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165388_ok,t165389_ok,t165390_ok,t165391_ok]
  decide +kernel
def t128823 : CertTree := (.conflictDup 1 3 5 7)
theorem t128823_ok : checkTreeNode 12 85 12 [1,9,7,0,3,5,11,0,0,2,4] [] [] t128823 = true := by
  decide +kernel
def t128822 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t128822_ok : checkTreeNode 12 85 12 [1,9,7,11,3,5,0,0,0,2,4] [] [] t128822 = true := by
  decide +kernel
def t128821 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t128821_ok : checkTreeNode 12 85 12 [1,9,7,0,3,5,0,0,0,2,4] [11] [] t128821 = true := by
  decide +kernel
def t128820 : CertTree := (.branch false t165384 [(3,t165385),(6,t165386),(8,t165387)])
theorem t128820_ok : checkTreeNode 12 85 12 [1,9,5,0,3,8,0,7,0,2,4] [] [] t128820 = true := by
  dsimp only [t128820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165384_ok,t165385_ok,t165386_ok,t165387_ok]
  decide +kernel
def t128819 : CertTree := (.conflictDup 6 8 8 11)
theorem t128819_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,10,7,11,2,4] [] [] t128819 = true := by
  decide +kernel
def t128818 : CertTree := (.conflictDup 0 3 4 6)
theorem t128818_ok : checkTreeNode 12 85 12 [1,8,5,0,3,11,10,7,0,2,4] [] [] t128818 = true := by
  decide +kernel
def t128817 : CertTree := (.conflictDup 0 3 3 5)
theorem t128817_ok : checkTreeNode 12 85 12 [1,8,5,11,3,0,10,7,0,2,4] [] [] t128817 = true := by
  decide +kernel
def t128816 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128816_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,10,7,0,2,4] [11] [] t128816 = true := by
  decide +kernel
def t128815 : CertTree := (.advance 8 10 t165383)
theorem t128815_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,7,11,10,2,4] [] [] t128815 = true := by
  dsimp only [t128815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165383_ok]
  decide +kernel
def t128814 : CertTree := (.conflictDup 0 3 4 6)
theorem t128814_ok : checkTreeNode 12 85 12 [1,8,5,0,3,11,7,0,10,2,4] [] [] t128814 = true := by
  decide +kernel
def t128813 : CertTree := (.conflictDup 2 4 8 11)
theorem t128813_ok : checkTreeNode 12 85 12 [1,8,5,11,3,0,7,0,10,2,4] [] [] t128813 = true := by
  decide +kernel
def t128812 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t128812_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,7,0,10,2,4] [11] [] t128812 = true := by
  decide +kernel
def t128811 : CertTree := (.conflictDup 6 8 8 11)
theorem t128811_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,7,10,11,2,4] [] [] t128811 = true := by
  decide +kernel
def t128810 : CertTree := (.conflictDup 0 3 4 6)
theorem t128810_ok : checkTreeNode 12 85 12 [1,8,5,0,3,11,7,10,0,2,4] [] [] t128810 = true := by
  decide +kernel
def t128809 : CertTree := (.conflictDup 0 3 3 5)
theorem t128809_ok : checkTreeNode 12 85 12 [1,8,5,11,3,0,7,10,0,2,4] [] [] t128809 = true := by
  decide +kernel
def t128808 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128808_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,7,10,0,2,4] [11] [] t128808 = true := by
  decide +kernel
def t128807 : CertTree := (.conflictDup 6 8 8 11)
theorem t128807_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,9,8,11,2,4] [] [] t128807 = true := by
  decide +kernel
def t128806 : CertTree := (.conflictDup 2 4 5 7)
theorem t128806_ok : checkTreeNode 12 85 12 [1,0,5,11,3,7,9,8,0,2,4] [] [] t128806 = true := by
  decide +kernel
def t128805 : CertTree := (.conflictDup 0 3 6 8)
theorem t128805_ok : checkTreeNode 12 85 12 [1,11,5,0,3,7,9,8,0,2,4] [] [] t128805 = true := by
  decide +kernel
def t128804 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t128804_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,9,8,0,2,4] [11] [] t128804 = true := by
  decide +kernel
def t128803 : CertTree := (.conflictDup 6 8 8 11)
theorem t128803_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,8,9,11,2,4] [] [] t128803 = true := by
  decide +kernel
def t128802 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t128802_ok : checkTreeNode 12 85 12 [1,0,5,11,3,7,8,9,0,2,4] [] [] t128802 = true := by
  decide +kernel
def t128801 : CertTree := (.conflictDup 0 3 6 8)
theorem t128801_ok : checkTreeNode 12 85 12 [1,11,5,0,3,7,8,9,0,2,4] [] [] t128801 = true := by
  decide +kernel
def t128800 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t128800_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,8,9,0,2,4] [11] [] t128800 = true := by
  decide +kernel
def t128799 : CertTree := (.conflictDup 1 3 8 10)
theorem t128799_ok : checkTreeNode 12 85 12 [1,8,5,0,3,7,0,0,11,2,4] [] [] t128799 = true := by
  decide +kernel
def t128798 : CertTree := (.branch false t165379 [(3,t165380),(6,t165381),(8,t165382)])
theorem t128798_ok : checkTreeNode 12 85 12 [1,8,5,0,3,7,0,11,0,2,4] [] [] t128798 = true := by
  dsimp only [t128798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165379_ok,t165380_ok,t165381_ok,t165382_ok]
  decide +kernel
def t128797 : CertTree := (.branch false t165375 [(3,t165376),(7,t165377),(8,t165378)])
theorem t128797_ok : checkTreeNode 12 85 12 [1,8,5,0,3,7,11,0,0,2,4] [] [] t128797 = true := by
  dsimp only [t128797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165375_ok,t165376_ok,t165377_ok,t165378_ok]
  decide +kernel
def t128796 : CertTree := (.conflictDup 0 3 3 5)
theorem t128796_ok : checkTreeNode 12 85 12 [1,8,5,11,3,7,0,0,0,2,4] [] [] t128796 = true := by
  decide +kernel
def t128795 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t128795_ok : checkTreeNode 12 85 12 [1,8,5,0,3,7,0,0,0,2,4] [11] [] t128795 = true := by
  decide +kernel
def t128794 : CertTree := (.conflictDup 0 3 8 10)
theorem t128794_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,10,9,11,2,4] [] [] t128794 = true := by
  decide +kernel
def t128793 : CertTree := (.advance 1 3 t165374)
theorem t128793_ok : checkTreeNode 12 85 12 [1,7,5,0,3,11,10,9,0,2,4] [] [] t128793 = true := by
  dsimp only [t128793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165374_ok]
  decide +kernel
def t128792 : CertTree := (.conflictDup 2 5 6 8)
theorem t128792_ok : checkTreeNode 12 85 12 [1,7,5,11,3,0,10,9,0,2,4] [] [] t128792 = true := by
  decide +kernel
def t128791 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128791_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,10,9,0,2,4] [11] [] t128791 = true := by
  decide +kernel
def t128790 : CertTree := (.conflictDup 0 3 8 10)
theorem t128790_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,9,10,11,2,4] [] [] t128790 = true := by
  decide +kernel
def t128789 : CertTree := (.advance 1 3 t165373)
theorem t128789_ok : checkTreeNode 12 85 12 [1,7,5,0,3,11,9,10,0,2,4] [] [] t128789 = true := by
  dsimp only [t128789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165373_ok]
  decide +kernel
def t128788 : CertTree := (.conflictDup 2 5 6 8)
theorem t128788_ok : checkTreeNode 12 85 12 [1,7,5,11,3,0,9,10,0,2,4] [] [] t128788 = true := by
  decide +kernel
def t128787 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128787_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,9,10,0,2,4] [11] [] t128787 = true := by
  decide +kernel
def t91435 : CertTree := (.dual 9998 [(333,p 0x172ce61672911c831a3082),(1000,p 0x111ce60e728d14830e1882),(1334,p 0xa1082)] [])
theorem t91435_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,0,7,10,2,4] [] [] t91435 = true := by
  decide +kernel
def t91434 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t91434_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,10,7,0,2,4] [] [] t91434 = true := by
  decide +kernel
def t91433 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t91433_ok : checkTreeNode 12 85 11 [1,0,9,10,3,5,0,7,0,2,4] [] [] t91433 = true := by
  decide +kernel
def t91432 : CertTree := (.advance 0 2 t128832)
theorem t91432_ok : checkTreeNode 12 85 11 [1,10,9,0,3,5,0,7,0,2,4] [] [] t91432 = true := by
  dsimp only [t91432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128832_ok]
  decide +kernel
def t91431 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t91431_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,0,7,0,2,4] [10] [] t91431 = true := by
  decide +kernel
def t91430 : CertTree := (.branch false t128827 [(2,t128828),(3,t128829),(6,t128830),(8,t128831)])
theorem t91430_ok : checkTreeNode 12 85 11 [1,9,0,0,3,5,0,7,0,2,4] [] [] t91430 = true := by
  dsimp only [t91430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128827_ok,t128828_ok,t128829_ok,t128830_ok,t128831_ok]
  decide +kernel
def t91429 : CertTree := (.dual 9998 [(333,p 0x172ce61672911c831a3082),(1000,p 0x111ce60e728d14830e1882),(1334,p 0xa1082)] [])
theorem t91429_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,0,9,10,2,4] [] [] t91429 = true := by
  decide +kernel
def t91428 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t91428_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,10,9,0,2,4] [] [] t91428 = true := by
  decide +kernel
def t91427 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t91427_ok : checkTreeNode 12 85 11 [1,0,7,10,3,5,0,9,0,2,4] [] [] t91427 = true := by
  decide +kernel
def t91426 : CertTree := (.advance 0 2 t128826)
theorem t91426_ok : checkTreeNode 12 85 11 [1,10,7,0,3,5,0,9,0,2,4] [] [] t91426 = true := by
  dsimp only [t91426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128826_ok]
  decide +kernel
def t91425 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t91425_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,0,9,0,2,4] [10] [] t91425 = true := by
  decide +kernel
def t91424 : CertTree := (.dual 100 [(6,p 0x2e5a0e2d0614828f1c831a3082),(3,p 0x10840b10830e1882),(7,p 0x421010840e1882)] [])
theorem t91424_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,9,0,10,2,4] [] [] t91424 = true := by
  decide +kernel
def t91423 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t91423_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,9,10,0,2,4] [] [] t91423 = true := by
  decide +kernel
def t91422 : CertTree := (.conflictDup 2 4 4 7)
theorem t91422_ok : checkTreeNode 12 85 11 [1,0,7,10,3,5,9,0,0,2,4] [] [] t91422 = true := by
  decide +kernel
def t91421 : CertTree := (.conflictDup 1 3 4 7)
theorem t91421_ok : checkTreeNode 12 85 11 [1,10,7,0,3,5,9,0,0,2,4] [] [] t91421 = true := by
  decide +kernel
def t91420 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t91420_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,9,0,0,2,4] [10] [] t91420 = true := by
  decide +kernel
def t91419 : CertTree := (.branch false t128821 [(3,t128822),(6,t128823),(7,t128824),(8,t128825)])
theorem t91419_ok : checkTreeNode 12 85 11 [1,9,7,0,3,5,0,0,0,2,4] [] [] t91419 = true := by
  dsimp only [t91419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128821_ok,t128822_ok,t128823_ok,t128824_ok,t128825_ok]
  decide +kernel
def t91418 : CertTree := (.conflictDup 4 6 8 10)
theorem t91418_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,8,7,10,2,4] [] [] t91418 = true := by
  decide +kernel
def t91417 : CertTree := (.conflictDup 2 4 6 8)
theorem t91417_ok : checkTreeNode 12 85 11 [1,0,5,10,3,9,8,7,0,2,4] [] [] t91417 = true := by
  decide +kernel
def t91416 : CertTree := (.conflictDup 1 3 6 8)
theorem t91416_ok : checkTreeNode 12 85 11 [1,10,5,0,3,9,8,7,0,2,4] [] [] t91416 = true := by
  decide +kernel
def t91415 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91415_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,8,7,0,2,4] [10] [] t91415 = true := by
  decide +kernel
def t91414 : CertTree := (.conflictDup 6 8 8 11)
theorem t91414_ok : checkTreeNode 12 85 11 [1,0,5,0,3,8,9,7,10,2,4] [] [] t91414 = true := by
  decide +kernel
def t91413 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t91413_ok : checkTreeNode 12 85 11 [1,0,5,10,3,8,9,7,0,2,4] [] [] t91413 = true := by
  decide +kernel
def t91412 : CertTree := (.conflictDup 0 3 6 8)
theorem t91412_ok : checkTreeNode 12 85 11 [1,10,5,0,3,8,9,7,0,2,4] [] [] t91412 = true := by
  decide +kernel
def t91411 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91411_ok : checkTreeNode 12 85 11 [1,0,5,0,3,8,9,7,0,2,4] [10] [] t91411 = true := by
  decide +kernel
def t91410 : CertTree := (.advance 4 6 t128820)
theorem t91410_ok : checkTreeNode 12 85 11 [1,9,5,0,3,8,0,7,0,2,4] [] [] t91410 = true := by
  dsimp only [t91410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128820_ok]
  decide +kernel
def t91409 : CertTree := (.dual 9999 [(714,p 0x113c631458a41842082102),(2143,p 0x113c63142908),(714,p 0x113463142908)] [])
theorem t91409_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,0,7,10,2,4] [] [] t91409 = true := by
  decide +kernel
def t91408 : CertTree := (.branch false t128816 [(3,t128817),(5,t128818),(8,t128819)])
theorem t91408_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,10,7,0,2,4] [] [] t91408 = true := by
  dsimp only [t91408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128816_ok,t128817_ok,t128818_ok,t128819_ok]
  decide +kernel
def t91407 : CertTree := (.conflictDup 1 3 4 6)
theorem t91407_ok : checkTreeNode 12 85 11 [1,8,5,0,3,10,0,7,0,2,4] [] [] t91407 = true := by
  decide +kernel
def t91406 : CertTree := (.conflictDup 1 3 3 5)
theorem t91406_ok : checkTreeNode 12 85 11 [1,8,5,10,3,0,0,7,0,2,4] [] [] t91406 = true := by
  decide +kernel
def t91405 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91405_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,0,7,0,2,4] [10] [] t91405 = true := by
  decide +kernel
def t91404 : CertTree := (.conflictDup 5 7 8 11)
theorem t91404_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,7,8,10,2,4] [] [] t91404 = true := by
  decide +kernel
def t91403 : CertTree := (.conflictDup 2 4 6 8)
theorem t91403_ok : checkTreeNode 12 85 11 [1,0,5,10,3,9,7,8,0,2,4] [] [] t91403 = true := by
  decide +kernel
def t91402 : CertTree := (.conflictDup 1 3 6 8)
theorem t91402_ok : checkTreeNode 12 85 11 [1,10,5,0,3,9,7,8,0,2,4] [] [] t91402 = true := by
  decide +kernel
def t91401 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91401_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,7,8,0,2,4] [10] [] t91401 = true := by
  decide +kernel
def t91400 : CertTree := (.conflictDup 6 8 8 11)
theorem t91400_ok : checkTreeNode 12 85 11 [1,0,5,0,3,8,7,9,10,2,4] [] [] t91400 = true := by
  decide +kernel
def t91399 : CertTree := (.conflictDup 2 4 5 7)
theorem t91399_ok : checkTreeNode 12 85 11 [1,0,5,10,3,8,7,9,0,2,4] [] [] t91399 = true := by
  decide +kernel
def t91398 : CertTree := (.conflictDup 0 3 6 8)
theorem t91398_ok : checkTreeNode 12 85 11 [1,10,5,0,3,8,7,9,0,2,4] [] [] t91398 = true := by
  decide +kernel
def t91397 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91397_ok : checkTreeNode 12 85 11 [1,0,5,0,3,8,7,9,0,2,4] [10] [] t91397 = true := by
  decide +kernel
def t91396 : CertTree := (.branch false t128812 [(3,t128813),(5,t128814),(7,t128815)])
theorem t91396_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,7,0,10,2,4] [] [] t91396 = true := by
  dsimp only [t91396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128812_ok,t128813_ok,t128814_ok,t128815_ok]
  decide +kernel
def t91395 : CertTree := (.branch false t128808 [(3,t128809),(5,t128810),(8,t128811)])
theorem t91395_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,7,10,0,2,4] [] [] t91395 = true := by
  dsimp only [t91395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128808_ok,t128809_ok,t128810_ok,t128811_ok]
  decide +kernel
def t91394 : CertTree := (.conflictDup 1 3 4 6)
theorem t91394_ok : checkTreeNode 12 85 11 [1,8,5,0,3,10,7,0,0,2,4] [] [] t91394 = true := by
  decide +kernel
def t91393 : CertTree := (.conflictDup 1 3 3 5)
theorem t91393_ok : checkTreeNode 12 85 11 [1,8,5,10,3,0,7,0,0,2,4] [] [] t91393 = true := by
  decide +kernel
def t91392 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91392_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,7,0,0,2,4] [10] [] t91392 = true := by
  decide +kernel
def t91391 : CertTree := (.branch false t128804 [(1,t128805),(3,t128806),(8,t128807)])
theorem t91391_ok : checkTreeNode 12 85 11 [1,0,5,0,3,7,9,8,0,2,4] [] [] t91391 = true := by
  dsimp only [t91391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128804_ok,t128805_ok,t128806_ok,t128807_ok]
  decide +kernel
def t91390 : CertTree := (.branch false t128800 [(1,t128801),(3,t128802),(8,t128803)])
theorem t91390_ok : checkTreeNode 12 85 11 [1,0,5,0,3,7,8,9,0,2,4] [] [] t91390 = true := by
  dsimp only [t91390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128800_ok,t128801_ok,t128802_ok,t128803_ok]
  decide +kernel
def t91389 : CertTree := (.branch false t128795 [(3,t128796),(6,t128797),(7,t128798),(8,t128799)])
theorem t91389_ok : checkTreeNode 12 85 11 [1,8,5,0,3,7,0,0,0,2,4] [] [] t91389 = true := by
  dsimp only [t91389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128795_ok,t128796_ok,t128797_ok,t128798_ok,t128799_ok]
  decide +kernel
def t91388 : CertTree := (.conflictDup 1 3 8 10)
theorem t91388_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,0,9,10,2,4] [] [] t91388 = true := by
  decide +kernel
def t91387 : CertTree := (.branch false t128791 [(3,t128792),(5,t128793),(8,t128794)])
theorem t91387_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,10,9,0,2,4] [] [] t91387 = true := by
  dsimp only [t91387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128791_ok,t128792_ok,t128793_ok,t128794_ok]
  decide +kernel
def t91386 : CertTree := (.conflictDup 0 3 4 6)
theorem t91386_ok : checkTreeNode 12 85 11 [1,7,5,0,3,10,0,9,0,2,4] [] [] t91386 = true := by
  decide +kernel
def t91385 : CertTree := (.conflictDup 0 3 3 5)
theorem t91385_ok : checkTreeNode 12 85 11 [1,7,5,10,3,0,0,9,0,2,4] [] [] t91385 = true := by
  decide +kernel
def t91384 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91384_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,0,9,0,2,4] [10] [] t91384 = true := by
  decide +kernel
def t91383 : CertTree := (.conflictDup 1 3 8 10)
theorem t91383_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,9,0,10,2,4] [] [] t91383 = true := by
  decide +kernel
def t91382 : CertTree := (.branch false t128787 [(3,t128788),(5,t128789),(8,t128790)])
theorem t91382_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,9,10,0,2,4] [] [] t91382 = true := by
  dsimp only [t91382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128787_ok,t128788_ok,t128789_ok,t128790_ok]
  decide +kernel
def t91381 : CertTree := (.conflictDup 0 3 4 6)
theorem t91381_ok : checkTreeNode 12 85 11 [1,7,5,0,3,10,9,0,0,2,4] [] [] t91381 = true := by
  decide +kernel
def t91380 : CertTree := (.conflictDup 0 3 3 5)
theorem t91380_ok : checkTreeNode 12 85 11 [1,7,5,10,3,0,9,0,0,2,4] [] [] t91380 = true := by
  decide +kernel
def t91379 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91379_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,9,0,0,2,4] [10] [] t91379 = true := by
  decide +kernel
def t55063 : CertTree := (.dual 9998 [(211,p 0x2e59cc28e52269a3082),(845,p 0x2239cc1ce51a58e1882),(282,p 0x111ce61a38e1882),(704,p 0x111ce61638e1882),(282,p 0x1ce71638a1082)] [])
theorem t55063_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,0,7,9,2,4] [] [] t55063 = true := by
  decide +kernel
def t55062 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082)] [])
theorem t55062_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,9,7,0,2,4] [] [] t55062 = true := by
  decide +kernel
def t55061 : CertTree := (.dual 80 [(1,p 0xb9694172ce614728839079a3082),(4,p 0xb96941120e61072873906922082),(7,p 0x5cb4a0890730739458e1882)] [])
theorem t55061_ok : checkTreeNode 12 85 10 [1,0,0,9,3,5,0,7,0,2,4] [] [] t55061 = true := by
  decide +kernel
def t55060 : CertTree := (.branch false t91431 [(1,t91432),(3,t91433),(6,t91434),(8,t91435)])
theorem t55060_ok : checkTreeNode 12 85 10 [1,0,9,0,3,5,0,7,0,2,4] [] [] t55060 = true := by
  dsimp only [t55060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91431_ok,t91432_ok,t91433_ok,t91434_ok,t91435_ok]
  decide +kernel
def t55059 : CertTree := (.advance 0 2 t91430)
theorem t55059_ok : checkTreeNode 12 85 10 [1,9,0,0,3,5,0,7,0,2,4] [] [] t55059 = true := by
  dsimp only [t55059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91430_ok]
  decide +kernel
def t55058 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t55058_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,0,7,0,2,4] [9] [] t55058 = true := by
  decide +kernel
def t55057 : CertTree := (.dual 10001 [(119,p 0x5d72ce61672911c831a3082),(119,p 0x5d120e60e728d14830e1882),(1429,p 0x5511ce60e728d14830e1882),(119,p 0x5511ce60e728d10830e1882),(1071,p 0x111ce70a1082)] [])
theorem t55057_ok : checkTreeNode 12 85 10 [1,0,7,0,3,5,0,0,9,2,4] [] [] t55057 = true := by
  decide +kernel
def t55056 : CertTree := (.branch false t91425 [(1,t91426),(3,t91427),(6,t91428),(8,t91429)])
theorem t55056_ok : checkTreeNode 12 85 10 [1,0,7,0,3,5,0,9,0,2,4] [] [] t55056 = true := by
  dsimp only [t55056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91425_ok,t91426_ok,t91427_ok,t91428_ok,t91429_ok]
  decide +kernel
def t55055 : CertTree := (.branch false t91420 [(1,t91421),(3,t91422),(7,t91423),(8,t91424)])
theorem t55055_ok : checkTreeNode 12 85 10 [1,0,7,0,3,5,9,0,0,2,4] [] [] t55055 = true := by
  dsimp only [t55055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91420_ok,t91421_ok,t91422_ok,t91423_ok,t91424_ok]
  decide +kernel
def t55054 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t55054_ok : checkTreeNode 12 85 10 [1,0,7,9,3,5,0,0,0,2,4] [] [] t55054 = true := by
  decide +kernel
def t55053 : CertTree := (.advance 0 2 t91419)
theorem t55053_ok : checkTreeNode 12 85 10 [1,9,7,0,3,5,0,0,0,2,4] [] [] t55053 = true := by
  dsimp only [t55053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91419_ok]
  decide +kernel
def t55052 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t55052_ok : checkTreeNode 12 85 10 [1,0,7,0,3,5,0,0,0,2,4] [9] [] t55052 = true := by
  decide +kernel
def t55051 : CertTree := (.conflictDup 6 8 8 11)
theorem t55051_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,8,7,9,2,4] [] [] t55051 = true := by
  decide +kernel
def t55050 : CertTree := (.branch false t91415 [(1,t91416),(3,t91417),(8,t91418)])
theorem t55050_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,8,7,0,2,4] [] [] t55050 = true := by
  dsimp only [t55050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91415_ok,t91416_ok,t91417_ok,t91418_ok]
  decide +kernel
def t55049 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55049_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,8,7,0,2,4] [] [] t55049 = true := by
  decide +kernel
def t55048 : CertTree := (.conflictDup 0 3 6 8)
theorem t55048_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,8,7,0,2,4] [] [] t55048 = true := by
  decide +kernel
def t55047 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55047_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,8,7,0,2,4] [9] [] t55047 = true := by
  decide +kernel
def t55046 : CertTree := (.conflictDup 4 6 8 10)
theorem t55046_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,0,7,9,2,4] [] [] t55046 = true := by
  decide +kernel
def t55045 : CertTree := (.branch false t91411 [(1,t91412),(3,t91413),(8,t91414)])
theorem t55045_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,9,7,0,2,4] [] [] t55045 = true := by
  dsimp only [t55045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91411_ok,t91412_ok,t91413_ok,t91414_ok]
  decide +kernel
def t55044 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t55044_ok : checkTreeNode 12 85 10 [1,0,5,9,3,8,0,7,0,2,4] [] [] t55044 = true := by
  decide +kernel
def t55043 : CertTree := (.advance 0 2 t91410)
theorem t55043_ok : checkTreeNode 12 85 10 [1,9,5,0,3,8,0,7,0,2,4] [] [] t55043 = true := by
  dsimp only [t55043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91410_ok]
  decide +kernel
def t55042 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55042_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,0,7,0,2,4] [9] [] t55042 = true := by
  decide +kernel
def t55041 : CertTree := (.branch false t91405 [(3,t91406),(5,t91407),(6,t91408),(8,t91409)])
theorem t55041_ok : checkTreeNode 12 85 10 [1,8,5,0,3,0,0,7,0,2,4] [] [] t55041 = true := by
  dsimp only [t55041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91405_ok,t91406_ok,t91407_ok,t91408_ok,t91409_ok]
  decide +kernel
def t55040 : CertTree := (.conflictDup 6 8 8 11)
theorem t55040_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,8,9,2,4] [] [] t55040 = true := by
  decide +kernel
def t55039 : CertTree := (.branch false t91401 [(1,t91402),(3,t91403),(8,t91404)])
theorem t55039_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,7,8,0,2,4] [] [] t55039 = true := by
  dsimp only [t55039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91401_ok,t91402_ok,t91403_ok,t91404_ok]
  decide +kernel
def t55038 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55038_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,7,8,0,2,4] [] [] t55038 = true := by
  decide +kernel
def t55037 : CertTree := (.conflictDup 0 3 6 8)
theorem t55037_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,7,8,0,2,4] [] [] t55037 = true := by
  decide +kernel
def t55036 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55036_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,8,0,2,4] [9] [] t55036 = true := by
  decide +kernel
def t55035 : CertTree := (.conflictDup 5 7 8 11)
theorem t55035_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,7,0,9,2,4] [] [] t55035 = true := by
  decide +kernel
def t55034 : CertTree := (.branch false t91397 [(1,t91398),(3,t91399),(8,t91400)])
theorem t55034_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,7,9,0,2,4] [] [] t55034 = true := by
  dsimp only [t55034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91397_ok,t91398_ok,t91399_ok,t91400_ok]
  decide +kernel
def t55033 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55033_ok : checkTreeNode 12 85 10 [1,0,5,9,3,8,7,0,0,2,4] [] [] t55033 = true := by
  decide +kernel
def t55032 : CertTree := (.conflictDup 0 3 5 7)
theorem t55032_ok : checkTreeNode 12 85 10 [1,9,5,0,3,8,7,0,0,2,4] [] [] t55032 = true := by
  decide +kernel
def t55031 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55031_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,7,0,0,2,4] [9] [] t55031 = true := by
  decide +kernel
def t55030 : CertTree := (.branch false t91392 [(3,t91393),(5,t91394),(7,t91395),(8,t91396)])
theorem t55030_ok : checkTreeNode 12 85 10 [1,8,5,0,3,0,7,0,0,2,4] [] [] t55030 = true := by
  dsimp only [t55030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91392_ok,t91393_ok,t91394_ok,t91395_ok,t91396_ok]
  decide +kernel
def t55029 : CertTree := (.dual 16 [(3,p 0x1120e60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t55029_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,0,8,9,2,4] [] [] t55029 = true := by
  decide +kernel
def t55028 : CertTree := (.advance 4 6 t91391)
theorem t55028_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,9,8,0,2,4] [] [] t55028 = true := by
  dsimp only [t55028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91391_ok]
  decide +kernel
def t55027 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t55027_ok : checkTreeNode 12 85 10 [1,0,5,9,3,7,0,8,0,2,4] [] [] t55027 = true := by
  decide +kernel
def t55026 : CertTree := (.conflictDup 0 2 4 6)
theorem t55026_ok : checkTreeNode 12 85 10 [1,9,5,0,3,7,0,8,0,2,4] [] [] t55026 = true := by
  decide +kernel
def t55025 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55025_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,0,8,0,2,4] [9] [] t55025 = true := by
  decide +kernel
def t55024 : CertTree := (.conflictDup 5 7 8 11)
theorem t55024_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,8,0,9,2,4] [] [] t55024 = true := by
  decide +kernel
def t55023 : CertTree := (.advance 4 6 t91390)
theorem t55023_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,8,9,0,2,4] [] [] t55023 = true := by
  dsimp only [t55023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91390_ok]
  decide +kernel
def t55022 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55022_ok : checkTreeNode 12 85 10 [1,0,5,9,3,7,8,0,0,2,4] [] [] t55022 = true := by
  decide +kernel
def t55021 : CertTree := (.conflictDup 0 3 5 7)
theorem t55021_ok : checkTreeNode 12 85 10 [1,9,5,0,3,7,8,0,0,2,4] [] [] t55021 = true := by
  decide +kernel
def t55020 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55020_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,8,0,0,2,4] [9] [] t55020 = true := by
  decide +kernel
def t55019 : CertTree := (.advance 4 6 t91389)
theorem t55019_ok : checkTreeNode 12 85 10 [1,8,5,0,3,7,0,0,0,2,4] [] [] t55019 = true := by
  dsimp only [t55019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91389_ok]
  decide +kernel
def t55018 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t55018_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,0,9,2,4] [] [] t55018 = true := by
  decide +kernel
def t55017 : CertTree := (.branch false t91384 [(3,t91385),(5,t91386),(6,t91387),(8,t91388)])
theorem t55017_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,9,0,2,4] [] [] t55017 = true := by
  dsimp only [t55017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91384_ok,t91385_ok,t91386_ok,t91387_ok,t91388_ok]
  decide +kernel
def t55016 : CertTree := (.branch false t91379 [(3,t91380),(5,t91381),(7,t91382),(8,t91383)])
theorem t55016_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,9,0,0,2,4] [] [] t55016 = true := by
  dsimp only [t55016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91379_ok,t91380_ok,t91381_ok,t91382_ok,t91383_ok]
  decide +kernel
def t55015 : CertTree := (.conflictDup 1 3 4 6)
theorem t55015_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,0,0,0,2,4] [] [] t55015 = true := by
  decide +kernel
def t55014 : CertTree := (.conflictDup 1 3 3 5)
theorem t55014_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,0,0,0,2,4] [] [] t55014 = true := by
  decide +kernel
def t55013 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t55013_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,0,0,2,4] [9] [] t55013 = true := by
  decide +kernel
def t29389 : CertTree := (.branch false t55058 [(1,t55059),(2,t55060),(3,t55061),(6,t55062),(8,t55063)])
theorem t29389_ok : checkTreeNode 12 85 9 [1,0,0,0,3,5,0,7,0,2,4] [] [] t29389 = true := by
  dsimp only [t29389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55058_ok,t55059_ok,t55060_ok,t55061_ok,t55062_ok,t55063_ok]
  decide +kernel
def t29388 : CertTree := (.branch false t55052 [(1,t55053),(3,t55054),(6,t55055),(7,t55056),(8,t55057)])
theorem t29388_ok : checkTreeNode 12 85 9 [1,0,7,0,3,5,0,0,0,2,4] [] [] t29388 = true := by
  dsimp only [t29388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55052_ok,t55053_ok,t55054_ok,t55055_ok,t55056_ok,t55057_ok]
  decide +kernel
def t29387 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t29387_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,0,7,8,2,4] [] [] t29387 = true := by
  decide +kernel
def t29386 : CertTree := (.branch false t55047 [(1,t55048),(3,t55049),(5,t55050),(8,t55051)])
theorem t29386_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,8,7,0,2,4] [] [] t29386 = true := by
  dsimp only [t29386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55047_ok,t55048_ok,t55049_ok,t55050_ok,t55051_ok]
  decide +kernel
def t29385 : CertTree := (.branch false t55042 [(1,t55043),(3,t55044),(6,t55045),(8,t55046)])
theorem t29385_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,0,7,0,2,4] [] [] t29385 = true := by
  dsimp only [t29385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55042_ok,t55043_ok,t55044_ok,t55045_ok,t55046_ok]
  decide +kernel
def t29384 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29384_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,0,7,0,2,4] [] [] t29384 = true := by
  decide +kernel
def t29383 : CertTree := (.advance 0 2 t55041)
theorem t29383_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,0,7,0,2,4] [] [] t29383 = true := by
  dsimp only [t29383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55041_ok]
  decide +kernel
def t29382 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29382_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,0,7,0,2,4] [8] [] t29382 = true := by
  decide +kernel
def t29381 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t29381_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,7,0,8,2,4] [] [] t29381 = true := by
  decide +kernel
def t29380 : CertTree := (.branch false t55036 [(1,t55037),(3,t55038),(5,t55039),(8,t55040)])
theorem t29380_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,7,8,0,2,4] [] [] t29380 = true := by
  dsimp only [t29380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55036_ok,t55037_ok,t55038_ok,t55039_ok,t55040_ok]
  decide +kernel
def t29379 : CertTree := (.branch false t55031 [(1,t55032),(3,t55033),(7,t55034),(8,t55035)])
theorem t29379_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,7,0,0,2,4] [] [] t29379 = true := by
  dsimp only [t29379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55031_ok,t55032_ok,t55033_ok,t55034_ok,t55035_ok]
  decide +kernel
def t29378 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29378_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,7,0,0,2,4] [] [] t29378 = true := by
  decide +kernel
def t29377 : CertTree := (.advance 0 2 t55030)
theorem t29377_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,7,0,0,2,4] [] [] t29377 = true := by
  dsimp only [t29377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55030_ok]
  decide +kernel
def t29376 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29376_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,7,0,0,2,4] [8] [] t29376 = true := by
  decide +kernel
def t29375 : CertTree := (.conflictDup 4 6 8 10)
theorem t29375_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,0,0,8,2,4] [] [] t29375 = true := by
  decide +kernel
def t29374 : CertTree := (.branch false t55025 [(1,t55026),(3,t55027),(6,t55028),(8,t55029)])
theorem t29374_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,0,8,0,2,4] [] [] t29374 = true := by
  dsimp only [t29374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55025_ok,t55026_ok,t55027_ok,t55028_ok,t55029_ok]
  decide +kernel
def t29373 : CertTree := (.branch false t55020 [(1,t55021),(3,t55022),(7,t55023),(8,t55024)])
theorem t29373_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,8,0,0,2,4] [] [] t29373 = true := by
  dsimp only [t29373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55020_ok,t55021_ok,t55022_ok,t55023_ok,t55024_ok]
  decide +kernel
def t29372 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29372_ok : checkTreeNode 12 85 9 [1,0,5,8,3,7,0,0,0,2,4] [] [] t29372 = true := by
  decide +kernel
def t29371 : CertTree := (.advance 0 2 t55019)
theorem t29371_ok : checkTreeNode 12 85 9 [1,8,5,0,3,7,0,0,0,2,4] [] [] t29371 = true := by
  dsimp only [t29371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55019_ok]
  decide +kernel
def t29370 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29370_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,0,0,0,2,4] [8] [] t29370 = true := by
  decide +kernel
def t29369 : CertTree := (.branch false t55013 [(3,t55014),(5,t55015),(6,t55016),(7,t55017),(8,t55018)])
theorem t29369_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,0,0,0,2,4] [] [] t29369 = true := by
  dsimp only [t29369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55013_ok,t55014_ok,t55015_ok,t55016_ok,t55017_ok,t55018_ok]
  decide +kernel
def t14952 : CertTree := (.dual 10001 [(303,p 0xbae59cc2ce51e79a3082),(606,p 0xba239cc1ce51a58e1882),(152,p 0x89e39cc1ce51a58e1882),(1969,p 0x111ce71238a1082)] [])
theorem t14952_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,0,7,2,4] [] [] t14952 = true := by
  decide +kernel
def t14951 : CertTree := (.advance 4 6 t29389)
theorem t14951_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,7,0,2,4] [] [] t14951 = true := by
  dsimp only [t14951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29389_ok]
  decide +kernel
def t14950 : CertTree := (.dual 10000 [(51,p 0x175cb41c5a0c2d052a89e3882),(306,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175cb41c5a0c2d052279a3082),(51,p 0x5d121071a38e1882),(1157,p 0x5d121071638e1882),(51,p 0x2e421014840a1082),(136,p 0x421010840a1082)] [])
theorem t14950_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,7,0,0,2,4] [] [] t14950 = true := by
  decide +kernel
def t14949 : CertTree := (.dual 10003 [(488,p 0x175d728e610728839069a3082),(366,p 0x175d120e60e72873906922082),(1219,p 0x1544739c38a1082),(244,p 0x111ce70a1082)] [])
theorem t14949_ok : checkTreeNode 12 85 8 [1,0,0,7,3,5,0,0,0,2,4] [] [] t14949 = true := by
  decide +kernel
def t14948 : CertTree := (.advance 4 6 t29388)
theorem t14948_ok : checkTreeNode 12 85 8 [1,0,7,0,3,5,0,0,0,2,4] [] [] t14948 = true := by
  dsimp only [t14948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29388_ok]
  decide +kernel
def t14947 : CertTree := (.conflictDup 0 2 4 6)
theorem t14947_ok : checkTreeNode 12 85 8 [1,7,0,0,3,5,0,0,0,2,4] [] [] t14947 = true := by
  decide +kernel
def t14946 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t14946_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,0,0,2,4] [7] [] t14946 = true := by
  decide +kernel
def t14945 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t14945_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,0,7,2,4] [] [] t14945 = true := by
  decide +kernel
def t14944 : CertTree := (.branch false t29382 [(1,t29383),(3,t29384),(5,t29385),(6,t29386),(8,t29387)])
theorem t14944_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,7,0,2,4] [] [] t14944 = true := by
  dsimp only [t14944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29382_ok,t29383_ok,t29384_ok,t29385_ok,t29386_ok,t29387_ok]
  decide +kernel
def t14943 : CertTree := (.branch false t29376 [(1,t29377),(3,t29378),(5,t29379),(7,t29380),(8,t29381)])
theorem t14943_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,7,0,0,2,4] [] [] t14943 = true := by
  dsimp only [t14943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29376_ok,t29377_ok,t29378_ok,t29379_ok,t29380_ok,t29381_ok]
  decide +kernel
def t14942 : CertTree := (.branch false t29370 [(1,t29371),(3,t29372),(6,t29373),(7,t29374),(8,t29375)])
theorem t14942_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,0,0,0,2,4] [] [] t14942 = true := by
  dsimp only [t14942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29370_ok,t29371_ok,t29372_ok,t29373_ok,t29374_ok,t29375_ok]
  decide +kernel
def t14941 : CertTree := (.dual 10000 [(588,p 0x175d74c8314398818c3162882),(294,p 0x175d5448314318818c3162882),(147,p 0x5d144f1cc50e1882),(368,p 0x5d13cd18c50e1882),(221,p 0x4d13cd18c50e1882)] [])
theorem t14941_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,0,0,0,2,4] [] [] t14941 = true := by
  decide +kernel
def t14940 : CertTree := (.advance 0 2 t29369)
theorem t14940_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,0,0,0,2,4] [] [] t14940 = true := by
  dsimp only [t14940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29369_ok]
  decide +kernel
def t14939 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t14939_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,0,0,2,4] [7] [] t14939 = true := by
  decide +kernel
def t7014 : CertTree := (.branch false t14946 [(1,t14947),(2,t14948),(3,t14949),(6,t14950),(7,t14951),(8,t14952)])
theorem t7014_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,0,0,0,2,4] [] [] t7014 = true := by
  dsimp only [t7014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14946_ok,t14947_ok,t14948_ok,t14949_ok,t14950_ok,t14951_ok,t14952_ok]
  decide +kernel
def t7013 : CertTree := (.branch false t14939 [(1,t14940),(3,t14941),(5,t14942),(6,t14943),(7,t14944),(8,t14945)])
theorem t7013_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,0,0,2,4] [] [] t7013 = true := by
  dsimp only [t7013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14939_ok,t14940_ok,t14941_ok,t14942_ok,t14943_ok,t14944_ok,t14945_ok]
  decide +kernel
def t2690 : CertTree := (.advance 9 11 t7014)
theorem t2690_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,0,0,0,2,4] [] [] t2690 = true := by
  dsimp only [t2690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7014_ok]
  decide +kernel
def t2689 : CertTree := (.dual 10 [(1,p 0x2ebaa89062873106962882),(1,p 0x1544f18c60a1082)] [])
theorem t2689_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,0,0,0,2,4] [] [] t2689 = true := by
  decide +kernel
def t2688 : CertTree := (.advance 9 11 t7013)
theorem t2688_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,0,0,0,2,4] [] [] t2688 = true := by
  dsimp only [t2688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7013_ok]
  decide +kernel
end Pure12L85
