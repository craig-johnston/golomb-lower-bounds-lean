import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230379 : CertTree := (.conflictDup 0 4 6 10)
theorem t230379_ok : checkTreeNode 11 72 19 [1,13,10,6,9,2,18,4,3,5] [] [] t230379 = true := by
  decide +kernel
def t230378 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230378_ok : checkTreeNode 11 72 19 [1,13,10,6,9,2,0,4,3,5] [18] [] t230378 = true := by
  decide +kernel
def t229919 : CertTree := (.branch false t230378 [(6,t230379)])
theorem t229919_ok : checkTreeNode 11 72 18 [1,13,10,6,9,2,0,4,3,5] [] [] t229919 = true := by
  dsimp only [t229919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230378_ok,t230379_ok]
  decide +kernel
def t228690 : CertTree := (.advance 3 6 t229919)
theorem t228690_ok : checkTreeNode 11 72 17 [1,13,10,6,9,2,0,4,3,5] [] [] t228690 = true := by
  dsimp only [t228690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229919_ok]
  decide +kernel
def t226215 : CertTree := (.advance 2 4 t228690)
theorem t226215_ok : checkTreeNode 11 72 16 [1,13,10,6,9,2,0,4,3,5] [] [] t226215 = true := by
  dsimp only [t226215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228690_ok]
  decide +kernel
def t226214 : CertTree := (.conflictDup 2 4 6 9)
theorem t226214_ok : checkTreeNode 11 72 16 [1,9,15,6,11,2,14,4,3,5] [] [] t226214 = true := by
  decide +kernel
def t226213 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226213_ok : checkTreeNode 11 72 16 [1,9,0,6,11,2,14,4,3,5] [15] [] t226213 = true := by
  decide +kernel
def t226212 : CertTree := (.conflictDup 3 6 6 8)
theorem t226212_ok : checkTreeNode 11 72 16 [1,9,14,6,11,2,15,4,3,5] [] [] t226212 = true := by
  decide +kernel
def t226211 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226211_ok : checkTreeNode 11 72 16 [1,9,14,6,11,2,0,4,3,5] [15] [] t226211 = true := by
  decide +kernel
def t226210 : CertTree := (.conflictDup 3 5 6 9)
theorem t226210_ok : checkTreeNode 11 72 16 [1,11,5,14,8,2,15,4,3,6] [] [] t226210 = true := by
  decide +kernel
def t226209 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226209_ok : checkTreeNode 11 72 16 [1,11,5,14,8,2,0,4,3,6] [15] [] t226209 = true := by
  decide +kernel
def t221223 : CertTree := (.advance 3 5 t226215)
theorem t221223_ok : checkTreeNode 11 72 15 [1,13,10,6,9,2,0,4,3,5] [] [] t221223 = true := by
  dsimp only [t221223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226215_ok]
  decide +kernel
def t221222 : CertTree := (.branch false t226213 [(2,t226214)])
theorem t221222_ok : checkTreeNode 11 72 15 [1,9,0,6,11,2,14,4,3,5] [] [] t221222 = true := by
  dsimp only [t221222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226213_ok,t226214_ok]
  decide +kernel
def t221221 : CertTree := (.branch false t226211 [(6,t226212)])
theorem t221221_ok : checkTreeNode 11 72 15 [1,9,14,6,11,2,0,4,3,5] [] [] t221221 = true := by
  dsimp only [t221221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226211_ok,t226212_ok]
  decide +kernel
def t221220 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t221220_ok : checkTreeNode 11 72 15 [1,9,0,6,11,2,0,4,3,5] [14] [] t221220 = true := by
  decide +kernel
def t221219 : CertTree := (.conflictDup 1 3 5 7)
theorem t221219_ok : checkTreeNode 11 72 15 [1,11,5,0,8,2,14,4,3,6] [] [] t221219 = true := by
  decide +kernel
def t221218 : CertTree := (.branch false t226209 [(6,t226210)])
theorem t221218_ok : checkTreeNode 11 72 15 [1,11,5,14,8,2,0,4,3,6] [] [] t221218 = true := by
  dsimp only [t221218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226209_ok,t226210_ok]
  decide +kernel
def t221217 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t221217_ok : checkTreeNode 11 72 15 [1,11,5,0,8,2,0,4,3,6] [14] [] t221217 = true := by
  decide +kernel
def t209750 : CertTree := (.conflictDup 2 5 6 10)
theorem t209750_ok : checkTreeNode 11 72 14 [1,0,10,6,9,2,13,4,3,5] [] [] t209750 = true := by
  decide +kernel
def t209749 : CertTree := (.advance 0 2 t221223)
theorem t209749_ok : checkTreeNode 11 72 14 [1,13,10,6,9,2,0,4,3,5] [] [] t209749 = true := by
  dsimp only [t209749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221223_ok]
  decide +kernel
def t209748 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t209748_ok : checkTreeNode 11 72 14 [1,0,10,6,9,2,0,4,3,5] [13] [] t209748 = true := by
  decide +kernel
def t209747 : CertTree := (.conflictDup 1 4 6 10)
theorem t209747_ok : checkTreeNode 11 72 14 [1,10,9,6,0,2,13,4,3,5] [] [] t209747 = true := by
  decide +kernel
def t209746 : CertTree := (.conflictDup 2 4 4 6)
theorem t209746_ok : checkTreeNode 11 72 14 [1,10,9,6,13,2,0,4,3,5] [] [] t209746 = true := by
  decide +kernel
def t209745 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209745_ok : checkTreeNode 11 72 14 [1,10,9,6,0,2,0,4,3,5] [13] [] t209745 = true := by
  decide +kernel
def t209744 : CertTree := (.branch false t221220 [(2,t221221),(6,t221222)])
theorem t209744_ok : checkTreeNode 11 72 14 [1,9,0,6,11,2,0,4,3,5] [] [] t209744 = true := by
  dsimp only [t209744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221220_ok,t221221_ok,t221222_ok]
  decide +kernel
def t209743 : CertTree := (.conflictDup 1 3 6 9)
theorem t209743_ok : checkTreeNode 11 72 14 [1,9,11,6,0,2,13,4,3,5] [] [] t209743 = true := by
  decide +kernel
def t209742 : CertTree := (.conflictDup 0 3 3 6)
theorem t209742_ok : checkTreeNode 11 72 14 [1,9,11,6,13,2,0,4,3,5] [] [] t209742 = true := by
  decide +kernel
def t209741 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209741_ok : checkTreeNode 11 72 14 [1,9,11,6,0,2,0,4,3,5] [13] [] t209741 = true := by
  decide +kernel
def t209740 : CertTree := (.conflictDup 2 5 6 10)
theorem t209740_ok : checkTreeNode 11 72 14 [1,0,6,10,9,2,13,4,3,5] [] [] t209740 = true := by
  decide +kernel
def t209739 : CertTree := (.conflictDup 1 3 3 5)
theorem t209739_ok : checkTreeNode 11 72 14 [1,13,6,10,9,2,0,4,3,5] [] [] t209739 = true := by
  decide +kernel
def t209738 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t209738_ok : checkTreeNode 11 72 14 [1,0,6,10,9,2,0,4,3,5] [13] [] t209738 = true := by
  decide +kernel
def t209737 : CertTree := (.conflictDup 1 4 6 10)
theorem t209737_ok : checkTreeNode 11 72 14 [1,10,6,9,0,2,13,4,3,5] [] [] t209737 = true := by
  decide +kernel
def t209736 : CertTree := (.conflictDup 2 4 4 6)
theorem t209736_ok : checkTreeNode 11 72 14 [1,10,6,9,13,2,0,4,3,5] [] [] t209736 = true := by
  decide +kernel
def t209735 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t209735_ok : checkTreeNode 11 72 14 [1,10,6,9,0,2,0,4,3,5] [13] [] t209735 = true := by
  decide +kernel
def t209734 : CertTree := (.conflictDup 2 4 6 8)
theorem t209734_ok : checkTreeNode 11 72 14 [1,9,6,11,0,2,13,4,3,5] [] [] t209734 = true := by
  decide +kernel
def t209733 : CertTree := (.conflictDup 1 3 4 6)
theorem t209733_ok : checkTreeNode 11 72 14 [1,9,6,11,13,2,0,4,3,5] [] [] t209733 = true := by
  decide +kernel
def t209732 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t209732_ok : checkTreeNode 11 72 14 [1,9,6,11,0,2,0,4,3,5] [13] [] t209732 = true := by
  decide +kernel
def t209731 : CertTree := (.branch false t221217 [(3,t221218),(6,t221219)])
theorem t209731_ok : checkTreeNode 11 72 14 [1,11,5,0,8,2,0,4,3,6] [] [] t209731 = true := by
  dsimp only [t209731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221217_ok,t221218_ok,t221219_ok]
  decide +kernel
def t209730 : CertTree := (.conflictDup 5 7 7 10)
theorem t209730_ok : checkTreeNode 11 72 14 [1,5,0,9,10,2,13,4,3,8] [] [] t209730 = true := by
  decide +kernel
def t209729 : CertTree := (.conflictDup 0 3 3 5)
theorem t209729_ok : checkTreeNode 11 72 14 [1,5,13,9,10,2,0,4,3,8] [] [] t209729 = true := by
  decide +kernel
def t209728 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t209728_ok : checkTreeNode 11 72 14 [1,5,0,9,10,2,0,4,3,8] [13] [] t209728 = true := by
  decide +kernel
def t209727 : CertTree := (.conflictDup 3 5 5 8)
theorem t209727_ok : checkTreeNode 11 72 14 [1,5,0,11,8,2,13,4,3,9] [] [] t209727 = true := by
  decide +kernel
def t209726 : CertTree := (.conflictDup 0 3 3 5)
theorem t209726_ok : checkTreeNode 11 72 14 [1,5,13,11,8,2,0,4,3,9] [] [] t209726 = true := by
  decide +kernel
def t209725 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t209725_ok : checkTreeNode 11 72 14 [1,5,0,11,8,2,0,4,3,9] [13] [] t209725 = true := by
  decide +kernel
def t187497 : CertTree := (.branch false t209748 [(1,t209749),(6,t209750)])
theorem t187497_ok : checkTreeNode 11 72 13 [1,0,10,6,9,2,0,4,3,5] [] [] t187497 = true := by
  dsimp only [t187497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209748_ok,t209749_ok,t209750_ok]
  decide +kernel
def t187496 : CertTree := (.branch false t209745 [(4,t209746),(6,t209747)])
theorem t187496_ok : checkTreeNode 11 72 13 [1,10,9,6,0,2,0,4,3,5] [] [] t187496 = true := by
  dsimp only [t187496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209745_ok,t209746_ok,t209747_ok]
  decide +kernel
def t187495 : CertTree := (.advance 4 6 t209744)
theorem t187495_ok : checkTreeNode 11 72 13 [1,9,0,6,11,2,0,4,3,5] [] [] t187495 = true := by
  dsimp only [t187495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209744_ok]
  decide +kernel
def t187494 : CertTree := (.branch false t209741 [(4,t209742),(6,t209743)])
theorem t187494_ok : checkTreeNode 11 72 13 [1,9,11,6,0,2,0,4,3,5] [] [] t187494 = true := by
  dsimp only [t187494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209741_ok,t209742_ok,t209743_ok]
  decide +kernel
def t187493 : CertTree := (.branch false t209738 [(1,t209739),(6,t209740)])
theorem t187493_ok : checkTreeNode 11 72 13 [1,0,6,10,9,2,0,4,3,5] [] [] t187493 = true := by
  dsimp only [t187493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209738_ok,t209739_ok,t209740_ok]
  decide +kernel
def t187492 : CertTree := (.branch false t209735 [(4,t209736),(6,t209737)])
theorem t187492_ok : checkTreeNode 11 72 13 [1,10,6,9,0,2,0,4,3,5] [] [] t187492 = true := by
  dsimp only [t187492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209735_ok,t209736_ok,t209737_ok]
  decide +kernel
def t187491 : CertTree := (.branch false t209732 [(4,t209733),(6,t209734)])
theorem t187491_ok : checkTreeNode 11 72 13 [1,9,6,11,0,2,0,4,3,5] [] [] t187491 = true := by
  dsimp only [t187491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209732_ok,t209733_ok,t209734_ok]
  decide +kernel
def t187490 : CertTree := (.conflictDup 3 5 6 9)
theorem t187490_ok : checkTreeNode 11 72 13 [1,0,5,11,8,2,12,4,3,6] [] [] t187490 = true := by
  decide +kernel
def t187489 : CertTree := (.conflictDup 0 2 7 10)
theorem t187489_ok : checkTreeNode 11 72 13 [1,12,5,11,8,2,0,4,3,6] [] [] t187489 = true := by
  decide +kernel
def t187488 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t187488_ok : checkTreeNode 11 72 13 [1,0,5,11,8,2,0,4,3,6] [12] [] t187488 = true := by
  decide +kernel
def t187487 : CertTree := (.advance 7 10 t209731)
theorem t187487_ok : checkTreeNode 11 72 13 [1,11,5,0,8,2,0,4,3,6] [] [] t187487 = true := by
  dsimp only [t187487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209731_ok]
  decide +kernel
def t187486 : CertTree := (.branch false t209728 [(2,t209729),(6,t209730)])
theorem t187486_ok : checkTreeNode 11 72 13 [1,5,0,9,10,2,0,4,3,8] [] [] t187486 = true := by
  dsimp only [t187486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209728_ok,t209729_ok,t209730_ok]
  decide +kernel
def t187485 : CertTree := (.branch false t209725 [(2,t209726),(6,t209727)])
theorem t187485_ok : checkTreeNode 11 72 13 [1,5,0,11,8,2,0,4,3,9] [] [] t187485 = true := by
  dsimp only [t187485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209725_ok,t209726_ok,t209727_ok]
  decide +kernel
def t156588 : CertTree := (.advance 7 10 t187497)
theorem t156588_ok : checkTreeNode 11 72 12 [1,0,10,6,9,2,0,4,3,5] [] [] t156588 = true := by
  dsimp only [t156588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187497_ok]
  decide +kernel
def t156587 : CertTree := (.advance 7 10 t187496)
theorem t156587_ok : checkTreeNode 11 72 12 [1,10,9,6,0,2,0,4,3,5] [] [] t156587 = true := by
  dsimp only [t156587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187496_ok]
  decide +kernel
def t156586 : CertTree := (.dual 10002 [(667,p 0x1e314824418820c2),(2000,p 0x1a29481c318818c2)] [])
theorem t156586_ok : checkTreeNode 11 72 12 [1,9,0,6,0,2,11,4,3,5] [] [] t156586 = true := by
  decide +kernel
def t156585 : CertTree := (.advance 7 10 t187495)
theorem t156585_ok : checkTreeNode 11 72 12 [1,9,0,6,11,2,0,4,3,5] [] [] t156585 = true := by
  dsimp only [t156585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187495_ok]
  decide +kernel
def t156584 : CertTree := (.advance 7 10 t187494)
theorem t156584_ok : checkTreeNode 11 72 12 [1,9,11,6,0,2,0,4,3,5] [] [] t156584 = true := by
  dsimp only [t156584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187494_ok]
  decide +kernel
def t156583 : CertTree := (.dual 10000 [(1154,p 0x1520e61a314824418820c2),(769,p 0x2239cc34629020c6),(769,p 0x39ce34529020c6)] [])
theorem t156583_ok : checkTreeNode 11 72 12 [1,9,0,6,0,2,0,4,3,5] [11] [] t156583 = true := by
  decide +kernel
def t156582 : CertTree := (.advance 7 10 t187493)
theorem t156582_ok : checkTreeNode 11 72 12 [1,0,6,10,9,2,0,4,3,5] [] [] t156582 = true := by
  dsimp only [t156582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187493_ok]
  decide +kernel
def t156581 : CertTree := (.advance 7 10 t187492)
theorem t156581_ok : checkTreeNode 11 72 12 [1,10,6,9,0,2,0,4,3,5] [] [] t156581 = true := by
  dsimp only [t156581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187492_ok]
  decide +kernel
def t156580 : CertTree := (.conflictDup 1 3 6 8)
theorem t156580_ok : checkTreeNode 11 72 12 [1,9,6,0,0,2,11,4,3,5] [] [] t156580 = true := by
  decide +kernel
def t156579 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t156579_ok : checkTreeNode 11 72 12 [1,9,6,0,11,2,0,4,3,5] [] [] t156579 = true := by
  decide +kernel
def t156578 : CertTree := (.advance 7 10 t187491)
theorem t156578_ok : checkTreeNode 11 72 12 [1,9,6,11,0,2,0,4,3,5] [] [] t156578 = true := by
  dsimp only [t156578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187491_ok]
  decide +kernel
def t156577 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t156577_ok : checkTreeNode 11 72 12 [1,9,6,0,0,2,0,4,3,5] [11] [] t156577 = true := by
  decide +kernel
def t156576 : CertTree := (.conflictDup 5 7 7 10)
theorem t156576_ok : checkTreeNode 11 72 12 [1,0,5,0,8,2,11,4,3,6] [] [] t156576 = true := by
  decide +kernel
def t156575 : CertTree := (.branch false t187488 [(1,t187489),(6,t187490)])
theorem t156575_ok : checkTreeNode 11 72 12 [1,0,5,11,8,2,0,4,3,6] [] [] t156575 = true := by
  dsimp only [t156575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187488_ok,t187489_ok,t187490_ok]
  decide +kernel
def t156574 : CertTree := (.advance 0 2 t187487)
theorem t156574_ok : checkTreeNode 11 72 12 [1,11,5,0,8,2,0,4,3,6] [] [] t156574 = true := by
  dsimp only [t156574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187487_ok]
  decide +kernel
def t156573 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t156573_ok : checkTreeNode 11 72 12 [1,0,5,0,8,2,0,4,3,6] [11] [] t156573 = true := by
  decide +kernel
def t156572 : CertTree := (.advance 4 6 t187486)
theorem t156572_ok : checkTreeNode 11 72 12 [1,5,0,9,10,2,0,4,3,8] [] [] t156572 = true := by
  dsimp only [t156572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187486_ok]
  decide +kernel
def t156571 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t156571_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,11,4,3,9] [] [] t156571 = true := by
  decide +kernel
def t156570 : CertTree := (.advance 8 10 t187485)
theorem t156570_ok : checkTreeNode 11 72 12 [1,5,0,11,8,2,0,4,3,9] [] [] t156570 = true := by
  dsimp only [t156570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187485_ok]
  decide +kernel
def t156569 : CertTree := (.conflictDup 1 3 7 10)
theorem t156569_ok : checkTreeNode 11 72 12 [1,5,11,0,8,2,0,4,3,9] [] [] t156569 = true := by
  decide +kernel
def t156568 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156568_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,0,4,3,9] [11] [] t156568 = true := by
  decide +kernel
def t119474 : CertTree := (.conflictDup 5 7 7 10)
theorem t119474_ok : checkTreeNode 11 72 11 [1,0,0,6,9,2,10,4,3,5] [] [] t119474 = true := by
  decide +kernel
def t119473 : CertTree := (.advance 4 6 t156588)
theorem t119473_ok : checkTreeNode 11 72 11 [1,0,10,6,9,2,0,4,3,5] [] [] t119473 = true := by
  dsimp only [t119473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156588_ok]
  decide +kernel
def t119472 : CertTree := (.conflictDup 0 2 4 6)
theorem t119472_ok : checkTreeNode 11 72 11 [1,10,0,6,9,2,0,4,3,5] [] [] t119472 = true := by
  decide +kernel
def t119471 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t119471_ok : checkTreeNode 11 72 11 [1,0,0,6,9,2,0,4,3,5] [10] [] t119471 = true := by
  decide +kernel
def t119470 : CertTree := (.conflictDup 5 7 7 10)
theorem t119470_ok : checkTreeNode 11 72 11 [1,0,9,6,0,2,10,4,3,5] [] [] t119470 = true := by
  decide +kernel
def t119469 : CertTree := (.conflictDup 4 6 7 10)
theorem t119469_ok : checkTreeNode 11 72 11 [1,0,9,6,10,2,0,4,3,5] [] [] t119469 = true := by
  decide +kernel
def t119468 : CertTree := (.advance 0 2 t156587)
theorem t119468_ok : checkTreeNode 11 72 11 [1,10,9,6,0,2,0,4,3,5] [] [] t119468 = true := by
  dsimp only [t119468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156587_ok]
  decide +kernel
def t119467 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119467_ok : checkTreeNode 11 72 11 [1,0,9,6,0,2,0,4,3,5] [10] [] t119467 = true := by
  decide +kernel
def t119466 : CertTree := (.branch false t156583 [(2,t156584),(4,t156585),(6,t156586)])
theorem t119466_ok : checkTreeNode 11 72 11 [1,9,0,6,0,2,0,4,3,5] [] [] t119466 = true := by
  dsimp only [t119466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156583_ok,t156584_ok,t156585_ok,t156586_ok]
  decide +kernel
def t119465 : CertTree := (.conflictDup 5 7 7 10)
theorem t119465_ok : checkTreeNode 11 72 11 [1,0,6,0,9,2,10,4,3,5] [] [] t119465 = true := by
  decide +kernel
def t119464 : CertTree := (.advance 4 6 t156582)
theorem t119464_ok : checkTreeNode 11 72 11 [1,0,6,10,9,2,0,4,3,5] [] [] t119464 = true := by
  dsimp only [t119464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156582_ok]
  decide +kernel
def t119463 : CertTree := (.conflictDup 0 2 4 6)
theorem t119463_ok : checkTreeNode 11 72 11 [1,10,6,0,9,2,0,4,3,5] [] [] t119463 = true := by
  decide +kernel
def t119462 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t119462_ok : checkTreeNode 11 72 11 [1,0,6,0,9,2,0,4,3,5] [10] [] t119462 = true := by
  decide +kernel
def t119461 : CertTree := (.conflictDup 5 7 7 10)
theorem t119461_ok : checkTreeNode 11 72 11 [1,0,6,9,0,2,10,4,3,5] [] [] t119461 = true := by
  decide +kernel
def t119460 : CertTree := (.conflictDup 4 6 7 10)
theorem t119460_ok : checkTreeNode 11 72 11 [1,0,6,9,10,2,0,4,3,5] [] [] t119460 = true := by
  decide +kernel
def t119459 : CertTree := (.advance 0 2 t156581)
theorem t119459_ok : checkTreeNode 11 72 11 [1,10,6,9,0,2,0,4,3,5] [] [] t119459 = true := by
  dsimp only [t119459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156581_ok]
  decide +kernel
def t119458 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119458_ok : checkTreeNode 11 72 11 [1,0,6,9,0,2,0,4,3,5] [10] [] t119458 = true := by
  decide +kernel
def t119457 : CertTree := (.branch false t156577 [(3,t156578),(4,t156579),(6,t156580)])
theorem t119457_ok : checkTreeNode 11 72 11 [1,9,6,0,0,2,0,4,3,5] [] [] t119457 = true := by
  dsimp only [t119457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156577_ok,t156578_ok,t156579_ok,t156580_ok]
  decide +kernel
def t119456 : CertTree := (.branch false t156573 [(1,t156574),(3,t156575),(6,t156576)])
theorem t119456_ok : checkTreeNode 11 72 11 [1,0,5,0,8,2,0,4,3,6] [] [] t119456 = true := by
  dsimp only [t119456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156573_ok,t156574_ok,t156575_ok,t156576_ok]
  decide +kernel
def t119455 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t119455_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,10,4,3,8] [] [] t119455 = true := by
  decide +kernel
def t119454 : CertTree := (.advance 8 10 t156572)
theorem t119454_ok : checkTreeNode 11 72 11 [1,5,0,9,10,2,0,4,3,8] [] [] t119454 = true := by
  dsimp only [t119454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156572_ok]
  decide +kernel
def t119453 : CertTree := (.conflictDup 1 3 7 10)
theorem t119453_ok : checkTreeNode 11 72 11 [1,5,10,9,0,2,0,4,3,8] [] [] t119453 = true := by
  decide +kernel
def t119452 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119452_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,0,4,3,8] [10] [] t119452 = true := by
  decide +kernel
def t119451 : CertTree := (.branch false t156568 [(2,t156569),(3,t156570),(6,t156571)])
theorem t119451_ok : checkTreeNode 11 72 11 [1,5,0,0,8,2,0,4,3,9] [] [] t119451 = true := by
  dsimp only [t119451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156568_ok,t156569_ok,t156570_ok,t156571_ok]
  decide +kernel
def t119450 : CertTree := (.conflictDup 5 7 8 10)
theorem t119450_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,10,4,3,9] [] [] t119450 = true := by
  decide +kernel
def t119449 : CertTree := (.conflictDup 4 6 8 10)
theorem t119449_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,0,4,3,9] [] [] t119449 = true := by
  decide +kernel
def t119448 : CertTree := (.conflictDup 0 3 7 10)
theorem t119448_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,0,4,3,9] [] [] t119448 = true := by
  decide +kernel
def t119447 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119447_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,0,4,3,9] [10] [] t119447 = true := by
  decide +kernel
def t119446 : CertTree := (.conflictDup 3 5 7 10)
theorem t119446_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,0,4,3,10] [] [] t119446 = true := by
  decide +kernel
def t119445 : CertTree := (.conflictDup 3 5 6 9)
theorem t119445_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,10,4,3,0] [] [] t119445 = true := by
  decide +kernel
def t119444 : CertTree := (.dual 10000 [(909,p 0xa94a48a520a94730839439c8),(5455,p 0x5294)] [])
theorem t119444_ok : checkTreeNode 11 72 11 [1,5,10,8,9,2,0,4,3,0] [] [] t119444 = true := by
  decide +kernel
def t119443 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t119443_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,0,4,3,0] [10] [] t119443 = true := by
  decide +kernel
def t81036 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t81036_ok : checkTreeNode 11 72 10 [1,0,0,6,0,2,9,4,3,5] [] [] t81036 = true := by
  decide +kernel
def t81035 : CertTree := (.branch false t119471 [(1,t119472),(2,t119473),(6,t119474)])
theorem t81035_ok : checkTreeNode 11 72 10 [1,0,0,6,9,2,0,4,3,5] [] [] t81035 = true := by
  dsimp only [t81035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119471_ok,t119472_ok,t119473_ok,t119474_ok]
  decide +kernel
def t81034 : CertTree := (.branch false t119467 [(1,t119468),(4,t119469),(6,t119470)])
theorem t81034_ok : checkTreeNode 11 72 10 [1,0,9,6,0,2,0,4,3,5] [] [] t81034 = true := by
  dsimp only [t81034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119467_ok,t119468_ok,t119469_ok,t119470_ok]
  decide +kernel
def t81033 : CertTree := (.advance 0 2 t119466)
theorem t81033_ok : checkTreeNode 11 72 10 [1,9,0,6,0,2,0,4,3,5] [] [] t81033 = true := by
  dsimp only [t81033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119466_ok]
  decide +kernel
def t81032 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t81032_ok : checkTreeNode 11 72 10 [1,0,0,6,0,2,0,4,3,5] [9] [] t81032 = true := by
  decide +kernel
def t81031 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t81031_ok : checkTreeNode 11 72 10 [1,0,6,0,0,2,9,4,3,5] [] [] t81031 = true := by
  decide +kernel
def t81030 : CertTree := (.branch false t119462 [(1,t119463),(3,t119464),(6,t119465)])
theorem t81030_ok : checkTreeNode 11 72 10 [1,0,6,0,9,2,0,4,3,5] [] [] t81030 = true := by
  dsimp only [t81030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119462_ok,t119463_ok,t119464_ok,t119465_ok]
  decide +kernel
def t81029 : CertTree := (.branch false t119458 [(1,t119459),(4,t119460),(6,t119461)])
theorem t81029_ok : checkTreeNode 11 72 10 [1,0,6,9,0,2,0,4,3,5] [] [] t81029 = true := by
  dsimp only [t81029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119458_ok,t119459_ok,t119460_ok,t119461_ok]
  decide +kernel
def t81028 : CertTree := (.advance 0 2 t119457)
theorem t81028_ok : checkTreeNode 11 72 10 [1,9,6,0,0,2,0,4,3,5] [] [] t81028 = true := by
  dsimp only [t81028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119457_ok]
  decide +kernel
def t81027 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t81027_ok : checkTreeNode 11 72 10 [1,0,6,0,0,2,0,4,3,5] [9] [] t81027 = true := by
  decide +kernel
def t81026 : CertTree := (.advance 4 6 t119456)
theorem t81026_ok : checkTreeNode 11 72 10 [1,0,5,0,8,2,0,4,3,6] [] [] t81026 = true := by
  dsimp only [t81026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119456_ok]
  decide +kernel
def t81025 : CertTree := (.conflictDup 5 7 8 10)
theorem t81025_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,9,4,3,8] [] [] t81025 = true := by
  decide +kernel
def t81024 : CertTree := (.conflictDup 4 6 8 10)
theorem t81024_ok : checkTreeNode 11 72 10 [1,5,0,0,9,2,0,4,3,8] [] [] t81024 = true := by
  decide +kernel
def t81023 : CertTree := (.branch false t119452 [(2,t119453),(4,t119454),(6,t119455)])
theorem t81023_ok : checkTreeNode 11 72 10 [1,5,0,9,0,2,0,4,3,8] [] [] t81023 = true := by
  dsimp only [t81023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119452_ok,t119453_ok,t119454_ok,t119455_ok]
  decide +kernel
def t81022 : CertTree := (.conflictDup 0 3 7 10)
theorem t81022_ok : checkTreeNode 11 72 10 [1,5,9,0,0,2,0,4,3,8] [] [] t81022 = true := by
  decide +kernel
def t81021 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t81021_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,0,4,3,8] [9] [] t81021 = true := by
  decide +kernel
def t81020 : CertTree := (.advance 4 6 t119451)
theorem t81020_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,0,4,3,9] [] [] t81020 = true := by
  dsimp only [t81020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119451_ok]
  decide +kernel
def t81019 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t81019_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,9,4,3,0] [] [] t81019 = true := by
  decide +kernel
def t81018 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t81018_ok : checkTreeNode 11 72 10 [1,5,0,9,8,2,0,4,3,0] [] [] t81018 = true := by
  decide +kernel
def t81017 : CertTree := (.dual 5001 [(349,p 0xa94a48a520a94730939478c41862083102),(116,p 0x2a529229482649cc1ce51a2106),(2907,p 0x5294)] [])
theorem t81017_ok : checkTreeNode 11 72 10 [1,5,9,0,8,2,0,4,3,0] [] [] t81017 = true := by
  decide +kernel
def t81016 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t81016_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,0,4,3,0] [9] [] t81016 = true := by
  decide +kernel
def t81015 : CertTree := (.branch false t119447 [(2,t119448),(4,t119449),(6,t119450)])
theorem t81015_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,4,3,9] [] [] t81015 = true := by
  dsimp only [t81015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119447_ok,t119448_ok,t119449_ok,t119450_ok]
  decide +kernel
def t81014 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t81014_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,9,4,3,0] [] [] t81014 = true := by
  decide +kernel
def t81013 : CertTree := (.branch false t119443 [(2,t119444),(6,t119445),(9,t119446)])
theorem t81013_ok : checkTreeNode 11 72 10 [1,5,0,8,9,2,0,4,3,0] [] [] t81013 = true := by
  dsimp only [t81013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119443_ok,t119444_ok,t119445_ok,t119446_ok]
  decide +kernel
def t81012 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t81012_ok : checkTreeNode 11 72 10 [1,5,9,8,0,2,0,4,3,0] [] [] t81012 = true := by
  decide +kernel
def t81011 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t81011_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,4,3,0] [9] [] t81011 = true := by
  decide +kernel
def t81010 : CertTree := (.dual 8 [(1,p 0x1324e61a68841842082102),(2,p 0x1ce71a2108)] [])
theorem t81010_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,0,4,3,9] [] [] t81010 = true := by
  decide +kernel
def t81009 : CertTree := (.conflictDup 1 3 6 8)
theorem t81009_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,9,4,3,0] [] [] t81009 = true := by
  decide +kernel
def t81008 : CertTree := (.dual 9999 [(286,p 0xa94a48a520992730839468c41842082102),(285,p 0xa94a48a520992730739468c41842082102),(286,p 0xa94a48a520992730739468841842082102),(3714,p 0xa94a48739c2108)] [])
theorem t81008_ok : checkTreeNode 11 72 10 [1,5,8,0,9,2,0,4,3,0] [] [] t81008 = true := by
  decide +kernel
def t81007 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t81007_ok : checkTreeNode 11 72 10 [1,5,8,9,0,2,0,4,3,0] [] [] t81007 = true := by
  decide +kernel
def t81006 : CertTree := (.dual 30 [(1,p 0x15294914a41528e62278c41852082902),(2,p 0x15294914a41520e61e68a41842082102),(2,p 0x15294914a40f1ce61a2908),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t81006_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,0,4,3,0] [9] [] t81006 = true := by
  decide +kernel
def t47329 : CertTree := (.branch false t81032 [(1,t81033),(2,t81034),(4,t81035),(6,t81036)])
theorem t47329_ok : checkTreeNode 11 72 9 [1,0,0,6,0,2,0,4,3,5] [] [] t47329 = true := by
  dsimp only [t47329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81032_ok,t81033_ok,t81034_ok,t81035_ok,t81036_ok]
  decide +kernel
def t47328 : CertTree := (.branch false t81027 [(1,t81028),(3,t81029),(4,t81030),(6,t81031)])
theorem t47328_ok : checkTreeNode 11 72 9 [1,0,6,0,0,2,0,4,3,5] [] [] t47328 = true := by
  dsimp only [t47328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81027_ok,t81028_ok,t81029_ok,t81030_ok,t81031_ok]
  decide +kernel
def t47327 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t47327_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,8,4,3,6] [] [] t47327 = true := by
  decide +kernel
def t47326 : CertTree := (.conflictDup 3 5 7 10)
theorem t47326_ok : checkTreeNode 11 72 9 [1,0,0,5,8,2,0,4,3,6] [] [] t47326 = true := by
  decide +kernel
def t47325 : CertTree := (.conflictDup 2 4 7 10)
theorem t47325_ok : checkTreeNode 11 72 9 [1,0,8,5,0,2,0,4,3,6] [] [] t47325 = true := by
  decide +kernel
def t47324 : CertTree := (.conflictDup 0 2 8 10)
theorem t47324_ok : checkTreeNode 11 72 9 [1,8,0,5,0,2,0,4,3,6] [] [] t47324 = true := by
  decide +kernel
def t47323 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47323_ok : checkTreeNode 11 72 9 [1,0,0,5,0,2,0,4,3,6] [8] [] t47323 = true := by
  decide +kernel
def t47322 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47322_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,8,4,3,6] [] [] t47322 = true := by
  decide +kernel
def t47321 : CertTree := (.advance 8 10 t81026)
theorem t47321_ok : checkTreeNode 11 72 9 [1,0,5,0,8,2,0,4,3,6] [] [] t47321 = true := by
  dsimp only [t47321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81026_ok]
  decide +kernel
def t47320 : CertTree := (.conflictDup 2 4 7 10)
theorem t47320_ok : checkTreeNode 11 72 9 [1,0,5,8,0,2,0,4,3,6] [] [] t47320 = true := by
  decide +kernel
def t47319 : CertTree := (.conflictDup 0 2 8 10)
theorem t47319_ok : checkTreeNode 11 72 9 [1,8,5,0,0,2,0,4,3,6] [] [] t47319 = true := by
  decide +kernel
def t47318 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t47318_ok : checkTreeNode 11 72 9 [1,0,5,0,0,2,0,4,3,6] [8] [] t47318 = true := by
  decide +kernel
def t47317 : CertTree := (.branch false t81021 [(2,t81022),(3,t81023),(4,t81024),(6,t81025)])
theorem t47317_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,4,3,8] [] [] t47317 = true := by
  dsimp only [t47317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81021_ok,t81022_ok,t81023_ok,t81024_ok,t81025_ok]
  decide +kernel
def t47316 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t47316_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,8,4,3,0] [] [] t47316 = true := by
  decide +kernel
def t47315 : CertTree := (.branch false t81016 [(2,t81017),(3,t81018),(6,t81019),(9,t81020)])
theorem t47315_ok : checkTreeNode 11 72 9 [1,5,0,0,8,2,0,4,3,0] [] [] t47315 = true := by
  dsimp only [t47315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81016_ok,t81017_ok,t81018_ok,t81019_ok,t81020_ok]
  decide +kernel
def t47314 : CertTree := (.branch false t81011 [(2,t81012),(4,t81013),(6,t81014),(9,t81015)])
theorem t47314_ok : checkTreeNode 11 72 9 [1,5,0,8,0,2,0,4,3,0] [] [] t47314 = true := by
  dsimp only [t47314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81011_ok,t81012_ok,t81013_ok,t81014_ok,t81015_ok]
  decide +kernel
def t47313 : CertTree := (.branch false t81006 [(3,t81007),(4,t81008),(6,t81009),(9,t81010)])
theorem t47313_ok : checkTreeNode 11 72 9 [1,5,8,0,0,2,0,4,3,0] [] [] t47313 = true := by
  dsimp only [t47313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81006_ok,t81007_ok,t81008_ok,t81009_ok,t81010_ok]
  decide +kernel
def t47312 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t47312_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,4,3,0] [8] [] t47312 = true := by
  decide +kernel
def t23751 : CertTree := (.advance 8 10 t47329)
theorem t23751_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,0,4,3,5] [] [] t23751 = true := by
  dsimp only [t23751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47329_ok]
  decide +kernel
def t23750 : CertTree := (.advance 8 10 t47328)
theorem t23750_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,0,4,3,5] [] [] t23750 = true := by
  dsimp only [t23750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47328_ok]
  decide +kernel
def t23749 : CertTree := (.branch false t47323 [(1,t47324),(2,t47325),(4,t47326),(6,t47327)])
theorem t23749_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,0,4,3,6] [] [] t23749 = true := by
  dsimp only [t23749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47323_ok,t47324_ok,t47325_ok,t47326_ok,t47327_ok]
  decide +kernel
def t23748 : CertTree := (.branch false t47318 [(1,t47319),(3,t47320),(4,t47321),(6,t47322)])
theorem t23748_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,0,4,3,6] [] [] t23748 = true := by
  dsimp only [t23748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47318_ok,t47319_ok,t47320_ok,t47321_ok,t47322_ok]
  decide +kernel
def t23747 : CertTree := (.branch false t47312 [(2,t47313),(3,t47314),(4,t47315),(6,t47316),(9,t47317)])
theorem t23747_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,0,4,3,0] [] [] t23747 = true := by
  dsimp only [t23747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47312_ok,t47313_ok,t47314_ok,t47315_ok,t47316_ok,t47317_ok]
  decide +kernel
def t9329 : CertTree := (.conflictDup 5 7 8 10)
theorem t9329_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,6,4,3,5] [] [] t9329 = true := by
  decide +kernel
def t9328 : CertTree := (.conflictDup 4 6 8 10)
theorem t9328_ok : checkTreeNode 11 72 7 [1,0,0,0,6,2,0,4,3,5] [] [] t9328 = true := by
  decide +kernel
def t9327 : CertTree := (.advance 7 9 t23751)
theorem t9327_ok : checkTreeNode 11 72 7 [1,0,0,6,0,2,0,4,3,5] [] [] t9327 = true := by
  dsimp only [t9327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23751_ok]
  decide +kernel
def t9326 : CertTree := (.advance 7 9 t23750)
theorem t9326_ok : checkTreeNode 11 72 7 [1,0,6,0,0,2,0,4,3,5] [] [] t9326 = true := by
  dsimp only [t9326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23750_ok]
  decide +kernel
def t9325 : CertTree := (.conflictDup 0 2 7 9)
theorem t9325_ok : checkTreeNode 11 72 7 [1,6,0,0,0,2,0,4,3,5] [] [] t9325 = true := by
  decide +kernel
def t9324 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t9324_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,0,4,3,5] [6] [] t9324 = true := by
  decide +kernel
def t9323 : CertTree := (.advance 7 9 t23749)
theorem t9323_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,4,3,6] [] [] t9323 = true := by
  dsimp only [t9323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23749_ok]
  decide +kernel
def t9322 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9322_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,6,4,3,0] [] [] t9322 = true := by
  decide +kernel
def t9321 : CertTree := (.dual 9998 [(714,p 0x15294914a41528e614728839069a3082),(1429,p 0xa52838a1082)] [])
theorem t9321_ok : checkTreeNode 11 72 7 [1,0,0,5,6,2,0,4,3,0] [] [] t9321 = true := by
  decide +kernel
def t9320 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t9320_ok : checkTreeNode 11 72 7 [1,0,6,5,0,2,0,4,3,0] [] [] t9320 = true := by
  decide +kernel
def t9319 : CertTree := (.conflictDup 0 2 7 9)
theorem t9319_ok : checkTreeNode 11 72 7 [1,6,0,5,0,2,0,4,3,0] [] [] t9319 = true := by
  decide +kernel
def t9318 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9318_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,4,3,0] [6] [] t9318 = true := by
  decide +kernel
def t9317 : CertTree := (.advance 7 9 t23748)
theorem t9317_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,4,3,6] [] [] t9317 = true := by
  dsimp only [t9317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23748_ok]
  decide +kernel
def t9316 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9316_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,6,4,3,0] [] [] t9316 = true := by
  decide +kernel
def t9315 : CertTree := (.dual 8 [(1,p 0x15294914a41324e610728d1883122082),(1,p 0x294a0a1082),(4,p 0x5294)] [])
theorem t9315_ok : checkTreeNode 11 72 7 [1,0,5,0,6,2,0,4,3,0] [] [] t9315 = true := by
  decide +kernel
def t9314 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t9314_ok : checkTreeNode 11 72 7 [1,0,5,6,0,2,0,4,3,0] [] [] t9314 = true := by
  decide +kernel
def t9313 : CertTree := (.conflictDup 0 2 7 9)
theorem t9313_ok : checkTreeNode 11 72 7 [1,6,5,0,0,2,0,4,3,0] [] [] t9313 = true := by
  decide +kernel
def t9312 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t9312_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,4,3,0] [6] [] t9312 = true := by
  decide +kernel
def t9311 : CertTree := (.advance 7 9 t23747)
theorem t9311_ok : checkTreeNode 11 72 7 [1,5,0,0,0,2,0,4,3,0] [] [] t9311 = true := by
  dsimp only [t9311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23747_ok]
  decide +kernel
def t2848 : CertTree := (.branch false t9324 [(1,t9325),(2,t9326),(3,t9327),(4,t9328),(6,t9329)])
theorem t2848_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,4,3,5] [] [] t2848 = true := by
  dsimp only [t2848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9324_ok,t9325_ok,t9326_ok,t9327_ok,t9328_ok,t9329_ok]
  decide +kernel
def t2847 : CertTree := (.conflictDup 5 7 7 9)
theorem t2847_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,5,4,3,0] [] [] t2847 = true := by
  decide +kernel
def t2846 : CertTree := (.conflictDup 4 6 7 9)
theorem t2846_ok : checkTreeNode 11 72 6 [1,0,0,0,5,2,0,4,3,0] [] [] t2846 = true := by
  decide +kernel
def t2845 : CertTree := (.branch false t9318 [(1,t9319),(2,t9320),(4,t9321),(6,t9322),(9,t9323)])
theorem t2845_ok : checkTreeNode 11 72 6 [1,0,0,5,0,2,0,4,3,0] [] [] t2845 = true := by
  dsimp only [t2845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9318_ok,t9319_ok,t9320_ok,t9321_ok,t9322_ok,t9323_ok]
  decide +kernel
def t2844 : CertTree := (.branch false t9312 [(1,t9313),(3,t9314),(4,t9315),(6,t9316),(9,t9317)])
theorem t2844_ok : checkTreeNode 11 72 6 [1,0,5,0,0,2,0,4,3,0] [] [] t2844 = true := by
  dsimp only [t2844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9312_ok,t9313_ok,t9314_ok,t9315_ok,t9316_ok,t9317_ok]
  decide +kernel
def t2843 : CertTree := (.advance 0 2 t9311)
theorem t2843_ok : checkTreeNode 11 72 6 [1,5,0,0,0,2,0,4,3,0] [] [] t2843 = true := by
  dsimp only [t2843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9311_ok]
  decide +kernel
def t2842 : CertTree := (.dual 30 [(1,p 0x54a524529054a39889e6962882),(2,p 0x54a524529054839879a5922082),(2,p 0x54a52452903c739869638e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t2842_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,4,3,0] [5] [] t2842 = true := by
  decide +kernel
def t611 : CertTree := (.dual 30 [(1,p 0x55554a39889e6962882),(2,p 0x55554839879a5922082),(2,p 0x5553c739869638e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t611_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,0,0,0,3] [4] [] t611 = true := by
  decide +kernel
def t609 : CertTree := (.branch false t2842 [(1,t2843),(2,t2844),(3,t2845),(4,t2846),(6,t2847),(9,t2848)])
theorem t609_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,0,4,3,0] [] [] t609 = true := by
  dsimp only [t609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2842_ok,t2843_ok,t2844_ok,t2845_ok,t2846_ok,t2847_ok,t2848_ok]
  decide +kernel
end Pure11L72
