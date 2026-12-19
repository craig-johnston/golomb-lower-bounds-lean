import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228658 : CertTree := (.conflictDup 2 5 6 10)
theorem t228658_ok : checkTreeNode 11 72 17 [1,8,16,11,2,4,14,5,7,3] [] [] t228658 = true := by
  decide +kernel
def t228657 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228657_ok : checkTreeNode 11 72 17 [1,8,0,11,2,4,14,5,7,3] [16] [] t228657 = true := by
  decide +kernel
def t228656 : CertTree := (.conflictDup 2 6 6 10)
theorem t228656_ok : checkTreeNode 11 72 17 [1,8,14,11,2,4,16,5,7,3] [] [] t228656 = true := by
  decide +kernel
def t228655 : CertTree := (.dual 1 [] [])
theorem t228655_ok : checkTreeNode 11 72 17 [1,8,14,11,2,4,0,5,7,3] [16] [] t228655 = true := by
  decide +kernel
def t228654 : CertTree := (.conflictDup 3 6 7 10)
theorem t228654_ok : checkTreeNode 11 72 17 [1,8,5,16,2,4,11,12,7,3] [] [] t228654 = true := by
  decide +kernel
def t228653 : CertTree := (.dual 14 [(1,p 0x78e41862083102)] [])
theorem t228653_ok : checkTreeNode 11 72 17 [1,8,5,0,2,4,11,12,7,3] [16] [] t228653 = true := by
  decide +kernel
def t226150 : CertTree := (.branch false t228657 [(2,t228658)])
theorem t226150_ok : checkTreeNode 11 72 16 [1,8,0,11,2,4,14,5,7,3] [] [] t226150 = true := by
  dsimp only [t226150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228657_ok,t228658_ok]
  decide +kernel
def t226149 : CertTree := (.branch false t228655 [(6,t228656)])
theorem t226149_ok : checkTreeNode 11 72 16 [1,8,14,11,2,4,0,5,7,3] [] [] t226149 = true := by
  dsimp only [t226149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228655_ok,t228656_ok]
  decide +kernel
def t226148 : CertTree := (.branch false t228653 [(3,t228654)])
theorem t226148_ok : checkTreeNode 11 72 16 [1,8,5,0,2,4,11,12,7,3] [] [] t226148 = true := by
  dsimp only [t226148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228653_ok,t228654_ok]
  decide +kernel
def t221045 : CertTree := (.advance 7 10 t226150)
theorem t221045_ok : checkTreeNode 11 72 15 [1,8,0,11,2,4,14,5,7,3] [] [] t221045 = true := by
  dsimp only [t221045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226150_ok]
  decide +kernel
def t221044 : CertTree := (.advance 7 10 t226149)
theorem t221044_ok : checkTreeNode 11 72 15 [1,8,14,11,2,4,0,5,7,3] [] [] t221044 = true := by
  dsimp only [t221044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226149_ok]
  decide +kernel
def t221043 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221043_ok : checkTreeNode 11 72 15 [1,8,0,11,2,4,0,5,7,3] [14] [] t221043 = true := by
  decide +kernel
def t221042 : CertTree := (.advance 5 7 t226148)
theorem t221042_ok : checkTreeNode 11 72 15 [1,8,5,0,2,4,11,12,7,3] [] [] t221042 = true := by
  dsimp only [t221042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226148_ok]
  decide +kernel
def t209302 : CertTree := (.conflictDup 0 3 6 8)
theorem t209302_ok : checkTreeNode 11 72 14 [1,10,9,0,2,4,13,7,5,3] [] [] t209302 = true := by
  decide +kernel
def t209301 : CertTree := (.conflictDup 3 5 7 10)
theorem t209301_ok : checkTreeNode 11 72 14 [1,10,9,13,2,4,0,7,5,3] [] [] t209301 = true := by
  decide +kernel
def t209300 : CertTree := (.dual 9997 [(571,p 0xa94730a39478c41862083102),(858,p 0x78e73073943108)] [])
theorem t209300_ok : checkTreeNode 11 72 14 [1,10,9,0,2,4,0,7,5,3] [13] [] t209300 = true := by
  decide +kernel
def t209299 : CertTree := (.conflictDup 1 3 6 8)
theorem t209299_ok : checkTreeNode 11 72 14 [1,9,11,0,2,4,13,7,5,3] [] [] t209299 = true := by
  decide +kernel
def t209298 : CertTree := (.conflictDup 3 5 7 10)
theorem t209298_ok : checkTreeNode 11 72 14 [1,9,11,13,2,4,0,7,5,3] [] [] t209298 = true := by
  decide +kernel
def t209297 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t209297_ok : checkTreeNode 11 72 14 [1,9,11,0,2,4,0,7,5,3] [13] [] t209297 = true := by
  decide +kernel
def t209296 : CertTree := (.branch false t221043 [(2,t221044),(6,t221045)])
theorem t209296_ok : checkTreeNode 11 72 14 [1,8,0,11,2,4,0,5,7,3] [] [] t209296 = true := by
  dsimp only [t209296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221043_ok,t221044_ok,t221045_ok]
  decide +kernel
def t209295 : CertTree := (.conflictDup 1 3 4 7)
theorem t209295_ok : checkTreeNode 11 72 14 [1,8,11,0,2,4,13,5,7,3] [] [] t209295 = true := by
  decide +kernel
def t209294 : CertTree := (.conflictDup 3 5 7 10)
theorem t209294_ok : checkTreeNode 11 72 14 [1,8,11,13,2,4,0,5,7,3] [] [] t209294 = true := by
  decide +kernel
def t209293 : CertTree := (.dual 9997 [(571,p 0xa94730a39478c41862083102),(858,p 0x78e73073943108)] [])
theorem t209293_ok : checkTreeNode 11 72 14 [1,8,11,0,2,4,0,5,7,3] [13] [] t209293 = true := by
  decide +kernel
def t209292 : CertTree := (.advance 0 3 t221042)
theorem t209292_ok : checkTreeNode 11 72 14 [1,8,5,0,2,4,11,12,7,3] [] [] t209292 = true := by
  dsimp only [t209292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221042_ok]
  decide +kernel
def t186825 : CertTree := (.branch false t209300 [(3,t209301),(6,t209302)])
theorem t186825_ok : checkTreeNode 11 72 13 [1,10,9,0,2,4,0,7,5,3] [] [] t186825 = true := by
  dsimp only [t186825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209300_ok,t209301_ok,t209302_ok]
  decide +kernel
def t186824 : CertTree := (.branch false t209297 [(3,t209298),(6,t209299)])
theorem t186824_ok : checkTreeNode 11 72 13 [1,9,11,0,2,4,0,7,5,3] [] [] t186824 = true := by
  dsimp only [t186824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209297_ok,t209298_ok,t209299_ok]
  decide +kernel
def t186823 : CertTree := (.conflictDup 1 3 7 9)
theorem t186823_ok : checkTreeNode 11 72 13 [1,10,7,0,2,4,9,12,5,3] [] [] t186823 = true := by
  decide +kernel
def t186822 : CertTree := (.conflictDup 0 3 3 6)
theorem t186822_ok : checkTreeNode 11 72 13 [1,10,7,12,2,4,9,0,5,3] [] [] t186822 = true := by
  decide +kernel
def t186821 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t186821_ok : checkTreeNode 11 72 13 [1,10,7,0,2,4,9,0,5,3] [12] [] t186821 = true := by
  decide +kernel
def t186820 : CertTree := (.advance 3 5 t209296)
theorem t186820_ok : checkTreeNode 11 72 13 [1,8,0,11,2,4,0,5,7,3] [] [] t186820 = true := by
  dsimp only [t186820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209296_ok]
  decide +kernel
def t186819 : CertTree := (.branch false t209293 [(3,t209294),(6,t209295)])
theorem t186819_ok : checkTreeNode 11 72 13 [1,8,11,0,2,4,0,5,7,3] [] [] t186819 = true := by
  dsimp only [t186819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209293_ok,t209294_ok,t209295_ok]
  decide +kernel
def t186818 : CertTree := (.conflictDup 3 6 8 10)
theorem t186818_ok : checkTreeNode 11 72 13 [1,7,10,9,2,4,0,5,12,3] [] [] t186818 = true := by
  decide +kernel
def t186817 : CertTree := (.conflictDup 1 3 6 8)
theorem t186817_ok : checkTreeNode 11 72 13 [1,7,10,9,2,4,12,5,0,3] [] [] t186817 = true := by
  decide +kernel
def t186816 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t186816_ok : checkTreeNode 11 72 13 [1,7,10,9,2,4,0,5,0,3] [12] [] t186816 = true := by
  decide +kernel
def t186815 : CertTree := (.conflictDup 4 7 7 9)
theorem t186815_ok : checkTreeNode 11 72 13 [1,8,5,0,2,4,12,11,7,3] [] [] t186815 = true := by
  decide +kernel
def t186814 : CertTree := (.conflictDup 3 6 7 9)
theorem t186814_ok : checkTreeNode 11 72 13 [1,8,5,12,2,4,0,11,7,3] [] [] t186814 = true := by
  decide +kernel
def t186813 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t186813_ok : checkTreeNode 11 72 13 [1,8,5,0,2,4,0,11,7,3] [12] [] t186813 = true := by
  decide +kernel
def t186812 : CertTree := (.advance 1 3 t209292)
theorem t186812_ok : checkTreeNode 11 72 13 [1,8,5,0,2,4,11,12,7,3] [] [] t186812 = true := by
  dsimp only [t186812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209292_ok]
  decide +kernel
def t186811 : CertTree := (.conflictDup 2 4 4 7)
theorem t186811_ok : checkTreeNode 11 72 13 [1,8,5,12,2,4,11,0,7,3] [] [] t186811 = true := by
  decide +kernel
def t186810 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t186810_ok : checkTreeNode 11 72 13 [1,8,5,0,2,4,11,0,7,3] [12] [] t186810 = true := by
  decide +kernel
def t155617 : CertTree := (.advance 7 9 t186825)
theorem t155617_ok : checkTreeNode 11 72 12 [1,10,9,0,2,4,0,7,5,3] [] [] t155617 = true := by
  dsimp only [t155617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186825_ok]
  decide +kernel
def t155616 : CertTree := (.conflictDup 5 7 7 10)
theorem t155616_ok : checkTreeNode 11 72 12 [1,9,0,0,2,4,11,7,5,3] [] [] t155616 = true := by
  decide +kernel
def t155615 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t155615_ok : checkTreeNode 11 72 12 [1,9,0,11,2,4,0,7,5,3] [] [] t155615 = true := by
  decide +kernel
def t155614 : CertTree := (.advance 7 9 t186824)
theorem t155614_ok : checkTreeNode 11 72 12 [1,9,11,0,2,4,0,7,5,3] [] [] t155614 = true := by
  dsimp only [t155614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186824_ok]
  decide +kernel
def t155613 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t155613_ok : checkTreeNode 11 72 12 [1,9,0,0,2,4,0,7,5,3] [11] [] t155613 = true := by
  decide +kernel
def t155612 : CertTree := (.conflictDup 5 7 7 9)
theorem t155612_ok : checkTreeNode 11 72 12 [1,0,0,7,2,4,11,10,5,3] [] [] t155612 = true := by
  decide +kernel
def t155611 : CertTree := (.conflictDup 2 4 7 10)
theorem t155611_ok : checkTreeNode 11 72 12 [1,0,11,7,2,4,0,10,5,3] [] [] t155611 = true := by
  decide +kernel
def t155610 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t155610_ok : checkTreeNode 11 72 12 [1,11,0,7,2,4,0,10,5,3] [] [] t155610 = true := by
  decide +kernel
def t155609 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t155609_ok : checkTreeNode 11 72 12 [1,0,0,7,2,4,0,10,5,3] [11] [] t155609 = true := by
  decide +kernel
def t155608 : CertTree := (.conflictDup 2 5 7 10)
theorem t155608_ok : checkTreeNode 11 72 12 [1,0,10,7,2,4,0,11,5,3] [] [] t155608 = true := by
  decide +kernel
def t155607 : CertTree := (.conflictDup 2 4 4 7)
theorem t155607_ok : checkTreeNode 11 72 12 [1,0,10,7,2,4,11,0,5,3] [] [] t155607 = true := by
  decide +kernel
def t155606 : CertTree := (.dual 10000 [(909,p 0x1544739839ca),(6364,p 0x2239ce)] [])
theorem t155606_ok : checkTreeNode 11 72 12 [1,11,10,7,2,4,0,0,5,3] [] [] t155606 = true := by
  decide +kernel
def t155605 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t155605_ok : checkTreeNode 11 72 12 [1,0,10,7,2,4,0,0,5,3] [11] [] t155605 = true := by
  decide +kernel
def t155604 : CertTree := (.conflictDup 2 5 7 10)
theorem t155604_ok : checkTreeNode 11 72 12 [1,0,7,10,2,4,9,11,5,3] [] [] t155604 = true := by
  decide +kernel
def t155603 : CertTree := (.conflictDup 0 2 3 5)
theorem t155603_ok : checkTreeNode 11 72 12 [1,11,7,10,2,4,9,0,5,3] [] [] t155603 = true := by
  decide +kernel
def t155602 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t155602_ok : checkTreeNode 11 72 12 [1,0,7,10,2,4,9,0,5,3] [11] [] t155602 = true := by
  decide +kernel
def t155601 : CertTree := (.branch false t186821 [(3,t186822),(7,t186823)])
theorem t155601_ok : checkTreeNode 11 72 12 [1,10,7,0,2,4,9,0,5,3] [] [] t155601 = true := by
  dsimp only [t155601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186821_ok,t186822_ok,t186823_ok]
  decide +kernel
def t155600 : CertTree := (.conflictDup 1 3 7 9)
theorem t155600_ok : checkTreeNode 11 72 12 [1,9,7,0,2,4,0,11,5,3] [] [] t155600 = true := by
  decide +kernel
def t155599 : CertTree := (.conflictDup 0 3 4 7)
theorem t155599_ok : checkTreeNode 11 72 12 [1,9,7,0,2,4,11,0,5,3] [] [] t155599 = true := by
  decide +kernel
def t155598 : CertTree := (.conflictDup 0 3 3 6)
theorem t155598_ok : checkTreeNode 11 72 12 [1,9,7,11,2,4,0,0,5,3] [] [] t155598 = true := by
  decide +kernel
def t155597 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t155597_ok : checkTreeNode 11 72 12 [1,9,7,0,2,4,0,0,5,3] [11] [] t155597 = true := by
  decide +kernel
def t155596 : CertTree := (.conflictDup 5 7 7 10)
theorem t155596_ok : checkTreeNode 11 72 12 [1,8,0,0,2,4,11,5,7,3] [] [] t155596 = true := by
  decide +kernel
def t155595 : CertTree := (.advance 7 9 t186820)
theorem t155595_ok : checkTreeNode 11 72 12 [1,8,0,11,2,4,0,5,7,3] [] [] t155595 = true := by
  dsimp only [t155595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186820_ok]
  decide +kernel
def t155594 : CertTree := (.advance 7 9 t186819)
theorem t155594_ok : checkTreeNode 11 72 12 [1,8,11,0,2,4,0,5,7,3] [] [] t155594 = true := by
  dsimp only [t155594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186819_ok]
  decide +kernel
def t155593 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t155593_ok : checkTreeNode 11 72 12 [1,8,0,0,2,4,0,5,7,3] [11] [] t155593 = true := by
  decide +kernel
def t155592 : CertTree := (.branch false t186816 [(6,t186817),(8,t186818)])
theorem t155592_ok : checkTreeNode 11 72 12 [1,7,10,9,2,4,0,5,0,3] [] [] t155592 = true := by
  dsimp only [t155592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186816_ok,t186817_ok,t186818_ok]
  decide +kernel
def t155591 : CertTree := (.conflictDup 5 7 7 9)
theorem t155591_ok : checkTreeNode 11 72 12 [1,7,9,0,2,4,11,5,10,3] [] [] t155591 = true := by
  decide +kernel
def t155590 : CertTree := (.conflictDup 3 5 8 10)
theorem t155590_ok : checkTreeNode 11 72 12 [1,7,9,11,2,4,0,5,10,3] [] [] t155590 = true := by
  decide +kernel
def t155589 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t155589_ok : checkTreeNode 11 72 12 [1,7,9,0,2,4,0,5,10,3] [11] [] t155589 = true := by
  decide +kernel
def t155588 : CertTree := (.conflictDup 2 4 7 9)
theorem t155588_ok : checkTreeNode 11 72 12 [1,0,5,11,2,4,8,9,7,3] [] [] t155588 = true := by
  decide +kernel
def t155587 : CertTree := (.conflictDup 1 3 7 9)
theorem t155587_ok : checkTreeNode 11 72 12 [1,11,5,0,2,4,8,9,7,3] [] [] t155587 = true := by
  decide +kernel
def t155586 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t155586_ok : checkTreeNode 11 72 12 [1,0,5,0,2,4,8,9,7,3] [11] [] t155586 = true := by
  decide +kernel
def t155585 : CertTree := (.branch false t186813 [(3,t186814),(6,t186815)])
theorem t155585_ok : checkTreeNode 11 72 12 [1,8,5,0,2,4,0,11,7,3] [] [] t155585 = true := by
  dsimp only [t155585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186813_ok,t186814_ok,t186815_ok]
  decide +kernel
def t155584 : CertTree := (.branch false t186810 [(3,t186811),(7,t186812)])
theorem t155584_ok : checkTreeNode 11 72 12 [1,8,5,0,2,4,11,0,7,3] [] [] t155584 = true := by
  dsimp only [t155584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186810_ok,t186811_ok,t186812_ok]
  decide +kernel
def t155583 : CertTree := (.conflictDup 1 3 3 5)
theorem t155583_ok : checkTreeNode 11 72 12 [1,8,5,11,2,4,0,0,7,3] [] [] t155583 = true := by
  decide +kernel
def t155582 : CertTree := (.dual 10000 [(909,p 0x2a88e730739468c41862082902),(6364,p 0x2239ce)] [])
theorem t155582_ok : checkTreeNode 11 72 12 [1,8,5,0,2,4,0,0,7,3] [11] [] t155582 = true := by
  decide +kernel
def t155581 : CertTree := (.conflictDup 5 7 8 10)
theorem t155581_ok : checkTreeNode 11 72 12 [1,7,5,0,2,4,10,9,11,3] [] [] t155581 = true := by
  decide +kernel
def t155580 : CertTree := (.conflictDup 1 4 5 8)
theorem t155580_ok : checkTreeNode 11 72 12 [1,7,5,11,2,4,10,9,0,3] [] [] t155580 = true := by
  decide +kernel
def t155579 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t155579_ok : checkTreeNode 11 72 12 [1,7,5,0,2,4,10,9,0,3] [11] [] t155579 = true := by
  decide +kernel
def t118171 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(833,p 0x14840e1882)] [])
theorem t118171_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,10,7,5,3] [] [] t118171 = true := by
  decide +kernel
def t118170 : CertTree := (.conflictDup 3 5 7 9)
theorem t118170_ok : checkTreeNode 11 72 11 [1,0,9,10,2,4,0,7,5,3] [] [] t118170 = true := by
  decide +kernel
def t118169 : CertTree := (.advance 0 2 t155617)
theorem t118169_ok : checkTreeNode 11 72 11 [1,10,9,0,2,4,0,7,5,3] [] [] t118169 = true := by
  dsimp only [t118169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155617_ok]
  decide +kernel
def t118168 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t118168_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,0,7,5,3] [10] [] t118168 = true := by
  decide +kernel
def t118167 : CertTree := (.branch false t155613 [(2,t155614),(3,t155615),(6,t155616)])
theorem t118167_ok : checkTreeNode 11 72 11 [1,9,0,0,2,4,0,7,5,3] [] [] t118167 = true := by
  dsimp only [t118167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155613_ok,t155614_ok,t155615_ok,t155616_ok]
  decide +kernel
def t118166 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(833,p 0x14840e1882)] [])
theorem t118166_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,7,10,5,3] [] [] t118166 = true := by
  decide +kernel
def t118165 : CertTree := (.dual 16 [(1,p 0xa94838a418520a21041a3082),(3,p 0x21080a1082)] [])
theorem t118165_ok : checkTreeNode 11 72 11 [1,0,9,10,2,4,7,0,5,3] [] [] t118165 = true := by
  decide +kernel
def t118164 : CertTree := (.conflictDup 0 2 5 7)
theorem t118164_ok : checkTreeNode 11 72 11 [1,10,9,0,2,4,7,0,5,3] [] [] t118164 = true := by
  decide +kernel
def t118163 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t118163_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,7,0,5,3] [10] [] t118163 = true := by
  decide +kernel
def t118162 : CertTree := (.branch false t155609 [(1,t155610),(2,t155611),(6,t155612)])
theorem t118162_ok : checkTreeNode 11 72 11 [1,0,0,7,2,4,0,10,5,3] [] [] t118162 = true := by
  dsimp only [t118162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155609_ok,t155610_ok,t155611_ok,t155612_ok]
  decide +kernel
def t118161 : CertTree := (.dual 16 [(1,p 0x2a520e290614828841079a3082),(3,p 0x842038a1082)] [])
theorem t118161_ok : checkTreeNode 11 72 11 [1,0,0,7,2,4,10,0,5,3] [] [] t118161 = true := by
  decide +kernel
def t118160 : CertTree := (.branch false t155605 [(1,t155606),(6,t155607),(7,t155608)])
theorem t118160_ok : checkTreeNode 11 72 11 [1,0,10,7,2,4,0,0,5,3] [] [] t118160 = true := by
  dsimp only [t118160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155605_ok,t155606_ok,t155607_ok,t155608_ok]
  decide +kernel
def t118159 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t118159_ok : checkTreeNode 11 72 11 [1,10,0,7,2,4,0,0,5,3] [] [] t118159 = true := by
  decide +kernel
def t118158 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t118158_ok : checkTreeNode 11 72 11 [1,0,0,7,2,4,0,0,5,3] [10] [] t118158 = true := by
  decide +kernel
def t118157 : CertTree := (.conflictDup 5 7 7 9)
theorem t118157_ok : checkTreeNode 11 72 11 [1,0,7,0,2,4,10,9,5,3] [] [] t118157 = true := by
  decide +kernel
def t118156 : CertTree := (.conflictDup 2 4 7 10)
theorem t118156_ok : checkTreeNode 11 72 11 [1,0,7,10,2,4,0,9,5,3] [] [] t118156 = true := by
  decide +kernel
def t118155 : CertTree := (.conflictDup 1 3 7 10)
theorem t118155_ok : checkTreeNode 11 72 11 [1,10,7,0,2,4,0,9,5,3] [] [] t118155 = true := by
  decide +kernel
def t118154 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t118154_ok : checkTreeNode 11 72 11 [1,0,7,0,2,4,0,9,5,3] [10] [] t118154 = true := by
  decide +kernel
def t118153 : CertTree := (.conflictDup 4 7 7 9)
theorem t118153_ok : checkTreeNode 11 72 11 [1,0,7,0,2,4,9,10,5,3] [] [] t118153 = true := by
  decide +kernel
def t118152 : CertTree := (.branch false t155602 [(1,t155603),(7,t155604)])
theorem t118152_ok : checkTreeNode 11 72 11 [1,0,7,10,2,4,9,0,5,3] [] [] t118152 = true := by
  dsimp only [t118152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155602_ok,t155603_ok,t155604_ok]
  decide +kernel
def t118151 : CertTree := (.advance 0 2 t155601)
theorem t118151_ok : checkTreeNode 11 72 11 [1,10,7,0,2,4,9,0,5,3] [] [] t118151 = true := by
  dsimp only [t118151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155601_ok]
  decide +kernel
def t118150 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t118150_ok : checkTreeNode 11 72 11 [1,0,7,0,2,4,9,0,5,3] [10] [] t118150 = true := by
  decide +kernel
def t118149 : CertTree := (.conflictDup 2 5 7 10)
theorem t118149_ok : checkTreeNode 11 72 11 [1,0,7,9,2,4,0,10,5,3] [] [] t118149 = true := by
  decide +kernel
def t118148 : CertTree := (.conflictDup 2 4 4 7)
theorem t118148_ok : checkTreeNode 11 72 11 [1,0,7,9,2,4,10,0,5,3] [] [] t118148 = true := by
  decide +kernel
def t118147 : CertTree := (.conflictDup 0 2 3 5)
theorem t118147_ok : checkTreeNode 11 72 11 [1,10,7,9,2,4,0,0,5,3] [] [] t118147 = true := by
  decide +kernel
def t118146 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t118146_ok : checkTreeNode 11 72 11 [1,0,7,9,2,4,0,0,5,3] [10] [] t118146 = true := by
  decide +kernel
def t118145 : CertTree := (.branch false t155597 [(3,t155598),(6,t155599),(7,t155600)])
theorem t118145_ok : checkTreeNode 11 72 11 [1,9,7,0,2,4,0,0,5,3] [] [] t118145 = true := by
  dsimp only [t118145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155597_ok,t155598_ok,t155599_ok,t155600_ok]
  decide +kernel
def t118144 : CertTree := (.branch false t155593 [(2,t155594),(3,t155595),(6,t155596)])
theorem t118144_ok : checkTreeNode 11 72 11 [1,8,0,0,2,4,0,5,7,3] [] [] t118144 = true := by
  dsimp only [t118144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155593_ok,t155594_ok,t155595_ok,t155596_ok]
  decide +kernel
def t118143 : CertTree := (.conflictDup 1 3 7 9)
theorem t118143_ok : checkTreeNode 11 72 11 [1,8,7,0,2,4,0,5,10,3] [] [] t118143 = true := by
  decide +kernel
def t118142 : CertTree := (.conflictDup 1 3 6 8)
theorem t118142_ok : checkTreeNode 11 72 11 [1,8,7,0,2,4,10,5,0,3] [] [] t118142 = true := by
  decide +kernel
def t118141 : CertTree := (.conflictDup 0 3 3 6)
theorem t118141_ok : checkTreeNode 11 72 11 [1,8,7,10,2,4,0,5,0,3] [] [] t118141 = true := by
  decide +kernel
def t118140 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t118140_ok : checkTreeNode 11 72 11 [1,8,7,0,2,4,0,5,0,3] [10] [] t118140 = true := by
  decide +kernel
def t118139 : CertTree := (.conflictDup 5 7 7 9)
theorem t118139_ok : checkTreeNode 11 72 11 [1,7,0,0,2,4,10,5,9,3] [] [] t118139 = true := by
  decide +kernel
def t118138 : CertTree := (.conflictDup 3 5 8 10)
theorem t118138_ok : checkTreeNode 11 72 11 [1,7,0,10,2,4,0,5,9,3] [] [] t118138 = true := by
  decide +kernel
def t118137 : CertTree := (.conflictDup 1 3 7 10)
theorem t118137_ok : checkTreeNode 11 72 11 [1,7,10,0,2,4,0,5,9,3] [] [] t118137 = true := by
  decide +kernel
def t118136 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t118136_ok : checkTreeNode 11 72 11 [1,7,0,0,2,4,0,5,9,3] [10] [] t118136 = true := by
  decide +kernel
def t118135 : CertTree := (.conflictDup 3 6 7 9)
theorem t118135_ok : checkTreeNode 11 72 11 [1,7,0,9,2,4,0,5,10,3] [] [] t118135 = true := by
  decide +kernel
def t118134 : CertTree := (.conflictDup 3 6 6 8)
theorem t118134_ok : checkTreeNode 11 72 11 [1,7,0,9,2,4,10,5,0,3] [] [] t118134 = true := by
  decide +kernel
def t118133 : CertTree := (.advance 3 5 t155592)
theorem t118133_ok : checkTreeNode 11 72 11 [1,7,10,9,2,4,0,5,0,3] [] [] t118133 = true := by
  dsimp only [t118133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155592_ok]
  decide +kernel
def t118132 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t118132_ok : checkTreeNode 11 72 11 [1,7,0,9,2,4,0,5,0,3] [10] [] t118132 = true := by
  decide +kernel
def t118131 : CertTree := (.branch false t155589 [(3,t155590),(6,t155591)])
theorem t118131_ok : checkTreeNode 11 72 11 [1,7,9,0,2,4,0,5,10,3] [] [] t118131 = true := by
  dsimp only [t118131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155589_ok,t155590_ok,t155591_ok]
  decide +kernel
def t118130 : CertTree := (.conflictDup 1 3 4 7)
theorem t118130_ok : checkTreeNode 11 72 11 [1,7,9,0,2,4,10,5,0,3] [] [] t118130 = true := by
  decide +kernel
def t118129 : CertTree := (.conflictDup 1 3 3 6)
theorem t118129_ok : checkTreeNode 11 72 11 [1,7,9,10,2,4,0,5,0,3] [] [] t118129 = true := by
  decide +kernel
def t118128 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t118128_ok : checkTreeNode 11 72 11 [1,7,9,0,2,4,0,5,0,3] [10] [] t118128 = true := by
  decide +kernel
def t118127 : CertTree := (.branch false t155586 [(1,t155587),(3,t155588)])
theorem t118127_ok : checkTreeNode 11 72 11 [1,0,5,0,2,4,8,9,7,3] [] [] t118127 = true := by
  dsimp only [t118127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155586_ok,t155587_ok,t155588_ok]
  decide +kernel
def t118126 : CertTree := (.branch false t155582 [(3,t155583),(6,t155584),(7,t155585)])
theorem t118126_ok : checkTreeNode 11 72 11 [1,8,5,0,2,4,0,0,7,3] [] [] t118126 = true := by
  dsimp only [t118126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155582_ok,t155583_ok,t155584_ok,t155585_ok]
  decide +kernel
def t118125 : CertTree := (.conflictDup 1 3 8 10)
theorem t118125_ok : checkTreeNode 11 72 11 [1,8,5,0,2,4,0,7,10,3] [] [] t118125 = true := by
  decide +kernel
def t118124 : CertTree := (.conflictDup 0 3 5 7)
theorem t118124_ok : checkTreeNode 11 72 11 [1,8,5,0,2,4,10,7,0,3] [] [] t118124 = true := by
  decide +kernel
def t118123 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t118123_ok : checkTreeNode 11 72 11 [1,8,5,10,2,4,0,7,0,3] [] [] t118123 = true := by
  decide +kernel
def t118122 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t118122_ok : checkTreeNode 11 72 11 [1,8,5,0,2,4,0,7,0,3] [10] [] t118122 = true := by
  decide +kernel
def t118121 : CertTree := (.conflictDup 0 3 8 10)
theorem t118121_ok : checkTreeNode 11 72 11 [1,7,5,0,2,4,0,9,10,3] [] [] t118121 = true := by
  decide +kernel
def t118120 : CertTree := (.branch false t155579 [(3,t155580),(8,t155581)])
theorem t118120_ok : checkTreeNode 11 72 11 [1,7,5,0,2,4,10,9,0,3] [] [] t118120 = true := by
  dsimp only [t118120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155579_ok,t155580_ok,t155581_ok]
  decide +kernel
def t118119 : CertTree := (.conflictDup 1 3 3 5)
theorem t118119_ok : checkTreeNode 11 72 11 [1,7,5,10,2,4,0,9,0,3] [] [] t118119 = true := by
  decide +kernel
def t118118 : CertTree := (.dual 9 [(1,p 0x54a4a0990730739468a41852082902),(3,p 0x94a439ce)] [])
theorem t118118_ok : checkTreeNode 11 72 11 [1,7,5,0,2,4,0,9,0,3] [10] [] t118118 = true := by
  decide +kernel
def t80240 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t80240_ok : checkTreeNode 11 72 10 [1,0,3,4,0,2,8,9,6,5] [] [] t80240 = true := by
  decide +kernel
def t80239 : CertTree := (.conflictDup 4 6 8 10)
theorem t80239_ok : checkTreeNode 11 72 10 [1,0,3,4,9,2,8,0,6,5] [] [] t80239 = true := by
  decide +kernel
def t80238 : CertTree := (.conflictDup 0 2 5 7)
theorem t80238_ok : checkTreeNode 11 72 10 [1,9,3,4,0,2,8,0,6,5] [] [] t80238 = true := by
  decide +kernel
def t80237 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80237_ok : checkTreeNode 11 72 10 [1,0,3,4,0,2,8,0,6,5] [9] [] t80237 = true := by
  decide +kernel
def t79639 : CertTree := (.conflictDup 4 7 7 10)
theorem t79639_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,9,7,5,3] [] [] t79639 = true := by
  decide +kernel
def t79638 : CertTree := (.conflictDup 3 6 7 10)
theorem t79638_ok : checkTreeNode 11 72 10 [1,0,0,9,2,4,0,7,5,3] [] [] t79638 = true := by
  decide +kernel
def t79637 : CertTree := (.branch false t118168 [(1,t118169),(3,t118170),(6,t118171)])
theorem t79637_ok : checkTreeNode 11 72 10 [1,0,9,0,2,4,0,7,5,3] [] [] t79637 = true := by
  dsimp only [t79637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118168_ok,t118169_ok,t118170_ok,t118171_ok]
  decide +kernel
def t79636 : CertTree := (.advance 0 2 t118167)
theorem t79636_ok : checkTreeNode 11 72 10 [1,9,0,0,2,4,0,7,5,3] [] [] t79636 = true := by
  dsimp only [t79636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118167_ok]
  decide +kernel
def t79635 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t79635_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,0,7,5,3] [9] [] t79635 = true := by
  decide +kernel
def t79634 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t79634_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,7,9,5,3] [] [] t79634 = true := by
  decide +kernel
def t79633 : CertTree := (.conflictDup 3 5 5 7)
theorem t79633_ok : checkTreeNode 11 72 10 [1,0,0,9,2,4,7,0,5,3] [] [] t79633 = true := by
  decide +kernel
def t79632 : CertTree := (.branch false t118163 [(1,t118164),(3,t118165),(7,t118166)])
theorem t79632_ok : checkTreeNode 11 72 10 [1,0,9,0,2,4,7,0,5,3] [] [] t79632 = true := by
  dsimp only [t79632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118163_ok,t118164_ok,t118165_ok,t118166_ok]
  decide +kernel
def t79631 : CertTree := (.dual 2 [(1,p 0x21081618c6),(1,p 0x842018c6)] [])
theorem t79631_ok : checkTreeNode 11 72 10 [1,9,0,0,2,4,7,0,5,3] [] [] t79631 = true := by
  decide +kernel
def t79630 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t79630_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,7,0,5,3] [9] [] t79630 = true := by
  decide +kernel
def t79629 : CertTree := (.branch false t118158 [(1,t118159),(2,t118160),(6,t118161),(7,t118162)])
theorem t79629_ok : checkTreeNode 11 72 10 [1,0,0,7,2,4,0,0,5,3] [] [] t79629 = true := by
  dsimp only [t79629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118158_ok,t118159_ok,t118160_ok,t118161_ok,t118162_ok]
  decide +kernel
def t79628 : CertTree := (.branch false t118154 [(1,t118155),(3,t118156),(6,t118157)])
theorem t79628_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,0,9,5,3] [] [] t79628 = true := by
  dsimp only [t79628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118154_ok,t118155_ok,t118156_ok,t118157_ok]
  decide +kernel
def t79627 : CertTree := (.branch false t118150 [(1,t118151),(3,t118152),(7,t118153)])
theorem t79627_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,9,0,5,3] [] [] t79627 = true := by
  dsimp only [t79627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118150_ok,t118151_ok,t118152_ok,t118153_ok]
  decide +kernel
def t79626 : CertTree := (.branch false t118146 [(1,t118147),(6,t118148),(7,t118149)])
theorem t79626_ok : checkTreeNode 11 72 10 [1,0,7,9,2,4,0,0,5,3] [] [] t79626 = true := by
  dsimp only [t79626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118146_ok,t118147_ok,t118148_ok,t118149_ok]
  decide +kernel
def t79625 : CertTree := (.advance 0 2 t118145)
theorem t79625_ok : checkTreeNode 11 72 10 [1,9,7,0,2,4,0,0,5,3] [] [] t79625 = true := by
  dsimp only [t79625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118145_ok]
  decide +kernel
def t79624 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t79624_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,0,0,5,3] [9] [] t79624 = true := by
  decide +kernel
def t79623 : CertTree := (.conflictDup 4 7 7 10)
theorem t79623_ok : checkTreeNode 11 72 10 [1,0,8,0,2,4,9,5,7,3] [] [] t79623 = true := by
  decide +kernel
def t79622 : CertTree := (.conflictDup 3 6 7 10)
theorem t79622_ok : checkTreeNode 11 72 10 [1,0,8,9,2,4,0,5,7,3] [] [] t79622 = true := by
  decide +kernel
def t79621 : CertTree := (.conflictDup 0 2 8 10)
theorem t79621_ok : checkTreeNode 11 72 10 [1,9,8,0,2,4,0,5,7,3] [] [] t79621 = true := by
  decide +kernel
def t79620 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t79620_ok : checkTreeNode 11 72 10 [1,0,8,0,2,4,0,5,7,3] [9] [] t79620 = true := by
  decide +kernel
def t79619 : CertTree := (.advance 8 10 t118144)
theorem t79619_ok : checkTreeNode 11 72 10 [1,8,0,0,2,4,0,5,7,3] [] [] t79619 = true := by
  dsimp only [t79619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118144_ok]
  decide +kernel
def t79618 : CertTree := (.conflictDup 5 7 7 9)
theorem t79618_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,9,5,8,3] [] [] t79618 = true := by
  decide +kernel
def t79617 : CertTree := (.conflictDup 3 5 8 10)
theorem t79617_ok : checkTreeNode 11 72 10 [1,0,7,9,2,4,0,5,8,3] [] [] t79617 = true := by
  decide +kernel
def t79616 : CertTree := (.conflictDup 1 3 7 10)
theorem t79616_ok : checkTreeNode 11 72 10 [1,9,7,0,2,4,0,5,8,3] [] [] t79616 = true := by
  decide +kernel
def t79615 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t79615_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,0,5,8,3] [9] [] t79615 = true := by
  decide +kernel
def t79614 : CertTree := (.branch false t118140 [(3,t118141),(6,t118142),(8,t118143)])
theorem t79614_ok : checkTreeNode 11 72 10 [1,8,7,0,2,4,0,5,0,3] [] [] t79614 = true := by
  dsimp only [t79614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118140_ok,t118141_ok,t118142_ok,t118143_ok]
  decide +kernel
def t79613 : CertTree := (.branch false t118136 [(2,t118137),(3,t118138),(6,t118139)])
theorem t79613_ok : checkTreeNode 11 72 10 [1,7,0,0,2,4,0,5,9,3] [] [] t79613 = true := by
  dsimp only [t79613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118136_ok,t118137_ok,t118138_ok,t118139_ok]
  decide +kernel
def t79612 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t79612_ok : checkTreeNode 11 72 10 [1,7,0,0,2,4,9,5,0,3] [] [] t79612 = true := by
  decide +kernel
def t79611 : CertTree := (.branch false t118132 [(2,t118133),(6,t118134),(8,t118135)])
theorem t79611_ok : checkTreeNode 11 72 10 [1,7,0,9,2,4,0,5,0,3] [] [] t79611 = true := by
  dsimp only [t79611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118132_ok,t118133_ok,t118134_ok,t118135_ok]
  decide +kernel
def t79610 : CertTree := (.branch false t118128 [(3,t118129),(6,t118130),(8,t118131)])
theorem t79610_ok : checkTreeNode 11 72 10 [1,7,9,0,2,4,0,5,0,3] [] [] t79610 = true := by
  dsimp only [t79610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118128_ok,t118129_ok,t118130_ok,t118131_ok]
  decide +kernel
def t79609 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t79609_ok : checkTreeNode 11 72 10 [1,7,0,0,2,4,0,5,0,3] [9] [] t79609 = true := by
  decide +kernel
def t79608 : CertTree := (.conflictDup 4 7 7 9)
theorem t79608_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,9,8,7,3] [] [] t79608 = true := by
  decide +kernel
def t79607 : CertTree := (.conflictDup 3 6 7 9)
theorem t79607_ok : checkTreeNode 11 72 10 [1,0,5,9,2,4,0,8,7,3] [] [] t79607 = true := by
  decide +kernel
def t79606 : CertTree := (.conflictDup 0 2 8 10)
theorem t79606_ok : checkTreeNode 11 72 10 [1,9,5,0,2,4,0,8,7,3] [] [] t79606 = true := by
  decide +kernel
def t79605 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t79605_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,0,8,7,3] [9] [] t79605 = true := by
  decide +kernel
def t79604 : CertTree := (.advance 8 10 t118127)
theorem t79604_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,8,9,7,3] [] [] t79604 = true := by
  dsimp only [t79604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118127_ok]
  decide +kernel
def t79603 : CertTree := (.conflictDup 2 4 4 7)
theorem t79603_ok : checkTreeNode 11 72 10 [1,0,5,9,2,4,8,0,7,3] [] [] t79603 = true := by
  decide +kernel
def t79602 : CertTree := (.conflictDup 0 2 8 10)
theorem t79602_ok : checkTreeNode 11 72 10 [1,9,5,0,2,4,8,0,7,3] [] [] t79602 = true := by
  decide +kernel
def t79601 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t79601_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,8,0,7,3] [9] [] t79601 = true := by
  decide +kernel
def t79600 : CertTree := (.advance 8 10 t118126)
theorem t79600_ok : checkTreeNode 11 72 10 [1,8,5,0,2,4,0,0,7,3] [] [] t79600 = true := by
  dsimp only [t79600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118126_ok]
  decide +kernel
def t79599 : CertTree := (.conflictDup 4 7 7 9)
theorem t79599_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,9,7,8,3] [] [] t79599 = true := by
  decide +kernel
def t79598 : CertTree := (.conflictDup 3 5 8 10)
theorem t79598_ok : checkTreeNode 11 72 10 [1,0,5,9,2,4,0,7,8,3] [] [] t79598 = true := by
  decide +kernel
def t79597 : CertTree := (.conflictDup 0 3 7 9)
theorem t79597_ok : checkTreeNode 11 72 10 [1,9,5,0,2,4,0,7,8,3] [] [] t79597 = true := by
  decide +kernel
def t79596 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t79596_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,0,7,8,3] [9] [] t79596 = true := by
  decide +kernel
def t79595 : CertTree := (.conflictDup 5 7 8 10)
theorem t79595_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,8,7,9,3] [] [] t79595 = true := by
  decide +kernel
def t79594 : CertTree := (.conflictDup 3 6 6 8)
theorem t79594_ok : checkTreeNode 11 72 10 [1,0,5,9,2,4,8,7,0,3] [] [] t79594 = true := by
  decide +kernel
def t79593 : CertTree := (.conflictDup 0 3 6 8)
theorem t79593_ok : checkTreeNode 11 72 10 [1,9,5,0,2,4,8,7,0,3] [] [] t79593 = true := by
  decide +kernel
def t79592 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t79592_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,8,7,0,3] [9] [] t79592 = true := by
  decide +kernel
def t79591 : CertTree := (.branch false t118122 [(3,t118123),(6,t118124),(8,t118125)])
theorem t79591_ok : checkTreeNode 11 72 10 [1,8,5,0,2,4,0,7,0,3] [] [] t79591 = true := by
  dsimp only [t79591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118122_ok,t118123_ok,t118124_ok,t118125_ok]
  decide +kernel
def t79590 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(833,p 0xe1882)] [])
theorem t79590_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,7,8,9,3] [] [] t79590 = true := by
  decide +kernel
def t79589 : CertTree := (.conflictDup 3 6 6 8)
theorem t79589_ok : checkTreeNode 11 72 10 [1,0,5,9,2,4,7,8,0,3] [] [] t79589 = true := by
  decide +kernel
def t79588 : CertTree := (.conflictDup 0 3 6 8)
theorem t79588_ok : checkTreeNode 11 72 10 [1,9,5,0,2,4,7,8,0,3] [] [] t79588 = true := by
  decide +kernel
def t79587 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t79587_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,7,8,0,3] [9] [] t79587 = true := by
  decide +kernel
def t79586 : CertTree := (.conflictDup 1 3 8 10)
theorem t79586_ok : checkTreeNode 11 72 10 [1,7,5,0,2,4,0,0,9,3] [] [] t79586 = true := by
  decide +kernel
def t79585 : CertTree := (.branch false t118118 [(3,t118119),(6,t118120),(8,t118121)])
theorem t79585_ok : checkTreeNode 11 72 10 [1,7,5,0,2,4,0,9,0,3] [] [] t79585 = true := by
  dsimp only [t79585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118118_ok,t118119_ok,t118120_ok,t118121_ok]
  decide +kernel
def t79584 : CertTree := (.conflictDup 0 3 5 7)
theorem t79584_ok : checkTreeNode 11 72 10 [1,7,5,0,2,4,9,0,0,3] [] [] t79584 = true := by
  decide +kernel
def t79583 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t79583_ok : checkTreeNode 11 72 10 [1,7,5,9,2,4,0,0,0,3] [] [] t79583 = true := by
  decide +kernel
def t79582 : CertTree := (.dual 9998 [(714,p 0xaaaa94730a39478e41862083102),(715,p 0x2a4a10)] [])
theorem t79582_ok : checkTreeNode 11 72 10 [1,7,5,0,2,4,0,0,0,3] [9] [] t79582 = true := by
  decide +kernel
def t46572 : CertTree := (.dual 10002 [(1111,p 0x1524e61a314818a3122082),(556,p 0x1120e61a314818a3122082)] [])
theorem t46572_ok : checkTreeNode 11 72 9 [1,0,3,4,0,2,0,8,6,5] [] [] t46572 = true := by
  decide +kernel
def t46571 : CertTree := (.branch false t80237 [(1,t80238),(4,t80239),(7,t80240)])
theorem t46571_ok : checkTreeNode 11 72 9 [1,0,3,4,0,2,8,0,6,5] [] [] t46571 = true := by
  dsimp only [t46571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80237_ok,t80238_ok,t80239_ok,t80240_ok]
  decide +kernel
def t46570 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t46570_ok : checkTreeNode 11 72 9 [1,0,3,4,8,2,0,0,6,5] [] [] t46570 = true := by
  decide +kernel
def t46569 : CertTree := (.conflictDup 1 3 8 10)
theorem t46569_ok : checkTreeNode 11 72 9 [1,8,3,4,0,2,0,0,6,5] [] [] t46569 = true := by
  decide +kernel
def t46568 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t46568_ok : checkTreeNode 11 72 9 [1,0,3,4,0,2,0,0,6,5] [8] [] t46568 = true := by
  decide +kernel
def t46130 : CertTree := (.branch false t79635 [(1,t79636),(2,t79637),(3,t79638),(6,t79639)])
theorem t46130_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,0,7,5,3] [] [] t46130 = true := by
  dsimp only [t46130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79635_ok,t79636_ok,t79637_ok,t79638_ok,t79639_ok]
  decide +kernel
def t46129 : CertTree := (.branch false t79630 [(1,t79631),(2,t79632),(3,t79633),(7,t79634)])
theorem t46129_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,7,0,5,3] [] [] t46129 = true := by
  dsimp only [t46129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79630_ok,t79631_ok,t79632_ok,t79633_ok,t79634_ok]
  decide +kernel
def t46128 : CertTree := (.advance 3 5 t79629)
theorem t46128_ok : checkTreeNode 11 72 9 [1,0,0,7,2,4,0,0,5,3] [] [] t46128 = true := by
  dsimp only [t46128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79629_ok]
  decide +kernel
def t46127 : CertTree := (.branch false t79624 [(1,t79625),(3,t79626),(6,t79627),(7,t79628)])
theorem t46127_ok : checkTreeNode 11 72 9 [1,0,7,0,2,4,0,0,5,3] [] [] t46127 = true := by
  dsimp only [t46127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79624_ok,t79625_ok,t79626_ok,t79627_ok,t79628_ok]
  decide +kernel
def t46126 : CertTree := (.conflictDup 5 7 7 9)
theorem t46126_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,8,5,7,3] [] [] t46126 = true := by
  decide +kernel
def t46125 : CertTree := (.conflictDup 3 5 8 10)
theorem t46125_ok : checkTreeNode 11 72 9 [1,0,0,8,2,4,0,5,7,3] [] [] t46125 = true := by
  decide +kernel
def t46124 : CertTree := (.branch false t79620 [(1,t79621),(3,t79622),(6,t79623)])
theorem t46124_ok : checkTreeNode 11 72 9 [1,0,8,0,2,4,0,5,7,3] [] [] t46124 = true := by
  dsimp only [t46124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79620_ok,t79621_ok,t79622_ok,t79623_ok]
  decide +kernel
def t46123 : CertTree := (.advance 0 2 t79619)
theorem t46123_ok : checkTreeNode 11 72 9 [1,8,0,0,2,4,0,5,7,3] [] [] t46123 = true := by
  dsimp only [t46123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79619_ok]
  decide +kernel
def t46122 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t46122_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,0,5,7,3] [8] [] t46122 = true := by
  decide +kernel
def t46121 : CertTree := (.conflictDup 3 6 7 9)
theorem t46121_ok : checkTreeNode 11 72 9 [1,0,0,7,2,4,0,5,8,3] [] [] t46121 = true := by
  decide +kernel
def t46120 : CertTree := (.conflictDup 3 6 6 8)
theorem t46120_ok : checkTreeNode 11 72 9 [1,0,0,7,2,4,8,5,0,3] [] [] t46120 = true := by
  decide +kernel
def t46119 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t46119_ok : checkTreeNode 11 72 9 [1,0,8,7,2,4,0,5,0,3] [] [] t46119 = true := by
  decide +kernel
def t46118 : CertTree := (.conflictDup 0 2 3 5)
theorem t46118_ok : checkTreeNode 11 72 9 [1,8,0,7,2,4,0,5,0,3] [] [] t46118 = true := by
  decide +kernel
def t46117 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t46117_ok : checkTreeNode 11 72 9 [1,0,0,7,2,4,0,5,0,3] [8] [] t46117 = true := by
  decide +kernel
def t46116 : CertTree := (.branch false t79615 [(1,t79616),(3,t79617),(6,t79618)])
theorem t46116_ok : checkTreeNode 11 72 9 [1,0,7,0,2,4,0,5,8,3] [] [] t46116 = true := by
  dsimp only [t46116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79615_ok,t79616_ok,t79617_ok,t79618_ok]
  decide +kernel
def t46115 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46115_ok : checkTreeNode 11 72 9 [1,0,7,0,2,4,8,5,0,3] [] [] t46115 = true := by
  decide +kernel
def t46114 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t46114_ok : checkTreeNode 11 72 9 [1,0,7,8,2,4,0,5,0,3] [] [] t46114 = true := by
  decide +kernel
def t46113 : CertTree := (.advance 0 2 t79614)
theorem t46113_ok : checkTreeNode 11 72 9 [1,8,7,0,2,4,0,5,0,3] [] [] t46113 = true := by
  dsimp only [t46113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79614_ok]
  decide +kernel
def t46112 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t46112_ok : checkTreeNode 11 72 9 [1,0,7,0,2,4,0,5,0,3] [8] [] t46112 = true := by
  decide +kernel
def t46111 : CertTree := (.branch false t79609 [(2,t79610),(3,t79611),(6,t79612),(8,t79613)])
theorem t46111_ok : checkTreeNode 11 72 9 [1,7,0,0,2,4,0,5,0,3] [] [] t46111 = true := by
  dsimp only [t46111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79609_ok,t79610_ok,t79611_ok,t79612_ok,t79613_ok]
  decide +kernel
def t46110 : CertTree := (.branch false t79605 [(1,t79606),(3,t79607),(6,t79608)])
theorem t46110_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,8,7,3] [] [] t46110 = true := by
  dsimp only [t46110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79605_ok,t79606_ok,t79607_ok,t79608_ok]
  decide +kernel
def t46109 : CertTree := (.branch false t79601 [(1,t79602),(3,t79603),(7,t79604)])
theorem t46109_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,8,0,7,3] [] [] t46109 = true := by
  dsimp only [t46109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79601_ok,t79602_ok,t79603_ok,t79604_ok]
  decide +kernel
def t46108 : CertTree := (.conflictDup 3 5 8 10)
theorem t46108_ok : checkTreeNode 11 72 9 [1,0,5,8,2,4,0,0,7,3] [] [] t46108 = true := by
  decide +kernel
def t46107 : CertTree := (.advance 0 2 t79600)
theorem t46107_ok : checkTreeNode 11 72 9 [1,8,5,0,2,4,0,0,7,3] [] [] t46107 = true := by
  dsimp only [t46107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79600_ok]
  decide +kernel
def t46106 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t46106_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,0,7,3] [8] [] t46106 = true := by
  decide +kernel
def t46105 : CertTree := (.branch false t79596 [(1,t79597),(3,t79598),(6,t79599)])
theorem t46105_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,7,8,3] [] [] t46105 = true := by
  dsimp only [t46105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79596_ok,t79597_ok,t79598_ok,t79599_ok]
  decide +kernel
def t46104 : CertTree := (.branch false t79592 [(1,t79593),(3,t79594),(8,t79595)])
theorem t46104_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,8,7,0,3] [] [] t46104 = true := by
  dsimp only [t46104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79592_ok,t79593_ok,t79594_ok,t79595_ok]
  decide +kernel
def t46103 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce50e1882),(833,p 0xa94940f1ce60e1882)] [])
theorem t46103_ok : checkTreeNode 11 72 9 [1,0,5,8,2,4,0,7,0,3] [] [] t46103 = true := by
  decide +kernel
def t46102 : CertTree := (.advance 0 2 t79591)
theorem t46102_ok : checkTreeNode 11 72 9 [1,8,5,0,2,4,0,7,0,3] [] [] t46102 = true := by
  dsimp only [t46102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79591_ok]
  decide +kernel
def t46101 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t46101_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,7,0,3] [8] [] t46101 = true := by
  decide +kernel
def t46100 : CertTree := (.conflictDup 5 7 8 10)
theorem t46100_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,7,0,8,3] [] [] t46100 = true := by
  decide +kernel
def t46099 : CertTree := (.branch false t79587 [(1,t79588),(3,t79589),(8,t79590)])
theorem t46099_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,7,8,0,3] [] [] t46099 = true := by
  dsimp only [t46099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79587_ok,t79588_ok,t79589_ok,t79590_ok]
  decide +kernel
def t46098 : CertTree := (.conflictDup 2 4 4 7)
theorem t46098_ok : checkTreeNode 11 72 9 [1,0,5,8,2,4,7,0,0,3] [] [] t46098 = true := by
  decide +kernel
def t46097 : CertTree := (.conflictDup 1 3 4 7)
theorem t46097_ok : checkTreeNode 11 72 9 [1,8,5,0,2,4,7,0,0,3] [] [] t46097 = true := by
  decide +kernel
def t46096 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t46096_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,7,0,0,3] [8] [] t46096 = true := by
  decide +kernel
def t46095 : CertTree := (.branch false t79582 [(3,t79583),(6,t79584),(7,t79585),(8,t79586)])
theorem t46095_ok : checkTreeNode 11 72 9 [1,7,5,0,2,4,0,0,0,3] [] [] t46095 = true := by
  dsimp only [t46095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79582_ok,t79583_ok,t79584_ok,t79585_ok,t79586_ok]
  decide +kernel
def t23142 : CertTree := (.branch false t46568 [(1,t46569),(4,t46570),(6,t46571),(7,t46572)])
theorem t23142_ok : checkTreeNode 11 72 8 [1,0,3,4,0,2,0,0,6,5] [] [] t23142 = true := by
  dsimp only [t23142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46568_ok,t46569_ok,t46570_ok,t46571_ok,t46572_ok]
  decide +kernel
def t22889 : CertTree := (.advance 8 10 t46130)
theorem t22889_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,7,5,3] [] [] t22889 = true := by
  dsimp only [t22889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46130_ok]
  decide +kernel
def t22888 : CertTree := (.advance 8 10 t46129)
theorem t22888_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,7,0,5,3] [] [] t22888 = true := by
  dsimp only [t22888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46129_ok]
  decide +kernel
def t22887 : CertTree := (.advance 8 10 t46128)
theorem t22887_ok : checkTreeNode 11 72 8 [1,0,0,7,2,4,0,0,5,3] [] [] t22887 = true := by
  dsimp only [t22887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46128_ok]
  decide +kernel
def t22886 : CertTree := (.advance 8 10 t46127)
theorem t22886_ok : checkTreeNode 11 72 8 [1,0,7,0,2,4,0,0,5,3] [] [] t22886 = true := by
  dsimp only [t22886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46127_ok]
  decide +kernel
def t22885 : CertTree := (.conflictDup 0 2 8 10)
theorem t22885_ok : checkTreeNode 11 72 8 [1,7,0,0,2,4,0,0,5,3] [] [] t22885 = true := by
  decide +kernel
def t22884 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t22884_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,0,5,3] [7] [] t22884 = true := by
  decide +kernel
def t22883 : CertTree := (.branch false t46122 [(1,t46123),(2,t46124),(3,t46125),(6,t46126)])
theorem t22883_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,5,7,3] [] [] t22883 = true := by
  dsimp only [t22883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46122_ok,t46123_ok,t46124_ok,t46125_ok,t46126_ok]
  decide +kernel
def t22882 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t22882_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,7,5,0,3] [] [] t22882 = true := by
  decide +kernel
def t22881 : CertTree := (.branch false t46117 [(1,t46118),(2,t46119),(6,t46120),(8,t46121)])
theorem t22881_ok : checkTreeNode 11 72 8 [1,0,0,7,2,4,0,5,0,3] [] [] t22881 = true := by
  dsimp only [t22881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46117_ok,t46118_ok,t46119_ok,t46120_ok,t46121_ok]
  decide +kernel
def t22880 : CertTree := (.branch false t46112 [(1,t46113),(3,t46114),(6,t46115),(8,t46116)])
theorem t22880_ok : checkTreeNode 11 72 8 [1,0,7,0,2,4,0,5,0,3] [] [] t22880 = true := by
  dsimp only [t22880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46112_ok,t46113_ok,t46114_ok,t46115_ok,t46116_ok]
  decide +kernel
def t22879 : CertTree := (.advance 0 2 t46111)
theorem t22879_ok : checkTreeNode 11 72 8 [1,7,0,0,2,4,0,5,0,3] [] [] t22879 = true := by
  dsimp only [t22879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46111_ok]
  decide +kernel
def t22878 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e51e69a3082),(555,p 0x1529281e39cc1ce51a38e1882),(556,p 0xa94940f1ce61638e1882)] [])
theorem t22878_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,5,0,3] [7] [] t22878 = true := by
  decide +kernel
def t22877 : CertTree := (.branch false t46106 [(1,t46107),(3,t46108),(6,t46109),(7,t46110)])
theorem t22877_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,0,7,3] [] [] t22877 = true := by
  dsimp only [t22877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46106_ok,t46107_ok,t46108_ok,t46109_ok,t46110_ok]
  decide +kernel
def t22876 : CertTree := (.branch false t46101 [(1,t46102),(3,t46103),(6,t46104),(8,t46105)])
theorem t22876_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,7,0,3] [] [] t22876 = true := by
  dsimp only [t22876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46101_ok,t46102_ok,t46103_ok,t46104_ok,t46105_ok]
  decide +kernel
def t22875 : CertTree := (.branch false t46096 [(1,t46097),(3,t46098),(7,t46099),(8,t46100)])
theorem t22875_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,7,0,0,3] [] [] t22875 = true := by
  dsimp only [t22875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46096_ok,t46097_ok,t46098_ok,t46099_ok,t46100_ok]
  decide +kernel
def t22874 : CertTree := (.dual 10000 [(714,p 0xaaaa94730a39439c81ce31a3082),(715,p 0x1525080e1882)] [])
theorem t22874_ok : checkTreeNode 11 72 8 [1,0,5,7,2,4,0,0,0,3] [] [] t22874 = true := by
  decide +kernel
def t22873 : CertTree := (.advance 0 2 t46095)
theorem t22873_ok : checkTreeNode 11 72 8 [1,7,5,0,2,4,0,0,0,3] [] [] t22873 = true := by
  dsimp only [t22873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46095_ok]
  decide +kernel
def t22872 : CertTree := (.dual 10000 [(714,p 0x1555528e614728f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t22872_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,0,0,3] [7] [] t22872 = true := by
  decide +kernel
def t8945 : CertTree := (.advance 2 4 t23142)
theorem t8945_ok : checkTreeNode 11 72 7 [1,0,3,4,0,2,0,0,6,5] [] [] t8945 = true := by
  dsimp only [t8945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23142_ok]
  decide +kernel
def t8944 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t8944_ok : checkTreeNode 11 72 7 [1,0,3,4,0,2,0,6,0,5] [] [] t8944 = true := by
  decide +kernel
def t8943 : CertTree := (.dual 9999 [(278,p 0xaaa520e29061e39481ca3122082),(833,p 0xaaa520e25061e39481ca3122082),(833,p 0x1521080e1882),(278,p 0x4a52)] [])
theorem t8943_ok : checkTreeNode 11 72 7 [1,0,3,4,0,2,6,0,0,5] [] [] t8943 = true := by
  decide +kernel
def t8942 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t8942_ok : checkTreeNode 11 72 7 [1,0,3,4,6,2,0,0,0,5] [] [] t8942 = true := by
  decide +kernel
def t8941 : CertTree := (.conflictDup 0 2 2 4)
theorem t8941_ok : checkTreeNode 11 72 7 [1,6,3,4,0,2,0,0,0,5] [] [] t8941 = true := by
  decide +kernel
def t8940 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t8940_ok : checkTreeNode 11 72 7 [1,0,3,4,0,2,0,0,0,5] [6] [] t8940 = true := by
  decide +kernel
def t8809 : CertTree := (.branch false t22884 [(1,t22885),(2,t22886),(3,t22887),(6,t22888),(7,t22889)])
theorem t8809_ok : checkTreeNode 11 72 7 [1,0,0,0,2,4,0,0,5,3] [] [] t8809 = true := by
  dsimp only [t8809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22884_ok,t22885_ok,t22886_ok,t22887_ok,t22888_ok,t22889_ok]
  decide +kernel
def t8808 : CertTree := (.branch false t22878 [(1,t22879),(2,t22880),(3,t22881),(6,t22882),(8,t22883)])
theorem t8808_ok : checkTreeNode 11 72 7 [1,0,0,0,2,4,0,5,0,3] [] [] t8808 = true := by
  dsimp only [t8808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22878_ok,t22879_ok,t22880_ok,t22881_ok,t22882_ok,t22883_ok]
  decide +kernel
def t8807 : CertTree := (.branch false t22872 [(1,t22873),(3,t22874),(6,t22875),(7,t22876),(8,t22877)])
theorem t8807_ok : checkTreeNode 11 72 7 [1,0,5,0,2,4,0,0,0,3] [] [] t8807 = true := by
  dsimp only [t8807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22872_ok,t22873_ok,t22874_ok,t22875_ok,t22876_ok,t22877_ok]
  decide +kernel
def t2698 : CertTree := (.branch false t8940 [(1,t8941),(4,t8942),(6,t8943),(7,t8944),(8,t8945)])
theorem t2698_ok : checkTreeNode 11 72 6 [1,0,3,4,0,2,0,0,0,5] [] [] t2698 = true := by
  dsimp only [t2698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8940_ok,t8941_ok,t8942_ok,t8943_ok,t8944_ok,t8945_ok]
  decide +kernel
def t2697 : CertTree := (.dual 10001 [(71,p 0x2a529255528e61e39481ca31a3082),(929,p 0x2a529255324e61e314818a3122082),(429,p 0x2a529255320e61a314818a3122082),(285,p 0x2a529244f1ce60e1882)] [])
theorem t2697_ok : checkTreeNode 11 72 6 [1,0,3,4,0,2,0,0,5,0] [] [] t2697 = true := by
  decide +kernel
def t2696 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2696_ok : checkTreeNode 11 72 6 [1,0,3,4,0,2,0,5,0,0] [] [] t2696 = true := by
  decide +kernel
def t2695 : CertTree := (.conflictDup 2 4 5 7)
theorem t2695_ok : checkTreeNode 11 72 6 [1,0,3,4,0,2,5,0,0,0] [] [] t2695 = true := by
  decide +kernel
def t2694 : CertTree := (.conflictDup 2 4 4 6)
theorem t2694_ok : checkTreeNode 11 72 6 [1,0,3,4,5,2,0,0,0,0] [] [] t2694 = true := by
  decide +kernel
def t2693 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t2693_ok : checkTreeNode 11 72 6 [1,5,3,4,0,2,0,0,0,0] [] [] t2693 = true := by
  decide +kernel
def t2692 : CertTree := (.dual 30 [(1,p 0x55555528e622394818a3162882),(2,p 0x55555520e61e314814a3122082),(2,p 0x2aaaa78e730d14a40e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t2692_ok : checkTreeNode 11 72 6 [1,0,3,4,0,2,0,0,0,0] [5] [] t2692 = true := by
  decide +kernel
def t2662 : CertTree := (.advance 4 6 t8809)
theorem t2662_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,0,5,3] [] [] t2662 = true := by
  dsimp only [t2662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8809_ok]
  decide +kernel
def t2661 : CertTree := (.advance 4 6 t8808)
theorem t2661_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,5,0,3] [] [] t2661 = true := by
  dsimp only [t2661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8808_ok]
  decide +kernel
def t2660 : CertTree := (.dual 10001 [(625,p 0x1554a41c520c29052279a3082),(313,p 0x1521081638a1082),(1562,p 0x54842038a1082)] [])
theorem t2660_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,5,0,0,3] [] [] t2660 = true := by
  decide +kernel
def t2659 : CertTree := (.dual 16 [(1,p 0x1555528e612728839079a3082),(1,p 0x154c739c38a1082),(1,p 0x1544739c38a1082),(1,p 0x54842038a1082)] [])
theorem t2659_ok : checkTreeNode 11 72 6 [1,0,0,5,2,4,0,0,0,3] [] [] t2659 = true := by
  decide +kernel
def t2658 : CertTree := (.advance 4 6 t8807)
theorem t2658_ok : checkTreeNode 11 72 6 [1,0,5,0,2,4,0,0,0,3] [] [] t2658 = true := by
  dsimp only [t2658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8807_ok]
  decide +kernel
def t2657 : CertTree := (.conflictDup 0 2 4 6)
theorem t2657_ok : checkTreeNode 11 72 6 [1,5,0,0,2,4,0,0,0,3] [] [] t2657 = true := by
  decide +kernel
def t2656 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e6962882),(2,p 0x2aaaa41cc1ce51a5922082),(2,p 0x1554f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t2656_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,0,0,3] [5] [] t2656 = true := by
  decide +kernel
def t565 : CertTree := (.branch false t2692 [(1,t2693),(4,t2694),(6,t2695),(7,t2696),(8,t2697),(9,t2698)])
theorem t565_ok : checkTreeNode 11 72 5 [1,0,3,4,0,2,0,0,0,0] [] [] t565 = true := by
  dsimp only [t565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2692_ok,t2693_ok,t2694_ok,t2695_ok,t2696_ok,t2697_ok,t2698_ok]
  decide +kernel
def t564 : CertTree := (.dual 10000 [(208,p 0x55555324e62268c41862083102),(209,p 0x5554d11ce61a48841842082102),(1041,p 0x155534473986922106),(2292,p 0x155513c73986922106),(417,p 0x154c8420294a),(1875,p 0xa5284210)] [])
theorem t564_ok : checkTreeNode 11 72 5 [1,4,3,0,0,2,0,0,0,0] [] [] t564 = true := by
  decide +kernel
def t563 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44f1883162882),(2,p 0xaaaaaa41cc3cd1483122082),(2,p 0x2aaaa78e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t563_ok : checkTreeNode 11 72 5 [1,0,3,0,0,2,0,0,0,0] [4] [] t563 = true := by
  decide +kernel
def t558 : CertTree := (.branch false t2656 [(1,t2657),(2,t2658),(3,t2659),(6,t2660),(7,t2661),(8,t2662)])
theorem t558_ok : checkTreeNode 11 72 5 [1,0,0,0,2,4,0,0,0,3] [] [] t558 = true := by
  dsimp only [t558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2656_ok,t2657_ok,t2658_ok,t2659_ok,t2660_ok,t2661_ok,t2662_ok]
  decide +kernel
end Pure11L72
