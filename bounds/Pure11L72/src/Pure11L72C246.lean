import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203304 : CertTree := (.conflictDup 5 7 8 10)
theorem t203304_ok : checkTreeNode 11 72 13 [2,6,1,0,10,4,11,5,12,3] [] [] t203304 = true := by
  decide +kernel
def t203303 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t203303_ok : checkTreeNode 11 72 13 [2,6,1,12,10,4,11,5,0,3] [] [] t203303 = true := by
  decide +kernel
def t203302 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203302_ok : checkTreeNode 11 72 13 [2,6,1,0,10,4,11,5,0,3] [12] [] t203302 = true := by
  decide +kernel
def t177215 : CertTree := (.conflictDup 2 5 7 10)
theorem t177215_ok : checkTreeNode 11 72 12 [2,0,1,6,11,4,9,10,5,3] [] [] t177215 = true := by
  decide +kernel
def t177214 : CertTree := (.conflictDup 1 4 7 10)
theorem t177214_ok : checkTreeNode 11 72 12 [2,11,1,6,0,4,9,10,5,3] [] [] t177214 = true := by
  decide +kernel
def t177213 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177213_ok : checkTreeNode 11 72 12 [2,0,1,6,0,4,9,10,5,3] [11] [] t177213 = true := by
  decide +kernel
def t177212 : CertTree := (.conflictDup 5 7 7 9)
theorem t177212_ok : checkTreeNode 11 72 12 [2,6,1,0,0,4,11,5,10,3] [] [] t177212 = true := by
  decide +kernel
def t177211 : CertTree := (.conflictDup 4 6 7 9)
theorem t177211_ok : checkTreeNode 11 72 12 [2,6,1,0,11,4,0,5,10,3] [] [] t177211 = true := by
  decide +kernel
def t177210 : CertTree := (.conflictDup 1 4 7 10)
theorem t177210_ok : checkTreeNode 11 72 12 [2,6,1,11,0,4,0,5,10,3] [] [] t177210 = true := by
  decide +kernel
def t177209 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t177209_ok : checkTreeNode 11 72 12 [2,6,1,0,0,4,0,5,10,3] [11] [] t177209 = true := by
  decide +kernel
def t177208 : CertTree := (.conflictDup 5 7 8 10)
theorem t177208_ok : checkTreeNode 11 72 12 [2,6,1,0,0,4,10,5,11,3] [] [] t177208 = true := by
  decide +kernel
def t177207 : CertTree := (.conflictDup 4 6 6 8)
theorem t177207_ok : checkTreeNode 11 72 12 [2,6,1,0,11,4,10,5,0,3] [] [] t177207 = true := by
  decide +kernel
def t177206 : CertTree := (.dual 10000 [(3333,p 0x5494a0314a),(3334,p 0x294a)] [])
theorem t177206_ok : checkTreeNode 11 72 12 [2,6,1,11,0,4,10,5,0,3] [] [] t177206 = true := by
  decide +kernel
def t177205 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t177205_ok : checkTreeNode 11 72 12 [2,6,1,0,0,4,10,5,0,3] [11] [] t177205 = true := by
  decide +kernel
def t177204 : CertTree := (.conflictDup 4 6 8 10)
theorem t177204_ok : checkTreeNode 11 72 12 [2,6,1,0,10,4,0,5,11,3] [] [] t177204 = true := by
  decide +kernel
def t177203 : CertTree := (.branch false t203302 [(3,t203303),(8,t203304)])
theorem t177203_ok : checkTreeNode 11 72 12 [2,6,1,0,10,4,11,5,0,3] [] [] t177203 = true := by
  dsimp only [t177203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203302_ok,t203303_ok,t203304_ok]
  decide +kernel
def t177202 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t177202_ok : checkTreeNode 11 72 12 [2,6,1,11,10,4,0,5,0,3] [] [] t177202 = true := by
  decide +kernel
def t177201 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177201_ok : checkTreeNode 11 72 12 [2,6,1,0,10,4,0,5,0,3] [11] [] t177201 = true := by
  decide +kernel
def t142805 : CertTree := (.conflictDup 5 7 7 9)
theorem t142805_ok : checkTreeNode 11 72 11 [2,0,1,6,0,4,10,9,5,3] [] [] t142805 = true := by
  decide +kernel
def t142804 : CertTree := (.conflictDup 2 5 7 10)
theorem t142804_ok : checkTreeNode 11 72 11 [2,0,1,6,10,4,0,9,5,3] [] [] t142804 = true := by
  decide +kernel
def t142803 : CertTree := (.conflictDup 1 4 7 10)
theorem t142803_ok : checkTreeNode 11 72 11 [2,10,1,6,0,4,0,9,5,3] [] [] t142803 = true := by
  decide +kernel
def t142802 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t142802_ok : checkTreeNode 11 72 11 [2,0,1,6,0,4,0,9,5,3] [10] [] t142802 = true := by
  decide +kernel
def t142801 : CertTree := (.branch false t177213 [(1,t177214),(4,t177215)])
theorem t142801_ok : checkTreeNode 11 72 11 [2,0,1,6,0,4,9,10,5,3] [] [] t142801 = true := by
  dsimp only [t142801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177213_ok,t177214_ok,t177215_ok]
  decide +kernel
def t142800 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t142800_ok : checkTreeNode 11 72 11 [2,0,1,6,10,4,9,0,5,3] [] [] t142800 = true := by
  decide +kernel
def t142799 : CertTree := (.conflictDup 0 3 5 7)
theorem t142799_ok : checkTreeNode 11 72 11 [2,10,1,6,0,4,9,0,5,3] [] [] t142799 = true := by
  decide +kernel
def t142798 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142798_ok : checkTreeNode 11 72 11 [2,0,1,6,0,4,9,0,5,3] [10] [] t142798 = true := by
  decide +kernel
def t142797 : CertTree := (.conflictDup 3 5 7 9)
theorem t142797_ok : checkTreeNode 11 72 11 [2,0,1,6,9,4,0,10,5,3] [] [] t142797 = true := by
  decide +kernel
def t142796 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t142796_ok : checkTreeNode 11 72 11 [2,0,1,6,9,4,10,0,5,3] [] [] t142796 = true := by
  decide +kernel
def t142795 : CertTree := (.conflictDup 0 3 4 6)
theorem t142795_ok : checkTreeNode 11 72 11 [2,10,1,6,9,4,0,0,5,3] [] [] t142795 = true := by
  decide +kernel
def t142794 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t142794_ok : checkTreeNode 11 72 11 [2,0,1,6,9,4,0,0,5,3] [10] [] t142794 = true := by
  decide +kernel
def t142793 : CertTree := (.conflictDup 5 7 7 10)
theorem t142793_ok : checkTreeNode 11 72 11 [2,0,1,7,0,4,10,5,6,3] [] [] t142793 = true := by
  decide +kernel
def t142792 : CertTree := (.conflictDup 4 6 7 10)
theorem t142792_ok : checkTreeNode 11 72 11 [2,0,1,7,10,4,0,5,6,3] [] [] t142792 = true := by
  decide +kernel
def t142791 : CertTree := (.conflictDup 1 3 7 9)
theorem t142791_ok : checkTreeNode 11 72 11 [2,10,1,7,0,4,0,5,6,3] [] [] t142791 = true := by
  decide +kernel
def t142790 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t142790_ok : checkTreeNode 11 72 11 [2,0,1,7,0,4,0,5,6,3] [10] [] t142790 = true := by
  decide +kernel
def t142789 : CertTree := (.branch false t177209 [(3,t177210),(4,t177211),(6,t177212)])
theorem t142789_ok : checkTreeNode 11 72 11 [2,6,1,0,0,4,0,5,10,3] [] [] t142789 = true := by
  dsimp only [t142789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177209_ok,t177210_ok,t177211_ok,t177212_ok]
  decide +kernel
def t142788 : CertTree := (.branch false t177205 [(3,t177206),(4,t177207),(8,t177208)])
theorem t142788_ok : checkTreeNode 11 72 11 [2,6,1,0,0,4,10,5,0,3] [] [] t142788 = true := by
  dsimp only [t142788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177205_ok,t177206_ok,t177207_ok,t177208_ok]
  decide +kernel
def t142787 : CertTree := (.branch false t177201 [(3,t177202),(6,t177203),(8,t177204)])
theorem t142787_ok : checkTreeNode 11 72 11 [2,6,1,0,10,4,0,5,0,3] [] [] t142787 = true := by
  dsimp only [t142787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177201_ok,t177202_ok,t177203_ok,t177204_ok]
  decide +kernel
def t142786 : CertTree := (.dual 10000 [(769,p 0x2a525044839878c520628c2944),(385,p 0xa94941120e61a2948),(961,p 0x2a5250448398314a),(385,p 0x2a52503c7398314a)] [])
theorem t142786_ok : checkTreeNode 11 72 11 [2,6,1,10,0,4,0,5,0,3] [] [] t142786 = true := by
  decide +kernel
def t142785 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t142785_ok : checkTreeNode 11 72 11 [2,6,1,0,0,4,0,5,0,3] [10] [] t142785 = true := by
  decide +kernel
def t142784 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t142784_ok : checkTreeNode 11 72 11 [2,0,1,6,0,4,5,10,8,3] [] [] t142784 = true := by
  decide +kernel
def t142783 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t142783_ok : checkTreeNode 11 72 11 [2,0,1,6,10,4,5,0,8,3] [] [] t142783 = true := by
  decide +kernel
def t142782 : CertTree := (.conflictDup 1 3 8 10)
theorem t142782_ok : checkTreeNode 11 72 11 [2,10,1,6,0,4,5,0,8,3] [] [] t142782 = true := by
  decide +kernel
def t142781 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142781_ok : checkTreeNode 11 72 11 [2,0,1,6,0,4,5,0,8,3] [10] [] t142781 = true := by
  decide +kernel
def t103380 : CertTree := (.conflictDup 4 7 7 10)
theorem t103380_ok : checkTreeNode 11 72 10 [2,0,1,0,7,4,6,9,5,3] [] [] t103380 = true := by
  decide +kernel
def t103379 : CertTree := (.conflictDup 2 4 5 7)
theorem t103379_ok : checkTreeNode 11 72 10 [2,0,1,9,7,4,6,0,5,3] [] [] t103379 = true := by
  decide +kernel
def t103378 : CertTree := (.conflictDup 1 3 5 7)
theorem t103378_ok : checkTreeNode 11 72 10 [2,9,1,0,7,4,6,0,5,3] [] [] t103378 = true := by
  decide +kernel
def t103377 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103377_ok : checkTreeNode 11 72 10 [2,0,1,0,7,4,6,0,5,3] [9] [] t103377 = true := by
  decide +kernel
def t103376 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t103376_ok : checkTreeNode 11 72 10 [2,0,1,0,6,4,9,7,5,3] [] [] t103376 = true := by
  decide +kernel
def t103375 : CertTree := (.conflictDup 3 5 7 10)
theorem t103375_ok : checkTreeNode 11 72 10 [2,0,1,9,6,4,0,7,5,3] [] [] t103375 = true := by
  decide +kernel
def t103374 : CertTree := (.conflictDup 0 3 7 9)
theorem t103374_ok : checkTreeNode 11 72 10 [2,9,1,0,6,4,0,7,5,3] [] [] t103374 = true := by
  decide +kernel
def t103373 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103373_ok : checkTreeNode 11 72 10 [2,0,1,0,6,4,0,7,5,3] [9] [] t103373 = true := by
  decide +kernel
def t103372 : CertTree := (.conflictDup 4 7 7 10)
theorem t103372_ok : checkTreeNode 11 72 10 [2,0,1,0,6,4,7,9,5,3] [] [] t103372 = true := by
  decide +kernel
def t103371 : CertTree := (.conflictDup 2 4 4 6)
theorem t103371_ok : checkTreeNode 11 72 10 [2,0,1,9,6,4,7,0,5,3] [] [] t103371 = true := by
  decide +kernel
def t103370 : CertTree := (.conflictDup 0 2 5 7)
theorem t103370_ok : checkTreeNode 11 72 10 [2,9,1,0,6,4,7,0,5,3] [] [] t103370 = true := by
  decide +kernel
def t103369 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103369_ok : checkTreeNode 11 72 10 [2,0,1,0,6,4,7,0,5,3] [9] [] t103369 = true := by
  decide +kernel
def t103368 : CertTree := (.branch false t142802 [(1,t142803),(4,t142804),(6,t142805)])
theorem t103368_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,0,9,5,3] [] [] t103368 = true := by
  dsimp only [t103368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142802_ok,t142803_ok,t142804_ok,t142805_ok]
  decide +kernel
def t103367 : CertTree := (.branch false t142798 [(1,t142799),(4,t142800),(7,t142801)])
theorem t103367_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,9,0,5,3] [] [] t103367 = true := by
  dsimp only [t103367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142798_ok,t142799_ok,t142800_ok,t142801_ok]
  decide +kernel
def t103366 : CertTree := (.branch false t142794 [(1,t142795),(6,t142796),(7,t142797)])
theorem t103366_ok : checkTreeNode 11 72 10 [2,0,1,6,9,4,0,0,5,3] [] [] t103366 = true := by
  dsimp only [t103366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142794_ok,t142795_ok,t142796_ok,t142797_ok]
  decide +kernel
def t103365 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t103365_ok : checkTreeNode 11 72 10 [2,9,1,6,0,4,0,0,5,3] [] [] t103365 = true := by
  decide +kernel
def t103364 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103364_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,0,0,5,3] [9] [] t103364 = true := by
  decide +kernel
def t103363 : CertTree := (.branch false t142790 [(1,t142791),(4,t142792),(6,t142793)])
theorem t103363_ok : checkTreeNode 11 72 10 [2,0,1,7,0,4,0,5,6,3] [] [] t103363 = true := by
  dsimp only [t103363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142790_ok,t142791_ok,t142792_ok,t142793_ok]
  decide +kernel
def t103362 : CertTree := (.conflictDup 5 7 7 9)
theorem t103362_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,9,5,8,3] [] [] t103362 = true := by
  decide +kernel
def t103361 : CertTree := (.conflictDup 2 5 7 10)
theorem t103361_ok : checkTreeNode 11 72 10 [2,0,1,6,9,4,0,5,8,3] [] [] t103361 = true := by
  decide +kernel
def t103360 : CertTree := (.conflictDup 0 2 8 10)
theorem t103360_ok : checkTreeNode 11 72 10 [2,9,1,6,0,4,0,5,8,3] [] [] t103360 = true := by
  decide +kernel
def t103359 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103359_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,0,5,8,3] [9] [] t103359 = true := by
  decide +kernel
def t103358 : CertTree := (.branch false t142785 [(3,t142786),(4,t142787),(6,t142788),(8,t142789)])
theorem t103358_ok : checkTreeNode 11 72 10 [2,6,1,0,0,4,0,5,0,3] [] [] t103358 = true := by
  dsimp only [t103358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142785_ok,t142786_ok,t142787_ok,t142788_ok,t142789_ok]
  decide +kernel
def t103357 : CertTree := (.branch false t142781 [(1,t142782),(4,t142783),(7,t142784)])
theorem t103357_ok : checkTreeNode 11 72 10 [2,0,1,6,0,4,5,0,8,3] [] [] t103357 = true := by
  dsimp only [t103357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142781_ok,t142782_ok,t142783_ok,t142784_ok]
  decide +kernel
def t103356 : CertTree := (.dual 10002 [(1389,p 0x1e314818a3122082),(278,p 0x14a5122082)] [])
theorem t103356_ok : checkTreeNode 11 72 10 [2,0,1,5,0,4,9,8,7,3] [] [] t103356 = true := by
  decide +kernel
def t103355 : CertTree := (.conflictDup 3 6 7 10)
theorem t103355_ok : checkTreeNode 11 72 10 [2,0,1,5,9,4,0,8,7,3] [] [] t103355 = true := by
  decide +kernel
def t103354 : CertTree := (.conflictDup 1 3 8 10)
theorem t103354_ok : checkTreeNode 11 72 10 [2,9,1,5,0,4,0,8,7,3] [] [] t103354 = true := by
  decide +kernel
def t103353 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103353_ok : checkTreeNode 11 72 10 [2,0,1,5,0,4,0,8,7,3] [9] [] t103353 = true := by
  decide +kernel
def t103352 : CertTree := (.dual 10002 [(1389,p 0x1e314818a3122082),(278,p 0x14a5122082)] [])
theorem t103352_ok : checkTreeNode 11 72 10 [2,0,1,5,0,4,8,9,7,3] [] [] t103352 = true := by
  decide +kernel
def t103351 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103351_ok : checkTreeNode 11 72 10 [2,0,1,5,9,4,8,0,7,3] [] [] t103351 = true := by
  decide +kernel
def t103350 : CertTree := (.conflictDup 1 3 8 10)
theorem t103350_ok : checkTreeNode 11 72 10 [2,9,1,5,0,4,8,0,7,3] [] [] t103350 = true := by
  decide +kernel
def t103349 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103349_ok : checkTreeNode 11 72 10 [2,0,1,5,0,4,8,0,7,3] [9] [] t103349 = true := by
  decide +kernel
def t103348 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t103348_ok : checkTreeNode 11 72 10 [2,0,1,5,0,4,9,7,8,3] [] [] t103348 = true := by
  decide +kernel
def t103347 : CertTree := (.conflictDup 3 6 7 10)
theorem t103347_ok : checkTreeNode 11 72 10 [2,0,1,5,9,4,0,7,8,3] [] [] t103347 = true := by
  decide +kernel
def t103346 : CertTree := (.conflictDup 0 2 8 10)
theorem t103346_ok : checkTreeNode 11 72 10 [2,9,1,5,0,4,0,7,8,3] [] [] t103346 = true := by
  decide +kernel
def t103345 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103345_ok : checkTreeNode 11 72 10 [2,0,1,5,0,4,0,7,8,3] [9] [] t103345 = true := by
  decide +kernel
def t64189 : CertTree := (.branch false t103377 [(1,t103378),(3,t103379),(7,t103380)])
theorem t64189_ok : checkTreeNode 11 72 9 [2,0,1,0,7,4,6,0,5,3] [] [] t64189 = true := by
  dsimp only [t64189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103377_ok,t103378_ok,t103379_ok,t103380_ok]
  decide +kernel
def t64188 : CertTree := (.branch false t103373 [(1,t103374),(3,t103375),(6,t103376)])
theorem t64188_ok : checkTreeNode 11 72 9 [2,0,1,0,6,4,0,7,5,3] [] [] t64188 = true := by
  dsimp only [t64188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103373_ok,t103374_ok,t103375_ok,t103376_ok]
  decide +kernel
def t64187 : CertTree := (.branch false t103369 [(1,t103370),(3,t103371),(7,t103372)])
theorem t64187_ok : checkTreeNode 11 72 9 [2,0,1,0,6,4,7,0,5,3] [] [] t64187 = true := by
  dsimp only [t64187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103369_ok,t103370_ok,t103371_ok,t103372_ok]
  decide +kernel
def t64186 : CertTree := (.branch false t103364 [(1,t103365),(4,t103366),(6,t103367),(7,t103368)])
theorem t64186_ok : checkTreeNode 11 72 9 [2,0,1,6,0,4,0,0,5,3] [] [] t64186 = true := by
  dsimp only [t64186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103364_ok,t103365_ok,t103366_ok,t103367_ok,t103368_ok]
  decide +kernel
def t64185 : CertTree := (.advance 8 10 t103363)
theorem t64185_ok : checkTreeNode 11 72 9 [2,0,1,7,0,4,0,5,6,3] [] [] t64185 = true := by
  dsimp only [t64185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103363_ok]
  decide +kernel
def t64184 : CertTree := (.branch false t103359 [(1,t103360),(4,t103361),(6,t103362)])
theorem t64184_ok : checkTreeNode 11 72 9 [2,0,1,6,0,4,0,5,8,3] [] [] t64184 = true := by
  dsimp only [t64184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103359_ok,t103360_ok,t103361_ok,t103362_ok]
  decide +kernel
def t64183 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e25261e314818a3122082),(556,p 0x1529281a294814a3122082)] [])
theorem t64183_ok : checkTreeNode 11 72 9 [2,0,1,6,0,4,8,5,0,3] [] [] t64183 = true := by
  decide +kernel
def t64182 : CertTree := (.dual 10002 [(53,p 0x54a4a0a92730739439c81ce31a3082),(1210,p 0x1529282a41cc1ce5122082),(53,p 0x1529282641cc1ce5122082),(263,p 0xa94940f1ce6122082),(158,p 0x52521ce70a1082),(316,p 0x4a52)] [])
theorem t64182_ok : checkTreeNode 11 72 9 [2,0,1,6,8,4,0,5,0,3] [] [] t64182 = true := by
  decide +kernel
def t64181 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t64181_ok : checkTreeNode 11 72 9 [2,8,1,6,0,4,0,5,0,3] [] [] t64181 = true := by
  decide +kernel
def t64180 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t64180_ok : checkTreeNode 11 72 9 [2,0,1,6,0,4,0,5,0,3] [8] [] t64180 = true := by
  decide +kernel
def t64179 : CertTree := (.advance 0 3 t103358)
theorem t64179_ok : checkTreeNode 11 72 9 [2,6,1,0,0,4,0,5,0,3] [] [] t64179 = true := by
  dsimp only [t64179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103358_ok]
  decide +kernel
def t64178 : CertTree := (.advance 5 7 t103357)
theorem t64178_ok : checkTreeNode 11 72 9 [2,0,1,6,0,4,5,0,8,3] [] [] t64178 = true := by
  dsimp only [t64178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103357_ok]
  decide +kernel
def t64177 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e25261e314818a3122082),(556,p 0x1529281a294814a3122082)] [])
theorem t64177_ok : checkTreeNode 11 72 9 [2,0,1,6,0,4,5,8,0,3] [] [] t64177 = true := by
  decide +kernel
def t64176 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t64176_ok : checkTreeNode 11 72 9 [2,0,1,6,8,4,5,0,0,3] [] [] t64176 = true := by
  decide +kernel
def t64175 : CertTree := (.conflictDup 1 3 5 7)
theorem t64175_ok : checkTreeNode 11 72 9 [2,8,1,6,0,4,5,0,0,3] [] [] t64175 = true := by
  decide +kernel
def t64174 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t64174_ok : checkTreeNode 11 72 9 [2,0,1,6,0,4,5,0,0,3] [8] [] t64174 = true := by
  decide +kernel
def t64173 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t64173_ok : checkTreeNode 11 72 9 [2,0,1,0,5,4,8,6,7,3] [] [] t64173 = true := by
  decide +kernel
def t64172 : CertTree := (.conflictDup 3 5 7 9)
theorem t64172_ok : checkTreeNode 11 72 9 [2,0,1,8,5,4,0,6,7,3] [] [] t64172 = true := by
  decide +kernel
def t64171 : CertTree := (.conflictDup 0 2 8 10)
theorem t64171_ok : checkTreeNode 11 72 9 [2,8,1,0,5,4,0,6,7,3] [] [] t64171 = true := by
  decide +kernel
def t64170 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64170_ok : checkTreeNode 11 72 9 [2,0,1,0,5,4,0,6,7,3] [8] [] t64170 = true := by
  decide +kernel
def t64169 : CertTree := (.branch false t103353 [(1,t103354),(4,t103355),(6,t103356)])
theorem t64169_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,0,8,7,3] [] [] t64169 = true := by
  dsimp only [t64169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103353_ok,t103354_ok,t103355_ok,t103356_ok]
  decide +kernel
def t64168 : CertTree := (.branch false t103349 [(1,t103350),(4,t103351),(7,t103352)])
theorem t64168_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,8,0,7,3] [] [] t64168 = true := by
  dsimp only [t64168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103349_ok,t103350_ok,t103351_ok,t103352_ok]
  decide +kernel
def t64167 : CertTree := (.dual 9999 [(625,p 0x2aa94730939439c81ce31a3082),(937,p 0x54f1ce60e1882)] [])
theorem t64167_ok : checkTreeNode 11 72 9 [2,0,1,5,8,4,0,0,7,3] [] [] t64167 = true := by
  decide +kernel
def t64166 : CertTree := (.conflictDup 0 2 8 10)
theorem t64166_ok : checkTreeNode 11 72 9 [2,8,1,5,0,4,0,0,7,3] [] [] t64166 = true := by
  decide +kernel
def t64165 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t64165_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,0,0,7,3] [8] [] t64165 = true := by
  decide +kernel
def t64164 : CertTree := (.branch false t103345 [(1,t103346),(4,t103347),(6,t103348)])
theorem t64164_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,0,7,8,3] [] [] t64164 = true := by
  dsimp only [t64164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103345_ok,t103346_ok,t103347_ok,t103348_ok]
  decide +kernel
def t64163 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e25261e314818a3122082),(556,p 0x1529281a294814a3122082)] [])
theorem t64163_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,8,7,0,3] [] [] t64163 = true := by
  decide +kernel
def t64162 : CertTree := (.dual 10002 [(53,p 0x54a4a0a92730739439c81ce31a3082),(1210,p 0x1529282a41cc1ce5122082),(53,p 0x1529282641cc1ce5122082),(263,p 0xa94940f1ce6122082),(158,p 0x52521ce70a1082),(316,p 0x4a52)] [])
theorem t64162_ok : checkTreeNode 11 72 9 [2,0,1,5,8,4,0,7,0,3] [] [] t64162 = true := by
  decide +kernel
def t64161 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t64161_ok : checkTreeNode 11 72 9 [2,8,1,5,0,4,0,7,0,3] [] [] t64161 = true := by
  decide +kernel
def t64160 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t64160_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,0,7,0,3] [8] [] t64160 = true := by
  decide +kernel
def t64159 : CertTree := (.conflictDup 5 7 8 10)
theorem t64159_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,7,0,8,3] [] [] t64159 = true := by
  decide +kernel
def t64158 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e25261e314818a3122082),(556,p 0x1529281a294814a3122082)] [])
theorem t64158_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,7,8,0,3] [] [] t64158 = true := by
  decide +kernel
def t64157 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t64157_ok : checkTreeNode 11 72 9 [2,0,1,5,8,4,7,0,0,3] [] [] t64157 = true := by
  decide +kernel
def t64156 : CertTree := (.conflictDup 0 3 5 7)
theorem t64156_ok : checkTreeNode 11 72 9 [2,8,1,5,0,4,7,0,0,3] [] [] t64156 = true := by
  decide +kernel
def t64155 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t64155_ok : checkTreeNode 11 72 9 [2,0,1,5,0,4,7,0,0,3] [8] [] t64155 = true := by
  decide +kernel
def t33137 : CertTree := (.conflictDup 5 7 7 9)
theorem t33137_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,7,6,5,3] [] [] t33137 = true := by
  decide +kernel
def t33136 : CertTree := (.conflictDup 4 6 7 9)
theorem t33136_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,0,6,5,3] [] [] t33136 = true := by
  decide +kernel
def t33135 : CertTree := (.conflictDup 2 4 8 10)
theorem t33135_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,0,6,5,3] [] [] t33135 = true := by
  decide +kernel
def t33134 : CertTree := (.conflictDup 1 3 8 10)
theorem t33134_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,0,6,5,3] [] [] t33134 = true := by
  decide +kernel
def t33133 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33133_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,0,6,5,3] [7] [] t33133 = true := by
  decide +kernel
def t33132 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t33132_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,6,7,5,3] [] [] t33132 = true := by
  decide +kernel
def t33131 : CertTree := (.advance 8 10 t64189)
theorem t33131_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,6,0,5,3] [] [] t33131 = true := by
  dsimp only [t33131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64189_ok]
  decide +kernel
def t33130 : CertTree := (.conflictDup 2 4 8 10)
theorem t33130_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,6,0,5,3] [] [] t33130 = true := by
  decide +kernel
def t33129 : CertTree := (.conflictDup 1 3 8 10)
theorem t33129_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,6,0,5,3] [] [] t33129 = true := by
  decide +kernel
def t33128 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t33128_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,6,0,5,3] [7] [] t33128 = true := by
  decide +kernel
def t33127 : CertTree := (.advance 8 10 t64188)
theorem t33127_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,7,5,3] [] [] t33127 = true := by
  dsimp only [t33127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64188_ok]
  decide +kernel
def t33126 : CertTree := (.advance 8 10 t64187)
theorem t33126_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,7,0,5,3] [] [] t33126 = true := by
  dsimp only [t33126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64187_ok]
  decide +kernel
def t33125 : CertTree := (.conflictDup 2 4 8 10)
theorem t33125_ok : checkTreeNode 11 72 8 [2,0,1,7,6,4,0,0,5,3] [] [] t33125 = true := by
  decide +kernel
def t33124 : CertTree := (.conflictDup 1 3 8 10)
theorem t33124_ok : checkTreeNode 11 72 8 [2,7,1,0,6,4,0,0,5,3] [] [] t33124 = true := by
  decide +kernel
def t33123 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t33123_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,0,5,3] [7] [] t33123 = true := by
  decide +kernel
def t33122 : CertTree := (.advance 8 10 t64186)
theorem t33122_ok : checkTreeNode 11 72 8 [2,0,1,6,0,4,0,0,5,3] [] [] t33122 = true := by
  dsimp only [t33122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64186_ok]
  decide +kernel
def t33121 : CertTree := (.conflictDup 5 7 7 9)
theorem t33121_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,7,5,6,3] [] [] t33121 = true := by
  decide +kernel
def t33120 : CertTree := (.conflictDup 4 6 7 9)
theorem t33120_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,0,5,6,3] [] [] t33120 = true := by
  decide +kernel
def t33119 : CertTree := (.advance 2 4 t64185)
theorem t33119_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,0,5,6,3] [] [] t33119 = true := by
  dsimp only [t33119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64185_ok]
  decide +kernel
def t33118 : CertTree := (.conflictDup 0 2 8 10)
theorem t33118_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,0,5,6,3] [] [] t33118 = true := by
  decide +kernel
def t33117 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33117_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,0,5,6,3] [7] [] t33117 = true := by
  decide +kernel
def t33116 : CertTree := (.conflictDup 5 7 8 10)
theorem t33116_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,6,5,7,3] [] [] t33116 = true := by
  decide +kernel
def t33115 : CertTree := (.conflictDup 4 6 6 8)
theorem t33115_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,6,5,0,3] [] [] t33115 = true := by
  decide +kernel
def t33114 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t33114_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,6,5,0,3] [] [] t33114 = true := by
  decide +kernel
def t33113 : CertTree := (.conflictDup 0 3 5 7)
theorem t33113_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,6,5,0,3] [] [] t33113 = true := by
  decide +kernel
def t33112 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t33112_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,6,5,0,3] [7] [] t33112 = true := by
  decide +kernel
def t33111 : CertTree := (.conflictDup 4 6 8 10)
theorem t33111_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,5,7,3] [] [] t33111 = true := by
  decide +kernel
def t33110 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t33110_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,7,5,0,3] [] [] t33110 = true := by
  decide +kernel
def t33109 : CertTree := (.dual 10005 [(556,p 0x2a525054a39851ca1ce41a3082),(555,p 0x1529281e39cc1ce50e1882),(556,p 0xa94940f1ce60e1882)] [])
theorem t33109_ok : checkTreeNode 11 72 8 [2,0,1,7,6,4,0,5,0,3] [] [] t33109 = true := by
  decide +kernel
def t33108 : CertTree := (.conflictDup 0 3 4 6)
theorem t33108_ok : checkTreeNode 11 72 8 [2,7,1,0,6,4,0,5,0,3] [] [] t33108 = true := by
  decide +kernel
def t33107 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33107_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,0,5,0,3] [7] [] t33107 = true := by
  decide +kernel
def t33106 : CertTree := (.branch false t64180 [(1,t64181),(4,t64182),(6,t64183),(8,t64184)])
theorem t33106_ok : checkTreeNode 11 72 8 [2,0,1,6,0,4,0,5,0,3] [] [] t33106 = true := by
  dsimp only [t33106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64180_ok,t64181_ok,t64182_ok,t64183_ok,t64184_ok]
  decide +kernel
def t33105 : CertTree := (.advance 0 2 t64179)
theorem t33105_ok : checkTreeNode 11 72 8 [2,6,1,0,0,4,0,5,0,3] [] [] t33105 = true := by
  dsimp only [t33105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64179_ok]
  decide +kernel
def t33104 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t33104_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,5,6,7,3] [] [] t33104 = true := by
  decide +kernel
def t33103 : CertTree := (.conflictDup 4 6 6 8)
theorem t33103_ok : checkTreeNode 11 72 8 [2,0,1,0,7,4,5,6,0,3] [] [] t33103 = true := by
  decide +kernel
def t33102 : CertTree := (.dual 10000 [(424,p 0x54a4a0524e292622394818a3162882),(762,p 0x54a4a0524e29261e314818a3122082),(509,p 0x25290e1882)] [])
theorem t33102_ok : checkTreeNode 11 72 8 [2,0,1,7,0,4,5,6,0,3] [] [] t33102 = true := by
  decide +kernel
def t33101 : CertTree := (.conflictDup 0 2 5 7)
theorem t33101_ok : checkTreeNode 11 72 8 [2,7,1,0,0,4,5,6,0,3] [] [] t33101 = true := by
  decide +kernel
def t33100 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t33100_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,5,6,0,3] [7] [] t33100 = true := by
  decide +kernel
def t33099 : CertTree := (.conflictDup 4 6 8 10)
theorem t33099_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,5,0,7,3] [] [] t33099 = true := by
  decide +kernel
def t33098 : CertTree := (.dual 10000 [(357,p 0x54a4a0524e292614929120831a3082),(1072,p 0x15292812938b14830e1882),(535,p 0x29290e1882)] [])
theorem t33098_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,5,7,0,3] [] [] t33098 = true := by
  decide +kernel
def t33097 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t33097_ok : checkTreeNode 11 72 8 [2,0,1,7,6,4,5,0,0,3] [] [] t33097 = true := by
  decide +kernel
def t33096 : CertTree := (.conflictDup 0 2 5 7)
theorem t33096_ok : checkTreeNode 11 72 8 [2,7,1,0,6,4,5,0,0,3] [] [] t33096 = true := by
  decide +kernel
def t33095 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t33095_ok : checkTreeNode 11 72 8 [2,0,1,0,6,4,5,0,0,3] [7] [] t33095 = true := by
  decide +kernel
def t33094 : CertTree := (.branch false t64174 [(1,t64175),(4,t64176),(7,t64177),(8,t64178)])
theorem t33094_ok : checkTreeNode 11 72 8 [2,0,1,6,0,4,5,0,0,3] [] [] t33094 = true := by
  dsimp only [t33094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64174_ok,t64175_ok,t64176_ok,t64177_ok,t64178_ok]
  decide +kernel
def t33093 : CertTree := (.branch false t64170 [(1,t64171),(3,t64172),(6,t64173)])
theorem t33093_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,0,6,7,3] [] [] t33093 = true := by
  dsimp only [t33093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64170_ok,t64171_ok,t64172_ok,t64173_ok]
  decide +kernel
def t33092 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t33092_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,7,6,0,3] [] [] t33092 = true := by
  decide +kernel
def t33091 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33091_ok : checkTreeNode 11 72 8 [2,0,1,7,5,4,0,6,0,3] [] [] t33091 = true := by
  decide +kernel
def t33090 : CertTree := (.conflictDup 0 2 4 6)
theorem t33090_ok : checkTreeNode 11 72 8 [2,7,1,0,5,4,0,6,0,3] [] [] t33090 = true := by
  decide +kernel
def t33089 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33089_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,0,6,0,3] [7] [] t33089 = true := by
  decide +kernel
def t33088 : CertTree := (.conflictDup 5 7 8 10)
theorem t33088_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,6,0,7,3] [] [] t33088 = true := by
  decide +kernel
def t33087 : CertTree := (.dual 10000 [(357,p 0x54a4a0524e292614929120831a3082),(1072,p 0x15292812938b14830e1882),(535,p 0x29290e1882)] [])
theorem t33087_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,6,7,0,3] [] [] t33087 = true := by
  decide +kernel
def t33086 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t33086_ok : checkTreeNode 11 72 8 [2,0,1,7,5,4,6,0,0,3] [] [] t33086 = true := by
  decide +kernel
def t33085 : CertTree := (.conflictDup 0 3 5 7)
theorem t33085_ok : checkTreeNode 11 72 8 [2,7,1,0,5,4,6,0,0,3] [] [] t33085 = true := by
  decide +kernel
def t33084 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t33084_ok : checkTreeNode 11 72 8 [2,0,1,0,5,4,6,0,0,3] [7] [] t33084 = true := by
  decide +kernel
def t33083 : CertTree := (.branch false t64165 [(1,t64166),(4,t64167),(6,t64168),(7,t64169)])
theorem t33083_ok : checkTreeNode 11 72 8 [2,0,1,5,0,4,0,0,7,3] [] [] t33083 = true := by
  dsimp only [t33083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64165_ok,t64166_ok,t64167_ok,t64168_ok,t64169_ok]
  decide +kernel
def t33082 : CertTree := (.branch false t64160 [(1,t64161),(4,t64162),(6,t64163),(8,t64164)])
theorem t33082_ok : checkTreeNode 11 72 8 [2,0,1,5,0,4,0,7,0,3] [] [] t33082 = true := by
  dsimp only [t33082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64160_ok,t64161_ok,t64162_ok,t64163_ok,t64164_ok]
  decide +kernel
def t33081 : CertTree := (.branch false t64155 [(1,t64156),(4,t64157),(7,t64158),(8,t64159)])
theorem t33081_ok : checkTreeNode 11 72 8 [2,0,1,5,0,4,7,0,0,3] [] [] t33081 = true := by
  dsimp only [t33081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64155_ok,t64156_ok,t64157_ok,t64158_ok,t64159_ok]
  decide +kernel
def t33080 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33080_ok : checkTreeNode 11 72 8 [2,0,1,5,7,4,0,0,0,3] [] [] t33080 = true := by
  decide +kernel
def t33079 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t33079_ok : checkTreeNode 11 72 8 [2,7,1,5,0,4,0,0,0,3] [] [] t33079 = true := by
  decide +kernel
def t33078 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t33078_ok : checkTreeNode 11 72 8 [2,0,1,5,0,4,0,0,0,3] [7] [] t33078 = true := by
  decide +kernel
def t14290 : CertTree := (.branch false t33133 [(1,t33134),(3,t33135),(4,t33136),(6,t33137)])
theorem t14290_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,6,5,3] [] [] t14290 = true := by
  dsimp only [t14290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33133_ok,t33134_ok,t33135_ok,t33136_ok,t33137_ok]
  decide +kernel
def t14289 : CertTree := (.branch false t33128 [(1,t33129),(3,t33130),(4,t33131),(7,t33132)])
theorem t14289_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,6,0,5,3] [] [] t14289 = true := by
  dsimp only [t14289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33128_ok,t33129_ok,t33130_ok,t33131_ok,t33132_ok]
  decide +kernel
def t14288 : CertTree := (.branch false t33123 [(1,t33124),(3,t33125),(6,t33126),(7,t33127)])
theorem t14288_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,0,0,5,3] [] [] t14288 = true := by
  dsimp only [t14288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33123_ok,t33124_ok,t33125_ok,t33126_ok,t33127_ok]
  decide +kernel
def t14287 : CertTree := (.advance 2 4 t33122)
theorem t14287_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,0,0,5,3] [] [] t14287 = true := by
  dsimp only [t14287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33122_ok]
  decide +kernel
def t14286 : CertTree := (.conflictDup 0 2 8 10)
theorem t14286_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,0,0,5,3] [] [] t14286 = true := by
  decide +kernel
def t14285 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14285_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,0,5,3] [6] [] t14285 = true := by
  decide +kernel
def t14284 : CertTree := (.branch false t33117 [(1,t33118),(3,t33119),(4,t33120),(6,t33121)])
theorem t14284_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,5,6,3] [] [] t14284 = true := by
  dsimp only [t14284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33117_ok,t33118_ok,t33119_ok,t33120_ok,t33121_ok]
  decide +kernel
def t14283 : CertTree := (.branch false t33112 [(1,t33113),(3,t33114),(4,t33115),(8,t33116)])
theorem t14283_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,6,5,0,3] [] [] t14283 = true := by
  dsimp only [t14283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33112_ok,t33113_ok,t33114_ok,t33115_ok,t33116_ok]
  decide +kernel
def t14282 : CertTree := (.branch false t33107 [(1,t33108),(3,t33109),(6,t33110),(8,t33111)])
theorem t14282_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,0,5,0,3] [] [] t14282 = true := by
  dsimp only [t14282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33107_ok,t33108_ok,t33109_ok,t33110_ok,t33111_ok]
  decide +kernel
def t14281 : CertTree := (.advance 2 4 t33106)
theorem t14281_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,0,5,0,3] [] [] t14281 = true := by
  dsimp only [t14281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33106_ok]
  decide +kernel
def t14280 : CertTree := (.advance 1 3 t33105)
theorem t14280_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,0,5,0,3] [] [] t14280 = true := by
  dsimp only [t14280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33105_ok]
  decide +kernel
def t14279 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14279_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,0,5,0,3] [6] [] t14279 = true := by
  decide +kernel
def t14278 : CertTree := (.conflictDup 5 7 8 10)
theorem t14278_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,5,0,6,3] [] [] t14278 = true := by
  decide +kernel
def t14277 : CertTree := (.branch false t33100 [(1,t33101),(3,t33102),(4,t33103),(8,t33104)])
theorem t14277_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,5,6,0,3] [] [] t14277 = true := by
  dsimp only [t14277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33100_ok,t33101_ok,t33102_ok,t33103_ok,t33104_ok]
  decide +kernel
def t14276 : CertTree := (.branch false t33095 [(1,t33096),(3,t33097),(7,t33098),(8,t33099)])
theorem t14276_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,5,0,0,3] [] [] t14276 = true := by
  dsimp only [t14276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33095_ok,t33096_ok,t33097_ok,t33098_ok,t33099_ok]
  decide +kernel
def t14275 : CertTree := (.advance 2 4 t33094)
theorem t14275_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,5,0,0,3] [] [] t14275 = true := by
  dsimp only [t14275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33094_ok]
  decide +kernel
def t14274 : CertTree := (.conflictDup 0 3 5 7)
theorem t14274_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,5,0,0,3] [] [] t14274 = true := by
  decide +kernel
def t14273 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t14273_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,5,0,0,3] [6] [] t14273 = true := by
  decide +kernel
def t14272 : CertTree := (.conflictDup 4 6 8 10)
theorem t14272_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,0,6,3] [] [] t14272 = true := by
  decide +kernel
def t14271 : CertTree := (.branch false t33089 [(1,t33090),(3,t33091),(6,t33092),(8,t33093)])
theorem t14271_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,6,0,3] [] [] t14271 = true := by
  dsimp only [t14271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33089_ok,t33090_ok,t33091_ok,t33092_ok,t33093_ok]
  decide +kernel
def t14270 : CertTree := (.branch false t33084 [(1,t33085),(3,t33086),(7,t33087),(8,t33088)])
theorem t14270_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,6,0,0,3] [] [] t14270 = true := by
  dsimp only [t14270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33084_ok,t33085_ok,t33086_ok,t33087_ok,t33088_ok]
  decide +kernel
def t14269 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t14269_ok : checkTreeNode 11 72 7 [2,0,1,6,5,4,0,0,0,3] [] [] t14269 = true := by
  decide +kernel
def t14268 : CertTree := (.conflictDup 0 3 4 6)
theorem t14268_ok : checkTreeNode 11 72 7 [2,6,1,0,5,4,0,0,0,3] [] [] t14268 = true := by
  decide +kernel
def t14267 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t14267_ok : checkTreeNode 11 72 7 [2,0,1,0,5,4,0,0,0,3] [6] [] t14267 = true := by
  decide +kernel
def t14266 : CertTree := (.branch false t33078 [(1,t33079),(4,t33080),(6,t33081),(7,t33082),(8,t33083)])
theorem t14266_ok : checkTreeNode 11 72 7 [2,0,1,5,0,4,0,0,0,3] [] [] t14266 = true := by
  dsimp only [t14266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33078_ok,t33079_ok,t33080_ok,t33081_ok,t33082_ok,t33083_ok]
  decide +kernel
def t4688 : CertTree := (.branch false t14285 [(1,t14286),(3,t14287),(4,t14288),(6,t14289),(7,t14290)])
theorem t4688_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,0,5,3] [] [] t4688 = true := by
  dsimp only [t4688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14285_ok,t14286_ok,t14287_ok,t14288_ok,t14289_ok,t14290_ok]
  decide +kernel
def t4687 : CertTree := (.branch false t14279 [(1,t14280),(3,t14281),(4,t14282),(6,t14283),(8,t14284)])
theorem t4687_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,5,0,3] [] [] t4687 = true := by
  dsimp only [t4687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14279_ok,t14280_ok,t14281_ok,t14282_ok,t14283_ok,t14284_ok]
  decide +kernel
def t4686 : CertTree := (.branch false t14273 [(1,t14274),(3,t14275),(4,t14276),(7,t14277),(8,t14278)])
theorem t4686_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,5,0,0,3] [] [] t4686 = true := by
  dsimp only [t4686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14273_ok,t14274_ok,t14275_ok,t14276_ok,t14277_ok,t14278_ok]
  decide +kernel
def t4685 : CertTree := (.branch false t14267 [(1,t14268),(3,t14269),(6,t14270),(7,t14271),(8,t14272)])
theorem t4685_ok : checkTreeNode 11 72 6 [2,0,1,0,5,4,0,0,0,3] [] [] t4685 = true := by
  dsimp only [t4685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14267_ok,t14268_ok,t14269_ok,t14270_ok,t14271_ok,t14272_ok]
  decide +kernel
def t4684 : CertTree := (.advance 2 4 t14266)
theorem t4684_ok : checkTreeNode 11 72 6 [2,0,1,5,0,4,0,0,0,3] [] [] t4684 = true := by
  dsimp only [t4684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14266_ok]
  decide +kernel
def t4683 : CertTree := (.dual 2 [(1,p 0x5513c73986922106),(1,p 0x4210)] [])
theorem t4683_ok : checkTreeNode 11 72 6 [2,5,1,0,0,4,0,0,0,3] [] [] t4683 = true := by
  decide +kernel
def t4682 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t4682_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,0,0,0,3] [5] [] t4682 = true := by
  decide +kernel
def t1180 : CertTree := (.branch false t4682 [(1,t4683),(3,t4684),(4,t4685),(6,t4686),(7,t4687),(8,t4688)])
theorem t1180_ok : checkTreeNode 11 72 5 [2,0,1,0,0,4,0,0,0,3] [] [] t1180 = true := by
  dsimp only [t1180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4682_ok,t4683_ok,t4684_ok,t4685_ok,t4686_ok,t4687_ok,t4688_ok]
  decide +kernel
end Pure11L72
