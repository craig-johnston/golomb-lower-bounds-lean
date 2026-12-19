import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228499 : CertTree := (.conflictDup 1 6 6 10)
theorem t228499_ok : checkTreeNode 11 72 17 [1,9,2,16,4,3,15,6,8,5] [] [] t228499 = true := by
  decide +kernel
def t228498 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228498_ok : checkTreeNode 11 72 17 [1,9,2,0,4,3,15,6,8,5] [16] [] t228498 = true := by
  decide +kernel
def t228497 : CertTree := (.conflictDup 1 6 6 10)
theorem t228497_ok : checkTreeNode 11 72 17 [1,9,2,16,4,3,15,5,8,6] [] [] t228497 = true := by
  decide +kernel
def t228496 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228496_ok : checkTreeNode 11 72 17 [1,9,2,0,4,3,15,5,8,6] [16] [] t228496 = true := by
  decide +kernel
def t225899 : CertTree := (.branch false t228498 [(3,t228499)])
theorem t225899_ok : checkTreeNode 11 72 16 [1,9,2,0,4,3,15,6,8,5] [] [] t225899 = true := by
  dsimp only [t225899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228498_ok,t228499_ok]
  decide +kernel
def t225898 : CertTree := (.conflictDup 3 5 7 10)
theorem t225898_ok : checkTreeNode 11 72 16 [1,9,2,15,4,3,0,6,8,5] [] [] t225898 = true := by
  decide +kernel
def t225897 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t225897_ok : checkTreeNode 11 72 16 [1,9,2,0,4,3,0,6,8,5] [15] [] t225897 = true := by
  decide +kernel
def t225896 : CertTree := (.branch false t228496 [(3,t228497)])
theorem t225896_ok : checkTreeNode 11 72 16 [1,9,2,0,4,3,15,5,8,6] [] [] t225896 = true := by
  dsimp only [t225896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228496_ok,t228497_ok]
  decide +kernel
def t225895 : CertTree := (.conflictDup 3 5 7 10)
theorem t225895_ok : checkTreeNode 11 72 16 [1,9,2,15,4,3,0,5,8,6] [] [] t225895 = true := by
  decide +kernel
def t225894 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t225894_ok : checkTreeNode 11 72 16 [1,9,2,0,4,3,0,5,8,6] [15] [] t225894 = true := by
  decide +kernel
def t220503 : CertTree := (.branch false t225897 [(3,t225898),(6,t225899)])
theorem t220503_ok : checkTreeNode 11 72 15 [1,9,2,0,4,3,0,6,8,5] [] [] t220503 = true := by
  dsimp only [t220503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225897_ok,t225898_ok,t225899_ok]
  decide +kernel
def t220502 : CertTree := (.conflictDup 2 6 7 10)
theorem t220502_ok : checkTreeNode 11 72 15 [1,8,2,14,4,3,13,6,12,5] [] [] t220502 = true := by
  decide +kernel
def t220501 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220501_ok : checkTreeNode 11 72 15 [1,8,2,0,4,3,13,6,12,5] [14] [] t220501 = true := by
  decide +kernel
def t220500 : CertTree := (.branch false t225894 [(3,t225895),(6,t225896)])
theorem t220500_ok : checkTreeNode 11 72 15 [1,9,2,0,4,3,0,5,8,6] [] [] t220500 = true := by
  dsimp only [t220500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225894_ok,t225895_ok,t225896_ok]
  decide +kernel
def t208088 : CertTree := (.advance 7 9 t220503)
theorem t208088_ok : checkTreeNode 11 72 14 [1,9,2,0,4,3,0,6,8,5] [] [] t208088 = true := by
  dsimp only [t208088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220503_ok]
  decide +kernel
def t208087 : CertTree := (.branch false t220501 [(3,t220502)])
theorem t208087_ok : checkTreeNode 11 72 14 [1,8,2,0,4,3,13,6,12,5] [] [] t208087 = true := by
  dsimp only [t208087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220501_ok,t220502_ok]
  decide +kernel
def t208086 : CertTree := (.conflictDup 3 5 8 10)
theorem t208086_ok : checkTreeNode 11 72 14 [1,8,2,13,4,3,0,6,12,5] [] [] t208086 = true := by
  decide +kernel
def t208085 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t208085_ok : checkTreeNode 11 72 14 [1,8,2,0,4,3,0,6,12,5] [13] [] t208085 = true := by
  decide +kernel
def t208084 : CertTree := (.advance 8 10 t220500)
theorem t208084_ok : checkTreeNode 11 72 14 [1,9,2,0,4,3,0,5,8,6] [] [] t208084 = true := by
  dsimp only [t208084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220500_ok]
  decide +kernel
def t184659 : CertTree := (.conflictDup 6 8 8 10)
theorem t184659_ok : checkTreeNode 11 72 13 [1,6,2,0,10,3,12,4,11,5] [] [] t184659 = true := by
  decide +kernel
def t184658 : CertTree := (.conflictDup 1 4 7 10)
theorem t184658_ok : checkTreeNode 11 72 13 [1,6,2,12,10,3,0,4,11,5] [] [] t184658 = true := by
  decide +kernel
def t184657 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t184657_ok : checkTreeNode 11 72 13 [1,6,2,0,10,3,0,4,11,5] [12] [] t184657 = true := by
  decide +kernel
def t184656 : CertTree := (.dual 5 [(1,p 0x24420c2104),(1,p 0x122106)] [])
theorem t184656_ok : checkTreeNode 11 72 13 [1,6,2,0,10,3,11,4,12,5] [] [] t184656 = true := by
  decide +kernel
def t184655 : CertTree := (.conflictDup 2 4 5 7)
theorem t184655_ok : checkTreeNode 11 72 13 [1,6,2,12,10,3,11,4,0,5] [] [] t184655 = true := by
  decide +kernel
def t184654 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184654_ok : checkTreeNode 11 72 13 [1,6,2,0,10,3,11,4,0,5] [12] [] t184654 = true := by
  decide +kernel
def t184653 : CertTree := (.advance 8 10 t208088)
theorem t184653_ok : checkTreeNode 11 72 13 [1,9,2,0,4,3,0,6,8,5] [] [] t184653 = true := by
  dsimp only [t184653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208088_ok]
  decide +kernel
def t184652 : CertTree := (.branch false t208085 [(3,t208086),(6,t208087)])
theorem t184652_ok : checkTreeNode 11 72 13 [1,8,2,0,4,3,0,6,12,5] [] [] t184652 = true := by
  dsimp only [t184652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208085_ok,t208086_ok,t208087_ok]
  decide +kernel
def t184651 : CertTree := (.dual 14 [(1,p 0x2a5250292714930949478e41862083102)] [])
theorem t184651_ok : checkTreeNode 11 72 13 [1,8,2,0,4,3,12,6,0,5] [] [] t184651 = true := by
  decide +kernel
def t184650 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184650_ok : checkTreeNode 11 72 13 [1,8,2,12,4,3,0,6,0,5] [] [] t184650 = true := by
  decide +kernel
def t184649 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t184649_ok : checkTreeNode 11 72 13 [1,8,2,0,4,3,0,6,0,5] [12] [] t184649 = true := by
  decide +kernel
def t184648 : CertTree := (.advance 7 9 t208084)
theorem t184648_ok : checkTreeNode 11 72 13 [1,9,2,0,4,3,0,5,8,6] [] [] t184648 = true := by
  dsimp only [t184648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208084_ok]
  decide +kernel
def t152613 : CertTree := (.conflictDup 6 8 8 10)
theorem t152613_ok : checkTreeNode 11 72 12 [1,6,2,0,0,3,11,4,10,5] [] [] t152613 = true := by
  decide +kernel
def t152612 : CertTree := (.conflictDup 4 6 7 9)
theorem t152612_ok : checkTreeNode 11 72 12 [1,6,2,0,11,3,0,4,10,5] [] [] t152612 = true := by
  decide +kernel
def t152611 : CertTree := (.conflictDup 1 4 7 10)
theorem t152611_ok : checkTreeNode 11 72 12 [1,6,2,11,0,3,0,4,10,5] [] [] t152611 = true := by
  decide +kernel
def t152610 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t152610_ok : checkTreeNode 11 72 12 [1,6,2,0,0,3,0,4,10,5] [11] [] t152610 = true := by
  decide +kernel
def t152609 : CertTree := (.branch false t184657 [(3,t184658),(6,t184659)])
theorem t152609_ok : checkTreeNode 11 72 12 [1,6,2,0,10,3,0,4,11,5] [] [] t152609 = true := by
  dsimp only [t152609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184657_ok,t184658_ok,t184659_ok]
  decide +kernel
def t152608 : CertTree := (.branch false t184654 [(3,t184655),(8,t184656)])
theorem t152608_ok : checkTreeNode 11 72 12 [1,6,2,0,10,3,11,4,0,5] [] [] t152608 = true := by
  dsimp only [t152608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184654_ok,t184655_ok,t184656_ok]
  decide +kernel
def t152607 : CertTree := (.conflictDup 2 4 4 6)
theorem t152607_ok : checkTreeNode 11 72 12 [1,6,2,11,10,3,0,4,0,5] [] [] t152607 = true := by
  decide +kernel
def t152606 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152606_ok : checkTreeNode 11 72 12 [1,6,2,0,10,3,0,4,0,5] [11] [] t152606 = true := by
  decide +kernel
def t152605 : CertTree := (.advance 0 3 t184653)
theorem t152605_ok : checkTreeNode 11 72 12 [1,9,2,0,4,3,0,6,8,5] [] [] t152605 = true := by
  dsimp only [t152605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184653_ok]
  decide +kernel
def t152604 : CertTree := (.branch false t184649 [(3,t184650),(6,t184651),(8,t184652)])
theorem t152604_ok : checkTreeNode 11 72 12 [1,8,2,0,4,3,0,6,0,5] [] [] t152604 = true := by
  dsimp only [t152604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184649_ok,t184650_ok,t184651_ok,t184652_ok]
  decide +kernel
def t152603 : CertTree := (.advance 0 3 t184648)
theorem t152603_ok : checkTreeNode 11 72 12 [1,9,2,0,4,3,0,5,8,6] [] [] t152603 = true := by
  dsimp only [t152603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184648_ok]
  decide +kernel
def t114490 : CertTree := (.branch false t152610 [(3,t152611),(4,t152612),(6,t152613)])
theorem t114490_ok : checkTreeNode 11 72 11 [1,6,2,0,0,3,0,4,10,5] [] [] t114490 = true := by
  dsimp only [t114490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152610_ok,t152611_ok,t152612_ok,t152613_ok]
  decide +kernel
def t114489 : CertTree := (.dual 10001 [(1667,p 0x54a4a06922106),(3333,p 0x94a46922106)] [])
theorem t114489_ok : checkTreeNode 11 72 11 [1,6,2,0,0,3,10,4,0,5] [] [] t114489 = true := by
  decide +kernel
def t114488 : CertTree := (.branch false t152606 [(3,t152607),(6,t152608),(8,t152609)])
theorem t114488_ok : checkTreeNode 11 72 11 [1,6,2,0,10,3,0,4,0,5] [] [] t114488 = true := by
  dsimp only [t114488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152606_ok,t152607_ok,t152608_ok,t152609_ok]
  decide +kernel
def t114487 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t114487_ok : checkTreeNode 11 72 11 [1,6,2,10,0,3,0,4,0,5] [] [] t114487 = true := by
  decide +kernel
def t114486 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t114486_ok : checkTreeNode 11 72 11 [1,6,2,0,0,3,0,4,0,5] [10] [] t114486 = true := by
  decide +kernel
def t114485 : CertTree := (.advance 1 3 t152605)
theorem t114485_ok : checkTreeNode 11 72 11 [1,9,2,0,4,3,0,6,8,5] [] [] t114485 = true := by
  dsimp only [t114485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152605_ok]
  decide +kernel
def t114484 : CertTree := (.advance 0 3 t152604)
theorem t114484_ok : checkTreeNode 11 72 11 [1,8,2,0,4,3,0,6,0,5] [] [] t114484 = true := by
  dsimp only [t114484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152604_ok]
  decide +kernel
def t114483 : CertTree := (.advance 1 3 t152603)
theorem t114483_ok : checkTreeNode 11 72 11 [1,9,2,0,4,3,0,5,8,6] [] [] t114483 = true := by
  dsimp only [t114483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152603_ok]
  decide +kernel
def t75688 : CertTree := (.branch false t114486 [(3,t114487),(4,t114488),(6,t114489),(8,t114490)])
theorem t75688_ok : checkTreeNode 11 72 10 [1,6,2,0,0,3,0,4,0,5] [] [] t75688 = true := by
  dsimp only [t75688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114486_ok,t114487_ok,t114488_ok,t114489_ok,t114490_ok]
  decide +kernel
def t75687 : CertTree := (.conflictDup 6 8 8 10)
theorem t75687_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,9,4,7,6] [] [] t75687 = true := by
  decide +kernel
def t75686 : CertTree := (.conflictDup 3 6 7 10)
theorem t75686_ok : checkTreeNode 11 72 10 [1,0,2,9,5,3,0,4,7,6] [] [] t75686 = true := by
  decide +kernel
def t75685 : CertTree := (.conflictDup 1 3 7 9)
theorem t75685_ok : checkTreeNode 11 72 10 [1,9,2,0,5,3,0,4,7,6] [] [] t75685 = true := by
  decide +kernel
def t75684 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75684_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,0,4,7,6] [9] [] t75684 = true := by
  decide +kernel
def t75683 : CertTree := (.conflictDup 6 8 8 10)
theorem t75683_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,9,4,6,7] [] [] t75683 = true := by
  decide +kernel
def t75682 : CertTree := (.conflictDup 3 6 7 10)
theorem t75682_ok : checkTreeNode 11 72 10 [1,0,2,9,5,3,0,4,6,7] [] [] t75682 = true := by
  decide +kernel
def t75681 : CertTree := (.conflictDup 0 2 7 9)
theorem t75681_ok : checkTreeNode 11 72 10 [1,9,2,0,5,3,0,4,6,7] [] [] t75681 = true := by
  decide +kernel
def t75680 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75680_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,0,4,6,7] [9] [] t75680 = true := by
  decide +kernel
def t75679 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75679_ok : checkTreeNode 11 72 10 [1,0,2,8,0,3,4,9,6,5] [] [] t75679 = true := by
  decide +kernel
def t75678 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75678_ok : checkTreeNode 11 72 10 [1,0,2,8,9,3,4,0,6,5] [] [] t75678 = true := by
  decide +kernel
def t75677 : CertTree := (.conflictDup 1 3 8 10)
theorem t75677_ok : checkTreeNode 11 72 10 [1,9,2,8,0,3,4,0,6,5] [] [] t75677 = true := by
  decide +kernel
def t75676 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75676_ok : checkTreeNode 11 72 10 [1,0,2,8,0,3,4,0,6,5] [9] [] t75676 = true := by
  decide +kernel
def t75675 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75675_ok : checkTreeNode 11 72 10 [1,0,2,8,0,3,4,9,5,6] [] [] t75675 = true := by
  decide +kernel
def t75674 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75674_ok : checkTreeNode 11 72 10 [1,0,2,8,9,3,4,0,5,6] [] [] t75674 = true := by
  decide +kernel
def t75673 : CertTree := (.conflictDup 1 3 8 10)
theorem t75673_ok : checkTreeNode 11 72 10 [1,9,2,8,0,3,4,0,5,6] [] [] t75673 = true := by
  decide +kernel
def t75672 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75672_ok : checkTreeNode 11 72 10 [1,0,2,8,0,3,4,0,5,6] [9] [] t75672 = true := by
  decide +kernel
def t75671 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(833,p 0xe1882)] [])
theorem t75671_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,9,8,6,5] [] [] t75671 = true := by
  decide +kernel
def t75670 : CertTree := (.conflictDup 2 4 8 10)
theorem t75670_ok : checkTreeNode 11 72 10 [1,0,2,9,4,3,0,8,6,5] [] [] t75670 = true := by
  decide +kernel
def t75669 : CertTree := (.conflictDup 1 3 8 10)
theorem t75669_ok : checkTreeNode 11 72 10 [1,9,2,0,4,3,0,8,6,5] [] [] t75669 = true := by
  decide +kernel
def t75668 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75668_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,0,8,6,5] [9] [] t75668 = true := by
  decide +kernel
def t75667 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(833,p 0xe1882)] [])
theorem t75667_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,9,6,8,5] [] [] t75667 = true := by
  decide +kernel
def t75666 : CertTree := (.conflictDup 3 5 8 10)
theorem t75666_ok : checkTreeNode 11 72 10 [1,0,2,9,4,3,0,6,8,5] [] [] t75666 = true := by
  decide +kernel
def t75665 : CertTree := (.advance 0 2 t114485)
theorem t75665_ok : checkTreeNode 11 72 10 [1,9,2,0,4,3,0,6,8,5] [] [] t75665 = true := by
  dsimp only [t75665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114485_ok]
  decide +kernel
def t75664 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75664_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,0,6,8,5] [9] [] t75664 = true := by
  decide +kernel
def t75663 : CertTree := (.advance 1 3 t114484)
theorem t75663_ok : checkTreeNode 11 72 10 [1,8,2,0,4,3,0,6,0,5] [] [] t75663 = true := by
  dsimp only [t75663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114484_ok]
  decide +kernel
def t75662 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(833,p 0xe1882)] [])
theorem t75662_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,9,8,5,6] [] [] t75662 = true := by
  decide +kernel
def t75661 : CertTree := (.conflictDup 2 4 8 10)
theorem t75661_ok : checkTreeNode 11 72 10 [1,0,2,9,4,3,0,8,5,6] [] [] t75661 = true := by
  decide +kernel
def t75660 : CertTree := (.conflictDup 1 3 8 10)
theorem t75660_ok : checkTreeNode 11 72 10 [1,9,2,0,4,3,0,8,5,6] [] [] t75660 = true := by
  decide +kernel
def t75659 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75659_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,0,8,5,6] [9] [] t75659 = true := by
  decide +kernel
def t75658 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t75658_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,9,6,5,8] [] [] t75658 = true := by
  decide +kernel
def t75657 : CertTree := (.conflictDup 3 5 8 10)
theorem t75657_ok : checkTreeNode 11 72 10 [1,0,2,9,4,3,0,6,5,8] [] [] t75657 = true := by
  decide +kernel
def t75656 : CertTree := (.conflictDup 1 3 7 9)
theorem t75656_ok : checkTreeNode 11 72 10 [1,9,2,0,4,3,0,6,5,8] [] [] t75656 = true := by
  decide +kernel
def t75655 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75655_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,0,6,5,8] [9] [] t75655 = true := by
  decide +kernel
def t75654 : CertTree := (.conflictDup 6 8 8 10)
theorem t75654_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,9,5,8,6] [] [] t75654 = true := by
  decide +kernel
def t75653 : CertTree := (.conflictDup 3 5 7 9)
theorem t75653_ok : checkTreeNode 11 72 10 [1,0,2,9,4,3,0,5,8,6] [] [] t75653 = true := by
  decide +kernel
def t75652 : CertTree := (.advance 0 2 t114483)
theorem t75652_ok : checkTreeNode 11 72 10 [1,9,2,0,4,3,0,5,8,6] [] [] t75652 = true := by
  dsimp only [t75652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114483_ok]
  decide +kernel
def t75651 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75651_ok : checkTreeNode 11 72 10 [1,0,2,0,4,3,0,5,8,6] [9] [] t75651 = true := by
  decide +kernel
def t42749 : CertTree := (.conflictDup 6 8 8 10)
theorem t42749_ok : checkTreeNode 11 72 9 [1,0,2,0,6,3,8,4,7,5] [] [] t42749 = true := by
  decide +kernel
def t42748 : CertTree := (.conflictDup 2 5 7 10)
theorem t42748_ok : checkTreeNode 11 72 9 [1,0,2,8,6,3,0,4,7,5] [] [] t42748 = true := by
  decide +kernel
def t42747 : CertTree := (.conflictDup 0 3 7 9)
theorem t42747_ok : checkTreeNode 11 72 9 [1,8,2,0,6,3,0,4,7,5] [] [] t42747 = true := by
  decide +kernel
def t42746 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42746_ok : checkTreeNode 11 72 9 [1,0,2,0,6,3,0,4,7,5] [8] [] t42746 = true := by
  decide +kernel
def t42745 : CertTree := (.advance 0 3 t75688)
theorem t42745_ok : checkTreeNode 11 72 9 [1,6,2,0,0,3,0,4,0,5] [] [] t42745 = true := by
  dsimp only [t42745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75688_ok]
  decide +kernel
def t42744 : CertTree := (.conflictDup 5 7 8 10)
theorem t42744_ok : checkTreeNode 11 72 9 [1,0,2,0,7,3,8,4,5,6] [] [] t42744 = true := by
  decide +kernel
def t42743 : CertTree := (.conflictDup 3 5 7 10)
theorem t42743_ok : checkTreeNode 11 72 9 [1,0,2,8,7,3,0,4,5,6] [] [] t42743 = true := by
  decide +kernel
def t42742 : CertTree := (.conflictDup 0 3 8 10)
theorem t42742_ok : checkTreeNode 11 72 9 [1,8,2,0,7,3,0,4,5,6] [] [] t42742 = true := by
  decide +kernel
def t42741 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42741_ok : checkTreeNode 11 72 9 [1,0,2,0,7,3,0,4,5,6] [8] [] t42741 = true := by
  decide +kernel
def t42740 : CertTree := (.branch false t75684 [(1,t75685),(3,t75686),(6,t75687)])
theorem t42740_ok : checkTreeNode 11 72 9 [1,0,2,0,5,3,0,4,7,6] [] [] t42740 = true := by
  dsimp only [t42740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75684_ok,t75685_ok,t75686_ok,t75687_ok]
  decide +kernel
def t42739 : CertTree := (.branch false t75680 [(1,t75681),(3,t75682),(6,t75683)])
theorem t42739_ok : checkTreeNode 11 72 9 [1,0,2,0,5,3,0,4,6,7] [] [] t42739 = true := by
  dsimp only [t42739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75680_ok,t75681_ok,t75682_ok,t75683_ok]
  decide +kernel
def t42738 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t42738_ok : checkTreeNode 11 72 9 [1,0,2,0,0,3,4,8,6,5] [] [] t42738 = true := by
  decide +kernel
def t42737 : CertTree := (.conflictDup 4 6 8 10)
theorem t42737_ok : checkTreeNode 11 72 9 [1,0,2,0,8,3,4,0,6,5] [] [] t42737 = true := by
  decide +kernel
def t42736 : CertTree := (.branch false t75676 [(1,t75677),(4,t75678),(7,t75679)])
theorem t42736_ok : checkTreeNode 11 72 9 [1,0,2,8,0,3,4,0,6,5] [] [] t42736 = true := by
  dsimp only [t42736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75676_ok,t75677_ok,t75678_ok,t75679_ok]
  decide +kernel
def t42735 : CertTree := (.conflictDup 0 3 8 10)
theorem t42735_ok : checkTreeNode 11 72 9 [1,8,2,0,0,3,4,0,6,5] [] [] t42735 = true := by
  decide +kernel
def t42734 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t42734_ok : checkTreeNode 11 72 9 [1,0,2,0,0,3,4,0,6,5] [8] [] t42734 = true := by
  decide +kernel
def t42733 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t42733_ok : checkTreeNode 11 72 9 [1,0,2,0,0,3,4,8,5,6] [] [] t42733 = true := by
  decide +kernel
def t42732 : CertTree := (.conflictDup 4 6 8 10)
theorem t42732_ok : checkTreeNode 11 72 9 [1,0,2,0,8,3,4,0,5,6] [] [] t42732 = true := by
  decide +kernel
def t42731 : CertTree := (.branch false t75672 [(1,t75673),(4,t75674),(7,t75675)])
theorem t42731_ok : checkTreeNode 11 72 9 [1,0,2,8,0,3,4,0,5,6] [] [] t42731 = true := by
  dsimp only [t42731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75672_ok,t75673_ok,t75674_ok,t75675_ok]
  decide +kernel
def t42730 : CertTree := (.conflictDup 0 3 8 10)
theorem t42730_ok : checkTreeNode 11 72 9 [1,8,2,0,0,3,4,0,5,6] [] [] t42730 = true := by
  decide +kernel
def t42729 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t42729_ok : checkTreeNode 11 72 9 [1,0,2,0,0,3,4,0,5,6] [8] [] t42729 = true := by
  decide +kernel
def t42728 : CertTree := (.branch false t75668 [(1,t75669),(3,t75670),(6,t75671)])
theorem t42728_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,8,6,5] [] [] t42728 = true := by
  dsimp only [t42728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75668_ok,t75669_ok,t75670_ok,t75671_ok]
  decide +kernel
def t42727 : CertTree := (.conflictDup 5 7 8 10)
theorem t42727_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,8,0,6,5] [] [] t42727 = true := by
  decide +kernel
def t42726 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t42726_ok : checkTreeNode 11 72 9 [1,0,2,8,4,3,0,0,6,5] [] [] t42726 = true := by
  decide +kernel
def t42725 : CertTree := (.conflictDup 0 3 8 10)
theorem t42725_ok : checkTreeNode 11 72 9 [1,8,2,0,4,3,0,0,6,5] [] [] t42725 = true := by
  decide +kernel
def t42724 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42724_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,0,6,5] [8] [] t42724 = true := by
  decide +kernel
def t42723 : CertTree := (.branch false t75664 [(1,t75665),(3,t75666),(6,t75667)])
theorem t42723_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,6,8,5] [] [] t42723 = true := by
  dsimp only [t42723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75664_ok,t75665_ok,t75666_ok,t75667_ok]
  decide +kernel
def t42722 : CertTree := (.dual 13 [(1,p 0x54a4a0524e292614928f1c831a2882),(1,p 0x29290e1882)] [])
theorem t42722_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,8,6,0,5] [] [] t42722 = true := by
  decide +kernel
def t42721 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t42721_ok : checkTreeNode 11 72 9 [1,0,2,8,4,3,0,6,0,5] [] [] t42721 = true := by
  decide +kernel
def t42720 : CertTree := (.advance 0 2 t75663)
theorem t42720_ok : checkTreeNode 11 72 9 [1,8,2,0,4,3,0,6,0,5] [] [] t42720 = true := by
  dsimp only [t42720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75663_ok]
  decide +kernel
def t42719 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t42719_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,6,0,5] [8] [] t42719 = true := by
  decide +kernel
def t42718 : CertTree := (.branch false t75659 [(1,t75660),(3,t75661),(6,t75662)])
theorem t42718_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,8,5,6] [] [] t42718 = true := by
  dsimp only [t42718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75659_ok,t75660_ok,t75661_ok,t75662_ok]
  decide +kernel
def t42717 : CertTree := (.conflictDup 5 7 8 10)
theorem t42717_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,8,0,5,6] [] [] t42717 = true := by
  decide +kernel
def t42716 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t42716_ok : checkTreeNode 11 72 9 [1,0,2,8,4,3,0,0,5,6] [] [] t42716 = true := by
  decide +kernel
def t42715 : CertTree := (.conflictDup 0 3 8 10)
theorem t42715_ok : checkTreeNode 11 72 9 [1,8,2,0,4,3,0,0,5,6] [] [] t42715 = true := by
  decide +kernel
def t42714 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42714_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,0,5,6] [8] [] t42714 = true := by
  decide +kernel
def t42713 : CertTree := (.branch false t75655 [(1,t75656),(3,t75657),(6,t75658)])
theorem t42713_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,6,5,8] [] [] t42713 = true := by
  dsimp only [t42713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75655_ok,t75656_ok,t75657_ok,t75658_ok]
  decide +kernel
def t42712 : CertTree := (.conflictDup 5 7 7 9)
theorem t42712_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,8,6,5,0] [] [] t42712 = true := by
  decide +kernel
def t42711 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t42711_ok : checkTreeNode 11 72 9 [1,0,2,8,4,3,0,6,5,0] [] [] t42711 = true := by
  decide +kernel
def t42710 : CertTree := (.conflictDup 0 3 7 9)
theorem t42710_ok : checkTreeNode 11 72 9 [1,8,2,0,4,3,0,6,5,0] [] [] t42710 = true := by
  decide +kernel
def t42709 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t42709_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,6,5,0] [8] [] t42709 = true := by
  decide +kernel
def t42708 : CertTree := (.branch false t75651 [(1,t75652),(3,t75653),(6,t75654)])
theorem t42708_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,5,8,6] [] [] t42708 = true := by
  dsimp only [t42708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75651_ok,t75652_ok,t75653_ok,t75654_ok]
  decide +kernel
def t42707 : CertTree := (.dual 13 [(1,p 0x54a4a0524e292614928f1c831a2882),(1,p 0x29290e1882)] [])
theorem t42707_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,8,5,0,6] [] [] t42707 = true := by
  decide +kernel
def t42706 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t42706_ok : checkTreeNode 11 72 9 [1,0,2,8,4,3,0,5,0,6] [] [] t42706 = true := by
  decide +kernel
def t42705 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t42705_ok : checkTreeNode 11 72 9 [1,8,2,0,4,3,0,5,0,6] [] [] t42705 = true := by
  decide +kernel
def t42704 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t42704_ok : checkTreeNode 11 72 9 [1,0,2,0,4,3,0,5,0,6] [8] [] t42704 = true := by
  decide +kernel
def t20450 : CertTree := (.conflictDup 6 8 8 10)
theorem t20450_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,7,4,6,5] [] [] t20450 = true := by
  decide +kernel
def t20449 : CertTree := (.conflictDup 4 6 7 9)
theorem t20449_ok : checkTreeNode 11 72 8 [1,0,2,0,7,3,0,4,6,5] [] [] t20449 = true := by
  decide +kernel
def t20448 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t20448_ok : checkTreeNode 11 72 8 [1,0,2,7,0,3,0,4,6,5] [] [] t20448 = true := by
  decide +kernel
def t20447 : CertTree := (.conflictDup 0 3 7 9)
theorem t20447_ok : checkTreeNode 11 72 8 [1,7,2,0,0,3,0,4,6,5] [] [] t20447 = true := by
  decide +kernel
def t20446 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20446_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,0,4,6,5] [7] [] t20446 = true := by
  decide +kernel
def t20445 : CertTree := (.branch false t42746 [(1,t42747),(3,t42748),(6,t42749)])
theorem t20445_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,0,4,7,5] [] [] t20445 = true := by
  dsimp only [t20445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42746_ok,t42747_ok,t42748_ok,t42749_ok]
  decide +kernel
def t20444 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20444_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,7,4,0,5] [] [] t20444 = true := by
  decide +kernel
def t20443 : CertTree := (.conflictDup 2 4 4 6)
theorem t20443_ok : checkTreeNode 11 72 8 [1,0,2,7,6,3,0,4,0,5] [] [] t20443 = true := by
  decide +kernel
def t20442 : CertTree := (.conflictDup 1 3 4 6)
theorem t20442_ok : checkTreeNode 11 72 8 [1,7,2,0,6,3,0,4,0,5] [] [] t20442 = true := by
  decide +kernel
def t20441 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20441_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,0,4,0,5] [7] [] t20441 = true := by
  decide +kernel
def t20440 : CertTree := (.advance 1 3 t42745)
theorem t20440_ok : checkTreeNode 11 72 8 [1,6,2,0,0,3,0,4,0,5] [] [] t20440 = true := by
  dsimp only [t20440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42745_ok]
  decide +kernel
def t20439 : CertTree := (.conflictDup 6 8 8 10)
theorem t20439_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,7,4,5,6] [] [] t20439 = true := by
  decide +kernel
def t20438 : CertTree := (.branch false t42741 [(1,t42742),(3,t42743),(6,t42744)])
theorem t20438_ok : checkTreeNode 11 72 8 [1,0,2,0,7,3,0,4,5,6] [] [] t20438 = true := by
  dsimp only [t20438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42741_ok,t42742_ok,t42743_ok,t42744_ok]
  decide +kernel
def t20437 : CertTree := (.conflictDup 2 4 7 9)
theorem t20437_ok : checkTreeNode 11 72 8 [1,0,2,7,0,3,0,4,5,6] [] [] t20437 = true := by
  decide +kernel
def t20436 : CertTree := (.conflictDup 1 3 7 9)
theorem t20436_ok : checkTreeNode 11 72 8 [1,7,2,0,0,3,0,4,5,6] [] [] t20436 = true := by
  decide +kernel
def t20435 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20435_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,0,4,5,6] [7] [] t20435 = true := by
  decide +kernel
def t20434 : CertTree := (.advance 4 6 t42740)
theorem t20434_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,4,7,6] [] [] t20434 = true := by
  dsimp only [t20434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42740_ok]
  decide +kernel
def t20433 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t20433_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,7,4,0,6] [] [] t20433 = true := by
  decide +kernel
def t20432 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t20432_ok : checkTreeNode 11 72 8 [1,0,2,7,5,3,0,4,0,6] [] [] t20432 = true := by
  decide +kernel
def t20431 : CertTree := (.conflictDup 0 2 4 6)
theorem t20431_ok : checkTreeNode 11 72 8 [1,7,2,0,5,3,0,4,0,6] [] [] t20431 = true := by
  decide +kernel
def t20430 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20430_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,4,0,6] [7] [] t20430 = true := by
  decide +kernel
def t20429 : CertTree := (.advance 4 6 t42739)
theorem t20429_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,4,6,7] [] [] t20429 = true := by
  dsimp only [t20429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42739_ok]
  decide +kernel
def t20428 : CertTree := (.conflictDup 5 7 7 9)
theorem t20428_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,7,4,6,0] [] [] t20428 = true := by
  decide +kernel
def t20427 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t20427_ok : checkTreeNode 11 72 8 [1,0,2,7,5,3,0,4,6,0] [] [] t20427 = true := by
  decide +kernel
def t20426 : CertTree := (.conflictDup 0 3 7 9)
theorem t20426_ok : checkTreeNode 11 72 8 [1,7,2,0,5,3,0,4,6,0] [] [] t20426 = true := by
  decide +kernel
def t20425 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t20425_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,4,6,0] [7] [] t20425 = true := by
  decide +kernel
def t20424 : CertTree := (.branch false t42734 [(1,t42735),(3,t42736),(4,t42737),(7,t42738)])
theorem t20424_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,4,0,6,5] [] [] t20424 = true := by
  dsimp only [t20424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42734_ok,t42735_ok,t42736_ok,t42737_ok,t42738_ok]
  decide +kernel
def t20423 : CertTree := (.branch false t42729 [(1,t42730),(3,t42731),(4,t42732),(7,t42733)])
theorem t20423_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,4,0,5,6] [] [] t20423 = true := by
  dsimp only [t20423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42729_ok,t42730_ok,t42731_ok,t42732_ok,t42733_ok]
  decide +kernel
def t20422 : CertTree := (.branch false t42724 [(1,t42725),(3,t42726),(6,t42727),(7,t42728)])
theorem t20422_ok : checkTreeNode 11 72 8 [1,0,2,0,4,3,0,0,6,5] [] [] t20422 = true := by
  dsimp only [t20422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42724_ok,t42725_ok,t42726_ok,t42727_ok,t42728_ok]
  decide +kernel
def t20421 : CertTree := (.branch false t42719 [(1,t42720),(3,t42721),(6,t42722),(8,t42723)])
theorem t20421_ok : checkTreeNode 11 72 8 [1,0,2,0,4,3,0,6,0,5] [] [] t20421 = true := by
  dsimp only [t20421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42719_ok,t42720_ok,t42721_ok,t42722_ok,t42723_ok]
  decide +kernel
def t20420 : CertTree := (.branch false t42714 [(1,t42715),(3,t42716),(6,t42717),(7,t42718)])
theorem t20420_ok : checkTreeNode 11 72 8 [1,0,2,0,4,3,0,0,5,6] [] [] t20420 = true := by
  dsimp only [t20420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42714_ok,t42715_ok,t42716_ok,t42717_ok,t42718_ok]
  decide +kernel
def t20419 : CertTree := (.branch false t42709 [(1,t42710),(3,t42711),(6,t42712),(9,t42713)])
theorem t20419_ok : checkTreeNode 11 72 8 [1,0,2,0,4,3,0,6,5,0] [] [] t20419 = true := by
  dsimp only [t20419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42709_ok,t42710_ok,t42711_ok,t42712_ok,t42713_ok]
  decide +kernel
def t20418 : CertTree := (.branch false t42704 [(1,t42705),(3,t42706),(6,t42707),(8,t42708)])
theorem t20418_ok : checkTreeNode 11 72 8 [1,0,2,0,4,3,0,5,0,6] [] [] t20418 = true := by
  dsimp only [t20418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42704_ok,t42705_ok,t42706_ok,t42707_ok,t42708_ok]
  decide +kernel
def t7364 : CertTree := (.branch false t20446 [(1,t20447),(3,t20448),(4,t20449),(6,t20450)])
theorem t7364_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,4,6,5] [] [] t7364 = true := by
  dsimp only [t7364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20446_ok,t20447_ok,t20448_ok,t20449_ok,t20450_ok]
  decide +kernel
def t7363 : CertTree := (.dual 10001 [(455,p 0xa94940a49c524c44f1883162882),(454,p 0xa94940a49c524c44d1483122082),(909,p 0x2a4a5034910830e1882)] [])
theorem t7363_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,6,4,0,5] [] [] t7363 = true := by
  decide +kernel
def t7362 : CertTree := (.branch false t20441 [(1,t20442),(3,t20443),(6,t20444),(8,t20445)])
theorem t7362_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,0,4,0,5] [] [] t7362 = true := by
  dsimp only [t7362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20441_ok,t20442_ok,t20443_ok,t20444_ok,t20445_ok]
  decide +kernel
def t7361 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t7361_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,0,4,0,5] [] [] t7361 = true := by
  decide +kernel
def t7360 : CertTree := (.advance 0 2 t20440)
theorem t7360_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,0,4,0,5] [] [] t7360 = true := by
  dsimp only [t7360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20440_ok]
  decide +kernel
def t7359 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t7359_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,4,0,5] [6] [] t7359 = true := by
  decide +kernel
def t7358 : CertTree := (.branch false t20435 [(1,t20436),(3,t20437),(4,t20438),(6,t20439)])
theorem t7358_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,4,5,6] [] [] t7358 = true := by
  dsimp only [t7358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20435_ok,t20436_ok,t20437_ok,t20438_ok,t20439_ok]
  decide +kernel
def t7357 : CertTree := (.conflictDup 5 7 7 9)
theorem t7357_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,6,4,5,0] [] [] t7357 = true := by
  decide +kernel
def t7356 : CertTree := (.conflictDup 4 6 7 9)
theorem t7356_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,0,4,5,0] [] [] t7356 = true := by
  decide +kernel
def t7355 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7355_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,0,4,5,0] [] [] t7355 = true := by
  decide +kernel
def t7354 : CertTree := (.conflictDup 0 3 7 9)
theorem t7354_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,0,4,5,0] [] [] t7354 = true := by
  decide +kernel
def t7353 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t7353_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,4,5,0] [6] [] t7353 = true := by
  decide +kernel
def t7352 : CertTree := (.branch false t20430 [(1,t20431),(3,t20432),(6,t20433),(8,t20434)])
theorem t7352_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,4,0,6] [] [] t7352 = true := by
  dsimp only [t7352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20430_ok,t20431_ok,t20432_ok,t20433_ok,t20434_ok]
  decide +kernel
def t7351 : CertTree := (.branch false t20425 [(1,t20426),(3,t20427),(6,t20428),(9,t20429)])
theorem t7351_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,4,6,0] [] [] t7351 = true := by
  dsimp only [t7351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20425_ok,t20426_ok,t20427_ok,t20428_ok,t20429_ok]
  decide +kernel
def t7350 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t7350_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,6,4,0,0] [] [] t7350 = true := by
  decide +kernel
def t7349 : CertTree := (.conflictDup 2 4 4 6)
theorem t7349_ok : checkTreeNode 11 72 7 [1,0,2,6,5,3,0,4,0,0] [] [] t7349 = true := by
  decide +kernel
def t7348 : CertTree := (.conflictDup 1 3 4 6)
theorem t7348_ok : checkTreeNode 11 72 7 [1,6,2,0,5,3,0,4,0,0] [] [] t7348 = true := by
  decide +kernel
def t7347 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t7347_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,4,0,0] [6] [] t7347 = true := by
  decide +kernel
def t7346 : CertTree := (.advance 5 7 t20424)
theorem t7346_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,4,0,6,5] [] [] t7346 = true := by
  dsimp only [t7346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20424_ok]
  decide +kernel
def t7345 : CertTree := (.dual 10001 [(455,p 0xa94940a49c524c44f1883162882),(454,p 0xa94940a49c524c44d1483122082),(909,p 0x2a4a5034910830e1882)] [])
theorem t7345_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,4,6,0,5] [] [] t7345 = true := by
  decide +kernel
def t7344 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x55121070e1882),(1428,p 0x4a52)] [])
theorem t7344_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,4,0,0,5] [] [] t7344 = true := by
  decide +kernel
def t7343 : CertTree := (.dual 10003 [(192,p 0xaaa520e29061e39481ca31a3082),(834,p 0xaaa520e29061e39481ca3122082),(769,p 0x1521080e1882),(256,p 0x4a52)] [])
theorem t7343_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,4,0,0,5] [] [] t7343 = true := by
  decide +kernel
def t7342 : CertTree := (.conflictDup 0 2 5 7)
theorem t7342_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,4,0,0,5] [] [] t7342 = true := by
  decide +kernel
def t7341 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t7341_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,4,0,0,5] [6] [] t7341 = true := by
  decide +kernel
def t7340 : CertTree := (.advance 5 7 t20423)
theorem t7340_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,4,0,5,6] [] [] t7340 = true := by
  dsimp only [t7340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20423_ok]
  decide +kernel
def t7339 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7339_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,4,6,5,0] [] [] t7339 = true := by
  decide +kernel
def t7338 : CertTree := (.dual 9998 [(714,p 0x1529492a520e290614828f1c831a3082),(1429,p 0x529421080a1082)] [])
theorem t7338_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,4,0,5,0] [] [] t7338 = true := by
  decide +kernel
def t7337 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(2,p 0xa5281084)] [])
theorem t7337_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,4,0,5,0] [] [] t7337 = true := by
  decide +kernel
def t7336 : CertTree := (.conflictDup 0 2 5 7)
theorem t7336_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,4,0,5,0] [] [] t7336 = true := by
  decide +kernel
def t7335 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7335_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,4,0,5,0] [6] [] t7335 = true := by
  decide +kernel
def t7334 : CertTree := (.advance 4 6 t20422)
theorem t7334_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,0,6,5] [] [] t7334 = true := by
  dsimp only [t7334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20422_ok]
  decide +kernel
def t7333 : CertTree := (.advance 4 6 t20421)
theorem t7333_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,6,0,5] [] [] t7333 = true := by
  dsimp only [t7333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20421_ok]
  decide +kernel
def t7332 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t7332_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,6,0,0,5] [] [] t7332 = true := by
  decide +kernel
def t7331 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t7331_ok : checkTreeNode 11 72 7 [1,0,2,6,4,3,0,0,0,5] [] [] t7331 = true := by
  decide +kernel
def t7330 : CertTree := (.conflictDup 0 2 4 6)
theorem t7330_ok : checkTreeNode 11 72 7 [1,6,2,0,4,3,0,0,0,5] [] [] t7330 = true := by
  decide +kernel
def t7329 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t7329_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,0,0,5] [6] [] t7329 = true := by
  decide +kernel
def t7328 : CertTree := (.advance 4 6 t20420)
theorem t7328_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,0,5,6] [] [] t7328 = true := by
  dsimp only [t7328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20420_ok]
  decide +kernel
def t7327 : CertTree := (.advance 4 6 t20419)
theorem t7327_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,6,5,0] [] [] t7327 = true := by
  dsimp only [t7327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20419_ok]
  decide +kernel
def t7326 : CertTree := (.dual 9998 [(714,p 0x1529492a520e290614828f1c831a3082),(1429,p 0x529421080a1082)] [])
theorem t7326_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,6,0,5,0] [] [] t7326 = true := by
  decide +kernel
def t7325 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t7325_ok : checkTreeNode 11 72 7 [1,0,2,6,4,3,0,0,5,0] [] [] t7325 = true := by
  decide +kernel
def t7324 : CertTree := (.conflictDup 0 2 4 6)
theorem t7324_ok : checkTreeNode 11 72 7 [1,6,2,0,4,3,0,0,5,0] [] [] t7324 = true := by
  decide +kernel
def t7323 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t7323_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,0,5,0] [6] [] t7323 = true := by
  decide +kernel
def t7322 : CertTree := (.advance 4 6 t20418)
theorem t7322_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,5,0,6] [] [] t7322 = true := by
  dsimp only [t7322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20418_ok]
  decide +kernel
def t7321 : CertTree := (.dual 10002 [(455,p 0x15294914a41528e612728d18831a3082),(454,p 0x15294914a41524e612728d1883162882),(455,p 0x2a52921ce70e1882),(5000,p 0x5294)] [])
theorem t7321_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,5,6,0] [] [] t7321 = true := by
  decide +kernel
def t7320 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t7320_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,6,5,0,0] [] [] t7320 = true := by
  decide +kernel
def t7319 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t7319_ok : checkTreeNode 11 72 7 [1,0,2,6,4,3,0,5,0,0] [] [] t7319 = true := by
  decide +kernel
def t7318 : CertTree := (.conflictDup 0 2 4 6)
theorem t7318_ok : checkTreeNode 11 72 7 [1,6,2,0,4,3,0,5,0,0] [] [] t7318 = true := by
  decide +kernel
def t7317 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t7317_ok : checkTreeNode 11 72 7 [1,0,2,0,4,3,0,5,0,0] [6] [] t7317 = true := by
  decide +kernel
def t2094 : CertTree := (.branch false t7359 [(1,t7360),(3,t7361),(4,t7362),(6,t7363),(8,t7364)])
theorem t2094_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,4,0,5] [] [] t2094 = true := by
  dsimp only [t2094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7359_ok,t7360_ok,t7361_ok,t7362_ok,t7363_ok,t7364_ok]
  decide +kernel
def t2093 : CertTree := (.branch false t7353 [(1,t7354),(3,t7355),(4,t7356),(6,t7357),(9,t7358)])
theorem t2093_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,4,5,0] [] [] t2093 = true := by
  dsimp only [t2093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7353_ok,t7354_ok,t7355_ok,t7356_ok,t7357_ok,t7358_ok]
  decide +kernel
def t2092 : CertTree := (.dual 10000 [(714,p 0x2aa94940a49c524c44f1c83122082),(1429,p 0x2a525234910830e1882),(1428,p 0x2a4a52)] [])
theorem t2092_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,5,4,0,0] [] [] t2092 = true := by
  decide +kernel
def t2091 : CertTree := (.branch false t7347 [(1,t7348),(3,t7349),(6,t7350),(8,t7351),(9,t7352)])
theorem t2091_ok : checkTreeNode 11 72 6 [1,0,2,0,5,3,0,4,0,0] [] [] t2091 = true := by
  dsimp only [t2091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7347_ok,t7348_ok,t7349_ok,t7350_ok,t7351_ok,t7352_ok]
  decide +kernel
def t2090 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2090_ok : checkTreeNode 11 72 6 [1,0,2,5,0,3,0,4,0,0] [] [] t2090 = true := by
  decide +kernel
def t2089 : CertTree := (.dual 80 [(1,p 0x2aa94941324e62268c41862083102),(4,p 0x2aa94941120e61a68c41842082102),(14,p 0xaaa4a504483986922106),(8,p 0x55325281a2108),(29,p 0x5294)] [])
theorem t2089_ok : checkTreeNode 11 72 6 [1,5,2,0,0,3,0,4,0,0] [] [] t2089 = true := by
  decide +kernel
def t2088 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t2088_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,4,0,0] [5] [] t2088 = true := by
  decide +kernel
def t2087 : CertTree := (.branch false t7341 [(1,t7342),(3,t7343),(4,t7344),(7,t7345),(8,t7346)])
theorem t2087_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,4,0,0,5] [] [] t2087 = true := by
  dsimp only [t2087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7341_ok,t7342_ok,t7343_ok,t7344_ok,t7345_ok,t7346_ok]
  decide +kernel
def t2086 : CertTree := (.branch false t7335 [(1,t7336),(3,t7337),(4,t7338),(7,t7339),(9,t7340)])
theorem t2086_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,4,0,5,0] [] [] t2086 = true := by
  dsimp only [t2086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7335_ok,t7336_ok,t7337_ok,t7338_ok,t7339_ok,t7340_ok]
  decide +kernel
def t2085 : CertTree := (.dual 10000 [(714,p 0x2aa94940a49c524c44f1c83122082),(1429,p 0x2a525234910830e1882),(1428,p 0x2a4a52)] [])
theorem t2085_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,4,5,0,0] [] [] t2085 = true := by
  decide +kernel
def t2084 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2084_ok : checkTreeNode 11 72 6 [1,0,2,0,5,3,4,0,0,0] [] [] t2084 = true := by
  decide +kernel
def t2083 : CertTree := (.conflictDup 2 4 5 7)
theorem t2083_ok : checkTreeNode 11 72 6 [1,0,2,5,0,3,4,0,0,0] [] [] t2083 = true := by
  decide +kernel
def t2082 : CertTree := (.conflictDup 1 3 5 7)
theorem t2082_ok : checkTreeNode 11 72 6 [1,5,2,0,0,3,4,0,0,0] [] [] t2082 = true := by
  decide +kernel
def t2081 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f1883162882),(2,p 0x55554a41c420c3cd1483122082),(2,p 0x2aa94840d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t2081_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,4,0,0,0] [5] [] t2081 = true := by
  decide +kernel
def t2080 : CertTree := (.branch false t7329 [(1,t7330),(3,t7331),(6,t7332),(7,t7333),(8,t7334)])
theorem t2080_ok : checkTreeNode 11 72 6 [1,0,2,0,4,3,0,0,0,5] [] [] t2080 = true := by
  dsimp only [t2080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7329_ok,t7330_ok,t7331_ok,t7332_ok,t7333_ok,t7334_ok]
  decide +kernel
def t2079 : CertTree := (.branch false t7323 [(1,t7324),(3,t7325),(6,t7326),(7,t7327),(9,t7328)])
theorem t2079_ok : checkTreeNode 11 72 6 [1,0,2,0,4,3,0,0,5,0] [] [] t2079 = true := by
  dsimp only [t2079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7323_ok,t7324_ok,t7325_ok,t7326_ok,t7327_ok,t7328_ok]
  decide +kernel
def t2078 : CertTree := (.branch false t7317 [(1,t7318),(3,t7319),(6,t7320),(8,t7321),(9,t7322)])
theorem t2078_ok : checkTreeNode 11 72 6 [1,0,2,0,4,3,0,5,0,0] [] [] t2078 = true := by
  dsimp only [t2078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7317_ok,t7318_ok,t7319_ok,t7320_ok,t7321_ok,t7322_ok]
  decide +kernel
def t2077 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2077_ok : checkTreeNode 11 72 6 [1,0,2,0,4,3,5,0,0,0] [] [] t2077 = true := by
  decide +kernel
def t2076 : CertTree := (.conflictDup 2 4 4 6)
theorem t2076_ok : checkTreeNode 11 72 6 [1,0,2,5,4,3,0,0,0,0] [] [] t2076 = true := by
  decide +kernel
def t2075 : CertTree := (.conflictDup 1 3 4 6)
theorem t2075_ok : checkTreeNode 11 72 6 [1,5,2,0,4,3,0,0,0,0] [] [] t2075 = true := by
  decide +kernel
def t2074 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t2074_ok : checkTreeNode 11 72 6 [1,0,2,0,4,3,0,0,0,0] [5] [] t2074 = true := by
  decide +kernel
def t413 : CertTree := (.branch false t2088 [(1,t2089),(3,t2090),(4,t2091),(6,t2092),(8,t2093),(9,t2094)])
theorem t413_ok : checkTreeNode 11 72 5 [1,0,2,0,0,3,0,4,0,0] [] [] t413 = true := by
  dsimp only [t413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2088_ok,t2089_ok,t2090_ok,t2091_ok,t2092_ok,t2093_ok,t2094_ok]
  decide +kernel
def t412 : CertTree := (.branch false t2081 [(1,t2082),(3,t2083),(4,t2084),(7,t2085),(8,t2086),(9,t2087)])
theorem t412_ok : checkTreeNode 11 72 5 [1,0,2,0,0,3,4,0,0,0] [] [] t412 = true := by
  dsimp only [t412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2081_ok,t2082_ok,t2083_ok,t2084_ok,t2085_ok,t2086_ok,t2087_ok]
  decide +kernel
def t411 : CertTree := (.branch false t2074 [(1,t2075),(3,t2076),(6,t2077),(7,t2078),(8,t2079),(9,t2080)])
theorem t411_ok : checkTreeNode 11 72 5 [1,0,2,0,4,3,0,0,0,0] [] [] t411 = true := by
  dsimp only [t411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2074_ok,t2075_ok,t2076_ok,t2077_ok,t2078_ok,t2079_ok,t2080_ok]
  decide +kernel
end Pure11L72
