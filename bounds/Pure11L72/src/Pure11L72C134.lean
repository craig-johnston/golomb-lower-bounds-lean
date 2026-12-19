import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228838 : CertTree := (.conflictDup 0 4 6 9)
theorem t228838_ok : checkTreeNode 11 72 17 [1,7,3,16,5,4,13,2,12,6] [] [] t228838 = true := by
  decide +kernel
def t228837 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228837_ok : checkTreeNode 11 72 17 [1,7,3,0,5,4,13,2,12,6] [16] [] t228837 = true := by
  decide +kernel
def t226426 : CertTree := (.conflictDup 2 4 6 8)
theorem t226426_ok : checkTreeNode 11 72 16 [1,6,3,14,8,4,15,2,11,5] [] [] t226426 = true := by
  decide +kernel
def t226425 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226425_ok : checkTreeNode 11 72 16 [1,6,3,14,8,4,0,2,11,5] [15] [] t226425 = true := by
  decide +kernel
def t226424 : CertTree := (.branch false t228837 [(3,t228838)])
theorem t226424_ok : checkTreeNode 11 72 16 [1,7,3,0,5,4,13,2,12,6] [] [] t226424 = true := by
  dsimp only [t226424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228837_ok,t228838_ok]
  decide +kernel
def t221616 : CertTree := (.conflictDup 6 8 8 10)
theorem t221616_ok : checkTreeNode 11 72 15 [1,6,3,0,8,4,14,2,11,5] [] [] t221616 = true := by
  decide +kernel
def t221615 : CertTree := (.branch false t226425 [(6,t226426)])
theorem t221615_ok : checkTreeNode 11 72 15 [1,6,3,14,8,4,0,2,11,5] [] [] t221615 = true := by
  dsimp only [t221615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226425_ok,t226426_ok]
  decide +kernel
def t221614 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t221614_ok : checkTreeNode 11 72 15 [1,6,3,0,8,4,0,2,11,5] [14] [] t221614 = true := by
  decide +kernel
def t221613 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221613_ok : checkTreeNode 11 72 15 [1,6,3,0,8,4,11,2,14,5] [] [] t221613 = true := by
  decide +kernel
def t221612 : CertTree := (.conflictDup 2 4 5 8)
theorem t221612_ok : checkTreeNode 11 72 15 [1,6,3,14,8,4,11,2,0,5] [] [] t221612 = true := by
  decide +kernel
def t221611 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221611_ok : checkTreeNode 11 72 15 [1,6,3,0,8,4,11,2,0,5] [14] [] t221611 = true := by
  decide +kernel
def t221610 : CertTree := (.advance 6 8 t226424)
theorem t221610_ok : checkTreeNode 11 72 15 [1,7,3,0,5,4,13,2,12,6] [] [] t221610 = true := by
  dsimp only [t221610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226424_ok]
  decide +kernel
def t221609 : CertTree := (.conflictDup 6 8 8 10)
theorem t221609_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,14,2,11,5] [] [] t221609 = true := by
  decide +kernel
def t221608 : CertTree := (.conflictDup 3 5 7 10)
theorem t221608_ok : checkTreeNode 11 72 15 [1,6,3,14,4,8,0,2,11,5] [] [] t221608 = true := by
  decide +kernel
def t221607 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t221607_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,0,2,11,5] [14] [] t221607 = true := by
  decide +kernel
def t221606 : CertTree := (.conflictDup 5 7 8 10)
theorem t221606_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,11,2,14,5] [] [] t221606 = true := by
  decide +kernel
def t221605 : CertTree := (.conflictDup 2 5 5 8)
theorem t221605_ok : checkTreeNode 11 72 15 [1,6,3,14,4,8,11,2,0,5] [] [] t221605 = true := by
  decide +kernel
def t221604 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221604_ok : checkTreeNode 11 72 15 [1,6,3,0,4,8,11,2,0,5] [14] [] t221604 = true := by
  decide +kernel
def t210574 : CertTree := (.branch false t221614 [(3,t221615),(6,t221616)])
theorem t210574_ok : checkTreeNode 11 72 14 [1,6,3,0,8,4,0,2,11,5] [] [] t210574 = true := by
  dsimp only [t210574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221614_ok,t221615_ok,t221616_ok]
  decide +kernel
def t210573 : CertTree := (.branch false t221611 [(3,t221612),(8,t221613)])
theorem t210573_ok : checkTreeNode 11 72 14 [1,6,3,0,8,4,11,2,0,5] [] [] t210573 = true := by
  dsimp only [t210573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221611_ok,t221612_ok,t221613_ok]
  decide +kernel
def t210572 : CertTree := (.advance 7 9 t221610)
theorem t210572_ok : checkTreeNode 11 72 14 [1,7,3,0,5,4,13,2,12,6] [] [] t210572 = true := by
  dsimp only [t210572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221610_ok]
  decide +kernel
def t210571 : CertTree := (.conflictDup 3 5 8 10)
theorem t210571_ok : checkTreeNode 11 72 14 [1,7,3,13,5,4,0,2,12,6] [] [] t210571 = true := by
  decide +kernel
def t210570 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t210570_ok : checkTreeNode 11 72 14 [1,7,3,0,5,4,0,2,12,6] [13] [] t210570 = true := by
  decide +kernel
def t210569 : CertTree := (.conflictDup 4 7 7 10)
theorem t210569_ok : checkTreeNode 11 72 14 [1,7,3,0,5,4,12,2,13,6] [] [] t210569 = true := by
  decide +kernel
def t210568 : CertTree := (.conflictDup 3 5 5 8)
theorem t210568_ok : checkTreeNode 11 72 14 [1,7,3,13,5,4,12,2,0,6] [] [] t210568 = true := by
  decide +kernel
def t210567 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210567_ok : checkTreeNode 11 72 14 [1,7,3,0,5,4,12,2,0,6] [13] [] t210567 = true := by
  decide +kernel
def t210566 : CertTree := (.branch false t221607 [(3,t221608),(6,t221609)])
theorem t210566_ok : checkTreeNode 11 72 14 [1,6,3,0,4,8,0,2,11,5] [] [] t210566 = true := by
  dsimp only [t210566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221607_ok,t221608_ok,t221609_ok]
  decide +kernel
def t210565 : CertTree := (.branch false t221604 [(3,t221605),(8,t221606)])
theorem t210565_ok : checkTreeNode 11 72 14 [1,6,3,0,4,8,11,2,0,5] [] [] t210565 = true := by
  dsimp only [t210565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221604_ok,t221605_ok,t221606_ok]
  decide +kernel
def t210564 : CertTree := (.conflictDup 5 7 8 10)
theorem t210564_ok : checkTreeNode 11 72 14 [1,7,3,0,4,5,13,2,12,6] [] [] t210564 = true := by
  decide +kernel
def t210563 : CertTree := (.conflictDup 2 5 7 10)
theorem t210563_ok : checkTreeNode 11 72 14 [1,7,3,13,4,5,0,2,12,6] [] [] t210563 = true := by
  decide +kernel
def t210562 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t210562_ok : checkTreeNode 11 72 14 [1,7,3,0,4,5,0,2,12,6] [13] [] t210562 = true := by
  decide +kernel
def t210561 : CertTree := (.conflictDup 5 8 8 10)
theorem t210561_ok : checkTreeNode 11 72 14 [1,7,3,0,4,5,12,2,13,6] [] [] t210561 = true := by
  decide +kernel
def t210560 : CertTree := (.conflictDup 3 5 5 7)
theorem t210560_ok : checkTreeNode 11 72 14 [1,7,3,13,4,5,12,2,0,6] [] [] t210560 = true := by
  decide +kernel
def t210559 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210559_ok : checkTreeNode 11 72 14 [1,7,3,0,4,5,12,2,0,6] [13] [] t210559 = true := by
  decide +kernel
def t189110 : CertTree := (.advance 7 9 t210574)
theorem t189110_ok : checkTreeNode 11 72 13 [1,6,3,0,8,4,0,2,11,5] [] [] t189110 = true := by
  dsimp only [t189110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210574_ok]
  decide +kernel
def t189109 : CertTree := (.advance 6 8 t210573)
theorem t189109_ok : checkTreeNode 11 72 13 [1,6,3,0,8,4,11,2,0,5] [] [] t189109 = true := by
  dsimp only [t189109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210573_ok]
  decide +kernel
def t189108 : CertTree := (.branch false t210570 [(3,t210571),(6,t210572)])
theorem t189108_ok : checkTreeNode 11 72 13 [1,7,3,0,5,4,0,2,12,6] [] [] t189108 = true := by
  dsimp only [t189108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210570_ok,t210571_ok,t210572_ok]
  decide +kernel
def t189107 : CertTree := (.branch false t210567 [(3,t210568),(8,t210569)])
theorem t189107_ok : checkTreeNode 11 72 13 [1,7,3,0,5,4,12,2,0,6] [] [] t189107 = true := by
  dsimp only [t189107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210567_ok,t210568_ok,t210569_ok]
  decide +kernel
def t189106 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t189106_ok : checkTreeNode 11 72 13 [1,7,3,12,5,4,0,2,0,6] [] [] t189106 = true := by
  decide +kernel
def t189105 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t189105_ok : checkTreeNode 11 72 13 [1,7,3,0,5,4,0,2,0,6] [12] [] t189105 = true := by
  decide +kernel
def t189104 : CertTree := (.advance 7 9 t210566)
theorem t189104_ok : checkTreeNode 11 72 13 [1,6,3,0,4,8,0,2,11,5] [] [] t189104 = true := by
  dsimp only [t189104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210566_ok]
  decide +kernel
def t189103 : CertTree := (.advance 6 8 t210565)
theorem t189103_ok : checkTreeNode 11 72 13 [1,6,3,0,4,8,11,2,0,5] [] [] t189103 = true := by
  dsimp only [t189103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210565_ok]
  decide +kernel
def t189102 : CertTree := (.branch false t210562 [(3,t210563),(6,t210564)])
theorem t189102_ok : checkTreeNode 11 72 13 [1,7,3,0,4,5,0,2,12,6] [] [] t189102 = true := by
  dsimp only [t189102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210562_ok,t210563_ok,t210564_ok]
  decide +kernel
def t189101 : CertTree := (.branch false t210559 [(3,t210560),(8,t210561)])
theorem t189101_ok : checkTreeNode 11 72 13 [1,7,3,0,4,5,12,2,0,6] [] [] t189101 = true := by
  dsimp only [t189101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210559_ok,t210560_ok,t210561_ok]
  decide +kernel
def t189100 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t189100_ok : checkTreeNode 11 72 13 [1,7,3,12,4,5,0,2,0,6] [] [] t189100 = true := by
  decide +kernel
def t189099 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t189099_ok : checkTreeNode 11 72 13 [1,7,3,0,4,5,0,2,0,6] [12] [] t189099 = true := by
  decide +kernel
def t158892 : CertTree := (.advance 4 6 t189110)
theorem t158892_ok : checkTreeNode 11 72 12 [1,6,3,0,8,4,0,2,11,5] [] [] t158892 = true := by
  dsimp only [t158892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189110_ok]
  decide +kernel
def t158891 : CertTree := (.advance 4 6 t189109)
theorem t158891_ok : checkTreeNode 11 72 12 [1,6,3,0,8,4,11,2,0,5] [] [] t158891 = true := by
  dsimp only [t158891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189109_ok]
  decide +kernel
def t158890 : CertTree := (.dual 5 [(1,p 0x1529282641cc)] [])
theorem t158890_ok : checkTreeNode 11 72 12 [1,6,3,11,8,4,0,2,0,5] [] [] t158890 = true := by
  decide +kernel
def t158889 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158889_ok : checkTreeNode 11 72 12 [1,6,3,0,8,4,0,2,0,5] [11] [] t158889 = true := by
  decide +kernel
def t158888 : CertTree := (.branch false t189105 [(3,t189106),(6,t189107),(8,t189108)])
theorem t158888_ok : checkTreeNode 11 72 12 [1,7,3,0,5,4,0,2,0,6] [] [] t158888 = true := by
  dsimp only [t158888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189105_ok,t189106_ok,t189107_ok,t189108_ok]
  decide +kernel
def t158887 : CertTree := (.advance 4 6 t189104)
theorem t158887_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,0,2,11,5] [] [] t158887 = true := by
  dsimp only [t158887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189104_ok]
  decide +kernel
def t158886 : CertTree := (.advance 4 6 t189103)
theorem t158886_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,11,2,0,5] [] [] t158886 = true := by
  dsimp only [t158886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189103_ok]
  decide +kernel
def t158885 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t158885_ok : checkTreeNode 11 72 12 [1,6,3,11,4,8,0,2,0,5] [] [] t158885 = true := by
  decide +kernel
def t158884 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158884_ok : checkTreeNode 11 72 12 [1,6,3,0,4,8,0,2,0,5] [11] [] t158884 = true := by
  decide +kernel
def t158883 : CertTree := (.branch false t189099 [(3,t189100),(6,t189101),(8,t189102)])
theorem t158883_ok : checkTreeNode 11 72 12 [1,7,3,0,4,5,0,2,0,6] [] [] t158883 = true := by
  dsimp only [t158883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189099_ok,t189100_ok,t189101_ok,t189102_ok]
  decide +kernel
def t122162 : CertTree := (.branch false t158889 [(3,t158890),(6,t158891),(8,t158892)])
theorem t122162_ok : checkTreeNode 11 72 11 [1,6,3,0,8,4,0,2,0,5] [] [] t122162 = true := by
  dsimp only [t122162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158889_ok,t158890_ok,t158891_ok,t158892_ok]
  decide +kernel
def t122161 : CertTree := (.advance 0 3 t158888)
theorem t122161_ok : checkTreeNode 11 72 11 [1,7,3,0,5,4,0,2,0,6] [] [] t122161 = true := by
  dsimp only [t122161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158888_ok]
  decide +kernel
def t122160 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t122160_ok : checkTreeNode 11 72 11 [1,0,3,0,5,4,10,2,6,7] [] [] t122160 = true := by
  decide +kernel
def t122159 : CertTree := (.conflictDup 2 4 8 10)
theorem t122159_ok : checkTreeNode 11 72 11 [1,0,3,10,5,4,0,2,6,7] [] [] t122159 = true := by
  decide +kernel
def t122158 : CertTree := (.conflictDup 1 3 8 10)
theorem t122158_ok : checkTreeNode 11 72 11 [1,10,3,0,5,4,0,2,6,7] [] [] t122158 = true := by
  decide +kernel
def t122157 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122157_ok : checkTreeNode 11 72 11 [1,0,3,0,5,4,0,2,6,7] [10] [] t122157 = true := by
  decide +kernel
def t122156 : CertTree := (.branch false t158884 [(3,t158885),(6,t158886),(8,t158887)])
theorem t122156_ok : checkTreeNode 11 72 11 [1,6,3,0,4,8,0,2,0,5] [] [] t122156 = true := by
  dsimp only [t122156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158884_ok,t158885_ok,t158886_ok,t158887_ok]
  decide +kernel
def t122155 : CertTree := (.advance 0 3 t158883)
theorem t122155_ok : checkTreeNode 11 72 11 [1,7,3,0,4,5,0,2,0,6] [] [] t122155 = true := by
  dsimp only [t122155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158883_ok]
  decide +kernel
def t122154 : CertTree := (.conflictDup 5 7 7 10)
theorem t122154_ok : checkTreeNode 11 72 11 [1,0,3,0,4,5,10,2,6,7] [] [] t122154 = true := by
  decide +kernel
def t122153 : CertTree := (.conflictDup 2 4 8 10)
theorem t122153_ok : checkTreeNode 11 72 11 [1,0,3,10,4,5,0,2,6,7] [] [] t122153 = true := by
  decide +kernel
def t122152 : CertTree := (.conflictDup 1 3 8 10)
theorem t122152_ok : checkTreeNode 11 72 11 [1,10,3,0,4,5,0,2,6,7] [] [] t122152 = true := by
  decide +kernel
def t122151 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122151_ok : checkTreeNode 11 72 11 [1,0,3,0,4,5,0,2,6,7] [10] [] t122151 = true := by
  decide +kernel
def t83493 : CertTree := (.conflictDup 6 8 8 10)
theorem t83493_ok : checkTreeNode 11 72 10 [1,0,3,7,0,4,9,2,6,5] [] [] t83493 = true := by
  decide +kernel
def t83492 : CertTree := (.conflictDup 4 6 7 10)
theorem t83492_ok : checkTreeNode 11 72 10 [1,0,3,7,9,4,0,2,6,5] [] [] t83492 = true := by
  decide +kernel
def t83491 : CertTree := (.conflictDup 0 3 7 10)
theorem t83491_ok : checkTreeNode 11 72 10 [1,9,3,7,0,4,0,2,6,5] [] [] t83491 = true := by
  decide +kernel
def t83490 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t83490_ok : checkTreeNode 11 72 10 [1,0,3,7,0,4,0,2,6,5] [9] [] t83490 = true := by
  decide +kernel
def t83489 : CertTree := (.advance 0 3 t122162)
theorem t83489_ok : checkTreeNode 11 72 10 [1,6,3,0,8,4,0,2,0,5] [] [] t83489 = true := by
  dsimp only [t83489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122162_ok]
  decide +kernel
def t83488 : CertTree := (.conflictDup 6 8 8 10)
theorem t83488_ok : checkTreeNode 11 72 10 [1,0,3,0,8,4,9,2,5,6] [] [] t83488 = true := by
  decide +kernel
def t83487 : CertTree := (.conflictDup 2 4 4 6)
theorem t83487_ok : checkTreeNode 11 72 10 [1,0,3,9,8,4,0,2,5,6] [] [] t83487 = true := by
  decide +kernel
def t83486 : CertTree := (.conflictDup 0 3 7 10)
theorem t83486_ok : checkTreeNode 11 72 10 [1,9,3,0,8,4,0,2,5,6] [] [] t83486 = true := by
  decide +kernel
def t83485 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83485_ok : checkTreeNode 11 72 10 [1,0,3,0,8,4,0,2,5,6] [9] [] t83485 = true := by
  decide +kernel
def t83484 : CertTree := (.conflictDup 5 7 8 10)
theorem t83484_ok : checkTreeNode 11 72 10 [1,0,3,0,6,4,9,2,5,8] [] [] t83484 = true := by
  decide +kernel
def t83483 : CertTree := (.conflictDup 3 5 7 10)
theorem t83483_ok : checkTreeNode 11 72 10 [1,0,3,9,6,4,0,2,5,8] [] [] t83483 = true := by
  decide +kernel
def t83482 : CertTree := (.conflictDup 0 3 8 10)
theorem t83482_ok : checkTreeNode 11 72 10 [1,9,3,0,6,4,0,2,5,8] [] [] t83482 = true := by
  decide +kernel
def t83481 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83481_ok : checkTreeNode 11 72 10 [1,0,3,0,6,4,0,2,5,8] [9] [] t83481 = true := by
  decide +kernel
def t83480 : CertTree := (.advance 1 3 t122161)
theorem t83480_ok : checkTreeNode 11 72 10 [1,7,3,0,5,4,0,2,0,6] [] [] t83480 = true := by
  dsimp only [t83480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122161_ok]
  decide +kernel
def t83479 : CertTree := (.branch false t122157 [(1,t122158),(3,t122159),(6,t122160)])
theorem t83479_ok : checkTreeNode 11 72 10 [1,0,3,0,5,4,0,2,6,7] [] [] t83479 = true := by
  dsimp only [t83479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122157_ok,t122158_ok,t122159_ok,t122160_ok]
  decide +kernel
def t83478 : CertTree := (.advance 0 3 t122156)
theorem t83478_ok : checkTreeNode 11 72 10 [1,6,3,0,4,8,0,2,0,5] [] [] t83478 = true := by
  dsimp only [t83478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122156_ok]
  decide +kernel
def t83477 : CertTree := (.conflictDup 6 8 8 10)
theorem t83477_ok : checkTreeNode 11 72 10 [1,0,3,0,4,8,9,2,5,6] [] [] t83477 = true := by
  decide +kernel
def t83476 : CertTree := (.conflictDup 3 5 7 10)
theorem t83476_ok : checkTreeNode 11 72 10 [1,0,3,9,4,8,0,2,5,6] [] [] t83476 = true := by
  decide +kernel
def t83475 : CertTree := (.conflictDup 0 3 7 10)
theorem t83475_ok : checkTreeNode 11 72 10 [1,9,3,0,4,8,0,2,5,6] [] [] t83475 = true := by
  decide +kernel
def t83474 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83474_ok : checkTreeNode 11 72 10 [1,0,3,0,4,8,0,2,5,6] [9] [] t83474 = true := by
  decide +kernel
def t83473 : CertTree := (.conflictDup 5 7 7 10)
theorem t83473_ok : checkTreeNode 11 72 10 [1,0,3,0,4,6,9,2,5,8] [] [] t83473 = true := by
  decide +kernel
def t83472 : CertTree := (.conflictDup 3 5 8 10)
theorem t83472_ok : checkTreeNode 11 72 10 [1,0,3,9,4,6,0,2,5,8] [] [] t83472 = true := by
  decide +kernel
def t83471 : CertTree := (.conflictDup 0 3 8 10)
theorem t83471_ok : checkTreeNode 11 72 10 [1,9,3,0,4,6,0,2,5,8] [] [] t83471 = true := by
  decide +kernel
def t83470 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83470_ok : checkTreeNode 11 72 10 [1,0,3,0,4,6,0,2,5,8] [9] [] t83470 = true := by
  decide +kernel
def t83469 : CertTree := (.advance 1 3 t122155)
theorem t83469_ok : checkTreeNode 11 72 10 [1,7,3,0,4,5,0,2,0,6] [] [] t83469 = true := by
  dsimp only [t83469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122155_ok]
  decide +kernel
def t83468 : CertTree := (.branch false t122151 [(1,t122152),(3,t122153),(6,t122154)])
theorem t83468_ok : checkTreeNode 11 72 10 [1,0,3,0,4,5,0,2,6,7] [] [] t83468 = true := by
  dsimp only [t83468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122151_ok,t122152_ok,t122153_ok,t122154_ok]
  decide +kernel
def t49364 : CertTree := (.branch false t83490 [(1,t83491),(4,t83492),(6,t83493)])
theorem t49364_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,0,2,6,5] [] [] t49364 = true := by
  dsimp only [t49364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83490_ok,t83491_ok,t83492_ok,t83493_ok]
  decide +kernel
def t49363 : CertTree := (.conflictDup 5 7 8 10)
theorem t49363_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,8,2,7,5] [] [] t49363 = true := by
  decide +kernel
def t49362 : CertTree := (.conflictDup 3 5 7 10)
theorem t49362_ok : checkTreeNode 11 72 9 [1,0,3,8,6,4,0,2,7,5] [] [] t49362 = true := by
  decide +kernel
def t49361 : CertTree := (.conflictDup 0 3 8 10)
theorem t49361_ok : checkTreeNode 11 72 9 [1,8,3,0,6,4,0,2,7,5] [] [] t49361 = true := by
  decide +kernel
def t49360 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t49360_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,2,7,5] [8] [] t49360 = true := by
  decide +kernel
def t49359 : CertTree := (.conflictDup 0 3 7 9)
theorem t49359_ok : checkTreeNode 11 72 9 [1,6,3,0,0,4,0,2,8,5] [] [] t49359 = true := by
  decide +kernel
def t49358 : CertTree := (.conflictDup 0 3 6 8)
theorem t49358_ok : checkTreeNode 11 72 9 [1,6,3,0,0,4,8,2,0,5] [] [] t49358 = true := by
  decide +kernel
def t49357 : CertTree := (.advance 1 3 t83489)
theorem t49357_ok : checkTreeNode 11 72 9 [1,6,3,0,8,4,0,2,0,5] [] [] t49357 = true := by
  dsimp only [t49357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83489_ok]
  decide +kernel
def t49356 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49356_ok : checkTreeNode 11 72 9 [1,6,3,8,0,4,0,2,0,5] [] [] t49356 = true := by
  decide +kernel
def t49355 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49355_ok : checkTreeNode 11 72 9 [1,6,3,0,0,4,0,2,0,5] [8] [] t49355 = true := by
  decide +kernel
def t49354 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t49354_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,8,2,5,6] [] [] t49354 = true := by
  decide +kernel
def t49353 : CertTree := (.branch false t83485 [(1,t83486),(3,t83487),(6,t83488)])
theorem t49353_ok : checkTreeNode 11 72 9 [1,0,3,0,8,4,0,2,5,6] [] [] t49353 = true := by
  dsimp only [t49353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83485_ok,t83486_ok,t83487_ok,t83488_ok]
  decide +kernel
def t49352 : CertTree := (.conflictDup 2 4 8 10)
theorem t49352_ok : checkTreeNode 11 72 9 [1,0,3,8,0,4,0,2,5,6] [] [] t49352 = true := by
  decide +kernel
def t49351 : CertTree := (.conflictDup 1 3 8 10)
theorem t49351_ok : checkTreeNode 11 72 9 [1,8,3,0,0,4,0,2,5,6] [] [] t49351 = true := by
  decide +kernel
def t49350 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49350_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,0,2,5,6] [8] [] t49350 = true := by
  decide +kernel
def t49349 : CertTree := (.branch false t83481 [(1,t83482),(3,t83483),(6,t83484)])
theorem t49349_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,2,5,8] [] [] t49349 = true := by
  dsimp only [t49349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83481_ok,t83482_ok,t83483_ok,t83484_ok]
  decide +kernel
def t49348 : CertTree := (.conflictDup 4 6 6 8)
theorem t49348_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,8,2,5,0] [] [] t49348 = true := by
  decide +kernel
def t49347 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t49347_ok : checkTreeNode 11 72 9 [1,0,3,8,6,4,0,2,5,0] [] [] t49347 = true := by
  decide +kernel
def t49346 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t49346_ok : checkTreeNode 11 72 9 [1,8,3,0,6,4,0,2,5,0] [] [] t49346 = true := by
  decide +kernel
def t49345 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49345_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,2,5,0] [8] [] t49345 = true := by
  decide +kernel
def t49344 : CertTree := (.advance 4 6 t83480)
theorem t49344_ok : checkTreeNode 11 72 9 [1,7,3,0,5,4,0,2,0,6] [] [] t49344 = true := by
  dsimp only [t49344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83480_ok]
  decide +kernel
def t49343 : CertTree := (.advance 4 6 t83479)
theorem t49343_ok : checkTreeNode 11 72 9 [1,0,3,0,5,4,0,2,6,7] [] [] t49343 = true := by
  dsimp only [t49343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83479_ok]
  decide +kernel
def t49342 : CertTree := (.conflictDup 5 7 7 10)
theorem t49342_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,8,2,7,5] [] [] t49342 = true := by
  decide +kernel
def t49341 : CertTree := (.conflictDup 3 5 8 10)
theorem t49341_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,0,2,7,5] [] [] t49341 = true := by
  decide +kernel
def t49340 : CertTree := (.conflictDup 0 3 8 10)
theorem t49340_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,0,2,7,5] [] [] t49340 = true := by
  decide +kernel
def t49339 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t49339_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,2,7,5] [8] [] t49339 = true := by
  decide +kernel
def t49338 : CertTree := (.conflictDup 0 3 7 9)
theorem t49338_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,0,2,8,5] [] [] t49338 = true := by
  decide +kernel
def t49337 : CertTree := (.conflictDup 0 3 6 8)
theorem t49337_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,8,2,0,5] [] [] t49337 = true := by
  decide +kernel
def t49336 : CertTree := (.advance 1 3 t83478)
theorem t49336_ok : checkTreeNode 11 72 9 [1,6,3,0,4,8,0,2,0,5] [] [] t49336 = true := by
  dsimp only [t49336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83478_ok]
  decide +kernel
def t49335 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t49335_ok : checkTreeNode 11 72 9 [1,6,3,8,4,0,0,2,0,5] [] [] t49335 = true := by
  decide +kernel
def t49334 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49334_ok : checkTreeNode 11 72 9 [1,6,3,0,4,0,0,2,0,5] [8] [] t49334 = true := by
  decide +kernel
def t49333 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t49333_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,8,2,5,6] [] [] t49333 = true := by
  decide +kernel
def t49332 : CertTree := (.branch false t83474 [(1,t83475),(3,t83476),(6,t83477)])
theorem t49332_ok : checkTreeNode 11 72 9 [1,0,3,0,4,8,0,2,5,6] [] [] t49332 = true := by
  dsimp only [t49332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83474_ok,t83475_ok,t83476_ok,t83477_ok]
  decide +kernel
def t49331 : CertTree := (.conflictDup 2 4 8 10)
theorem t49331_ok : checkTreeNode 11 72 9 [1,0,3,8,4,0,0,2,5,6] [] [] t49331 = true := by
  decide +kernel
def t49330 : CertTree := (.conflictDup 1 3 8 10)
theorem t49330_ok : checkTreeNode 11 72 9 [1,8,3,0,4,0,0,2,5,6] [] [] t49330 = true := by
  decide +kernel
def t49329 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49329_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,0,2,5,6] [8] [] t49329 = true := by
  decide +kernel
def t49328 : CertTree := (.branch false t83470 [(1,t83471),(3,t83472),(6,t83473)])
theorem t49328_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,2,5,8] [] [] t49328 = true := by
  dsimp only [t49328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83470_ok,t83471_ok,t83472_ok,t83473_ok]
  decide +kernel
def t49327 : CertTree := (.conflictDup 4 6 6 8)
theorem t49327_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,8,2,5,0] [] [] t49327 = true := by
  decide +kernel
def t49326 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t49326_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,0,2,5,0] [] [] t49326 = true := by
  decide +kernel
def t49325 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t49325_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,0,2,5,0] [] [] t49325 = true := by
  decide +kernel
def t49324 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49324_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,2,5,0] [8] [] t49324 = true := by
  decide +kernel
def t49323 : CertTree := (.advance 4 6 t83469)
theorem t49323_ok : checkTreeNode 11 72 9 [1,7,3,0,4,5,0,2,0,6] [] [] t49323 = true := by
  dsimp only [t49323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83469_ok]
  decide +kernel
def t49322 : CertTree := (.advance 4 6 t83468)
theorem t49322_ok : checkTreeNode 11 72 9 [1,0,3,0,4,5,0,2,6,7] [] [] t49322 = true := by
  dsimp only [t49322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83468_ok]
  decide +kernel
def t25037 : CertTree := (.conflictDup 5 7 8 10)
theorem t25037_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,7,2,6,5] [] [] t25037 = true := by
  decide +kernel
def t25036 : CertTree := (.conflictDup 4 6 8 10)
theorem t25036_ok : checkTreeNode 11 72 8 [1,0,3,0,7,4,0,2,6,5] [] [] t25036 = true := by
  decide +kernel
def t25035 : CertTree := (.advance 7 9 t49364)
theorem t25035_ok : checkTreeNode 11 72 8 [1,0,3,7,0,4,0,2,6,5] [] [] t25035 = true := by
  dsimp only [t25035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49364_ok]
  decide +kernel
def t25034 : CertTree := (.conflictDup 0 3 8 10)
theorem t25034_ok : checkTreeNode 11 72 8 [1,7,3,0,0,4,0,2,6,5] [] [] t25034 = true := by
  decide +kernel
def t25033 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t25033_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,0,2,6,5] [7] [] t25033 = true := by
  decide +kernel
def t25032 : CertTree := (.branch false t49360 [(1,t49361),(3,t49362),(6,t49363)])
theorem t25032_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,0,2,7,5] [] [] t25032 = true := by
  dsimp only [t25032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49360_ok,t49361_ok,t49362_ok,t49363_ok]
  decide +kernel
def t25031 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t25031_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,7,2,0,5] [] [] t25031 = true := by
  decide +kernel
def t25030 : CertTree := (.conflictDup 2 4 4 6)
theorem t25030_ok : checkTreeNode 11 72 8 [1,0,3,7,6,4,0,2,0,5] [] [] t25030 = true := by
  decide +kernel
def t25029 : CertTree := (.conflictDup 1 3 4 6)
theorem t25029_ok : checkTreeNode 11 72 8 [1,7,3,0,6,4,0,2,0,5] [] [] t25029 = true := by
  decide +kernel
def t25028 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25028_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,0,2,0,5] [7] [] t25028 = true := by
  decide +kernel
def t25027 : CertTree := (.branch false t49355 [(3,t49356),(4,t49357),(6,t49358),(8,t49359)])
theorem t25027_ok : checkTreeNode 11 72 8 [1,6,3,0,0,4,0,2,0,5] [] [] t25027 = true := by
  dsimp only [t25027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49355_ok,t49356_ok,t49357_ok,t49358_ok,t49359_ok]
  decide +kernel
def t25026 : CertTree := (.branch false t49350 [(1,t49351),(3,t49352),(4,t49353),(6,t49354)])
theorem t25026_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,0,2,5,6] [] [] t25026 = true := by
  dsimp only [t25026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49350_ok,t49351_ok,t49352_ok,t49353_ok,t49354_ok]
  decide +kernel
def t25025 : CertTree := (.branch false t49345 [(1,t49346),(3,t49347),(6,t49348),(9,t49349)])
theorem t25025_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,0,2,5,0] [] [] t25025 = true := by
  dsimp only [t25025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49345_ok,t49346_ok,t49347_ok,t49348_ok,t49349_ok]
  decide +kernel
def t25024 : CertTree := (.conflictDup 4 6 7 9)
theorem t25024_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,2,7,6] [] [] t25024 = true := by
  decide +kernel
def t25023 : CertTree := (.conflictDup 4 6 6 8)
theorem t25023_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,7,2,0,6] [] [] t25023 = true := by
  decide +kernel
def t25022 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t25022_ok : checkTreeNode 11 72 8 [1,0,3,7,5,4,0,2,0,6] [] [] t25022 = true := by
  decide +kernel
def t25021 : CertTree := (.advance 0 2 t49344)
theorem t25021_ok : checkTreeNode 11 72 8 [1,7,3,0,5,4,0,2,0,6] [] [] t25021 = true := by
  dsimp only [t25021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49344_ok]
  decide +kernel
def t25020 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25020_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,2,0,6] [7] [] t25020 = true := by
  decide +kernel
def t25019 : CertTree := (.advance 7 9 t49343)
theorem t25019_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,2,6,7] [] [] t25019 = true := by
  dsimp only [t25019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49343_ok]
  decide +kernel
def t25018 : CertTree := (.conflictDup 4 6 6 8)
theorem t25018_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,7,2,6,0] [] [] t25018 = true := by
  decide +kernel
def t25017 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t25017_ok : checkTreeNode 11 72 8 [1,0,3,7,5,4,0,2,6,0] [] [] t25017 = true := by
  decide +kernel
def t25016 : CertTree := (.conflictDup 0 2 7 9)
theorem t25016_ok : checkTreeNode 11 72 8 [1,7,3,0,5,4,0,2,6,0] [] [] t25016 = true := by
  decide +kernel
def t25015 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t25015_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,2,6,0] [7] [] t25015 = true := by
  decide +kernel
def t25014 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t25014_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,7,2,6,5] [] [] t25014 = true := by
  decide +kernel
def t25013 : CertTree := (.conflictDup 4 6 8 10)
theorem t25013_ok : checkTreeNode 11 72 8 [1,0,3,0,4,7,0,2,6,5] [] [] t25013 = true := by
  decide +kernel
def t25012 : CertTree := (.conflictDup 3 5 8 10)
theorem t25012_ok : checkTreeNode 11 72 8 [1,0,3,7,4,0,0,2,6,5] [] [] t25012 = true := by
  decide +kernel
def t25011 : CertTree := (.conflictDup 0 3 8 10)
theorem t25011_ok : checkTreeNode 11 72 8 [1,7,3,0,4,0,0,2,6,5] [] [] t25011 = true := by
  decide +kernel
def t25010 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25010_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,0,2,6,5] [7] [] t25010 = true := by
  decide +kernel
def t25009 : CertTree := (.branch false t49339 [(1,t49340),(3,t49341),(6,t49342)])
theorem t25009_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,0,2,7,5] [] [] t25009 = true := by
  dsimp only [t25009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49339_ok,t49340_ok,t49341_ok,t49342_ok]
  decide +kernel
def t25008 : CertTree := (.dual 10000 [(98,p 0x54a4a0524e29261492911883162882),(588,p 0x2a5250292714930f1883162882),(98,p 0x2a5250292714930f14830e1882),(883,p 0x2a525014840e1882)] [])
theorem t25008_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,7,2,0,5] [] [] t25008 = true := by
  decide +kernel
def t25007 : CertTree := (.conflictDup 2 4 4 6)
theorem t25007_ok : checkTreeNode 11 72 8 [1,0,3,7,4,6,0,2,0,5] [] [] t25007 = true := by
  decide +kernel
def t25006 : CertTree := (.conflictDup 1 3 4 6)
theorem t25006_ok : checkTreeNode 11 72 8 [1,7,3,0,4,6,0,2,0,5] [] [] t25006 = true := by
  decide +kernel
def t25005 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25005_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,0,2,0,5] [7] [] t25005 = true := by
  decide +kernel
def t25004 : CertTree := (.branch false t49334 [(3,t49335),(5,t49336),(6,t49337),(8,t49338)])
theorem t25004_ok : checkTreeNode 11 72 8 [1,6,3,0,4,0,0,2,0,5] [] [] t25004 = true := by
  dsimp only [t25004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49334_ok,t49335_ok,t49336_ok,t49337_ok,t49338_ok]
  decide +kernel
def t25003 : CertTree := (.branch false t49329 [(1,t49330),(3,t49331),(5,t49332),(6,t49333)])
theorem t25003_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,0,2,5,6] [] [] t25003 = true := by
  dsimp only [t25003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49329_ok,t49330_ok,t49331_ok,t49332_ok,t49333_ok]
  decide +kernel
def t25002 : CertTree := (.branch false t49324 [(1,t49325),(3,t49326),(6,t49327),(9,t49328)])
theorem t25002_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,0,2,5,0] [] [] t25002 = true := by
  dsimp only [t25002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49324_ok,t49325_ok,t49326_ok,t49327_ok,t49328_ok]
  decide +kernel
def t25001 : CertTree := (.conflictDup 4 6 7 9)
theorem t25001_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,2,7,6] [] [] t25001 = true := by
  decide +kernel
def t25000 : CertTree := (.conflictDup 4 6 6 8)
theorem t25000_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,7,2,0,6] [] [] t25000 = true := by
  decide +kernel
def t24999 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t24999_ok : checkTreeNode 11 72 8 [1,0,3,7,4,5,0,2,0,6] [] [] t24999 = true := by
  decide +kernel
def t24998 : CertTree := (.advance 0 2 t49323)
theorem t24998_ok : checkTreeNode 11 72 8 [1,7,3,0,4,5,0,2,0,6] [] [] t24998 = true := by
  dsimp only [t24998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49323_ok]
  decide +kernel
def t24997 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t24997_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,2,0,6] [7] [] t24997 = true := by
  decide +kernel
def t24996 : CertTree := (.advance 7 9 t49322)
theorem t24996_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,2,6,7] [] [] t24996 = true := by
  dsimp only [t24996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49322_ok]
  decide +kernel
def t24995 : CertTree := (.conflictDup 4 6 6 8)
theorem t24995_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,7,2,6,0] [] [] t24995 = true := by
  decide +kernel
def t24994 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t24994_ok : checkTreeNode 11 72 8 [1,0,3,7,4,5,0,2,6,0] [] [] t24994 = true := by
  decide +kernel
def t24993 : CertTree := (.conflictDup 0 2 7 9)
theorem t24993_ok : checkTreeNode 11 72 8 [1,7,3,0,4,5,0,2,6,0] [] [] t24993 = true := by
  decide +kernel
def t24992 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t24992_ok : checkTreeNode 11 72 8 [1,0,3,0,4,5,0,2,6,0] [7] [] t24992 = true := by
  decide +kernel
def t10095 : CertTree := (.branch false t25033 [(1,t25034),(3,t25035),(4,t25036),(6,t25037)])
theorem t10095_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,2,6,5] [] [] t10095 = true := by
  dsimp only [t10095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25033_ok,t25034_ok,t25035_ok,t25036_ok,t25037_ok]
  decide +kernel
def t10094 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c44f1483122082),(1,p 0x525234910830e1882)] [])
theorem t10094_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,6,2,0,5] [] [] t10094 = true := by
  decide +kernel
def t10093 : CertTree := (.branch false t25028 [(1,t25029),(3,t25030),(6,t25031),(8,t25032)])
theorem t10093_ok : checkTreeNode 11 72 7 [1,0,3,0,6,4,0,2,0,5] [] [] t10093 = true := by
  dsimp only [t10093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25028_ok,t25029_ok,t25030_ok,t25031_ok,t25032_ok]
  decide +kernel
def t10092 : CertTree := (.dual 6 [(1,p 0xa94941324e61a314818a3122082)] [])
theorem t10092_ok : checkTreeNode 11 72 7 [1,0,3,6,0,4,0,2,0,5] [] [] t10092 = true := by
  decide +kernel
def t10091 : CertTree := (.advance 0 2 t25027)
theorem t10091_ok : checkTreeNode 11 72 7 [1,6,3,0,0,4,0,2,0,5] [] [] t10091 = true := by
  dsimp only [t10091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25027_ok]
  decide +kernel
def t10090 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t10090_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,2,0,5] [6] [] t10090 = true := by
  decide +kernel
def t10089 : CertTree := (.advance 7 9 t25026)
theorem t10089_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,2,5,6] [] [] t10089 = true := by
  dsimp only [t10089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25026_ok]
  decide +kernel
def t10088 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10088_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,6,2,5,0] [] [] t10088 = true := by
  decide +kernel
def t10087 : CertTree := (.advance 7 9 t25025)
theorem t10087_ok : checkTreeNode 11 72 7 [1,0,3,0,6,4,0,2,5,0] [] [] t10087 = true := by
  dsimp only [t10087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25025_ok]
  decide +kernel
def t10086 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10086_ok : checkTreeNode 11 72 7 [1,0,3,6,0,4,0,2,5,0] [] [] t10086 = true := by
  decide +kernel
def t10085 : CertTree := (.conflictDup 0 2 7 9)
theorem t10085_ok : checkTreeNode 11 72 7 [1,6,3,0,0,4,0,2,5,0] [] [] t10085 = true := by
  decide +kernel
def t10084 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t10084_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,2,5,0] [6] [] t10084 = true := by
  decide +kernel
def t10083 : CertTree := (.branch false t25020 [(1,t25021),(3,t25022),(6,t25023),(8,t25024)])
theorem t10083_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,2,0,6] [] [] t10083 = true := by
  dsimp only [t10083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25020_ok,t25021_ok,t25022_ok,t25023_ok,t25024_ok]
  decide +kernel
def t10082 : CertTree := (.branch false t25015 [(1,t25016),(3,t25017),(6,t25018),(9,t25019)])
theorem t10082_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,2,6,0] [] [] t10082 = true := by
  dsimp only [t10082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25015_ok,t25016_ok,t25017_ok,t25018_ok,t25019_ok]
  decide +kernel
def t10081 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t10081_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,6,2,0,0] [] [] t10081 = true := by
  decide +kernel
def t10080 : CertTree := (.conflictDup 2 4 4 6)
theorem t10080_ok : checkTreeNode 11 72 7 [1,0,3,6,5,4,0,2,0,0] [] [] t10080 = true := by
  decide +kernel
def t10079 : CertTree := (.conflictDup 1 3 4 6)
theorem t10079_ok : checkTreeNode 11 72 7 [1,6,3,0,5,4,0,2,0,0] [] [] t10079 = true := by
  decide +kernel
def t10078 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t10078_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,2,0,0] [6] [] t10078 = true := by
  decide +kernel
def t10077 : CertTree := (.branch false t25010 [(1,t25011),(3,t25012),(5,t25013),(6,t25014)])
theorem t10077_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,2,6,5] [] [] t10077 = true := by
  dsimp only [t10077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25010_ok,t25011_ok,t25012_ok,t25013_ok,t25014_ok]
  decide +kernel
def t10076 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t10076_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,6,2,0,5] [] [] t10076 = true := by
  decide +kernel
def t10075 : CertTree := (.branch false t25005 [(1,t25006),(3,t25007),(6,t25008),(8,t25009)])
theorem t10075_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,0,2,0,5] [] [] t10075 = true := by
  dsimp only [t10075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25005_ok,t25006_ok,t25007_ok,t25008_ok,t25009_ok]
  decide +kernel
def t10074 : CertTree := (.dual 20 [(1,p 0xa949415448314398818c3162882),(1,p 0xa949415447314318818c3162882),(2,p 0x2a525044d18c50a1082)] [])
theorem t10074_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,0,2,0,5] [] [] t10074 = true := by
  decide +kernel
def t10073 : CertTree := (.advance 0 2 t25004)
theorem t10073_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,0,2,0,5] [] [] t10073 = true := by
  dsimp only [t10073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25004_ok]
  decide +kernel
def t10072 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t10072_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,2,0,5] [6] [] t10072 = true := by
  decide +kernel
def t10071 : CertTree := (.advance 7 9 t25003)
theorem t10071_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,2,5,6] [] [] t10071 = true := by
  dsimp only [t10071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25003_ok]
  decide +kernel
def t10070 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f1883162882),(2,p 0x15294914a40a51c88e628d1483122082),(2,p 0x2a529229481e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t10070_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,6,2,5,0] [] [] t10070 = true := by
  decide +kernel
def t10069 : CertTree := (.advance 7 9 t25002)
theorem t10069_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,0,2,5,0] [] [] t10069 = true := by
  dsimp only [t10069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25002_ok]
  decide +kernel
def t10068 : CertTree := (.dual 10002 [(833,p 0x15294914a4154c6314318818c3122082),(834,p 0xa94a48a5209a2318a18c4122082)] [])
theorem t10068_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,0,2,5,0] [] [] t10068 = true := by
  decide +kernel
def t10067 : CertTree := (.conflictDup 0 2 7 9)
theorem t10067_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,0,2,5,0] [] [] t10067 = true := by
  decide +kernel
def t10066 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t10066_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,2,5,0] [6] [] t10066 = true := by
  decide +kernel
def t10065 : CertTree := (.branch false t24997 [(1,t24998),(3,t24999),(6,t25000),(8,t25001)])
theorem t10065_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,2,0,6] [] [] t10065 = true := by
  dsimp only [t10065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24997_ok,t24998_ok,t24999_ok,t25000_ok,t25001_ok]
  decide +kernel
def t10064 : CertTree := (.branch false t24992 [(1,t24993),(3,t24994),(6,t24995),(9,t24996)])
theorem t10064_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,2,6,0] [] [] t10064 = true := by
  dsimp only [t10064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24992_ok,t24993_ok,t24994_ok,t24995_ok,t24996_ok]
  decide +kernel
def t10063 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t10063_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,6,2,0,0] [] [] t10063 = true := by
  decide +kernel
def t10062 : CertTree := (.conflictDup 2 4 4 6)
theorem t10062_ok : checkTreeNode 11 72 7 [1,0,3,6,4,5,0,2,0,0] [] [] t10062 = true := by
  decide +kernel
def t10061 : CertTree := (.conflictDup 1 3 4 6)
theorem t10061_ok : checkTreeNode 11 72 7 [1,6,3,0,4,5,0,2,0,0] [] [] t10061 = true := by
  decide +kernel
def t10060 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t10060_ok : checkTreeNode 11 72 7 [1,0,3,0,4,5,0,2,0,0] [6] [] t10060 = true := by
  decide +kernel
def t3125 : CertTree := (.branch false t10090 [(1,t10091),(3,t10092),(4,t10093),(6,t10094),(8,t10095)])
theorem t3125_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,2,0,5] [] [] t3125 = true := by
  dsimp only [t3125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10090_ok,t10091_ok,t10092_ok,t10093_ok,t10094_ok,t10095_ok]
  decide +kernel
def t3124 : CertTree := (.branch false t10084 [(1,t10085),(3,t10086),(4,t10087),(6,t10088),(9,t10089)])
theorem t3124_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,2,5,0] [] [] t3124 = true := by
  dsimp only [t3124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10084_ok,t10085_ok,t10086_ok,t10087_ok,t10088_ok,t10089_ok]
  decide +kernel
def t3123 : CertTree := (.dual 10000 [(227,p 0x2aa94940a49c524c4511883162882),(455,p 0x2aa94940a49c524c4511083122082),(227,p 0x2aa94940a49c524c44f1083122082),(341,p 0x2aa94940a49c524c44d10830e1882),(682,p 0x529410840e1882)] [])
theorem t3123_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,5,2,0,0] [] [] t3123 = true := by
  decide +kernel
def t3122 : CertTree := (.branch false t10078 [(1,t10079),(3,t10080),(6,t10081),(8,t10082),(9,t10083)])
theorem t3122_ok : checkTreeNode 11 72 6 [1,0,3,0,5,4,0,2,0,0] [] [] t3122 = true := by
  dsimp only [t3122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10078_ok,t10079_ok,t10080_ok,t10081_ok,t10082_ok,t10083_ok]
  decide +kernel
def t3121 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t3121_ok : checkTreeNode 11 72 6 [1,0,3,5,0,4,0,2,0,0] [] [] t3121 = true := by
  decide +kernel
def t3120 : CertTree := (.dual 10001 [(91,p 0x2aa94941324e62268c41852082902),(1454,p 0x2aa94941120e61a58841842082102),(819,p 0xaaa52504483986922106),(181,p 0xaa64a501ce71a2108),(2728,p 0xa528294a)] [])
theorem t3120_ok : checkTreeNode 11 72 6 [1,5,3,0,0,4,0,2,0,0] [] [] t3120 = true := by
  decide +kernel
def t3119 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t3119_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,2,0,0] [5] [] t3119 = true := by
  decide +kernel
def t3118 : CertTree := (.branch false t10072 [(1,t10073),(3,t10074),(5,t10075),(6,t10076),(8,t10077)])
theorem t3118_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,2,0,5] [] [] t3118 = true := by
  dsimp only [t3118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10072_ok,t10073_ok,t10074_ok,t10075_ok,t10076_ok,t10077_ok]
  decide +kernel
def t3117 : CertTree := (.branch false t10066 [(1,t10067),(3,t10068),(5,t10069),(6,t10070),(9,t10071)])
theorem t3117_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,2,5,0] [] [] t3117 = true := by
  dsimp only [t3117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10066_ok,t10067_ok,t10068_ok,t10069_ok,t10070_ok,t10071_ok]
  decide +kernel
def t3116 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t3116_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,5,2,0,0] [] [] t3116 = true := by
  decide +kernel
def t3115 : CertTree := (.branch false t10060 [(1,t10061),(3,t10062),(6,t10063),(8,t10064),(9,t10065)])
theorem t3115_ok : checkTreeNode 11 72 6 [1,0,3,0,4,5,0,2,0,0] [] [] t3115 = true := by
  dsimp only [t3115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10060_ok,t10061_ok,t10062_ok,t10063_ok,t10064_ok,t10065_ok]
  decide +kernel
def t3114 : CertTree := (.dual 10002 [(833,p 0x2aa949415447314318818c3122082),(834,p 0x1554a4a09a2318a18c4122082),(416,p 0xaa64a50)] [])
theorem t3114_ok : checkTreeNode 11 72 6 [1,0,3,5,4,0,0,2,0,0] [] [] t3114 = true := by
  decide +kernel
def t3113 : CertTree := (.dual 16 [(1,p 0x2aa94941544831468c41852082902),(1,p 0xaaa525044d18c5162106),(3,p 0x2a99294113463142108),(6,p 0x5294)] [])
theorem t3113_ok : checkTreeNode 11 72 6 [1,5,3,0,4,0,0,2,0,0] [] [] t3113 = true := by
  decide +kernel
def t3112 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t3112_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,2,0,0] [5] [] t3112 = true := by
  decide +kernel
def t682 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t682_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,4,2,0,0] [] [] t682 = true := by
  decide +kernel
def t681 : CertTree := (.branch false t3119 [(1,t3120),(3,t3121),(4,t3122),(6,t3123),(8,t3124),(9,t3125)])
theorem t681_ok : checkTreeNode 11 72 5 [1,0,3,0,0,4,0,2,0,0] [] [] t681 = true := by
  dsimp only [t681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3119_ok,t3120_ok,t3121_ok,t3122_ok,t3123_ok,t3124_ok,t3125_ok]
  decide +kernel
def t680 : CertTree := (.branch false t3112 [(1,t3113),(3,t3114),(5,t3115),(6,t3116),(8,t3117),(9,t3118)])
theorem t680_ok : checkTreeNode 11 72 5 [1,0,3,0,4,0,0,2,0,0] [] [] t680 = true := by
  dsimp only [t680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3112_ok,t3113_ok,t3114_ok,t3115_ok,t3116_ok,t3117_ok,t3118_ok]
  decide +kernel
end Pure11L72
