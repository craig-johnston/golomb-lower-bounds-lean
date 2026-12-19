import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229575 : CertTree := (.conflictDup 1 5 6 10)
theorem t229575_ok : checkTreeNode 11 72 17 [2,6,1,16,5,12,10,3,11,4] [] [] t229575 = true := by
  decide +kernel
def t229574 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229574_ok : checkTreeNode 11 72 17 [2,6,1,0,5,12,10,3,11,4] [16] [] t229574 = true := by
  decide +kernel
def t227942 : CertTree := (.branch false t229574 [(3,t229575)])
theorem t227942_ok : checkTreeNode 11 72 16 [2,6,1,0,5,12,10,3,11,4] [] [] t227942 = true := by
  dsimp only [t227942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229574_ok,t229575_ok]
  decide +kernel
def t224786 : CertTree := (.conflictDup 3 5 6 8)
theorem t224786_ok : checkTreeNode 11 72 15 [2,0,1,10,7,6,14,3,5,4] [] [] t224786 = true := by
  decide +kernel
def t224785 : CertTree := (.conflictDup 0 3 3 5)
theorem t224785_ok : checkTreeNode 11 72 15 [2,14,1,10,7,6,0,3,5,4] [] [] t224785 = true := by
  decide +kernel
def t224784 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t224784_ok : checkTreeNode 11 72 15 [2,0,1,10,7,6,0,3,5,4] [14] [] t224784 = true := by
  decide +kernel
def t224783 : CertTree := (.conflictDup 2 5 6 8)
theorem t224783_ok : checkTreeNode 11 72 15 [2,0,1,10,6,7,14,3,5,4] [] [] t224783 = true := by
  decide +kernel
def t224782 : CertTree := (.conflictDup 0 2 3 5)
theorem t224782_ok : checkTreeNode 11 72 15 [2,14,1,10,6,7,0,3,5,4] [] [] t224782 = true := by
  decide +kernel
def t224781 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t224781_ok : checkTreeNode 11 72 15 [2,0,1,10,6,7,0,3,5,4] [14] [] t224781 = true := by
  decide +kernel
def t224780 : CertTree := (.conflictDup 2 5 7 10)
theorem t224780_ok : checkTreeNode 11 72 15 [2,7,1,14,5,6,12,3,13,4] [] [] t224780 = true := by
  decide +kernel
def t224779 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224779_ok : checkTreeNode 11 72 15 [2,7,1,0,5,6,12,3,13,4] [14] [] t224779 = true := by
  decide +kernel
def t224778 : CertTree := (.advance 8 10 t227942)
theorem t224778_ok : checkTreeNode 11 72 15 [2,6,1,0,5,12,10,3,11,4] [] [] t224778 = true := by
  dsimp only [t224778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227942_ok]
  decide +kernel
def t217689 : CertTree := (.branch false t224784 [(1,t224785),(6,t224786)])
theorem t217689_ok : checkTreeNode 11 72 14 [2,0,1,10,7,6,0,3,5,4] [] [] t217689 = true := by
  dsimp only [t217689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224784_ok,t224785_ok,t224786_ok]
  decide +kernel
def t217688 : CertTree := (.branch false t224781 [(1,t224782),(6,t224783)])
theorem t217688_ok : checkTreeNode 11 72 14 [2,0,1,10,6,7,0,3,5,4] [] [] t217688 = true := by
  dsimp only [t217688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224781_ok,t224782_ok,t224783_ok]
  decide +kernel
def t217687 : CertTree := (.conflictDup 6 8 8 10)
theorem t217687_ok : checkTreeNode 11 72 14 [2,7,1,0,6,5,13,3,12,4] [] [] t217687 = true := by
  decide +kernel
def t217686 : CertTree := (.conflictDup 3 5 7 10)
theorem t217686_ok : checkTreeNode 11 72 14 [2,7,1,13,6,5,0,3,12,4] [] [] t217686 = true := by
  decide +kernel
def t217685 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t217685_ok : checkTreeNode 11 72 14 [2,7,1,0,6,5,0,3,12,4] [13] [] t217685 = true := by
  decide +kernel
def t217684 : CertTree := (.conflictDup 5 7 8 10)
theorem t217684_ok : checkTreeNode 11 72 14 [2,7,1,0,6,5,12,3,13,4] [] [] t217684 = true := by
  decide +kernel
def t217683 : CertTree := (.conflictDup 2 5 5 8)
theorem t217683_ok : checkTreeNode 11 72 14 [2,7,1,13,6,5,12,3,0,4] [] [] t217683 = true := by
  decide +kernel
def t217682 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217682_ok : checkTreeNode 11 72 14 [2,7,1,0,6,5,12,3,0,4] [13] [] t217682 = true := by
  decide +kernel
def t217681 : CertTree := (.conflictDup 6 8 8 10)
theorem t217681_ok : checkTreeNode 11 72 14 [2,7,1,0,5,6,13,3,12,4] [] [] t217681 = true := by
  decide +kernel
def t217680 : CertTree := (.conflictDup 2 5 7 10)
theorem t217680_ok : checkTreeNode 11 72 14 [2,7,1,13,5,6,0,3,12,4] [] [] t217680 = true := by
  decide +kernel
def t217679 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t217679_ok : checkTreeNode 11 72 14 [2,7,1,0,5,6,0,3,12,4] [13] [] t217679 = true := by
  decide +kernel
def t217678 : CertTree := (.branch false t224779 [(3,t224780)])
theorem t217678_ok : checkTreeNode 11 72 14 [2,7,1,0,5,6,12,3,13,4] [] [] t217678 = true := by
  dsimp only [t217678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224779_ok,t224780_ok]
  decide +kernel
def t217677 : CertTree := (.conflictDup 1 4 5 8)
theorem t217677_ok : checkTreeNode 11 72 14 [2,7,1,13,5,6,12,3,0,4] [] [] t217677 = true := by
  decide +kernel
def t217676 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217676_ok : checkTreeNode 11 72 14 [2,7,1,0,5,6,12,3,0,4] [13] [] t217676 = true := by
  decide +kernel
def t217675 : CertTree := (.advance 7 9 t224778)
theorem t217675_ok : checkTreeNode 11 72 14 [2,6,1,0,5,12,10,3,11,4] [] [] t217675 = true := by
  dsimp only [t217675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224778_ok]
  decide +kernel
def t203250 : CertTree := (.advance 4 6 t217689)
theorem t203250_ok : checkTreeNode 11 72 13 [2,0,1,10,7,6,0,3,5,4] [] [] t203250 = true := by
  dsimp only [t203250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217689_ok]
  decide +kernel
def t203249 : CertTree := (.advance 4 6 t217688)
theorem t203249_ok : checkTreeNode 11 72 13 [2,0,1,10,6,7,0,3,5,4] [] [] t203249 = true := by
  dsimp only [t203249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217688_ok]
  decide +kernel
def t203248 : CertTree := (.branch false t217685 [(3,t217686),(6,t217687)])
theorem t203248_ok : checkTreeNode 11 72 13 [2,7,1,0,6,5,0,3,12,4] [] [] t203248 = true := by
  dsimp only [t203248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217685_ok,t217686_ok,t217687_ok]
  decide +kernel
def t203247 : CertTree := (.branch false t217682 [(3,t217683),(8,t217684)])
theorem t203247_ok : checkTreeNode 11 72 13 [2,7,1,0,6,5,12,3,0,4] [] [] t203247 = true := by
  dsimp only [t203247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217682_ok,t217683_ok,t217684_ok]
  decide +kernel
def t203246 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t203246_ok : checkTreeNode 11 72 13 [2,7,1,12,6,5,0,3,0,4] [] [] t203246 = true := by
  decide +kernel
def t203245 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t203245_ok : checkTreeNode 11 72 13 [2,7,1,0,6,5,0,3,0,4] [12] [] t203245 = true := by
  decide +kernel
def t203244 : CertTree := (.conflictDup 5 7 8 10)
theorem t203244_ok : checkTreeNode 11 72 13 [2,6,1,0,10,5,11,3,12,4] [] [] t203244 = true := by
  decide +kernel
def t203243 : CertTree := (.conflictDup 1 4 5 8)
theorem t203243_ok : checkTreeNode 11 72 13 [2,6,1,12,10,5,11,3,0,4] [] [] t203243 = true := by
  decide +kernel
def t203242 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203242_ok : checkTreeNode 11 72 13 [2,6,1,0,10,5,11,3,0,4] [12] [] t203242 = true := by
  decide +kernel
def t203241 : CertTree := (.branch false t217679 [(3,t217680),(6,t217681)])
theorem t203241_ok : checkTreeNode 11 72 13 [2,7,1,0,5,6,0,3,12,4] [] [] t203241 = true := by
  dsimp only [t203241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217679_ok,t217680_ok,t217681_ok]
  decide +kernel
def t203240 : CertTree := (.branch false t217676 [(3,t217677),(8,t217678)])
theorem t203240_ok : checkTreeNode 11 72 13 [2,7,1,0,5,6,12,3,0,4] [] [] t203240 = true := by
  dsimp only [t203240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217676_ok,t217677_ok,t217678_ok]
  decide +kernel
def t203239 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t203239_ok : checkTreeNode 11 72 13 [2,7,1,12,5,6,0,3,0,4] [] [] t203239 = true := by
  decide +kernel
def t203238 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t203238_ok : checkTreeNode 11 72 13 [2,7,1,0,5,6,0,3,0,4] [12] [] t203238 = true := by
  decide +kernel
def t203237 : CertTree := (.advance 6 8 t217675)
theorem t203237_ok : checkTreeNode 11 72 13 [2,6,1,0,5,12,10,3,11,4] [] [] t203237 = true := by
  dsimp only [t203237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217675_ok]
  decide +kernel
def t203236 : CertTree := (.conflictDup 2 5 7 10)
theorem t203236_ok : checkTreeNode 11 72 13 [2,6,1,12,5,0,10,3,11,4] [] [] t203236 = true := by
  decide +kernel
def t203235 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203235_ok : checkTreeNode 11 72 13 [2,6,1,0,5,0,10,3,11,4] [12] [] t203235 = true := by
  decide +kernel
def t203234 : CertTree := (.conflictDup 4 6 8 10)
theorem t203234_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,10,3,12,4] [] [] t203234 = true := by
  decide +kernel
def t203233 : CertTree := (.conflictDup 2 4 6 8)
theorem t203233_ok : checkTreeNode 11 72 13 [2,6,1,12,5,11,10,3,0,4] [] [] t203233 = true := by
  decide +kernel
def t203232 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203232_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,10,3,0,4] [12] [] t203232 = true := by
  decide +kernel
def t203231 : CertTree := (.conflictDup 4 6 7 9)
theorem t203231_ok : checkTreeNode 11 72 13 [2,6,1,0,5,10,11,3,12,4] [] [] t203231 = true := by
  decide +kernel
def t203230 : CertTree := (.conflictDup 1 5 5 8)
theorem t203230_ok : checkTreeNode 11 72 13 [2,6,1,12,5,10,11,3,0,4] [] [] t203230 = true := by
  decide +kernel
def t203229 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203229_ok : checkTreeNode 11 72 13 [2,6,1,0,5,10,11,3,0,4] [12] [] t203229 = true := by
  decide +kernel
def t177132 : CertTree := (.advance 7 10 t203250)
theorem t177132_ok : checkTreeNode 11 72 12 [2,0,1,10,7,6,0,3,5,4] [] [] t177132 = true := by
  dsimp only [t177132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203250_ok]
  decide +kernel
def t177131 : CertTree := (.advance 7 10 t203249)
theorem t177131_ok : checkTreeNode 11 72 12 [2,0,1,10,6,7,0,3,5,4] [] [] t177131 = true := by
  dsimp only [t177131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203249_ok]
  decide +kernel
def t177130 : CertTree := (.branch false t203245 [(3,t203246),(6,t203247),(8,t203248)])
theorem t177130_ok : checkTreeNode 11 72 12 [2,7,1,0,6,5,0,3,0,4] [] [] t177130 = true := by
  dsimp only [t177130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203245_ok,t203246_ok,t203247_ok,t203248_ok]
  decide +kernel
def t177129 : CertTree := (.conflictDup 4 6 8 10)
theorem t177129_ok : checkTreeNode 11 72 12 [2,6,1,0,10,5,0,3,11,4] [] [] t177129 = true := by
  decide +kernel
def t177128 : CertTree := (.branch false t203242 [(3,t203243),(8,t203244)])
theorem t177128_ok : checkTreeNode 11 72 12 [2,6,1,0,10,5,11,3,0,4] [] [] t177128 = true := by
  dsimp only [t177128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203242_ok,t203243_ok,t203244_ok]
  decide +kernel
def t177127 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t177127_ok : checkTreeNode 11 72 12 [2,6,1,11,10,5,0,3,0,4] [] [] t177127 = true := by
  decide +kernel
def t177126 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177126_ok : checkTreeNode 11 72 12 [2,6,1,0,10,5,0,3,0,4] [11] [] t177126 = true := by
  decide +kernel
def t177125 : CertTree := (.branch false t203238 [(3,t203239),(6,t203240),(8,t203241)])
theorem t177125_ok : checkTreeNode 11 72 12 [2,7,1,0,5,6,0,3,0,4] [] [] t177125 = true := by
  dsimp only [t177125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203238_ok,t203239_ok,t203240_ok,t203241_ok]
  decide +kernel
def t177124 : CertTree := (.branch false t203235 [(3,t203236),(5,t203237)])
theorem t177124_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,10,3,11,4] [] [] t177124 = true := by
  dsimp only [t177124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203235_ok,t203236_ok,t203237_ok]
  decide +kernel
def t177123 : CertTree := (.branch false t203232 [(3,t203233),(8,t203234)])
theorem t177123_ok : checkTreeNode 11 72 12 [2,6,1,0,5,11,10,3,0,4] [] [] t177123 = true := by
  dsimp only [t177123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203232_ok,t203233_ok,t203234_ok]
  decide +kernel
def t177122 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177122_ok : checkTreeNode 11 72 12 [2,6,1,11,5,0,10,3,0,4] [] [] t177122 = true := by
  decide +kernel
def t177121 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177121_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,10,3,0,4] [11] [] t177121 = true := by
  decide +kernel
def t177120 : CertTree := (.conflictDup 4 6 8 10)
theorem t177120_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,0,3,11,4] [] [] t177120 = true := by
  decide +kernel
def t177119 : CertTree := (.branch false t203229 [(3,t203230),(8,t203231)])
theorem t177119_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,11,3,0,4] [] [] t177119 = true := by
  dsimp only [t177119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203229_ok,t203230_ok,t203231_ok]
  decide +kernel
def t177118 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177118_ok : checkTreeNode 11 72 12 [2,6,1,11,5,10,0,3,0,4] [] [] t177118 = true := by
  decide +kernel
def t177117 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177117_ok : checkTreeNode 11 72 12 [2,6,1,0,5,10,0,3,0,4] [11] [] t177117 = true := by
  decide +kernel
def t142678 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t142678_ok : checkTreeNode 11 72 11 [2,0,1,0,4,7,10,6,3,5] [] [] t142678 = true := by
  decide +kernel
def t142677 : CertTree := (.conflictDup 3 5 7 10)
theorem t142677_ok : checkTreeNode 11 72 11 [2,0,1,10,4,7,0,6,3,5] [] [] t142677 = true := by
  decide +kernel
def t142676 : CertTree := (.conflictDup 1 3 4 6)
theorem t142676_ok : checkTreeNode 11 72 11 [2,10,1,0,4,7,0,6,3,5] [] [] t142676 = true := by
  decide +kernel
def t142675 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142675_ok : checkTreeNode 11 72 11 [2,0,1,0,4,7,0,6,3,5] [10] [] t142675 = true := by
  decide +kernel
def t142674 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t142674_ok : checkTreeNode 11 72 11 [2,0,1,0,4,7,10,5,3,6] [] [] t142674 = true := by
  decide +kernel
def t142673 : CertTree := (.conflictDup 3 5 7 10)
theorem t142673_ok : checkTreeNode 11 72 11 [2,0,1,10,4,7,0,5,3,6] [] [] t142673 = true := by
  decide +kernel
def t142672 : CertTree := (.conflictDup 1 3 4 6)
theorem t142672_ok : checkTreeNode 11 72 11 [2,10,1,0,4,7,0,5,3,6] [] [] t142672 = true := by
  decide +kernel
def t142671 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142671_ok : checkTreeNode 11 72 11 [2,0,1,0,4,7,0,5,3,6] [10] [] t142671 = true := by
  decide +kernel
def t142670 : CertTree := (.conflictDup 4 6 6 8)
theorem t142670_ok : checkTreeNode 11 72 11 [2,0,1,0,7,6,10,3,5,4] [] [] t142670 = true := by
  decide +kernel
def t142669 : CertTree := (.advance 2 4 t177132)
theorem t142669_ok : checkTreeNode 11 72 11 [2,0,1,10,7,6,0,3,5,4] [] [] t142669 = true := by
  dsimp only [t142669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177132_ok]
  decide +kernel
def t142668 : CertTree := (.conflictDup 0 2 7 10)
theorem t142668_ok : checkTreeNode 11 72 11 [2,10,1,0,7,6,0,3,5,4] [] [] t142668 = true := by
  decide +kernel
def t142667 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142667_ok : checkTreeNode 11 72 11 [2,0,1,0,7,6,0,3,5,4] [10] [] t142667 = true := by
  decide +kernel
def t142666 : CertTree := (.conflictDup 4 6 6 8)
theorem t142666_ok : checkTreeNode 11 72 11 [2,0,1,0,6,7,10,3,5,4] [] [] t142666 = true := by
  decide +kernel
def t142665 : CertTree := (.advance 2 4 t177131)
theorem t142665_ok : checkTreeNode 11 72 11 [2,0,1,10,6,7,0,3,5,4] [] [] t142665 = true := by
  dsimp only [t142665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177131_ok]
  decide +kernel
def t142664 : CertTree := (.conflictDup 0 2 7 10)
theorem t142664_ok : checkTreeNode 11 72 11 [2,10,1,0,6,7,0,3,5,4] [] [] t142664 = true := by
  decide +kernel
def t142663 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142663_ok : checkTreeNode 11 72 11 [2,0,1,0,6,7,0,3,5,4] [10] [] t142663 = true := by
  decide +kernel
def t142662 : CertTree := (.advance 4 6 t177130)
theorem t142662_ok : checkTreeNode 11 72 11 [2,7,1,0,6,5,0,3,0,4] [] [] t142662 = true := by
  dsimp only [t142662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177130_ok]
  decide +kernel
def t142661 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t142661_ok : checkTreeNode 11 72 11 [2,6,1,0,0,5,0,3,10,4] [] [] t142661 = true := by
  decide +kernel
def t142660 : CertTree := (.dual 10000 [(1667,p 0x1525281a48841842082102),(1666,p 0x5494a06922106)] [])
theorem t142660_ok : checkTreeNode 11 72 11 [2,6,1,0,0,5,10,3,0,4] [] [] t142660 = true := by
  decide +kernel
def t142659 : CertTree := (.branch false t177126 [(3,t177127),(6,t177128),(8,t177129)])
theorem t142659_ok : checkTreeNode 11 72 11 [2,6,1,0,10,5,0,3,0,4] [] [] t142659 = true := by
  dsimp only [t142659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177126_ok,t177127_ok,t177128_ok,t177129_ok]
  decide +kernel
def t142658 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t142658_ok : checkTreeNode 11 72 11 [2,6,1,10,0,5,0,3,0,4] [] [] t142658 = true := by
  decide +kernel
def t142657 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t142657_ok : checkTreeNode 11 72 11 [2,6,1,0,0,5,0,3,0,4] [10] [] t142657 = true := by
  decide +kernel
def t142656 : CertTree := (.advance 4 6 t177125)
theorem t142656_ok : checkTreeNode 11 72 11 [2,7,1,0,5,6,0,3,0,4] [] [] t142656 = true := by
  dsimp only [t142656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177125_ok]
  decide +kernel
def t142655 : CertTree := (.dual 2 [(1,p 0x44d18c5122106)] [])
theorem t142655_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,0,3,10,4] [] [] t142655 = true := by
  decide +kernel
def t142654 : CertTree := (.branch false t177121 [(3,t177122),(5,t177123),(8,t177124)])
theorem t142654_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,10,3,0,4] [] [] t142654 = true := by
  dsimp only [t142654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177121_ok,t177122_ok,t177123_ok,t177124_ok]
  decide +kernel
def t142653 : CertTree := (.branch false t177117 [(3,t177118),(6,t177119),(8,t177120)])
theorem t142653_ok : checkTreeNode 11 72 11 [2,6,1,0,5,10,0,3,0,4] [] [] t142653 = true := by
  dsimp only [t142653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177117_ok,t177118_ok,t177119_ok,t177120_ok]
  decide +kernel
def t142652 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t142652_ok : checkTreeNode 11 72 11 [2,6,1,10,5,0,0,3,0,4] [] [] t142652 = true := by
  decide +kernel
def t142651 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t142651_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,0,3,0,4] [10] [] t142651 = true := by
  decide +kernel
def t103222 : CertTree := (.branch false t142675 [(1,t142676),(3,t142677),(6,t142678)])
theorem t103222_ok : checkTreeNode 11 72 10 [2,0,1,0,4,7,0,6,3,5] [] [] t103222 = true := by
  dsimp only [t103222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142675_ok,t142676_ok,t142677_ok,t142678_ok]
  decide +kernel
def t103221 : CertTree := (.conflictDup 4 7 7 10)
theorem t103221_ok : checkTreeNode 11 72 10 [2,0,1,0,4,7,6,9,3,5] [] [] t103221 = true := by
  decide +kernel
def t103220 : CertTree := (.conflictDup 3 5 5 7)
theorem t103220_ok : checkTreeNode 11 72 10 [2,0,1,9,4,7,6,0,3,5] [] [] t103220 = true := by
  decide +kernel
def t103219 : CertTree := (.conflictDup 0 2 4 6)
theorem t103219_ok : checkTreeNode 11 72 10 [2,9,1,0,4,7,6,0,3,5] [] [] t103219 = true := by
  decide +kernel
def t103218 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103218_ok : checkTreeNode 11 72 10 [2,0,1,0,4,7,6,0,3,5] [9] [] t103218 = true := by
  decide +kernel
def t103217 : CertTree := (.conflictDup 4 7 7 10)
theorem t103217_ok : checkTreeNode 11 72 10 [2,0,1,0,4,6,7,9,3,5] [] [] t103217 = true := by
  decide +kernel
def t103216 : CertTree := (.conflictDup 3 5 5 7)
theorem t103216_ok : checkTreeNode 11 72 10 [2,0,1,9,4,6,7,0,3,5] [] [] t103216 = true := by
  decide +kernel
def t103215 : CertTree := (.conflictDup 1 3 4 6)
theorem t103215_ok : checkTreeNode 11 72 10 [2,9,1,0,4,6,7,0,3,5] [] [] t103215 = true := by
  decide +kernel
def t103214 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103214_ok : checkTreeNode 11 72 10 [2,0,1,0,4,6,7,0,3,5] [9] [] t103214 = true := by
  decide +kernel
def t103213 : CertTree := (.branch false t142671 [(1,t142672),(3,t142673),(6,t142674)])
theorem t103213_ok : checkTreeNode 11 72 10 [2,0,1,0,4,7,0,5,3,6] [] [] t103213 = true := by
  dsimp only [t103213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142671_ok,t142672_ok,t142673_ok,t142674_ok]
  decide +kernel
def t103212 : CertTree := (.branch false t142667 [(1,t142668),(3,t142669),(6,t142670)])
theorem t103212_ok : checkTreeNode 11 72 10 [2,0,1,0,7,6,0,3,5,4] [] [] t103212 = true := by
  dsimp only [t103212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142667_ok,t142668_ok,t142669_ok,t142670_ok]
  decide +kernel
def t103211 : CertTree := (.branch false t142663 [(1,t142664),(3,t142665),(6,t142666)])
theorem t103211_ok : checkTreeNode 11 72 10 [2,0,1,0,6,7,0,3,5,4] [] [] t103211 = true := by
  dsimp only [t103211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142663_ok,t142664_ok,t142665_ok,t142666_ok]
  decide +kernel
def t103210 : CertTree := (.advance 0 3 t142662)
theorem t103210_ok : checkTreeNode 11 72 10 [2,7,1,0,6,5,0,3,0,4] [] [] t103210 = true := by
  dsimp only [t103210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142662_ok]
  decide +kernel
def t103209 : CertTree := (.branch false t142657 [(3,t142658),(4,t142659),(6,t142660),(8,t142661)])
theorem t103209_ok : checkTreeNode 11 72 10 [2,6,1,0,0,5,0,3,0,4] [] [] t103209 = true := by
  dsimp only [t103209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142657_ok,t142658_ok,t142659_ok,t142660_ok,t142661_ok]
  decide +kernel
def t103208 : CertTree := (.advance 0 3 t142656)
theorem t103208_ok : checkTreeNode 11 72 10 [2,7,1,0,5,6,0,3,0,4] [] [] t103208 = true := by
  dsimp only [t103208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142656_ok]
  decide +kernel
def t103207 : CertTree := (.branch false t142651 [(3,t142652),(5,t142653),(6,t142654),(8,t142655)])
theorem t103207_ok : checkTreeNode 11 72 10 [2,6,1,0,5,0,0,3,0,4] [] [] t103207 = true := by
  dsimp only [t103207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142651_ok,t142652_ok,t142653_ok,t142654_ok,t142655_ok]
  decide +kernel
def t64033 : CertTree := (.advance 7 9 t103222)
theorem t64033_ok : checkTreeNode 11 72 9 [2,0,1,0,4,7,0,6,3,5] [] [] t64033 = true := by
  dsimp only [t64033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103222_ok]
  decide +kernel
def t64032 : CertTree := (.branch false t103218 [(1,t103219),(3,t103220),(7,t103221)])
theorem t64032_ok : checkTreeNode 11 72 9 [2,0,1,0,4,7,6,0,3,5] [] [] t64032 = true := by
  dsimp only [t64032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103218_ok,t103219_ok,t103220_ok,t103221_ok]
  decide +kernel
def t64031 : CertTree := (.branch false t103214 [(1,t103215),(3,t103216),(7,t103217)])
theorem t64031_ok : checkTreeNode 11 72 9 [2,0,1,0,4,6,7,0,3,5] [] [] t64031 = true := by
  dsimp only [t64031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103214_ok,t103215_ok,t103216_ok,t103217_ok]
  decide +kernel
def t64030 : CertTree := (.advance 8 10 t103213)
theorem t64030_ok : checkTreeNode 11 72 9 [2,0,1,0,4,7,0,5,3,6] [] [] t64030 = true := by
  dsimp only [t64030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103213_ok]
  decide +kernel
def t64029 : CertTree := (.conflictDup 4 6 7 9)
theorem t64029_ok : checkTreeNode 11 72 9 [2,0,1,0,4,7,5,8,3,6] [] [] t64029 = true := by
  decide +kernel
def t64028 : CertTree := (.conflictDup 2 4 8 10)
theorem t64028_ok : checkTreeNode 11 72 9 [2,0,1,8,4,7,5,0,3,6] [] [] t64028 = true := by
  decide +kernel
def t64027 : CertTree := (.conflictDup 1 3 8 10)
theorem t64027_ok : checkTreeNode 11 72 9 [2,8,1,0,4,7,5,0,3,6] [] [] t64027 = true := by
  decide +kernel
def t64026 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t64026_ok : checkTreeNode 11 72 9 [2,0,1,0,4,7,5,0,3,6] [8] [] t64026 = true := by
  decide +kernel
def t64025 : CertTree := (.advance 8 10 t103212)
theorem t64025_ok : checkTreeNode 11 72 9 [2,0,1,0,7,6,0,3,5,4] [] [] t64025 = true := by
  dsimp only [t64025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103212_ok]
  decide +kernel
def t64024 : CertTree := (.advance 8 10 t103211)
theorem t64024_ok : checkTreeNode 11 72 9 [2,0,1,0,6,7,0,3,5,4] [] [] t64024 = true := by
  dsimp only [t64024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103211_ok]
  decide +kernel
def t64023 : CertTree := (.conflictDup 5 7 7 10)
theorem t64023_ok : checkTreeNode 11 72 9 [2,0,1,0,7,5,8,3,6,4] [] [] t64023 = true := by
  decide +kernel
def t64022 : CertTree := (.conflictDup 2 4 7 9)
theorem t64022_ok : checkTreeNode 11 72 9 [2,0,1,8,7,5,0,3,6,4] [] [] t64022 = true := by
  decide +kernel
def t64021 : CertTree := (.conflictDup 0 2 8 10)
theorem t64021_ok : checkTreeNode 11 72 9 [2,8,1,0,7,5,0,3,6,4] [] [] t64021 = true := by
  decide +kernel
def t64020 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64020_ok : checkTreeNode 11 72 9 [2,0,1,0,7,5,0,3,6,4] [8] [] t64020 = true := by
  decide +kernel
def t64019 : CertTree := (.advance 0 2 t103210)
theorem t64019_ok : checkTreeNode 11 72 9 [2,7,1,0,6,5,0,3,0,4] [] [] t64019 = true := by
  dsimp only [t64019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103210_ok]
  decide +kernel
def t64018 : CertTree := (.advance 0 3 t103209)
theorem t64018_ok : checkTreeNode 11 72 9 [2,6,1,0,0,5,0,3,0,4] [] [] t64018 = true := by
  dsimp only [t64018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103209_ok]
  decide +kernel
def t64017 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t64017_ok : checkTreeNode 11 72 9 [2,0,1,0,5,7,8,3,6,4] [] [] t64017 = true := by
  decide +kernel
def t64016 : CertTree := (.conflictDup 3 5 7 10)
theorem t64016_ok : checkTreeNode 11 72 9 [2,0,1,8,5,7,0,3,6,4] [] [] t64016 = true := by
  decide +kernel
def t64015 : CertTree := (.conflictDup 0 2 8 10)
theorem t64015_ok : checkTreeNode 11 72 9 [2,8,1,0,5,7,0,3,6,4] [] [] t64015 = true := by
  decide +kernel
def t64014 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64014_ok : checkTreeNode 11 72 9 [2,0,1,0,5,7,0,3,6,4] [8] [] t64014 = true := by
  decide +kernel
def t64013 : CertTree := (.advance 0 2 t103208)
theorem t64013_ok : checkTreeNode 11 72 9 [2,7,1,0,5,6,0,3,0,4] [] [] t64013 = true := by
  dsimp only [t64013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103208_ok]
  decide +kernel
def t64012 : CertTree := (.advance 0 3 t103207)
theorem t64012_ok : checkTreeNode 11 72 9 [2,6,1,0,5,0,0,3,0,4] [] [] t64012 = true := by
  dsimp only [t64012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103207_ok]
  decide +kernel
def t32945 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32945_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,7,6,3,5] [] [] t32945 = true := by
  decide +kernel
def t32944 : CertTree := (.advance 8 10 t64033)
theorem t32944_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,0,6,3,5] [] [] t32944 = true := by
  dsimp only [t32944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64033_ok]
  decide +kernel
def t32943 : CertTree := (.conflictDup 2 4 8 10)
theorem t32943_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,0,6,3,5] [] [] t32943 = true := by
  decide +kernel
def t32942 : CertTree := (.conflictDup 1 3 8 10)
theorem t32942_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,0,6,3,5] [] [] t32942 = true := by
  decide +kernel
def t32941 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32941_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,0,6,3,5] [7] [] t32941 = true := by
  decide +kernel
def t32940 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32940_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,6,7,3,5] [] [] t32940 = true := by
  decide +kernel
def t32939 : CertTree := (.advance 8 10 t64032)
theorem t32939_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,6,0,3,5] [] [] t32939 = true := by
  dsimp only [t32939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64032_ok]
  decide +kernel
def t32938 : CertTree := (.conflictDup 2 4 8 10)
theorem t32938_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,6,0,3,5] [] [] t32938 = true := by
  decide +kernel
def t32937 : CertTree := (.conflictDup 1 3 8 10)
theorem t32937_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,6,0,3,5] [] [] t32937 = true := by
  decide +kernel
def t32936 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32936_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,6,0,3,5] [7] [] t32936 = true := by
  decide +kernel
def t32935 : CertTree := (.conflictDup 4 6 7 9)
theorem t32935_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,7,3,5] [] [] t32935 = true := by
  decide +kernel
def t32934 : CertTree := (.advance 8 10 t64031)
theorem t32934_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,7,0,3,5] [] [] t32934 = true := by
  dsimp only [t32934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64031_ok]
  decide +kernel
def t32933 : CertTree := (.conflictDup 2 4 8 10)
theorem t32933_ok : checkTreeNode 11 72 8 [2,0,1,7,4,6,0,0,3,5] [] [] t32933 = true := by
  decide +kernel
def t32932 : CertTree := (.conflictDup 1 3 8 10)
theorem t32932_ok : checkTreeNode 11 72 8 [2,7,1,0,4,6,0,0,3,5] [] [] t32932 = true := by
  decide +kernel
def t32931 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t32931_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,0,3,5] [7] [] t32931 = true := by
  decide +kernel
def t32930 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32930_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,7,5,3,6] [] [] t32930 = true := by
  decide +kernel
def t32929 : CertTree := (.advance 7 9 t64030)
theorem t32929_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,0,5,3,6] [] [] t32929 = true := by
  dsimp only [t32929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64030_ok]
  decide +kernel
def t32928 : CertTree := (.conflictDup 2 4 7 9)
theorem t32928_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,0,5,3,6] [] [] t32928 = true := by
  decide +kernel
def t32927 : CertTree := (.conflictDup 0 2 8 10)
theorem t32927_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,0,5,3,6] [] [] t32927 = true := by
  decide +kernel
def t32926 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32926_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,0,5,3,6] [7] [] t32926 = true := by
  decide +kernel
def t32925 : CertTree := (.conflictDup 4 6 8 10)
theorem t32925_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,5,3,7] [] [] t32925 = true := by
  decide +kernel
def t32924 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t32924_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,7,5,3,0] [] [] t32924 = true := by
  decide +kernel
def t32923 : CertTree := (.conflictDup 2 4 7 9)
theorem t32923_ok : checkTreeNode 11 72 8 [2,0,1,7,4,6,0,5,3,0] [] [] t32923 = true := by
  decide +kernel
def t32922 : CertTree := (.conflictDup 1 3 7 9)
theorem t32922_ok : checkTreeNode 11 72 8 [2,7,1,0,4,6,0,5,3,0] [] [] t32922 = true := by
  decide +kernel
def t32921 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t32921_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,5,3,0] [7] [] t32921 = true := by
  decide +kernel
def t32920 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32920_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,5,7,3,6] [] [] t32920 = true := by
  decide +kernel
def t32919 : CertTree := (.branch false t64026 [(1,t64027),(3,t64028),(7,t64029)])
theorem t32919_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,5,0,3,6] [] [] t32919 = true := by
  dsimp only [t32919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64026_ok,t64027_ok,t64028_ok,t64029_ok]
  decide +kernel
def t32918 : CertTree := (.dual 10002 [(476,p 0x2a520e4c831439881cc3162882),(238,p 0x2a520e3c731439881cc3162882),(715,p 0xa94838f1cc5122082)] [])
theorem t32918_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,5,0,3,6] [] [] t32918 = true := by
  decide +kernel
def t32917 : CertTree := (.conflictDup 0 2 8 10)
theorem t32917_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,5,0,3,6] [] [] t32917 = true := by
  decide +kernel
def t32916 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32916_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,5,0,3,6] [7] [] t32916 = true := by
  decide +kernel
def t32915 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t32915_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,7,3,5,4] [] [] t32915 = true := by
  decide +kernel
def t32914 : CertTree := (.advance 7 9 t64025)
theorem t32914_ok : checkTreeNode 11 72 8 [2,0,1,0,7,6,0,3,5,4] [] [] t32914 = true := by
  dsimp only [t32914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64025_ok]
  decide +kernel
def t32913 : CertTree := (.conflictDup 2 4 7 9)
theorem t32913_ok : checkTreeNode 11 72 8 [2,0,1,7,0,6,0,3,5,4] [] [] t32913 = true := by
  decide +kernel
def t32912 : CertTree := (.conflictDup 0 2 8 10)
theorem t32912_ok : checkTreeNode 11 72 8 [2,7,1,0,0,6,0,3,5,4] [] [] t32912 = true := by
  decide +kernel
def t32911 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32911_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,0,3,5,4] [7] [] t32911 = true := by
  decide +kernel
def t32910 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32910_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,7,3,5,4] [] [] t32910 = true := by
  decide +kernel
def t32909 : CertTree := (.advance 7 9 t64024)
theorem t32909_ok : checkTreeNode 11 72 8 [2,0,1,0,6,7,0,3,5,4] [] [] t32909 = true := by
  dsimp only [t32909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64024_ok]
  decide +kernel
def t32908 : CertTree := (.conflictDup 2 4 7 9)
theorem t32908_ok : checkTreeNode 11 72 8 [2,0,1,7,6,0,0,3,5,4] [] [] t32908 = true := by
  decide +kernel
def t32907 : CertTree := (.conflictDup 0 2 8 10)
theorem t32907_ok : checkTreeNode 11 72 8 [2,7,1,0,6,0,0,3,5,4] [] [] t32907 = true := by
  decide +kernel
def t32906 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32906_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,0,3,5,4] [7] [] t32906 = true := by
  decide +kernel
def t32905 : CertTree := (.conflictDup 6 8 8 10)
theorem t32905_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,7,3,6,4] [] [] t32905 = true := by
  decide +kernel
def t32904 : CertTree := (.branch false t64020 [(1,t64021),(3,t64022),(6,t64023)])
theorem t32904_ok : checkTreeNode 11 72 8 [2,0,1,0,7,5,0,3,6,4] [] [] t32904 = true := by
  dsimp only [t32904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64020_ok,t64021_ok,t64022_ok,t64023_ok]
  decide +kernel
def t32903 : CertTree := (.dual 10003 [(556,p 0x1528e61a314818a3122082),(1111,p 0x1320e61a314818a3122082)] [])
theorem t32903_ok : checkTreeNode 11 72 8 [2,0,1,7,0,5,0,3,6,4] [] [] t32903 = true := by
  decide +kernel
def t32902 : CertTree := (.conflictDup 0 3 8 10)
theorem t32902_ok : checkTreeNode 11 72 8 [2,7,1,0,0,5,0,3,6,4] [] [] t32902 = true := by
  decide +kernel
def t32901 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32901_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,0,3,6,4] [7] [] t32901 = true := by
  decide +kernel
def t32900 : CertTree := (.conflictDup 4 6 8 10)
theorem t32900_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,0,3,7,4] [] [] t32900 = true := by
  decide +kernel
def t32899 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32899_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,7,3,0,4] [] [] t32899 = true := by
  decide +kernel
def t32898 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32898_ok : checkTreeNode 11 72 8 [2,0,1,7,6,5,0,3,0,4] [] [] t32898 = true := by
  decide +kernel
def t32897 : CertTree := (.advance 1 3 t64019)
theorem t32897_ok : checkTreeNode 11 72 8 [2,7,1,0,6,5,0,3,0,4] [] [] t32897 = true := by
  dsimp only [t32897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64019_ok]
  decide +kernel
def t32896 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32896_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,0,3,0,4] [7] [] t32896 = true := by
  decide +kernel
def t32895 : CertTree := (.advance 0 2 t64018)
theorem t32895_ok : checkTreeNode 11 72 8 [2,6,1,0,0,5,0,3,0,4] [] [] t32895 = true := by
  dsimp only [t32895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64018_ok]
  decide +kernel
def t32894 : CertTree := (.conflictDup 6 8 8 10)
theorem t32894_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,7,3,6,4] [] [] t32894 = true := by
  decide +kernel
def t32893 : CertTree := (.branch false t64014 [(1,t64015),(3,t64016),(6,t64017)])
theorem t32893_ok : checkTreeNode 11 72 8 [2,0,1,0,5,7,0,3,6,4] [] [] t32893 = true := by
  dsimp only [t32893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64014_ok,t64015_ok,t64016_ok,t64017_ok]
  decide +kernel
def t32892 : CertTree := (.conflictDup 2 5 7 10)
theorem t32892_ok : checkTreeNode 11 72 8 [2,0,1,7,5,0,0,3,6,4] [] [] t32892 = true := by
  decide +kernel
def t32891 : CertTree := (.conflictDup 0 3 8 10)
theorem t32891_ok : checkTreeNode 11 72 8 [2,7,1,0,5,0,0,3,6,4] [] [] t32891 = true := by
  decide +kernel
def t32890 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32890_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,0,3,6,4] [7] [] t32890 = true := by
  decide +kernel
def t32889 : CertTree := (.conflictDup 4 6 8 10)
theorem t32889_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,0,3,7,4] [] [] t32889 = true := by
  decide +kernel
def t32888 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32888_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,7,3,0,4] [] [] t32888 = true := by
  decide +kernel
def t32887 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32887_ok : checkTreeNode 11 72 8 [2,0,1,7,5,6,0,3,0,4] [] [] t32887 = true := by
  decide +kernel
def t32886 : CertTree := (.advance 1 3 t64013)
theorem t32886_ok : checkTreeNode 11 72 8 [2,7,1,0,5,6,0,3,0,4] [] [] t32886 = true := by
  dsimp only [t32886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64013_ok]
  decide +kernel
def t32885 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32885_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,0,3,0,4] [7] [] t32885 = true := by
  decide +kernel
def t32884 : CertTree := (.advance 0 2 t64012)
theorem t32884_ok : checkTreeNode 11 72 8 [2,6,1,0,5,0,0,3,0,4] [] [] t32884 = true := by
  dsimp only [t32884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64012_ok]
  decide +kernel
def t14149 : CertTree := (.branch false t32941 [(1,t32942),(3,t32943),(5,t32944),(6,t32945)])
theorem t14149_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,6,3,5] [] [] t14149 = true := by
  dsimp only [t14149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32941_ok,t32942_ok,t32943_ok,t32944_ok,t32945_ok]
  decide +kernel
def t14148 : CertTree := (.branch false t32936 [(1,t32937),(3,t32938),(5,t32939),(7,t32940)])
theorem t14148_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,6,0,3,5] [] [] t14148 = true := by
  dsimp only [t14148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32936_ok,t32937_ok,t32938_ok,t32939_ok,t32940_ok]
  decide +kernel
def t14147 : CertTree := (.branch false t32931 [(1,t32932),(3,t32933),(6,t32934),(7,t32935)])
theorem t14147_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,0,0,3,5] [] [] t14147 = true := by
  dsimp only [t14147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32931_ok,t32932_ok,t32933_ok,t32934_ok,t32935_ok]
  decide +kernel
def t14146 : CertTree := (.dual 10000 [(156,p 0x5554c831439881cc3162882),(1094,p 0x555447314318818c3162882),(312,p 0x2a79a318a),(313,p 0x39ce)] [])
theorem t14146_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,0,0,3,5] [] [] t14146 = true := by
  decide +kernel
def t14145 : CertTree := (.conflictDup 0 2 8 10)
theorem t14145_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,0,0,3,5] [] [] t14145 = true := by
  decide +kernel
def t14144 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14144_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,0,3,5] [6] [] t14144 = true := by
  decide +kernel
def t14143 : CertTree := (.branch false t32926 [(1,t32927),(3,t32928),(5,t32929),(6,t32930)])
theorem t14143_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,5,3,6] [] [] t14143 = true := by
  dsimp only [t14143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32926_ok,t32927_ok,t32928_ok,t32929_ok,t32930_ok]
  decide +kernel
def t14142 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14142_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,6,5,3,0] [] [] t14142 = true := by
  decide +kernel
def t14141 : CertTree := (.branch false t32921 [(1,t32922),(3,t32923),(6,t32924),(9,t32925)])
theorem t14141_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,0,5,3,0] [] [] t14141 = true := by
  dsimp only [t14141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32921_ok,t32922_ok,t32923_ok,t32924_ok,t32925_ok]
  decide +kernel
def t14140 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t14140_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,0,5,3,0] [] [] t14140 = true := by
  decide +kernel
def t14139 : CertTree := (.conflictDup 0 2 7 9)
theorem t14139_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,0,5,3,0] [] [] t14139 = true := by
  decide +kernel
def t14138 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t14138_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,5,3,0] [6] [] t14138 = true := by
  decide +kernel
def t14137 : CertTree := (.branch false t32916 [(1,t32917),(3,t32918),(5,t32919),(7,t32920)])
theorem t14137_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,5,0,3,6] [] [] t14137 = true := by
  dsimp only [t14137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32916_ok,t32917_ok,t32918_ok,t32919_ok,t32920_ok]
  decide +kernel
def t14136 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14136_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,5,6,3,0] [] [] t14136 = true := by
  decide +kernel
def t14135 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t14135_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,5,0,3,0] [] [] t14135 = true := by
  decide +kernel
def t14134 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4c731439881cc3162882),(1153,p 0xa94a495250722318a18c4122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t14134_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,5,0,3,0] [] [] t14134 = true := by
  decide +kernel
def t14133 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t14133_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,5,0,3,0] [] [] t14133 = true := by
  decide +kernel
def t14132 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14132_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,5,0,3,0] [6] [] t14132 = true := by
  decide +kernel
def t14131 : CertTree := (.conflictDup 4 6 8 10)
theorem t14131_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,0,3,6] [] [] t14131 = true := by
  decide +kernel
def t14130 : CertTree := (.conflictDup 4 6 7 9)
theorem t14130_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,6,3,0] [] [] t14130 = true := by
  decide +kernel
def t14129 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t14129_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,6,0,3,0] [] [] t14129 = true := by
  decide +kernel
def t14128 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t14128_ok : checkTreeNode 11 72 7 [2,0,1,6,4,5,0,0,3,0] [] [] t14128 = true := by
  decide +kernel
def t14127 : CertTree := (.conflictDup 0 3 4 6)
theorem t14127_ok : checkTreeNode 11 72 7 [2,6,1,0,4,5,0,0,3,0] [] [] t14127 = true := by
  decide +kernel
def t14126 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t14126_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,0,3,0] [6] [] t14126 = true := by
  decide +kernel
def t14125 : CertTree := (.conflictDup 6 8 8 10)
theorem t14125_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,6,3,5,4] [] [] t14125 = true := by
  decide +kernel
def t14124 : CertTree := (.branch false t32911 [(1,t32912),(3,t32913),(4,t32914),(6,t32915)])
theorem t14124_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,0,3,5,4] [] [] t14124 = true := by
  dsimp only [t14124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32911_ok,t32912_ok,t32913_ok,t32914_ok,t32915_ok]
  decide +kernel
def t14123 : CertTree := (.branch false t32906 [(1,t32907),(3,t32908),(5,t32909),(6,t32910)])
theorem t14123_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,0,3,5,4] [] [] t14123 = true := by
  dsimp only [t14123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32906_ok,t32907_ok,t32908_ok,t32909_ok,t32910_ok]
  decide +kernel
def t14122 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t14122_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,0,3,5,4] [] [] t14122 = true := by
  decide +kernel
def t14121 : CertTree := (.conflictDup 0 3 8 10)
theorem t14121_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,0,3,5,4] [] [] t14121 = true := by
  decide +kernel
def t14120 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14120_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,0,3,5,4] [6] [] t14120 = true := by
  decide +kernel
def t14119 : CertTree := (.branch false t32901 [(1,t32902),(3,t32903),(4,t32904),(6,t32905)])
theorem t14119_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,3,6,4] [] [] t14119 = true := by
  dsimp only [t14119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32901_ok,t32902_ok,t32903_ok,t32904_ok,t32905_ok]
  decide +kernel
def t14118 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14118_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,6,3,0,4] [] [] t14118 = true := by
  decide +kernel
def t14117 : CertTree := (.branch false t32896 [(1,t32897),(3,t32898),(6,t32899),(8,t32900)])
theorem t14117_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,0,3,0,4] [] [] t14117 = true := by
  dsimp only [t14117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32896_ok,t32897_ok,t32898_ok,t32899_ok,t32900_ok]
  decide +kernel
def t14116 : CertTree := (.dual 10002 [(833,p 0xa94941520e61e314818a3122082),(834,p 0xa94941320e61a314814a3122082),(833,p 0x4a52)] [])
theorem t14116_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,0,3,0,4] [] [] t14116 = true := by
  decide +kernel
def t14115 : CertTree := (.advance 1 3 t32895)
theorem t14115_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,0,3,0,4] [] [] t14115 = true := by
  dsimp only [t14115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32895_ok]
  decide +kernel
def t14114 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14114_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,3,0,4] [6] [] t14114 = true := by
  decide +kernel
def t14113 : CertTree := (.branch false t32890 [(1,t32891),(3,t32892),(5,t32893),(6,t32894)])
theorem t14113_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,3,6,4] [] [] t14113 = true := by
  dsimp only [t14113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32890_ok,t32891_ok,t32892_ok,t32893_ok,t32894_ok]
  decide +kernel
def t14112 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14112_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,6,3,0,4] [] [] t14112 = true := by
  decide +kernel
def t14111 : CertTree := (.branch false t32885 [(1,t32886),(3,t32887),(6,t32888),(8,t32889)])
theorem t14111_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,0,3,0,4] [] [] t14111 = true := by
  dsimp only [t14111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32885_ok,t32886_ok,t32887_ok,t32888_ok,t32889_ok]
  decide +kernel
def t14110 : CertTree := (.dual 40 [(2,p 0xa949415548314398818c3162882),(3,p 0xa9494153c7314318818c3162882),(6,p 0x4a52)] [])
theorem t14110_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,0,3,0,4] [] [] t14110 = true := by
  decide +kernel
def t14109 : CertTree := (.advance 1 3 t32884)
theorem t14109_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,0,3,0,4] [] [] t14109 = true := by
  dsimp only [t14109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32884_ok]
  decide +kernel
def t14108 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14108_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,3,0,4] [6] [] t14108 = true := by
  decide +kernel
def t4645 : CertTree := (.branch false t14144 [(1,t14145),(3,t14146),(5,t14147),(6,t14148),(7,t14149)])
theorem t4645_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,0,3,5] [] [] t4645 = true := by
  dsimp only [t4645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14144_ok,t14145_ok,t14146_ok,t14147_ok,t14148_ok,t14149_ok]
  decide +kernel
def t4644 : CertTree := (.branch false t14138 [(1,t14139),(3,t14140),(5,t14141),(6,t14142),(9,t14143)])
theorem t4644_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,5,3,0] [] [] t4644 = true := by
  dsimp only [t4644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14138_ok,t14139_ok,t14140_ok,t14141_ok,t14142_ok,t14143_ok]
  decide +kernel
def t4643 : CertTree := (.branch false t14132 [(1,t14133),(3,t14134),(5,t14135),(7,t14136),(9,t14137)])
theorem t4643_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,5,0,3,0] [] [] t4643 = true := by
  dsimp only [t4643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14132_ok,t14133_ok,t14134_ok,t14135_ok,t14136_ok,t14137_ok]
  decide +kernel
def t4642 : CertTree := (.branch false t14126 [(1,t14127),(3,t14128),(6,t14129),(7,t14130),(9,t14131)])
theorem t4642_ok : checkTreeNode 11 72 6 [2,0,1,0,4,5,0,0,3,0] [] [] t4642 = true := by
  dsimp only [t4642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14126_ok,t14127_ok,t14128_ok,t14129_ok,t14130_ok,t14131_ok]
  decide +kernel
def t4641 : CertTree := (.dual 10001 [(313,p 0x2a52925554c7314398818c3162882),(937,p 0x2a52925553c7314398818c3162882),(625,p 0x54a524a9e318c)] [])
theorem t4641_ok : checkTreeNode 11 72 6 [2,0,1,5,4,0,0,0,3,0] [] [] t4641 = true := by
  decide +kernel
def t4640 : CertTree := (.dual 10002 [(476,p 0x2a52925533c731458a41852082902),(953,p 0x1529492a99e398a2c520c2104),(1428,p 0x2a52924cf3463142108),(1429,p 0x1529491e318c)] [])
theorem t4640_ok : checkTreeNode 11 72 6 [2,5,1,0,4,0,0,0,3,0] [] [] t4640 = true := by
  decide +kernel
def t4639 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t4639_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,0,3,0] [5] [] t4639 = true := by
  decide +kernel
def t4638 : CertTree := (.branch false t14120 [(1,t14121),(3,t14122),(4,t14123),(5,t14124),(6,t14125)])
theorem t4638_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,3,5,4] [] [] t4638 = true := by
  dsimp only [t4638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14120_ok,t14121_ok,t14122_ok,t14123_ok,t14124_ok,t14125_ok]
  decide +kernel
def t4637 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t4637_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,5,3,0,4] [] [] t4637 = true := by
  decide +kernel
def t4636 : CertTree := (.branch false t14114 [(1,t14115),(3,t14116),(4,t14117),(6,t14118),(8,t14119)])
theorem t4636_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,0,3,0,4] [] [] t4636 = true := by
  dsimp only [t4636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14114_ok,t14115_ok,t14116_ok,t14117_ok,t14118_ok,t14119_ok]
  decide +kernel
def t4635 : CertTree := (.branch false t14108 [(1,t14109),(3,t14110),(5,t14111),(6,t14112),(8,t14113)])
theorem t4635_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,0,3,0,4] [] [] t4635 = true := by
  dsimp only [t4635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14108_ok,t14109_ok,t14110_ok,t14111_ok,t14112_ok,t14113_ok]
  decide +kernel
def t4634 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t4634_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,0,3,0,4] [] [] t4634 = true := by
  decide +kernel
def t4633 : CertTree := (.dual 8 [(1,p 0x1529282689a58a41842082102),(1,p 0x5494a089a5922106),(1,p 0x79a294a),(2,p 0x1a294a)] [])
theorem t4633_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,0,3,0,4] [] [] t4633 = true := by
  decide +kernel
def t4632 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t4632_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,3,0,4] [5] [] t4632 = true := by
  decide +kernel
def t1171 : CertTree := (.branch false t4639 [(1,t4640),(3,t4641),(5,t4642),(6,t4643),(7,t4644),(9,t4645)])
theorem t1171_ok : checkTreeNode 11 72 5 [2,0,1,0,4,0,0,0,3,0] [] [] t1171 = true := by
  dsimp only [t1171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4639_ok,t4640_ok,t4641_ok,t4642_ok,t4643_ok,t4644_ok,t4645_ok]
  decide +kernel
def t1170 : CertTree := (.dual 10000 [(385,p 0x54a524aaa99e39481ca3162882),(1153,p 0x54a524aa689a314814a3122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t1170_ok : checkTreeNode 11 72 5 [2,0,1,4,0,0,0,0,3,0] [] [] t1170 = true := by
  decide +kernel
def t1169 : CertTree := (.dual 9 [(1,p 0x54a524aa679e58a41842082102),(1,p 0x1529492679e6922106),(1,p 0x54a52499e6962108),(1,p 0x54a52479a294a)] [])
theorem t1169_ok : checkTreeNode 11 72 5 [2,4,1,0,0,0,0,0,3,0] [] [] t1169 = true := by
  decide +kernel
def t1168 : CertTree := (.dual 30 [(1,p 0xa94a49555544f1883162882),(2,p 0xa94a4955513cd1483122082),(2,p 0x2a529254f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t1168_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,0,0,3,0] [4] [] t1168 = true := by
  decide +kernel
def t1167 : CertTree := (.branch false t4632 [(1,t4633),(3,t4634),(4,t4635),(5,t4636),(6,t4637),(8,t4638)])
theorem t1167_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,0,3,0,4] [] [] t1167 = true := by
  dsimp only [t1167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4632_ok,t4633_ok,t4634_ok,t4635_ok,t4636_ok,t4637_ok,t4638_ok]
  decide +kernel
end Pure11L72
