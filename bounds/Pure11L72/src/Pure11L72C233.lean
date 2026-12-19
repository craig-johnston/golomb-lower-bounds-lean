import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224720 : CertTree := (.conflictDup 3 5 6 8)
theorem t224720_ok : checkTreeNode 11 72 15 [6,1,0,12,5,4,14,3,8,2] [] [] t224720 = true := by
  decide +kernel
def t224719 : CertTree := (.conflictDup 0 3 3 6)
theorem t224719_ok : checkTreeNode 11 72 15 [6,1,14,12,5,4,0,3,8,2] [] [] t224719 = true := by
  decide +kernel
def t224718 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t224718_ok : checkTreeNode 11 72 15 [6,1,0,12,5,4,0,3,8,2] [14] [] t224718 = true := by
  decide +kernel
def t217488 : CertTree := (.branch false t224718 [(2,t224719),(6,t224720)])
theorem t217488_ok : checkTreeNode 11 72 14 [6,1,0,12,5,4,0,3,8,2] [] [] t217488 = true := by
  dsimp only [t217488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224718_ok,t224719_ok,t224720_ok]
  decide +kernel
def t217487 : CertTree := (.conflictDup 3 6 6 9)
theorem t217487_ok : checkTreeNode 11 72 14 [5,1,0,8,11,4,13,3,7,2] [] [] t217487 = true := by
  decide +kernel
def t217486 : CertTree := (.conflictDup 0 3 3 5)
theorem t217486_ok : checkTreeNode 11 72 14 [5,1,13,8,11,4,0,3,7,2] [] [] t217486 = true := by
  decide +kernel
def t217485 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t217485_ok : checkTreeNode 11 72 14 [5,1,0,8,11,4,0,3,7,2] [13] [] t217485 = true := by
  decide +kernel
def t202815 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t202815_ok : checkTreeNode 11 72 13 [6,1,0,0,5,4,12,3,8,2] [] [] t202815 = true := by
  decide +kernel
def t202814 : CertTree := (.advance 7 10 t217488)
theorem t202814_ok : checkTreeNode 11 72 13 [6,1,0,12,5,4,0,3,8,2] [] [] t202814 = true := by
  dsimp only [t202814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217488_ok]
  decide +kernel
def t202813 : CertTree := (.conflictDup 1 3 7 10)
theorem t202813_ok : checkTreeNode 11 72 13 [6,1,12,0,5,4,0,3,8,2] [] [] t202813 = true := by
  decide +kernel
def t202812 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t202812_ok : checkTreeNode 11 72 13 [6,1,0,0,5,4,0,3,8,2] [12] [] t202812 = true := by
  decide +kernel
def t202811 : CertTree := (.branch false t217485 [(2,t217486),(6,t217487)])
theorem t202811_ok : checkTreeNode 11 72 13 [5,1,0,8,11,4,0,3,7,2] [] [] t202811 = true := by
  dsimp only [t202811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217485_ok,t217486_ok,t217487_ok]
  decide +kernel
def t202810 : CertTree := (.conflictDup 0 3 8 10)
theorem t202810_ok : checkTreeNode 11 72 13 [5,1,8,10,7,4,0,3,12,2] [] [] t202810 = true := by
  decide +kernel
def t202809 : CertTree := (.conflictDup 1 4 5 8)
theorem t202809_ok : checkTreeNode 11 72 13 [5,1,8,10,7,4,12,3,0,2] [] [] t202809 = true := by
  decide +kernel
def t202808 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t202808_ok : checkTreeNode 11 72 13 [5,1,8,10,7,4,0,3,0,2] [12] [] t202808 = true := by
  decide +kernel
def t176575 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t176575_ok : checkTreeNode 11 72 12 [5,1,9,0,8,0,4,3,11,2] [] [] t176575 = true := by
  decide +kernel
def t176574 : CertTree := (.conflictDup 0 3 5 7)
theorem t176574_ok : checkTreeNode 11 72 12 [5,1,9,0,8,11,4,3,0,2] [] [] t176574 = true := by
  decide +kernel
def t176573 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t176573_ok : checkTreeNode 11 72 12 [5,1,9,11,8,0,4,3,0,2] [] [] t176573 = true := by
  decide +kernel
def t176572 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t176572_ok : checkTreeNode 11 72 12 [5,1,9,0,8,0,4,3,0,2] [11] [] t176572 = true := by
  decide +kernel
def t176571 : CertTree := (.branch false t202812 [(2,t202813),(3,t202814),(6,t202815)])
theorem t176571_ok : checkTreeNode 11 72 12 [6,1,0,0,5,4,0,3,8,2] [] [] t176571 = true := by
  dsimp only [t176571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202812_ok,t202813_ok,t202814_ok,t202815_ok]
  decide +kernel
def t176570 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t176570_ok : checkTreeNode 11 72 12 [5,1,0,8,0,4,11,3,7,2] [] [] t176570 = true := by
  decide +kernel
def t176569 : CertTree := (.advance 7 10 t202811)
theorem t176569_ok : checkTreeNode 11 72 12 [5,1,0,8,11,4,0,3,7,2] [] [] t176569 = true := by
  dsimp only [t176569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202811_ok]
  decide +kernel
def t176568 : CertTree := (.conflictDup 1 3 7 10)
theorem t176568_ok : checkTreeNode 11 72 12 [5,1,11,8,0,4,0,3,7,2] [] [] t176568 = true := by
  decide +kernel
def t176567 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t176567_ok : checkTreeNode 11 72 12 [5,1,0,8,0,4,0,3,7,2] [11] [] t176567 = true := by
  decide +kernel
def t176566 : CertTree := (.branch false t202808 [(6,t202809),(8,t202810)])
theorem t176566_ok : checkTreeNode 11 72 12 [5,1,8,10,7,4,0,3,0,2] [] [] t176566 = true := by
  dsimp only [t176566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202808_ok,t202809_ok,t202810_ok]
  decide +kernel
def t142205 : CertTree := (.conflictDup 5 7 7 9)
theorem t142205_ok : checkTreeNode 11 72 11 [5,1,0,0,8,9,4,3,10,2] [] [] t142205 = true := by
  decide +kernel
def t142204 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t142204_ok : checkTreeNode 11 72 11 [5,1,0,10,8,9,4,3,0,2] [] [] t142204 = true := by
  decide +kernel
def t142203 : CertTree := (.conflictDup 0 3 5 8)
theorem t142203_ok : checkTreeNode 11 72 11 [5,1,10,0,8,9,4,3,0,2] [] [] t142203 = true := by
  decide +kernel
def t142202 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t142202_ok : checkTreeNode 11 72 11 [5,1,0,0,8,9,4,3,0,2] [10] [] t142202 = true := by
  decide +kernel
def t142201 : CertTree := (.conflictDup 3 5 6 9)
theorem t142201_ok : checkTreeNode 11 72 11 [5,1,0,9,8,0,4,3,10,2] [] [] t142201 = true := by
  decide +kernel
def t142200 : CertTree := (.conflictDup 3 5 5 8)
theorem t142200_ok : checkTreeNode 11 72 11 [5,1,0,9,8,10,4,3,0,2] [] [] t142200 = true := by
  decide +kernel
def t142199 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t142199_ok : checkTreeNode 11 72 11 [5,1,10,9,8,0,4,3,0,2] [] [] t142199 = true := by
  decide +kernel
def t142198 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t142198_ok : checkTreeNode 11 72 11 [5,1,0,9,8,0,4,3,0,2] [10] [] t142198 = true := by
  decide +kernel
def t142197 : CertTree := (.branch false t176572 [(3,t176573),(5,t176574),(8,t176575)])
theorem t142197_ok : checkTreeNode 11 72 11 [5,1,9,0,8,0,4,3,0,2] [] [] t142197 = true := by
  dsimp only [t142197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176572_ok,t176573_ok,t176574_ok,t176575_ok]
  decide +kernel
def t142196 : CertTree := (.conflictDup 5 7 7 9)
theorem t142196_ok : checkTreeNode 11 72 11 [5,1,0,8,0,9,4,3,10,2] [] [] t142196 = true := by
  decide +kernel
def t142195 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t142195_ok : checkTreeNode 11 72 11 [5,1,0,8,10,9,4,3,0,2] [] [] t142195 = true := by
  decide +kernel
def t142194 : CertTree := (.conflictDup 0 3 5 8)
theorem t142194_ok : checkTreeNode 11 72 11 [5,1,10,8,0,9,4,3,0,2] [] [] t142194 = true := by
  decide +kernel
def t142193 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t142193_ok : checkTreeNode 11 72 11 [5,1,0,8,0,9,4,3,0,2] [10] [] t142193 = true := by
  decide +kernel
def t142192 : CertTree := (.conflictDup 3 5 6 9)
theorem t142192_ok : checkTreeNode 11 72 11 [5,1,0,8,9,0,4,3,10,2] [] [] t142192 = true := by
  decide +kernel
def t142191 : CertTree := (.conflictDup 3 5 5 8)
theorem t142191_ok : checkTreeNode 11 72 11 [5,1,0,8,9,10,4,3,0,2] [] [] t142191 = true := by
  decide +kernel
def t142190 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t142190_ok : checkTreeNode 11 72 11 [5,1,10,8,9,0,4,3,0,2] [] [] t142190 = true := by
  decide +kernel
def t142189 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t142189_ok : checkTreeNode 11 72 11 [5,1,0,8,9,0,4,3,0,2] [10] [] t142189 = true := by
  decide +kernel
def t142188 : CertTree := (.conflictDup 3 6 7 10)
theorem t142188_ok : checkTreeNode 11 72 11 [7,1,0,6,5,4,0,3,10,2] [] [] t142188 = true := by
  decide +kernel
def t142187 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142187_ok : checkTreeNode 11 72 11 [7,1,0,6,5,4,10,3,0,2] [] [] t142187 = true := by
  decide +kernel
def t142186 : CertTree := (.conflictDup 1 3 3 5)
theorem t142186_ok : checkTreeNode 11 72 11 [7,1,10,6,5,4,0,3,0,2] [] [] t142186 = true := by
  decide +kernel
def t142185 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t142185_ok : checkTreeNode 11 72 11 [7,1,0,6,5,4,0,3,0,2] [10] [] t142185 = true := by
  decide +kernel
def t142184 : CertTree := (.advance 7 9 t176571)
theorem t142184_ok : checkTreeNode 11 72 11 [6,1,0,0,5,4,0,3,8,2] [] [] t142184 = true := by
  dsimp only [t142184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176571_ok]
  decide +kernel
def t142183 : CertTree := (.conflictDup 3 5 7 9)
theorem t142183_ok : checkTreeNode 11 72 11 [6,1,0,8,5,4,0,3,10,2] [] [] t142183 = true := by
  decide +kernel
def t142182 : CertTree := (.conflictDup 3 5 6 8)
theorem t142182_ok : checkTreeNode 11 72 11 [6,1,0,8,5,4,10,3,0,2] [] [] t142182 = true := by
  decide +kernel
def t142181 : CertTree := (.conflictDup 0 3 3 6)
theorem t142181_ok : checkTreeNode 11 72 11 [6,1,10,8,5,4,0,3,0,2] [] [] t142181 = true := by
  decide +kernel
def t142180 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t142180_ok : checkTreeNode 11 72 11 [6,1,0,8,5,4,0,3,0,2] [10] [] t142180 = true := by
  decide +kernel
def t142179 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t142179_ok : checkTreeNode 11 72 11 [8,1,5,0,7,4,0,3,10,2] [] [] t142179 = true := by
  decide +kernel
def t142178 : CertTree := (.conflictDup 0 3 5 7)
theorem t142178_ok : checkTreeNode 11 72 11 [8,1,5,0,7,4,10,3,0,2] [] [] t142178 = true := by
  decide +kernel
def t142177 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t142177_ok : checkTreeNode 11 72 11 [8,1,5,10,7,4,0,3,0,2] [] [] t142177 = true := by
  decide +kernel
def t142176 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142176_ok : checkTreeNode 11 72 11 [8,1,5,0,7,4,0,3,0,2] [10] [] t142176 = true := by
  decide +kernel
def t142175 : CertTree := (.branch false t176567 [(2,t176568),(4,t176569),(6,t176570)])
theorem t142175_ok : checkTreeNode 11 72 11 [5,1,0,8,0,4,0,3,7,2] [] [] t142175 = true := by
  dsimp only [t142175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176567_ok,t176568_ok,t176569_ok,t176570_ok]
  decide +kernel
def t142174 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t142174_ok : checkTreeNode 11 72 11 [5,1,8,0,7,4,0,3,10,2] [] [] t142174 = true := by
  decide +kernel
def t142173 : CertTree := (.conflictDup 0 3 5 7)
theorem t142173_ok : checkTreeNode 11 72 11 [5,1,8,0,7,4,10,3,0,2] [] [] t142173 = true := by
  decide +kernel
def t142172 : CertTree := (.advance 4 6 t176566)
theorem t142172_ok : checkTreeNode 11 72 11 [5,1,8,10,7,4,0,3,0,2] [] [] t142172 = true := by
  dsimp only [t142172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176566_ok]
  decide +kernel
def t142171 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142171_ok : checkTreeNode 11 72 11 [5,1,8,0,7,4,0,3,0,2] [10] [] t142171 = true := by
  decide +kernel
def t102800 : CertTree := (.dual 5 [(1,p 0x78c628b1c318818c2),(1,p 0x631848e18c4),(1,p 0x63182108)] [])
theorem t102800_ok : checkTreeNode 11 72 10 [5,1,0,0,8,0,4,3,9,2] [] [] t102800 = true := by
  decide +kernel
def t102799 : CertTree := (.branch false t142202 [(2,t142203),(3,t142204),(8,t142205)])
theorem t102799_ok : checkTreeNode 11 72 10 [5,1,0,0,8,9,4,3,0,2] [] [] t102799 = true := by
  dsimp only [t102799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142202_ok,t142203_ok,t142204_ok,t142205_ok]
  decide +kernel
def t102798 : CertTree := (.branch false t142198 [(2,t142199),(5,t142200),(8,t142201)])
theorem t102798_ok : checkTreeNode 11 72 10 [5,1,0,9,8,0,4,3,0,2] [] [] t102798 = true := by
  dsimp only [t102798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142198_ok,t142199_ok,t142200_ok,t142201_ok]
  decide +kernel
def t102797 : CertTree := (.advance 1 3 t142197)
theorem t102797_ok : checkTreeNode 11 72 10 [5,1,9,0,8,0,4,3,0,2] [] [] t102797 = true := by
  dsimp only [t102797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142197_ok]
  decide +kernel
def t102796 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t102796_ok : checkTreeNode 11 72 10 [5,1,0,0,8,0,4,3,0,2] [9] [] t102796 = true := by
  decide +kernel
def t102795 : CertTree := (.dual 2 [(1,p 0x3cb14a40e18c4)] [])
theorem t102795_ok : checkTreeNode 11 72 10 [5,1,0,8,0,0,4,3,9,2] [] [] t102795 = true := by
  decide +kernel
def t102794 : CertTree := (.branch false t142193 [(2,t142194),(4,t142195),(8,t142196)])
theorem t102794_ok : checkTreeNode 11 72 10 [5,1,0,8,0,9,4,3,0,2] [] [] t102794 = true := by
  dsimp only [t102794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142193_ok,t142194_ok,t142195_ok,t142196_ok]
  decide +kernel
def t102793 : CertTree := (.branch false t142189 [(2,t142190),(5,t142191),(8,t142192)])
theorem t102793_ok : checkTreeNode 11 72 10 [5,1,0,8,9,0,4,3,0,2] [] [] t102793 = true := by
  dsimp only [t102793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142189_ok,t142190_ok,t142191_ok,t142192_ok]
  decide +kernel
def t102792 : CertTree := (.dual 10002 [(833,p 0x2a525029272288c520528c2944),(834,p 0xa94940a49c89e2948)] [])
theorem t102792_ok : checkTreeNode 11 72 10 [5,1,9,8,0,0,4,3,0,2] [] [] t102792 = true := by
  decide +kernel
def t102791 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t102791_ok : checkTreeNode 11 72 10 [5,1,0,8,0,0,4,3,0,2] [9] [] t102791 = true := by
  decide +kernel
def t102790 : CertTree := (.branch false t142185 [(2,t142186),(6,t142187),(8,t142188)])
theorem t102790_ok : checkTreeNode 11 72 10 [7,1,0,6,5,4,0,3,0,2] [] [] t102790 = true := by
  dsimp only [t102790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142185_ok,t142186_ok,t142187_ok,t142188_ok]
  decide +kernel
def t102789 : CertTree := (.advance 8 10 t142184)
theorem t102789_ok : checkTreeNode 11 72 10 [6,1,0,0,5,4,0,3,8,2] [] [] t102789 = true := by
  dsimp only [t102789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142184_ok]
  decide +kernel
def t102788 : CertTree := (.branch false t142180 [(2,t142181),(6,t142182),(8,t142183)])
theorem t102788_ok : checkTreeNode 11 72 10 [6,1,0,8,5,4,0,3,0,2] [] [] t102788 = true := by
  dsimp only [t102788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142180_ok,t142181_ok,t142182_ok,t142183_ok]
  decide +kernel
def t102787 : CertTree := (.conflictDup 3 5 8 10)
theorem t102787_ok : checkTreeNode 11 72 10 [7,1,0,5,6,4,0,3,9,2] [] [] t102787 = true := by
  decide +kernel
def t102786 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t102786_ok : checkTreeNode 11 72 10 [7,1,0,5,6,4,9,3,0,2] [] [] t102786 = true := by
  decide +kernel
def t102785 : CertTree := (.conflictDup 1 3 4 6)
theorem t102785_ok : checkTreeNode 11 72 10 [7,1,9,5,6,4,0,3,0,2] [] [] t102785 = true := by
  decide +kernel
def t102784 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102784_ok : checkTreeNode 11 72 10 [7,1,0,5,6,4,0,3,0,2] [9] [] t102784 = true := by
  decide +kernel
def t102783 : CertTree := (.conflictDup 5 7 7 10)
theorem t102783_ok : checkTreeNode 11 72 10 [6,1,0,5,0,4,9,3,8,2] [] [] t102783 = true := by
  decide +kernel
def t102782 : CertTree := (.conflictDup 4 6 7 10)
theorem t102782_ok : checkTreeNode 11 72 10 [6,1,0,5,9,4,0,3,8,2] [] [] t102782 = true := by
  decide +kernel
def t102781 : CertTree := (.conflictDup 1 3 8 10)
theorem t102781_ok : checkTreeNode 11 72 10 [6,1,9,5,0,4,0,3,8,2] [] [] t102781 = true := by
  decide +kernel
def t102780 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102780_ok : checkTreeNode 11 72 10 [6,1,0,5,0,4,0,3,8,2] [9] [] t102780 = true := by
  decide +kernel
def t102779 : CertTree := (.conflictDup 6 8 8 10)
theorem t102779_ok : checkTreeNode 11 72 10 [6,1,0,5,0,4,8,3,9,2] [] [] t102779 = true := by
  decide +kernel
def t102778 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t102778_ok : checkTreeNode 11 72 10 [6,1,0,5,9,4,8,3,0,2] [] [] t102778 = true := by
  decide +kernel
def t102777 : CertTree := (.conflictDup 1 4 5 8)
theorem t102777_ok : checkTreeNode 11 72 10 [6,1,9,5,0,4,8,3,0,2] [] [] t102777 = true := by
  decide +kernel
def t102776 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102776_ok : checkTreeNode 11 72 10 [6,1,0,5,0,4,8,3,0,2] [9] [] t102776 = true := by
  decide +kernel
def t102775 : CertTree := (.conflictDup 4 6 7 9)
theorem t102775_ok : checkTreeNode 11 72 10 [6,1,0,5,8,4,0,3,9,2] [] [] t102775 = true := by
  decide +kernel
def t102774 : CertTree := (.conflictDup 4 6 6 8)
theorem t102774_ok : checkTreeNode 11 72 10 [6,1,0,5,8,4,9,3,0,2] [] [] t102774 = true := by
  decide +kernel
def t102773 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t102773_ok : checkTreeNode 11 72 10 [6,1,9,5,8,4,0,3,0,2] [] [] t102773 = true := by
  decide +kernel
def t102772 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102772_ok : checkTreeNode 11 72 10 [6,1,0,5,8,4,0,3,0,2] [9] [] t102772 = true := by
  decide +kernel
def t102771 : CertTree := (.branch false t142176 [(3,t142177),(6,t142178),(8,t142179)])
theorem t102771_ok : checkTreeNode 11 72 10 [8,1,5,0,7,4,0,3,0,2] [] [] t102771 = true := by
  dsimp only [t102771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142176_ok,t142177_ok,t142178_ok,t142179_ok]
  decide +kernel
def t102770 : CertTree := (.advance 7 9 t142175)
theorem t102770_ok : checkTreeNode 11 72 10 [5,1,0,8,0,4,0,3,7,2] [] [] t102770 = true := by
  dsimp only [t102770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142175_ok]
  decide +kernel
def t102769 : CertTree := (.conflictDup 5 7 8 10)
theorem t102769_ok : checkTreeNode 11 72 10 [5,1,0,8,0,4,7,3,9,2] [] [] t102769 = true := by
  decide +kernel
def t102768 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t102768_ok : checkTreeNode 11 72 10 [5,1,0,8,9,4,7,3,0,2] [] [] t102768 = true := by
  decide +kernel
def t102767 : CertTree := (.conflictDup 1 3 6 8)
theorem t102767_ok : checkTreeNode 11 72 10 [5,1,9,8,0,4,7,3,0,2] [] [] t102767 = true := by
  decide +kernel
def t102766 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102766_ok : checkTreeNode 11 72 10 [5,1,0,8,0,4,7,3,0,2] [9] [] t102766 = true := by
  decide +kernel
def t102765 : CertTree := (.conflictDup 4 6 8 10)
theorem t102765_ok : checkTreeNode 11 72 10 [5,1,0,8,7,4,0,3,9,2] [] [] t102765 = true := by
  decide +kernel
def t102764 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102764_ok : checkTreeNode 11 72 10 [5,1,0,8,7,4,9,3,0,2] [] [] t102764 = true := by
  decide +kernel
def t102763 : CertTree := (.conflictDup 0 3 3 5)
theorem t102763_ok : checkTreeNode 11 72 10 [5,1,9,8,7,4,0,3,0,2] [] [] t102763 = true := by
  decide +kernel
def t102762 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102762_ok : checkTreeNode 11 72 10 [5,1,0,8,7,4,0,3,0,2] [9] [] t102762 = true := by
  decide +kernel
def t102761 : CertTree := (.branch false t142171 [(3,t142172),(6,t142173),(8,t142174)])
theorem t102761_ok : checkTreeNode 11 72 10 [5,1,8,0,7,4,0,3,0,2] [] [] t102761 = true := by
  dsimp only [t102761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142171_ok,t142172_ok,t142173_ok,t142174_ok]
  decide +kernel
def t102760 : CertTree := (.conflictDup 5 7 7 10)
theorem t102760_ok : checkTreeNode 11 72 10 [5,1,0,7,0,4,9,3,8,2] [] [] t102760 = true := by
  decide +kernel
def t102759 : CertTree := (.conflictDup 4 6 7 10)
theorem t102759_ok : checkTreeNode 11 72 10 [5,1,0,7,9,4,0,3,8,2] [] [] t102759 = true := by
  decide +kernel
def t102758 : CertTree := (.conflictDup 1 3 8 10)
theorem t102758_ok : checkTreeNode 11 72 10 [5,1,9,7,0,4,0,3,8,2] [] [] t102758 = true := by
  decide +kernel
def t102757 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102757_ok : checkTreeNode 11 72 10 [5,1,0,7,0,4,0,3,8,2] [9] [] t102757 = true := by
  decide +kernel
def t102756 : CertTree := (.conflictDup 6 8 8 10)
theorem t102756_ok : checkTreeNode 11 72 10 [5,1,0,7,0,4,8,3,9,2] [] [] t102756 = true := by
  decide +kernel
def t102755 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t102755_ok : checkTreeNode 11 72 10 [5,1,0,7,9,4,8,3,0,2] [] [] t102755 = true := by
  decide +kernel
def t102754 : CertTree := (.conflictDup 0 3 5 8)
theorem t102754_ok : checkTreeNode 11 72 10 [5,1,9,7,0,4,8,3,0,2] [] [] t102754 = true := by
  decide +kernel
def t102753 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102753_ok : checkTreeNode 11 72 10 [5,1,0,7,0,4,8,3,0,2] [9] [] t102753 = true := by
  decide +kernel
def t102752 : CertTree := (.conflictDup 4 6 7 9)
theorem t102752_ok : checkTreeNode 11 72 10 [5,1,0,7,8,4,0,3,9,2] [] [] t102752 = true := by
  decide +kernel
def t102751 : CertTree := (.conflictDup 4 6 6 8)
theorem t102751_ok : checkTreeNode 11 72 10 [5,1,0,7,8,4,9,3,0,2] [] [] t102751 = true := by
  decide +kernel
def t102750 : CertTree := (.conflictDup 0 3 3 5)
theorem t102750_ok : checkTreeNode 11 72 10 [5,1,9,7,8,4,0,3,0,2] [] [] t102750 = true := by
  decide +kernel
def t102749 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102749_ok : checkTreeNode 11 72 10 [5,1,0,7,8,4,0,3,0,2] [9] [] t102749 = true := by
  decide +kernel
def t102748 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t102748_ok : checkTreeNode 11 72 10 [5,1,7,0,0,4,0,3,9,2] [] [] t102748 = true := by
  decide +kernel
def t102747 : CertTree := (.conflictDup 0 3 5 7)
theorem t102747_ok : checkTreeNode 11 72 10 [5,1,7,0,0,4,9,3,0,2] [] [] t102747 = true := by
  decide +kernel
def t102746 : CertTree := (.conflictDup 0 3 4 6)
theorem t102746_ok : checkTreeNode 11 72 10 [5,1,7,0,9,4,0,3,0,2] [] [] t102746 = true := by
  decide +kernel
def t102745 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t102745_ok : checkTreeNode 11 72 10 [5,1,7,9,0,4,0,3,0,2] [] [] t102745 = true := by
  decide +kernel
def t102744 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102744_ok : checkTreeNode 11 72 10 [5,1,7,0,0,4,0,3,0,2] [9] [] t102744 = true := by
  decide +kernel
def t63603 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t63603_ok : checkTreeNode 11 72 9 [5,1,0,0,0,0,4,3,8,2] [] [] t63603 = true := by
  decide +kernel
def t63602 : CertTree := (.dual 6 [(1,p 0x54a4a0524e44d24418820c2)] [])
theorem t63602_ok : checkTreeNode 11 72 9 [5,1,0,0,0,8,4,3,0,2] [] [] t63602 = true := by
  decide +kernel
def t63601 : CertTree := (.branch false t102796 [(2,t102797),(3,t102798),(5,t102799),(8,t102800)])
theorem t63601_ok : checkTreeNode 11 72 9 [5,1,0,0,8,0,4,3,0,2] [] [] t63601 = true := by
  dsimp only [t63601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102796_ok,t102797_ok,t102798_ok,t102799_ok,t102800_ok]
  decide +kernel
def t63600 : CertTree := (.branch false t102791 [(2,t102792),(4,t102793),(5,t102794),(8,t102795)])
theorem t63600_ok : checkTreeNode 11 72 9 [5,1,0,8,0,0,4,3,0,2] [] [] t63600 = true := by
  dsimp only [t63600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102791_ok,t102792_ok,t102793_ok,t102794_ok,t102795_ok]
  decide +kernel
def t63599 : CertTree := (.dual 10002 [(1667,p 0xa94940a49c89e58841842082102),(1666,p 0x6962108),(1667,p 0x294a)] [])
theorem t63599_ok : checkTreeNode 11 72 9 [5,1,8,0,0,0,4,3,0,2] [] [] t63599 = true := by
  decide +kernel
def t63598 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t63598_ok : checkTreeNode 11 72 9 [5,1,0,0,0,0,4,3,0,2] [8] [] t63598 = true := by
  decide +kernel
def t63597 : CertTree := (.advance 4 6 t102790)
theorem t63597_ok : checkTreeNode 11 72 9 [7,1,0,6,5,4,0,3,0,2] [] [] t63597 = true := by
  dsimp only [t63597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102790_ok]
  decide +kernel
def t63596 : CertTree := (.advance 4 6 t102789)
theorem t63596_ok : checkTreeNode 11 72 9 [6,1,0,0,5,4,0,3,8,2] [] [] t63596 = true := by
  dsimp only [t63596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102789_ok]
  decide +kernel
def t63595 : CertTree := (.dual 5 [(1,p 0x15292812938d24418818c2)] [])
theorem t63595_ok : checkTreeNode 11 72 9 [6,1,0,0,5,4,8,3,0,2] [] [] t63595 = true := by
  decide +kernel
def t63594 : CertTree := (.advance 4 6 t102788)
theorem t63594_ok : checkTreeNode 11 72 9 [6,1,0,8,5,4,0,3,0,2] [] [] t63594 = true := by
  dsimp only [t63594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102788_ok]
  decide +kernel
def t63593 : CertTree := (.conflictDup 1 3 4 6)
theorem t63593_ok : checkTreeNode 11 72 9 [6,1,8,0,5,4,0,3,0,2] [] [] t63593 = true := by
  decide +kernel
def t63592 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63592_ok : checkTreeNode 11 72 9 [6,1,0,0,5,4,0,3,0,2] [8] [] t63592 = true := by
  decide +kernel
def t63591 : CertTree := (.branch false t102784 [(2,t102785),(6,t102786),(8,t102787)])
theorem t63591_ok : checkTreeNode 11 72 9 [7,1,0,5,6,4,0,3,0,2] [] [] t63591 = true := by
  dsimp only [t63591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102784_ok,t102785_ok,t102786_ok,t102787_ok]
  decide +kernel
def t63590 : CertTree := (.branch false t102780 [(2,t102781),(4,t102782),(6,t102783)])
theorem t63590_ok : checkTreeNode 11 72 9 [6,1,0,5,0,4,0,3,8,2] [] [] t63590 = true := by
  dsimp only [t63590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102780_ok,t102781_ok,t102782_ok,t102783_ok]
  decide +kernel
def t63589 : CertTree := (.branch false t102776 [(2,t102777),(4,t102778),(8,t102779)])
theorem t63589_ok : checkTreeNode 11 72 9 [6,1,0,5,0,4,8,3,0,2] [] [] t63589 = true := by
  dsimp only [t63589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102776_ok,t102777_ok,t102778_ok,t102779_ok]
  decide +kernel
def t63588 : CertTree := (.branch false t102772 [(2,t102773),(6,t102774),(8,t102775)])
theorem t63588_ok : checkTreeNode 11 72 9 [6,1,0,5,8,4,0,3,0,2] [] [] t63588 = true := by
  dsimp only [t63588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102772_ok,t102773_ok,t102774_ok,t102775_ok]
  decide +kernel
def t63587 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63587_ok : checkTreeNode 11 72 9 [6,1,8,5,0,4,0,3,0,2] [] [] t63587 = true := by
  decide +kernel
def t63586 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63586_ok : checkTreeNode 11 72 9 [6,1,0,5,0,4,0,3,0,2] [8] [] t63586 = true := by
  decide +kernel
def t63585 : CertTree := (.conflictDup 4 6 7 9)
theorem t63585_ok : checkTreeNode 11 72 9 [0,1,5,0,7,4,0,3,8,2] [] [] t63585 = true := by
  decide +kernel
def t63584 : CertTree := (.conflictDup 4 6 6 8)
theorem t63584_ok : checkTreeNode 11 72 9 [0,1,5,0,7,4,8,3,0,2] [] [] t63584 = true := by
  decide +kernel
def t63583 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t63583_ok : checkTreeNode 11 72 9 [0,1,5,8,7,4,0,3,0,2] [] [] t63583 = true := by
  decide +kernel
def t63582 : CertTree := (.advance 0 2 t102771)
theorem t63582_ok : checkTreeNode 11 72 9 [8,1,5,0,7,4,0,3,0,2] [] [] t63582 = true := by
  dsimp only [t63582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102771_ok]
  decide +kernel
def t63581 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t63581_ok : checkTreeNode 11 72 9 [0,1,5,0,7,4,0,3,0,2] [8] [] t63581 = true := by
  decide +kernel
def t63580 : CertTree := (.conflictDup 5 7 7 10)
theorem t63580_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,8,3,7,2] [] [] t63580 = true := by
  decide +kernel
def t63579 : CertTree := (.conflictDup 4 6 7 10)
theorem t63579_ok : checkTreeNode 11 72 9 [5,1,0,0,8,4,0,3,7,2] [] [] t63579 = true := by
  decide +kernel
def t63578 : CertTree := (.advance 8 10 t102770)
theorem t63578_ok : checkTreeNode 11 72 9 [5,1,0,8,0,4,0,3,7,2] [] [] t63578 = true := by
  dsimp only [t63578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102770_ok]
  decide +kernel
def t63577 : CertTree := (.conflictDup 1 3 8 10)
theorem t63577_ok : checkTreeNode 11 72 9 [5,1,8,0,0,4,0,3,7,2] [] [] t63577 = true := by
  decide +kernel
def t63576 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t63576_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,0,3,7,2] [8] [] t63576 = true := by
  decide +kernel
def t63575 : CertTree := (.conflictDup 6 8 8 10)
theorem t63575_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,7,3,8,2] [] [] t63575 = true := by
  decide +kernel
def t63574 : CertTree := (.dual 5 [(1,p 0x15292812938d24418818c2)] [])
theorem t63574_ok : checkTreeNode 11 72 9 [5,1,0,0,8,4,7,3,0,2] [] [] t63574 = true := by
  decide +kernel
def t63573 : CertTree := (.branch false t102766 [(2,t102767),(4,t102768),(8,t102769)])
theorem t63573_ok : checkTreeNode 11 72 9 [5,1,0,8,0,4,7,3,0,2] [] [] t63573 = true := by
  dsimp only [t63573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102766_ok,t102767_ok,t102768_ok,t102769_ok]
  decide +kernel
def t63572 : CertTree := (.conflictDup 0 3 5 8)
theorem t63572_ok : checkTreeNode 11 72 9 [5,1,8,0,0,4,7,3,0,2] [] [] t63572 = true := by
  decide +kernel
def t63571 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63571_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,7,3,0,2] [8] [] t63571 = true := by
  decide +kernel
def t63570 : CertTree := (.conflictDup 4 6 7 9)
theorem t63570_ok : checkTreeNode 11 72 9 [5,1,0,0,7,4,0,3,8,2] [] [] t63570 = true := by
  decide +kernel
def t63569 : CertTree := (.conflictDup 4 6 6 8)
theorem t63569_ok : checkTreeNode 11 72 9 [5,1,0,0,7,4,8,3,0,2] [] [] t63569 = true := by
  decide +kernel
def t63568 : CertTree := (.branch false t102762 [(2,t102763),(6,t102764),(8,t102765)])
theorem t63568_ok : checkTreeNode 11 72 9 [5,1,0,8,7,4,0,3,0,2] [] [] t63568 = true := by
  dsimp only [t63568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102762_ok,t102763_ok,t102764_ok,t102765_ok]
  decide +kernel
def t63567 : CertTree := (.advance 1 3 t102761)
theorem t63567_ok : checkTreeNode 11 72 9 [5,1,8,0,7,4,0,3,0,2] [] [] t63567 = true := by
  dsimp only [t63567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102761_ok]
  decide +kernel
def t63566 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63566_ok : checkTreeNode 11 72 9 [5,1,0,0,7,4,0,3,0,2] [8] [] t63566 = true := by
  decide +kernel
def t63565 : CertTree := (.branch false t102757 [(2,t102758),(4,t102759),(6,t102760)])
theorem t63565_ok : checkTreeNode 11 72 9 [5,1,0,7,0,4,0,3,8,2] [] [] t63565 = true := by
  dsimp only [t63565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102757_ok,t102758_ok,t102759_ok,t102760_ok]
  decide +kernel
def t63564 : CertTree := (.branch false t102753 [(2,t102754),(4,t102755),(8,t102756)])
theorem t63564_ok : checkTreeNode 11 72 9 [5,1,0,7,0,4,8,3,0,2] [] [] t63564 = true := by
  dsimp only [t63564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102753_ok,t102754_ok,t102755_ok,t102756_ok]
  decide +kernel
def t63563 : CertTree := (.branch false t102749 [(2,t102750),(6,t102751),(8,t102752)])
theorem t63563_ok : checkTreeNode 11 72 9 [5,1,0,7,8,4,0,3,0,2] [] [] t63563 = true := by
  dsimp only [t63563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102749_ok,t102750_ok,t102751_ok,t102752_ok]
  decide +kernel
def t63562 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63562_ok : checkTreeNode 11 72 9 [5,1,8,7,0,4,0,3,0,2] [] [] t63562 = true := by
  decide +kernel
def t63561 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63561_ok : checkTreeNode 11 72 9 [5,1,0,7,0,4,0,3,0,2] [8] [] t63561 = true := by
  decide +kernel
def t63560 : CertTree := (.branch false t102744 [(3,t102745),(4,t102746),(6,t102747),(8,t102748)])
theorem t63560_ok : checkTreeNode 11 72 9 [5,1,7,0,0,4,0,3,0,2] [] [] t63560 = true := by
  dsimp only [t63560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102744_ok,t102745_ok,t102746_ok,t102747_ok,t102748_ok]
  decide +kernel
def t32450 : CertTree := (.branch false t63598 [(2,t63599),(3,t63600),(4,t63601),(5,t63602),(8,t63603)])
theorem t32450_ok : checkTreeNode 11 72 8 [5,1,0,0,0,0,4,3,0,2] [] [] t32450 = true := by
  dsimp only [t32450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63598_ok,t63599_ok,t63600_ok,t63601_ok,t63602_ok,t63603_ok]
  decide +kernel
def t32449 : CertTree := (.conflictDup 4 6 8 10)
theorem t32449_ok : checkTreeNode 11 72 8 [0,1,0,6,5,4,0,3,7,2] [] [] t32449 = true := by
  decide +kernel
def t32448 : CertTree := (.conflictDup 3 5 5 7)
theorem t32448_ok : checkTreeNode 11 72 8 [0,1,0,6,5,4,7,3,0,2] [] [] t32448 = true := by
  decide +kernel
def t32447 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t32447_ok : checkTreeNode 11 72 8 [0,1,7,6,5,4,0,3,0,2] [] [] t32447 = true := by
  decide +kernel
def t32446 : CertTree := (.advance 0 2 t63597)
theorem t32446_ok : checkTreeNode 11 72 8 [7,1,0,6,5,4,0,3,0,2] [] [] t32446 = true := by
  dsimp only [t32446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63597_ok]
  decide +kernel
def t32445 : CertTree := (.dual 30 [(1,p 0xa94941528e610728739068a310b),(2,p 0x54a4a0a9073073945883109),(2,p 0x2a52503c73983863107),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t32445_ok : checkTreeNode 11 72 8 [0,1,0,6,5,4,0,3,0,2] [7] [] t32445 = true := by
  decide +kernel
def t32444 : CertTree := (.branch false t63592 [(2,t63593),(3,t63594),(6,t63595),(8,t63596)])
theorem t32444_ok : checkTreeNode 11 72 8 [6,1,0,0,5,4,0,3,0,2] [] [] t32444 = true := by
  dsimp only [t32444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63592_ok,t63593_ok,t63594_ok,t63595_ok,t63596_ok]
  decide +kernel
def t32443 : CertTree := (.conflictDup 5 7 7 10)
theorem t32443_ok : checkTreeNode 11 72 8 [0,1,0,5,0,4,7,3,6,2] [] [] t32443 = true := by
  decide +kernel
def t32442 : CertTree := (.conflictDup 4 6 7 10)
theorem t32442_ok : checkTreeNode 11 72 8 [0,1,0,5,7,4,0,3,6,2] [] [] t32442 = true := by
  decide +kernel
def t32441 : CertTree := (.conflictDup 1 3 8 10)
theorem t32441_ok : checkTreeNode 11 72 8 [0,1,7,5,0,4,0,3,6,2] [] [] t32441 = true := by
  decide +kernel
def t32440 : CertTree := (.conflictDup 0 2 8 10)
theorem t32440_ok : checkTreeNode 11 72 8 [7,1,0,5,0,4,0,3,6,2] [] [] t32440 = true := by
  decide +kernel
def t32439 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32439_ok : checkTreeNode 11 72 8 [0,1,0,5,0,4,0,3,6,2] [7] [] t32439 = true := by
  decide +kernel
def t32438 : CertTree := (.conflictDup 4 6 7 9)
theorem t32438_ok : checkTreeNode 11 72 8 [0,1,0,5,6,4,0,3,7,2] [] [] t32438 = true := by
  decide +kernel
def t32437 : CertTree := (.conflictDup 4 6 6 8)
theorem t32437_ok : checkTreeNode 11 72 8 [0,1,0,5,6,4,7,3,0,2] [] [] t32437 = true := by
  decide +kernel
def t32436 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t32436_ok : checkTreeNode 11 72 8 [0,1,7,5,6,4,0,3,0,2] [] [] t32436 = true := by
  decide +kernel
def t32435 : CertTree := (.advance 0 2 t63591)
theorem t32435_ok : checkTreeNode 11 72 8 [7,1,0,5,6,4,0,3,0,2] [] [] t32435 = true := by
  dsimp only [t32435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63591_ok]
  decide +kernel
def t32434 : CertTree := (.dual 30 [(1,p 0xa94941528e610728739068a310b),(2,p 0x54a4a0a9073073945883109),(2,p 0x2a52503c73983863107),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t32434_ok : checkTreeNode 11 72 8 [0,1,0,5,6,4,0,3,0,2] [7] [] t32434 = true := by
  decide +kernel
def t32433 : CertTree := (.branch false t63586 [(2,t63587),(4,t63588),(6,t63589),(8,t63590)])
theorem t32433_ok : checkTreeNode 11 72 8 [6,1,0,5,0,4,0,3,0,2] [] [] t32433 = true := by
  dsimp only [t32433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63586_ok,t63587_ok,t63588_ok,t63589_ok,t63590_ok]
  decide +kernel
def t32432 : CertTree := (.dual 3 [(1,p 0x2239cc3491083084107)] [])
theorem t32432_ok : checkTreeNode 11 72 8 [0,1,5,0,0,4,0,3,7,2] [] [] t32432 = true := by
  decide +kernel
def t32431 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c44f18830a410b),(3,p 0x2a52503c91083084107)] [])
theorem t32431_ok : checkTreeNode 11 72 8 [0,1,5,0,0,4,7,3,0,2] [] [] t32431 = true := by
  decide +kernel
def t32430 : CertTree := (.branch false t63581 [(0,t63582),(3,t63583),(6,t63584),(8,t63585)])
theorem t32430_ok : checkTreeNode 11 72 8 [0,1,5,0,7,4,0,3,0,2] [] [] t32430 = true := by
  dsimp only [t32430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63581_ok,t63582_ok,t63583_ok,t63584_ok,t63585_ok]
  decide +kernel
def t32429 : CertTree := (.dual 9999 [(278,p 0xa94941520e61e314814a30a5109),(833,p 0x54a4a0a90730f18a40a5189),(278,p 0x54a4a0890730d18a40a5189),(555,p 0x2a52503c739868a5207)] [])
theorem t32429_ok : checkTreeNode 11 72 8 [0,1,5,7,0,4,0,3,0,2] [] [] t32429 = true := by
  decide +kernel
def t32428 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x294a)] [])
theorem t32428_ok : checkTreeNode 11 72 8 [7,1,5,0,0,4,0,3,0,2] [] [] t32428 = true := by
  decide +kernel
def t32427 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t32427_ok : checkTreeNode 11 72 8 [0,1,5,0,0,4,0,3,0,2] [7] [] t32427 = true := by
  decide +kernel
def t32426 : CertTree := (.branch false t63576 [(2,t63577),(3,t63578),(4,t63579),(6,t63580)])
theorem t32426_ok : checkTreeNode 11 72 8 [5,1,0,0,0,4,0,3,7,2] [] [] t32426 = true := by
  dsimp only [t32426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63576_ok,t63577_ok,t63578_ok,t63579_ok,t63580_ok]
  decide +kernel
def t32425 : CertTree := (.branch false t63571 [(2,t63572),(3,t63573),(4,t63574),(8,t63575)])
theorem t32425_ok : checkTreeNode 11 72 8 [5,1,0,0,0,4,7,3,0,2] [] [] t32425 = true := by
  dsimp only [t32425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63571_ok,t63572_ok,t63573_ok,t63574_ok,t63575_ok]
  decide +kernel
def t32424 : CertTree := (.branch false t63566 [(2,t63567),(3,t63568),(6,t63569),(8,t63570)])
theorem t32424_ok : checkTreeNode 11 72 8 [5,1,0,0,7,4,0,3,0,2] [] [] t32424 = true := by
  dsimp only [t32424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63566_ok,t63567_ok,t63568_ok,t63569_ok,t63570_ok]
  decide +kernel
def t32423 : CertTree := (.branch false t63561 [(2,t63562),(4,t63563),(6,t63564),(8,t63565)])
theorem t32423_ok : checkTreeNode 11 72 8 [5,1,0,7,0,4,0,3,0,2] [] [] t32423 = true := by
  dsimp only [t32423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63561_ok,t63562_ok,t63563_ok,t63564_ok,t63565_ok]
  decide +kernel
def t32422 : CertTree := (.advance 1 3 t63560)
theorem t32422_ok : checkTreeNode 11 72 8 [5,1,7,0,0,4,0,3,0,2] [] [] t32422 = true := by
  dsimp only [t32422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63560_ok]
  decide +kernel
def t32421 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t32421_ok : checkTreeNode 11 72 8 [5,1,0,0,0,4,0,3,0,2] [7] [] t32421 = true := by
  decide +kernel
def t13771 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13771_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,4,3,6,2] [] [] t13771 = true := by
  decide +kernel
def t13770 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13770_ok : checkTreeNode 11 72 7 [0,1,0,0,5,6,4,3,0,2] [] [] t13770 = true := by
  decide +kernel
def t13769 : CertTree := (.dual 10000 [(1250,p 0xa94940a49c890628731058a3109),(833,p 0xa929405)] [])
theorem t13769_ok : checkTreeNode 11 72 7 [0,1,0,6,5,0,4,3,0,2] [] [] t13769 = true := by
  decide +kernel
def t13768 : CertTree := (.conflictDup 1 3 6 8)
theorem t13768_ok : checkTreeNode 11 72 7 [0,1,6,0,5,0,4,3,0,2] [] [] t13768 = true := by
  decide +kernel
def t13767 : CertTree := (.conflictDup 0 2 6 8)
theorem t13767_ok : checkTreeNode 11 72 7 [6,1,0,0,5,0,4,3,0,2] [] [] t13767 = true := by
  decide +kernel
def t13766 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t13766_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,4,3,0,2] [6] [] t13766 = true := by
  decide +kernel
def t13765 : CertTree := (.advance 6 8 t32450)
theorem t13765_ok : checkTreeNode 11 72 7 [5,1,0,0,0,0,4,3,0,2] [] [] t13765 = true := by
  dsimp only [t13765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32450_ok]
  decide +kernel
def t13764 : CertTree := (.conflictDup 4 6 7 9)
theorem t13764_ok : checkTreeNode 11 72 7 [0,1,0,0,5,4,0,3,6,2] [] [] t13764 = true := by
  decide +kernel
def t13763 : CertTree := (.conflictDup 4 6 6 8)
theorem t13763_ok : checkTreeNode 11 72 7 [0,1,0,0,5,4,6,3,0,2] [] [] t13763 = true := by
  decide +kernel
def t13762 : CertTree := (.branch false t32445 [(0,t32446),(2,t32447),(6,t32448),(8,t32449)])
theorem t13762_ok : checkTreeNode 11 72 7 [0,1,0,6,5,4,0,3,0,2] [] [] t13762 = true := by
  dsimp only [t13762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32445_ok,t32446_ok,t32447_ok,t32448_ok,t32449_ok]
  decide +kernel
def t13761 : CertTree := (.dual 10 [(1,p 0xa94941528e610728d18830c4109),(2,p 0x129485),(1,p 0x5)] [])
theorem t13761_ok : checkTreeNode 11 72 7 [0,1,6,0,5,4,0,3,0,2] [] [] t13761 = true := by
  decide +kernel
def t13760 : CertTree := (.advance 0 2 t32444)
theorem t13760_ok : checkTreeNode 11 72 7 [6,1,0,0,5,4,0,3,0,2] [] [] t13760 = true := by
  dsimp only [t13760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32444_ok]
  decide +kernel
def t13759 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13759_ok : checkTreeNode 11 72 7 [0,1,0,0,5,4,0,3,0,2] [6] [] t13759 = true := by
  decide +kernel
def t13758 : CertTree := (.branch false t32439 [(0,t32440),(2,t32441),(4,t32442),(6,t32443)])
theorem t13758_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,0,3,6,2] [] [] t13758 = true := by
  dsimp only [t13758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32439_ok,t32440_ok,t32441_ok,t32442_ok,t32443_ok]
  decide +kernel
def t13757 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13757_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,6,3,0,2] [] [] t13757 = true := by
  decide +kernel
def t13756 : CertTree := (.branch false t32434 [(0,t32435),(2,t32436),(6,t32437),(8,t32438)])
theorem t13756_ok : checkTreeNode 11 72 7 [0,1,0,5,6,4,0,3,0,2] [] [] t13756 = true := by
  dsimp only [t13756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32434_ok,t32435_ok,t32436_ok,t32437_ok,t32438_ok]
  decide +kernel
def t13755 : CertTree := (.dual 8 [(2,p 0x2a525044839868a5207),(1,p 0xa5285)] [])
theorem t13755_ok : checkTreeNode 11 72 7 [0,1,6,5,0,4,0,3,0,2] [] [] t13755 = true := by
  decide +kernel
def t13754 : CertTree := (.advance 0 2 t32433)
theorem t13754_ok : checkTreeNode 11 72 7 [6,1,0,5,0,4,0,3,0,2] [] [] t13754 = true := by
  dsimp only [t13754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32433_ok]
  decide +kernel
def t13753 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13753_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,0,3,0,2] [6] [] t13753 = true := by
  decide +kernel
def t13752 : CertTree := (.branch false t32427 [(0,t32428),(3,t32429),(4,t32430),(6,t32431),(8,t32432)])
theorem t13752_ok : checkTreeNode 11 72 7 [0,1,5,0,0,4,0,3,0,2] [] [] t13752 = true := by
  dsimp only [t13752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32427_ok,t32428_ok,t32429_ok,t32430_ok,t32431_ok,t32432_ok]
  decide +kernel
def t13751 : CertTree := (.branch false t32421 [(2,t32422),(3,t32423),(4,t32424),(6,t32425),(8,t32426)])
theorem t13751_ok : checkTreeNode 11 72 7 [5,1,0,0,0,4,0,3,0,2] [] [] t13751 = true := by
  dsimp only [t13751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32421_ok,t32422_ok,t32423_ok,t32424_ok,t32425_ok,t32426_ok]
  decide +kernel
def t4508 : CertTree := (.conflictDup 6 8 8 10)
theorem t4508_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,4,3,5,2] [] [] t4508 = true := by
  decide +kernel
def t4507 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4507_ok : checkTreeNode 11 72 6 [0,1,0,0,0,5,4,3,0,2] [] [] t4507 = true := by
  decide +kernel
def t4506 : CertTree := (.branch false t13766 [(0,t13767),(2,t13768),(3,t13769),(5,t13770),(8,t13771)])
theorem t4506_ok : checkTreeNode 11 72 6 [0,1,0,0,5,0,4,3,0,2] [] [] t4506 = true := by
  dsimp only [t4506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13766_ok,t13767_ok,t13768_ok,t13769_ok,t13770_ok,t13771_ok]
  decide +kernel
def t4505 : CertTree := (.dual 9999 [(385,p 0x15292814939544729058a3109),(384,p 0x15292814939144729058a3109),(769,p 0x1529281493913452904883107),(770,p 0xa5285),(1538,p 0x5)] [])
theorem t4505_ok : checkTreeNode 11 72 6 [0,1,0,5,0,0,4,3,0,2] [] [] t4505 = true := by
  decide +kernel
def t4504 : CertTree := (.dual 10002 [(395,p 0x15292814939544d14830a4109),(789,p 0x15292814939134b14830a4109),(132,p 0xa9494113491083084107),(263,p 0xa94940d3491083084107),(132,p 0x1529281a6884207),(1842,p 0x68a5285),(131,p 0x318c)] [])
theorem t4504_ok : checkTreeNode 11 72 6 [0,1,5,0,0,0,4,3,0,2] [] [] t4504 = true := by
  decide +kernel
def t4503 : CertTree := (.advance 0 2 t13765)
theorem t4503_ok : checkTreeNode 11 72 6 [5,1,0,0,0,0,4,3,0,2] [] [] t4503 = true := by
  dsimp only [t4503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13765_ok]
  decide +kernel
def t4502 : CertTree := (.dual 30 [(1,p 0x2a525029272a89e68a310b),(2,p 0x2a525029272279a5883109),(2,p 0x1529281e6963863107),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t4502_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,4,3,0,2] [5] [] t4502 = true := by
  decide +kernel
def t4501 : CertTree := (.dual 10002 [(1429,p 0x54839869a4883107),(1428,p 0x739c6923863105),(1429,p 0x5884205)] [])
theorem t4501_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,0,3,5,2] [] [] t4501 = true := by
  decide +kernel
def t4500 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4500_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,5,3,0,2] [] [] t4500 = true := by
  decide +kernel
def t4499 : CertTree := (.branch false t13759 [(0,t13760),(2,t13761),(3,t13762),(6,t13763),(8,t13764)])
theorem t4499_ok : checkTreeNode 11 72 6 [0,1,0,0,5,4,0,3,0,2] [] [] t4499 = true := by
  dsimp only [t4499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13759_ok,t13760_ok,t13761_ok,t13762_ok,t13763_ok,t13764_ok]
  decide +kernel
def t4498 : CertTree := (.branch false t13753 [(0,t13754),(2,t13755),(4,t13756),(6,t13757),(8,t13758)])
theorem t4498_ok : checkTreeNode 11 72 6 [0,1,0,5,0,4,0,3,0,2] [] [] t4498 = true := by
  dsimp only [t4498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13753_ok,t13754_ok,t13755_ok,t13756_ok,t13757_ok,t13758_ok]
  decide +kernel
def t4497 : CertTree := (.advance 1 3 t13752)
theorem t4497_ok : checkTreeNode 11 72 6 [0,1,5,0,0,4,0,3,0,2] [] [] t4497 = true := by
  dsimp only [t4497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13752_ok]
  decide +kernel
def t4496 : CertTree := (.advance 0 2 t13751)
theorem t4496_ok : checkTreeNode 11 72 6 [5,1,0,0,0,4,0,3,0,2] [] [] t4496 = true := by
  dsimp only [t4496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13751_ok]
  decide +kernel
def t4495 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e68a310b),(2,p 0x2a525054839879a5883109),(2,p 0x2a52503c73986963863107),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t4495_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,0,3,0,2] [5] [] t4495 = true := by
  decide +kernel
def t1138 : CertTree := (.dual 8 [(1,p 0x5555553c7314398818c3162882),(1,p 0x2aaa239ce)] [])
theorem t1138_ok : checkTreeNode 11 72 5 [2,0,1,4,3,0,0,0,0,0] [] [] t1138 = true := by
  decide +kernel
def t1137 : CertTree := (.dual 10 [(1,p 0x5555533c731468c41852082902),(4,p 0xaa689e318c),(1,p 0x5494a439ce),(2,p 0x5294)] [])
theorem t1137_ok : checkTreeNode 11 72 5 [2,4,1,0,3,0,0,0,0,0] [] [] t1137 = true := by
  decide +kernel
def t1136 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f1883162882),(2,p 0xaaaaaa88e628d1483122082),(2,p 0x2aaaa79e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t1136_ok : checkTreeNode 11 72 5 [2,0,1,0,3,0,0,0,0,0] [4] [] t1136 = true := by
  decide +kernel
def t1135 : CertTree := (.dual 9 [(1,p 0xaa269a4883107),(1,p 0x89a6963863105),(1,p 0x79a5923863105),(1,p 0x1a5884205)] [])
theorem t1135_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,0,4,3,2] [] [] t1135 = true := by
  decide +kernel
def t1130 : CertTree := (.conflictDup 1 3 8 10)
theorem t1130_ok : checkTreeNode 11 72 5 [0,1,4,0,0,0,0,0,3,2] [] [] t1130 = true := by
  decide +kernel
def t1129 : CertTree := (.conflictDup 0 2 8 10)
theorem t1129_ok : checkTreeNode 11 72 5 [4,1,0,0,0,0,0,0,3,2] [] [] t1129 = true := by
  decide +kernel
def t1128 : CertTree := (.dual 30 [(1,p 0x2aaaa89e68a310b),(2,p 0x2aaa279a5883109),(2,p 0x2a79e6963863107),(1,p 0x79a5884205),(9,p 0x3)] [])
theorem t1128_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,0,0,3,2] [4] [] t1128 = true := by
  decide +kernel
def t1127 : CertTree := (.dual 9 [(1,p 0xaa269a4883107),(1,p 0x89a6963863105),(1,p 0x79a5923863105),(1,p 0x1a5884205)] [])
theorem t1127_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,0,3,4,2] [] [] t1127 = true := by
  decide +kernel
def t1126 : CertTree := (.branch false t4502 [(0,t4503),(2,t4504),(3,t4505),(4,t4506),(5,t4507),(8,t4508)])
theorem t1126_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,4,3,0,2] [] [] t1126 = true := by
  dsimp only [t1126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4502_ok,t4503_ok,t4504_ok,t4505_ok,t4506_ok,t4507_ok,t4508_ok]
  decide +kernel
def t1125 : CertTree := (.branch false t4495 [(0,t4496),(2,t4497),(3,t4498),(4,t4499),(6,t4500),(8,t4501)])
theorem t1125_ok : checkTreeNode 11 72 5 [0,1,0,0,0,4,0,3,0,2] [] [] t1125 = true := by
  dsimp only [t1125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4495_ok,t4496_ok,t4497_ok,t4498_ok,t4499_ok,t4500_ok,t4501_ok]
  decide +kernel
end Pure11L72
