import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223275 : CertTree := (.conflictDup 1 3 8 10)
theorem t223275_ok : checkTreeNode 11 72 15 [1,10,6,7,0,3,5,4,14,2] [] [] t223275 = true := by
  decide +kernel
def t223274 : CertTree := (.conflictDup 0 3 4 6)
theorem t223274_ok : checkTreeNode 11 72 15 [1,10,6,7,14,3,5,4,0,2] [] [] t223274 = true := by
  decide +kernel
def t223273 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t223273_ok : checkTreeNode 11 72 15 [1,10,6,7,0,3,5,4,0,2] [14] [] t223273 = true := by
  decide +kernel
def t214061 : CertTree := (.branch false t223273 [(4,t223274),(8,t223275)])
theorem t214061_ok : checkTreeNode 11 72 14 [1,10,6,7,0,3,5,4,0,2] [] [] t214061 = true := by
  dsimp only [t214061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223273_ok,t223274_ok,t223275_ok]
  decide +kernel
def t214060 : CertTree := (.conflictDup 4 7 7 10)
theorem t214060_ok : checkTreeNode 11 72 14 [1,6,0,10,11,3,5,4,13,2] [] [] t214060 = true := by
  decide +kernel
def t214059 : CertTree := (.conflictDup 2 4 4 8)
theorem t214059_ok : checkTreeNode 11 72 14 [1,6,13,10,11,3,5,4,0,2] [] [] t214059 = true := by
  decide +kernel
def t214058 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t214058_ok : checkTreeNode 11 72 14 [1,6,0,10,11,3,5,4,0,2] [13] [] t214058 = true := by
  decide +kernel
def t214057 : CertTree := (.conflictDup 1 3 7 9)
theorem t214057_ok : checkTreeNode 11 72 14 [1,6,11,10,0,3,5,4,13,2] [] [] t214057 = true := by
  decide +kernel
def t214056 : CertTree := (.conflictDup 2 4 4 7)
theorem t214056_ok : checkTreeNode 11 72 14 [1,6,11,10,13,3,5,4,0,2] [] [] t214056 = true := by
  decide +kernel
def t214055 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t214055_ok : checkTreeNode 11 72 14 [1,6,11,10,0,3,5,4,0,2] [13] [] t214055 = true := by
  decide +kernel
def t214054 : CertTree := (.conflictDup 4 7 7 10)
theorem t214054_ok : checkTreeNode 11 72 14 [1,6,10,0,11,3,5,4,13,2] [] [] t214054 = true := by
  decide +kernel
def t214053 : CertTree := (.conflictDup 2 4 4 8)
theorem t214053_ok : checkTreeNode 11 72 14 [1,6,10,13,11,3,5,4,0,2] [] [] t214053 = true := by
  decide +kernel
def t214052 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214052_ok : checkTreeNode 11 72 14 [1,6,10,0,11,3,5,4,0,2] [13] [] t214052 = true := by
  decide +kernel
def t214051 : CertTree := (.conflictDup 0 3 7 9)
theorem t214051_ok : checkTreeNode 11 72 14 [1,6,10,11,0,3,5,4,13,2] [] [] t214051 = true := by
  decide +kernel
def t214050 : CertTree := (.conflictDup 2 4 4 7)
theorem t214050_ok : checkTreeNode 11 72 14 [1,6,10,11,13,3,5,4,0,2] [] [] t214050 = true := by
  decide +kernel
def t214049 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t214049_ok : checkTreeNode 11 72 14 [1,6,10,11,0,3,5,4,0,2] [13] [] t214049 = true := by
  decide +kernel
def t195581 : CertTree := (.conflictDup 3 5 6 8)
theorem t195581_ok : checkTreeNode 11 72 13 [1,0,8,6,10,3,12,4,5,2] [] [] t195581 = true := by
  decide +kernel
def t195580 : CertTree := (.conflictDup 0 2 4 6)
theorem t195580_ok : checkTreeNode 11 72 13 [1,12,8,6,10,3,0,4,5,2] [] [] t195580 = true := by
  decide +kernel
def t195579 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t195579_ok : checkTreeNode 11 72 13 [1,0,8,6,10,3,0,4,5,2] [12] [] t195579 = true := by
  decide +kernel
def t195578 : CertTree := (.conflictDup 3 6 6 9)
theorem t195578_ok : checkTreeNode 11 72 13 [1,0,6,8,10,3,12,4,5,2] [] [] t195578 = true := by
  decide +kernel
def t195577 : CertTree := (.conflictDup 0 2 4 6)
theorem t195577_ok : checkTreeNode 11 72 13 [1,12,6,8,10,3,0,4,5,2] [] [] t195577 = true := by
  decide +kernel
def t195576 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t195576_ok : checkTreeNode 11 72 13 [1,0,6,8,10,3,0,4,5,2] [12] [] t195576 = true := by
  decide +kernel
def t195575 : CertTree := (.advance 2 4 t214061)
theorem t195575_ok : checkTreeNode 11 72 13 [1,10,6,7,0,3,5,4,0,2] [] [] t195575 = true := by
  dsimp only [t195575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214061_ok]
  decide +kernel
def t195574 : CertTree := (.branch false t214058 [(2,t214059),(8,t214060)])
theorem t195574_ok : checkTreeNode 11 72 13 [1,6,0,10,11,3,5,4,0,2] [] [] t195574 = true := by
  dsimp only [t195574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214058_ok,t214059_ok,t214060_ok]
  decide +kernel
def t195573 : CertTree := (.branch false t214055 [(4,t214056),(8,t214057)])
theorem t195573_ok : checkTreeNode 11 72 13 [1,6,11,10,0,3,5,4,0,2] [] [] t195573 = true := by
  dsimp only [t195573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214055_ok,t214056_ok,t214057_ok]
  decide +kernel
def t195572 : CertTree := (.branch false t214052 [(3,t214053),(8,t214054)])
theorem t195572_ok : checkTreeNode 11 72 13 [1,6,10,0,11,3,5,4,0,2] [] [] t195572 = true := by
  dsimp only [t195572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214052_ok,t214053_ok,t214054_ok]
  decide +kernel
def t195571 : CertTree := (.branch false t214049 [(4,t214050),(8,t214051)])
theorem t195571_ok : checkTreeNode 11 72 13 [1,6,10,11,0,3,5,4,0,2] [] [] t195571 = true := by
  dsimp only [t195571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214049_ok,t214050_ok,t214051_ok]
  decide +kernel
def t195570 : CertTree := (.conflictDup 2 4 6 8)
theorem t195570_ok : checkTreeNode 11 72 13 [1,0,6,10,5,3,12,4,7,2] [] [] t195570 = true := by
  decide +kernel
def t195569 : CertTree := (.conflictDup 0 2 7 10)
theorem t195569_ok : checkTreeNode 11 72 13 [1,12,6,10,5,3,0,4,7,2] [] [] t195569 = true := by
  decide +kernel
def t195568 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t195568_ok : checkTreeNode 11 72 13 [1,0,6,10,5,3,0,4,7,2] [12] [] t195568 = true := by
  decide +kernel
def t195567 : CertTree := (.conflictDup 5 7 7 10)
theorem t195567_ok : checkTreeNode 11 72 13 [1,6,10,0,5,3,12,4,9,2] [] [] t195567 = true := by
  decide +kernel
def t195566 : CertTree := (.conflictDup 0 3 3 5)
theorem t195566_ok : checkTreeNode 11 72 13 [1,6,10,12,5,3,0,4,9,2] [] [] t195566 = true := by
  decide +kernel
def t195565 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t195565_ok : checkTreeNode 11 72 13 [1,6,10,0,5,3,0,4,9,2] [12] [] t195565 = true := by
  decide +kernel
def t195564 : CertTree := (.conflictDup 1 3 7 10)
theorem t195564_ok : checkTreeNode 11 72 13 [1,7,11,5,0,3,6,4,12,2] [] [] t195564 = true := by
  decide +kernel
def t195563 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t195563_ok : checkTreeNode 11 72 13 [1,7,11,5,12,3,6,4,0,2] [] [] t195563 = true := by
  decide +kernel
def t195562 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t195562_ok : checkTreeNode 11 72 13 [1,7,11,5,0,3,6,4,0,2] [12] [] t195562 = true := by
  decide +kernel
def t166865 : CertTree := (.branch false t195579 [(1,t195580),(6,t195581)])
theorem t166865_ok : checkTreeNode 11 72 12 [1,0,8,6,10,3,0,4,5,2] [] [] t166865 = true := by
  dsimp only [t166865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195579_ok,t195580_ok,t195581_ok]
  decide +kernel
def t166864 : CertTree := (.branch false t195576 [(1,t195577),(6,t195578)])
theorem t166864_ok : checkTreeNode 11 72 12 [1,0,6,8,10,3,0,4,5,2] [] [] t166864 = true := by
  dsimp only [t166864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195576_ok,t195577_ok,t195578_ok]
  decide +kernel
def t166863 : CertTree := (.advance 5 8 t195575)
theorem t166863_ok : checkTreeNode 11 72 12 [1,10,6,7,0,3,5,4,0,2] [] [] t166863 = true := by
  dsimp only [t166863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195575_ok]
  decide +kernel
def t166862 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t166862_ok : checkTreeNode 11 72 12 [1,6,0,10,0,3,5,4,11,2] [] [] t166862 = true := by
  decide +kernel
def t166861 : CertTree := (.advance 5 8 t195574)
theorem t166861_ok : checkTreeNode 11 72 12 [1,6,0,10,11,3,5,4,0,2] [] [] t166861 = true := by
  dsimp only [t166861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195574_ok]
  decide +kernel
def t166860 : CertTree := (.advance 5 8 t195573)
theorem t166860_ok : checkTreeNode 11 72 12 [1,6,11,10,0,3,5,4,0,2] [] [] t166860 = true := by
  dsimp only [t166860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195573_ok]
  decide +kernel
def t166859 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t166859_ok : checkTreeNode 11 72 12 [1,6,0,10,0,3,5,4,0,2] [11] [] t166859 = true := by
  decide +kernel
def t166858 : CertTree := (.conflictDup 0 3 7 10)
theorem t166858_ok : checkTreeNode 11 72 12 [1,6,10,0,0,3,5,4,11,2] [] [] t166858 = true := by
  decide +kernel
def t166857 : CertTree := (.advance 5 8 t195572)
theorem t166857_ok : checkTreeNode 11 72 12 [1,6,10,0,11,3,5,4,0,2] [] [] t166857 = true := by
  dsimp only [t166857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195572_ok]
  decide +kernel
def t166856 : CertTree := (.advance 5 8 t195571)
theorem t166856_ok : checkTreeNode 11 72 12 [1,6,10,11,0,3,5,4,0,2] [] [] t166856 = true := by
  dsimp only [t166856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195571_ok]
  decide +kernel
def t166855 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t166855_ok : checkTreeNode 11 72 12 [1,6,10,0,0,3,5,4,0,2] [11] [] t166855 = true := by
  decide +kernel
def t166854 : CertTree := (.branch false t195568 [(1,t195569),(6,t195570)])
theorem t166854_ok : checkTreeNode 11 72 12 [1,0,6,10,5,3,0,4,7,2] [] [] t166854 = true := by
  dsimp only [t166854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195568_ok,t195569_ok,t195570_ok]
  decide +kernel
def t166853 : CertTree := (.branch false t195565 [(3,t195566),(6,t195567)])
theorem t166853_ok : checkTreeNode 11 72 12 [1,6,10,0,5,3,0,4,9,2] [] [] t166853 = true := by
  dsimp only [t166853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195565_ok,t195566_ok,t195567_ok]
  decide +kernel
def t166852 : CertTree := (.conflictDup 6 8 8 10)
theorem t166852_ok : checkTreeNode 11 72 12 [1,6,0,10,5,3,9,4,11,2] [] [] t166852 = true := by
  decide +kernel
def t166851 : CertTree := (.conflictDup 2 4 4 8)
theorem t166851_ok : checkTreeNode 11 72 12 [1,6,11,10,5,3,9,4,0,2] [] [] t166851 = true := by
  decide +kernel
def t166850 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166850_ok : checkTreeNode 11 72 12 [1,6,0,10,5,3,9,4,0,2] [11] [] t166850 = true := by
  decide +kernel
def t166849 : CertTree := (.conflictDup 5 7 8 10)
theorem t166849_ok : checkTreeNode 11 72 12 [1,6,9,0,5,3,10,4,11,2] [] [] t166849 = true := by
  decide +kernel
def t166848 : CertTree := (.conflictDup 0 3 3 5)
theorem t166848_ok : checkTreeNode 11 72 12 [1,6,9,11,5,3,10,4,0,2] [] [] t166848 = true := by
  decide +kernel
def t166847 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t166847_ok : checkTreeNode 11 72 12 [1,6,9,0,5,3,10,4,0,2] [11] [] t166847 = true := by
  decide +kernel
def t166846 : CertTree := (.conflictDup 5 8 8 10)
theorem t166846_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,6,4,11,2] [] [] t166846 = true := by
  decide +kernel
def t166845 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t166845_ok : checkTreeNode 11 72 12 [1,7,0,5,11,3,6,4,0,2] [] [] t166845 = true := by
  decide +kernel
def t166844 : CertTree := (.branch false t195562 [(4,t195563),(8,t195564)])
theorem t166844_ok : checkTreeNode 11 72 12 [1,7,11,5,0,3,6,4,0,2] [] [] t166844 = true := by
  dsimp only [t166844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195562_ok,t195563_ok,t195564_ok]
  decide +kernel
def t166843 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t166843_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,6,4,0,2] [11] [] t166843 = true := by
  decide +kernel
def t130351 : CertTree := (.conflictDup 2 4 6 8)
theorem t130351_ok : checkTreeNode 11 72 11 [1,0,8,6,0,3,10,4,5,2] [] [] t130351 = true := by
  decide +kernel
def t130350 : CertTree := (.advance 7 10 t166865)
theorem t130350_ok : checkTreeNode 11 72 11 [1,0,8,6,10,3,0,4,5,2] [] [] t130350 = true := by
  dsimp only [t130350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166865_ok]
  decide +kernel
def t130349 : CertTree := (.conflictDup 0 2 7 10)
theorem t130349_ok : checkTreeNode 11 72 11 [1,10,8,6,0,3,0,4,5,2] [] [] t130349 = true := by
  decide +kernel
def t130348 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t130348_ok : checkTreeNode 11 72 11 [1,0,8,6,0,3,0,4,5,2] [10] [] t130348 = true := by
  decide +kernel
def t130347 : CertTree := (.conflictDup 2 4 6 8)
theorem t130347_ok : checkTreeNode 11 72 11 [1,0,6,8,0,3,10,4,5,2] [] [] t130347 = true := by
  decide +kernel
def t130346 : CertTree := (.advance 7 10 t166864)
theorem t130346_ok : checkTreeNode 11 72 11 [1,0,6,8,10,3,0,4,5,2] [] [] t130346 = true := by
  dsimp only [t130346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166864_ok]
  decide +kernel
def t130345 : CertTree := (.conflictDup 0 2 7 10)
theorem t130345_ok : checkTreeNode 11 72 11 [1,10,6,8,0,3,0,4,5,2] [] [] t130345 = true := by
  decide +kernel
def t130344 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t130344_ok : checkTreeNode 11 72 11 [1,0,6,8,0,3,0,4,5,2] [10] [] t130344 = true := by
  decide +kernel
def t130343 : CertTree := (.conflictDup 5 8 8 10)
theorem t130343_ok : checkTreeNode 11 72 11 [1,0,6,7,0,3,5,4,10,2] [] [] t130343 = true := by
  decide +kernel
def t130342 : CertTree := (.conflictDup 2 4 4 6)
theorem t130342_ok : checkTreeNode 11 72 11 [1,0,6,7,10,3,5,4,0,2] [] [] t130342 = true := by
  decide +kernel
def t130341 : CertTree := (.advance 0 2 t166863)
theorem t130341_ok : checkTreeNode 11 72 11 [1,10,6,7,0,3,5,4,0,2] [] [] t130341 = true := by
  dsimp only [t130341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166863_ok]
  decide +kernel
def t130340 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t130340_ok : checkTreeNode 11 72 11 [1,0,6,7,0,3,5,4,0,2] [10] [] t130340 = true := by
  decide +kernel
def t130339 : CertTree := (.conflictDup 5 8 8 10)
theorem t130339_ok : checkTreeNode 11 72 11 [1,6,0,0,0,3,5,4,10,2] [] [] t130339 = true := by
  decide +kernel
def t130338 : CertTree := (.dual 8 [(1,p 0x2a5250292714930d24318818c2),(4,p 0x1218c6)] [])
theorem t130338_ok : checkTreeNode 11 72 11 [1,6,0,0,10,3,5,4,0,2] [] [] t130338 = true := by
  decide +kernel
def t130337 : CertTree := (.branch false t166859 [(2,t166860),(4,t166861),(8,t166862)])
theorem t130337_ok : checkTreeNode 11 72 11 [1,6,0,10,0,3,5,4,0,2] [] [] t130337 = true := by
  dsimp only [t130337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166859_ok,t166860_ok,t166861_ok,t166862_ok]
  decide +kernel
def t130336 : CertTree := (.branch false t166855 [(3,t166856),(4,t166857),(8,t166858)])
theorem t130336_ok : checkTreeNode 11 72 11 [1,6,10,0,0,3,5,4,0,2] [] [] t130336 = true := by
  dsimp only [t130336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166855_ok,t166856_ok,t166857_ok,t166858_ok]
  decide +kernel
def t130335 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t130335_ok : checkTreeNode 11 72 11 [1,6,0,0,0,3,5,4,0,2] [10] [] t130335 = true := by
  decide +kernel
def t130334 : CertTree := (.conflictDup 5 7 7 10)
theorem t130334_ok : checkTreeNode 11 72 11 [1,0,6,0,5,3,10,4,7,2] [] [] t130334 = true := by
  decide +kernel
def t130333 : CertTree := (.advance 7 9 t166854)
theorem t130333_ok : checkTreeNode 11 72 11 [1,0,6,10,5,3,0,4,7,2] [] [] t130333 = true := by
  dsimp only [t130333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166854_ok]
  decide +kernel
def t130332 : CertTree := (.conflictDup 0 2 7 9)
theorem t130332_ok : checkTreeNode 11 72 11 [1,10,6,0,5,3,0,4,7,2] [] [] t130332 = true := by
  decide +kernel
def t130331 : CertTree := (.dual 10004 [(385,p 0x1528e614728f1883162882),(769,p 0x111ce60e728d14830e1882),(1923,p 0x39ce10840a1082)] [])
theorem t130331_ok : checkTreeNode 11 72 11 [1,0,6,0,5,3,0,4,7,2] [10] [] t130331 = true := by
  decide +kernel
def t130330 : CertTree := (.conflictDup 5 7 7 9)
theorem t130330_ok : checkTreeNode 11 72 11 [1,6,0,0,5,3,10,4,9,2] [] [] t130330 = true := by
  decide +kernel
def t130329 : CertTree := (.conflictDup 3 5 7 10)
theorem t130329_ok : checkTreeNode 11 72 11 [1,6,0,10,5,3,0,4,9,2] [] [] t130329 = true := by
  decide +kernel
def t130328 : CertTree := (.advance 8 10 t166853)
theorem t130328_ok : checkTreeNode 11 72 11 [1,6,10,0,5,3,0,4,9,2] [] [] t130328 = true := by
  dsimp only [t130328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166853_ok]
  decide +kernel
def t130327 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t130327_ok : checkTreeNode 11 72 11 [1,6,0,0,5,3,0,4,9,2] [10] [] t130327 = true := by
  decide +kernel
def t130326 : CertTree := (.conflictDup 5 7 8 10)
theorem t130326_ok : checkTreeNode 11 72 11 [1,6,0,0,5,3,9,4,10,2] [] [] t130326 = true := by
  decide +kernel
def t130325 : CertTree := (.branch false t166850 [(2,t166851),(8,t166852)])
theorem t130325_ok : checkTreeNode 11 72 11 [1,6,0,10,5,3,9,4,0,2] [] [] t130325 = true := by
  dsimp only [t130325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166850_ok,t166851_ok,t166852_ok]
  decide +kernel
def t130324 : CertTree := (.conflictDup 1 3 5 8)
theorem t130324_ok : checkTreeNode 11 72 11 [1,6,10,0,5,3,9,4,0,2] [] [] t130324 = true := by
  decide +kernel
def t130323 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t130323_ok : checkTreeNode 11 72 11 [1,6,0,0,5,3,9,4,0,2] [10] [] t130323 = true := by
  decide +kernel
def t130322 : CertTree := (.conflictDup 3 5 7 9)
theorem t130322_ok : checkTreeNode 11 72 11 [1,6,0,9,5,3,0,4,10,2] [] [] t130322 = true := by
  decide +kernel
def t130321 : CertTree := (.conflictDup 3 5 6 8)
theorem t130321_ok : checkTreeNode 11 72 11 [1,6,0,9,5,3,10,4,0,2] [] [] t130321 = true := by
  decide +kernel
def t130320 : CertTree := (.conflictDup 0 3 3 6)
theorem t130320_ok : checkTreeNode 11 72 11 [1,6,10,9,5,3,0,4,0,2] [] [] t130320 = true := by
  decide +kernel
def t130319 : CertTree := (.dual 10006 [(556,p 0x54a4a0a94730a39441c834618830c2),(1111,p 0x1529281e39cc1c318818c2)] [])
theorem t130319_ok : checkTreeNode 11 72 11 [1,6,0,9,5,3,0,4,0,2] [10] [] t130319 = true := by
  decide +kernel
def t130318 : CertTree := (.conflictDup 0 3 7 10)
theorem t130318_ok : checkTreeNode 11 72 11 [1,6,9,0,5,3,0,4,10,2] [] [] t130318 = true := by
  decide +kernel
def t130317 : CertTree := (.branch false t166847 [(3,t166848),(8,t166849)])
theorem t130317_ok : checkTreeNode 11 72 11 [1,6,9,0,5,3,10,4,0,2] [] [] t130317 = true := by
  dsimp only [t130317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166847_ok,t166848_ok,t166849_ok]
  decide +kernel
def t130316 : CertTree := (.conflictDup 1 3 3 5)
theorem t130316_ok : checkTreeNode 11 72 11 [1,6,9,10,5,3,0,4,0,2] [] [] t130316 = true := by
  decide +kernel
def t130315 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t130315_ok : checkTreeNode 11 72 11 [1,6,9,0,5,3,0,4,0,2] [10] [] t130315 = true := by
  decide +kernel
def t130314 : CertTree := (.branch false t166843 [(2,t166844),(4,t166845),(8,t166846)])
theorem t130314_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,6,4,0,2] [] [] t130314 = true := by
  dsimp only [t130314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166843_ok,t166844_ok,t166845_ok,t166846_ok]
  decide +kernel
def t130313 : CertTree := (.conflictDup 3 6 7 9)
theorem t130313_ok : checkTreeNode 11 72 11 [1,7,0,5,6,3,0,4,10,2] [] [] t130313 = true := by
  decide +kernel
def t130312 : CertTree := (.conflictDup 3 6 6 8)
theorem t130312_ok : checkTreeNode 11 72 11 [1,7,0,5,6,3,10,4,0,2] [] [] t130312 = true := by
  decide +kernel
def t130311 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t130311_ok : checkTreeNode 11 72 11 [1,7,10,5,6,3,0,4,0,2] [] [] t130311 = true := by
  decide +kernel
def t130310 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t130310_ok : checkTreeNode 11 72 11 [1,7,0,5,6,3,0,4,0,2] [10] [] t130310 = true := by
  decide +kernel
def t130309 : CertTree := (.conflictDup 1 3 8 10)
theorem t130309_ok : checkTreeNode 11 72 11 [1,7,5,0,6,3,0,4,10,2] [] [] t130309 = true := by
  decide +kernel
def t130308 : CertTree := (.conflictDup 0 3 5 7)
theorem t130308_ok : checkTreeNode 11 72 11 [1,7,5,0,6,3,10,4,0,2] [] [] t130308 = true := by
  decide +kernel
def t130307 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t130307_ok : checkTreeNode 11 72 11 [1,7,5,10,6,3,0,4,0,2] [] [] t130307 = true := by
  decide +kernel
def t130306 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t130306_ok : checkTreeNode 11 72 11 [1,7,5,0,6,3,0,4,0,2] [10] [] t130306 = true := by
  decide +kernel
def t90735 : CertTree := (.branch false t130348 [(1,t130349),(4,t130350),(6,t130351)])
theorem t90735_ok : checkTreeNode 11 72 10 [1,0,8,6,0,3,0,4,5,2] [] [] t90735 = true := by
  dsimp only [t90735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130348_ok,t130349_ok,t130350_ok,t130351_ok]
  decide +kernel
def t90734 : CertTree := (.branch false t130344 [(1,t130345),(4,t130346),(6,t130347)])
theorem t90734_ok : checkTreeNode 11 72 10 [1,0,6,8,0,3,0,4,5,2] [] [] t90734 = true := by
  dsimp only [t90734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130344_ok,t130345_ok,t130346_ok,t130347_ok]
  decide +kernel
def t90733 : CertTree := (.branch false t130340 [(1,t130341),(4,t130342),(8,t130343)])
theorem t90733_ok : checkTreeNode 11 72 10 [1,0,6,7,0,3,5,4,0,2] [] [] t90733 = true := by
  dsimp only [t90733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130340_ok,t130341_ok,t130342_ok,t130343_ok]
  decide +kernel
def t90732 : CertTree := (.branch false t130335 [(2,t130336),(3,t130337),(4,t130338),(8,t130339)])
theorem t90732_ok : checkTreeNode 11 72 10 [1,6,0,0,0,3,5,4,0,2] [] [] t90732 = true := by
  dsimp only [t90732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130335_ok,t130336_ok,t130337_ok,t130338_ok,t130339_ok]
  decide +kernel
def t90731 : CertTree := (.conflictDup 3 5 8 10)
theorem t90731_ok : checkTreeNode 11 72 10 [1,0,7,6,5,3,0,4,9,2] [] [] t90731 = true := by
  decide +kernel
def t90730 : CertTree := (.conflictDup 2 4 6 8)
theorem t90730_ok : checkTreeNode 11 72 10 [1,0,7,6,5,3,9,4,0,2] [] [] t90730 = true := by
  decide +kernel
def t90729 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t90729_ok : checkTreeNode 11 72 10 [1,9,7,6,5,3,0,4,0,2] [] [] t90729 = true := by
  decide +kernel
def t90728 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t90728_ok : checkTreeNode 11 72 10 [1,0,7,6,5,3,0,4,0,2] [9] [] t90728 = true := by
  decide +kernel
def t90727 : CertTree := (.branch false t130331 [(1,t130332),(3,t130333),(6,t130334)])
theorem t90727_ok : checkTreeNode 11 72 10 [1,0,6,0,5,3,0,4,7,2] [] [] t90727 = true := by
  dsimp only [t90727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130331_ok,t130332_ok,t130333_ok,t130334_ok]
  decide +kernel
def t90726 : CertTree := (.conflictDup 3 6 7 10)
theorem t90726_ok : checkTreeNode 11 72 10 [1,0,6,7,5,3,0,4,9,2] [] [] t90726 = true := by
  decide +kernel
def t90725 : CertTree := (.conflictDup 2 4 6 8)
theorem t90725_ok : checkTreeNode 11 72 10 [1,0,6,7,5,3,9,4,0,2] [] [] t90725 = true := by
  decide +kernel
def t90724 : CertTree := (.conflictDup 1 3 3 6)
theorem t90724_ok : checkTreeNode 11 72 10 [1,9,6,7,5,3,0,4,0,2] [] [] t90724 = true := by
  decide +kernel
def t90723 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t90723_ok : checkTreeNode 11 72 10 [1,0,6,7,5,3,0,4,0,2] [9] [] t90723 = true := by
  decide +kernel
def t90722 : CertTree := (.branch false t130327 [(2,t130328),(3,t130329),(6,t130330)])
theorem t90722_ok : checkTreeNode 11 72 10 [1,6,0,0,5,3,0,4,9,2] [] [] t90722 = true := by
  dsimp only [t90722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130327_ok,t130328_ok,t130329_ok,t130330_ok]
  decide +kernel
def t90721 : CertTree := (.branch false t130323 [(2,t130324),(3,t130325),(8,t130326)])
theorem t90721_ok : checkTreeNode 11 72 10 [1,6,0,0,5,3,9,4,0,2] [] [] t90721 = true := by
  dsimp only [t90721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130323_ok,t130324_ok,t130325_ok,t130326_ok]
  decide +kernel
def t90720 : CertTree := (.branch false t130319 [(2,t130320),(6,t130321),(8,t130322)])
theorem t90720_ok : checkTreeNode 11 72 10 [1,6,0,9,5,3,0,4,0,2] [] [] t90720 = true := by
  dsimp only [t90720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130319_ok,t130320_ok,t130321_ok,t130322_ok]
  decide +kernel
def t90719 : CertTree := (.branch false t130315 [(3,t130316),(6,t130317),(8,t130318)])
theorem t90719_ok : checkTreeNode 11 72 10 [1,6,9,0,5,3,0,4,0,2] [] [] t90719 = true := by
  dsimp only [t90719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130315_ok,t130316_ok,t130317_ok,t130318_ok]
  decide +kernel
def t90718 : CertTree := (.dual 5 [(1,p 0xa94941120e60e728d2c318818c2)] [])
theorem t90718_ok : checkTreeNode 11 72 10 [1,6,0,0,5,3,0,4,0,2] [9] [] t90718 = true := by
  decide +kernel
def t90717 : CertTree := (.advance 6 8 t130314)
theorem t90717_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,6,4,0,2] [] [] t90717 = true := by
  dsimp only [t90717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130314_ok]
  decide +kernel
def t90716 : CertTree := (.branch false t130310 [(2,t130311),(6,t130312),(8,t130313)])
theorem t90716_ok : checkTreeNode 11 72 10 [1,7,0,5,6,3,0,4,0,2] [] [] t90716 = true := by
  dsimp only [t90716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130310_ok,t130311_ok,t130312_ok,t130313_ok]
  decide +kernel
def t90715 : CertTree := (.conflictDup 2 4 8 10)
theorem t90715_ok : checkTreeNode 11 72 10 [1,7,6,5,0,3,0,4,9,2] [] [] t90715 = true := by
  decide +kernel
def t90714 : CertTree := (.conflictDup 1 3 6 8)
theorem t90714_ok : checkTreeNode 11 72 10 [1,7,6,5,0,3,9,4,0,2] [] [] t90714 = true := by
  decide +kernel
def t90713 : CertTree := (.conflictDup 0 3 3 5)
theorem t90713_ok : checkTreeNode 11 72 10 [1,7,6,5,9,3,0,4,0,2] [] [] t90713 = true := by
  decide +kernel
def t90712 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90712_ok : checkTreeNode 11 72 10 [1,7,6,5,0,3,0,4,0,2] [9] [] t90712 = true := by
  decide +kernel
def t90711 : CertTree := (.conflictDup 5 7 7 9)
theorem t90711_ok : checkTreeNode 11 72 10 [1,6,0,5,0,3,9,4,8,2] [] [] t90711 = true := by
  decide +kernel
def t90710 : CertTree := (.conflictDup 3 5 7 10)
theorem t90710_ok : checkTreeNode 11 72 10 [1,6,0,5,9,3,0,4,8,2] [] [] t90710 = true := by
  decide +kernel
def t90709 : CertTree := (.conflictDup 2 4 7 10)
theorem t90709_ok : checkTreeNode 11 72 10 [1,6,9,5,0,3,0,4,8,2] [] [] t90709 = true := by
  decide +kernel
def t90708 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t90708_ok : checkTreeNode 11 72 10 [1,6,0,5,0,3,0,4,8,2] [9] [] t90708 = true := by
  decide +kernel
def t90707 : CertTree := (.conflictDup 5 7 8 10)
theorem t90707_ok : checkTreeNode 11 72 10 [1,6,0,5,0,3,8,4,9,2] [] [] t90707 = true := by
  decide +kernel
def t90706 : CertTree := (.conflictDup 4 6 6 8)
theorem t90706_ok : checkTreeNode 11 72 10 [1,6,0,5,9,3,8,4,0,2] [] [] t90706 = true := by
  decide +kernel
def t90705 : CertTree := (.conflictDup 1 3 5 8)
theorem t90705_ok : checkTreeNode 11 72 10 [1,6,9,5,0,3,8,4,0,2] [] [] t90705 = true := by
  decide +kernel
def t90704 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t90704_ok : checkTreeNode 11 72 10 [1,6,0,5,0,3,8,4,0,2] [9] [] t90704 = true := by
  decide +kernel
def t90703 : CertTree := (.conflictDup 4 6 8 10)
theorem t90703_ok : checkTreeNode 11 72 10 [1,6,0,5,8,3,0,4,9,2] [] [] t90703 = true := by
  decide +kernel
def t90702 : CertTree := (.conflictDup 3 5 6 8)
theorem t90702_ok : checkTreeNode 11 72 10 [1,6,0,5,8,3,9,4,0,2] [] [] t90702 = true := by
  decide +kernel
def t90701 : CertTree := (.conflictDup 0 3 3 6)
theorem t90701_ok : checkTreeNode 11 72 10 [1,6,9,5,8,3,0,4,0,2] [] [] t90701 = true := by
  decide +kernel
def t90700 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(1667,p 0x5252)] [])
theorem t90700_ok : checkTreeNode 11 72 10 [1,6,0,5,8,3,0,4,0,2] [9] [] t90700 = true := by
  decide +kernel
def t90699 : CertTree := (.conflictDup 0 3 7 10)
theorem t90699_ok : checkTreeNode 11 72 10 [1,6,8,5,0,3,0,4,9,2] [] [] t90699 = true := by
  decide +kernel
def t90698 : CertTree := (.conflictDup 2 4 6 8)
theorem t90698_ok : checkTreeNode 11 72 10 [1,6,8,5,0,3,9,4,0,2] [] [] t90698 = true := by
  decide +kernel
def t90697 : CertTree := (.conflictDup 1 3 3 5)
theorem t90697_ok : checkTreeNode 11 72 10 [1,6,8,5,9,3,0,4,0,2] [] [] t90697 = true := by
  decide +kernel
def t90696 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90696_ok : checkTreeNode 11 72 10 [1,6,8,5,0,3,0,4,0,2] [9] [] t90696 = true := by
  decide +kernel
def t90695 : CertTree := (.branch false t130306 [(3,t130307),(6,t130308),(8,t130309)])
theorem t90695_ok : checkTreeNode 11 72 10 [1,7,5,0,6,3,0,4,0,2] [] [] t90695 = true := by
  dsimp only [t90695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130306_ok,t130307_ok,t130308_ok,t130309_ok]
  decide +kernel
def t90694 : CertTree := (.conflictDup 2 4 8 10)
theorem t90694_ok : checkTreeNode 11 72 10 [1,7,5,6,0,3,0,4,9,2] [] [] t90694 = true := by
  decide +kernel
def t90693 : CertTree := (.conflictDup 0 3 6 8)
theorem t90693_ok : checkTreeNode 11 72 10 [1,7,5,6,0,3,9,4,0,2] [] [] t90693 = true := by
  decide +kernel
def t90692 : CertTree := (.conflictDup 1 3 4 6)
theorem t90692_ok : checkTreeNode 11 72 10 [1,7,5,6,9,3,0,4,0,2] [] [] t90692 = true := by
  decide +kernel
def t90691 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90691_ok : checkTreeNode 11 72 10 [1,7,5,6,0,3,0,4,0,2] [9] [] t90691 = true := by
  decide +kernel
def t90690 : CertTree := (.conflictDup 1 3 8 10)
theorem t90690_ok : checkTreeNode 11 72 10 [1,6,5,8,0,3,0,4,9,2] [] [] t90690 = true := by
  decide +kernel
def t90689 : CertTree := (.conflictDup 2 4 6 8)
theorem t90689_ok : checkTreeNode 11 72 10 [1,6,5,8,0,3,9,4,0,2] [] [] t90689 = true := by
  decide +kernel
def t90688 : CertTree := (.conflictDup 0 3 4 6)
theorem t90688_ok : checkTreeNode 11 72 10 [1,6,5,8,9,3,0,4,0,2] [] [] t90688 = true := by
  decide +kernel
def t90687 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90687_ok : checkTreeNode 11 72 10 [1,6,5,8,0,3,0,4,0,2] [9] [] t90687 = true := by
  decide +kernel
def t54738 : CertTree := (.conflictDup 5 7 7 10)
theorem t54738_ok : checkTreeNode 11 72 9 [1,0,0,6,0,3,8,4,5,2] [] [] t54738 = true := by
  decide +kernel
def t54737 : CertTree := (.conflictDup 4 6 7 10)
theorem t54737_ok : checkTreeNode 11 72 9 [1,0,0,6,8,3,0,4,5,2] [] [] t54737 = true := by
  decide +kernel
def t54736 : CertTree := (.advance 7 9 t90735)
theorem t54736_ok : checkTreeNode 11 72 9 [1,0,8,6,0,3,0,4,5,2] [] [] t54736 = true := by
  dsimp only [t54736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90735_ok]
  decide +kernel
def t54735 : CertTree := (.conflictDup 0 2 7 9)
theorem t54735_ok : checkTreeNode 11 72 9 [1,8,0,6,0,3,0,4,5,2] [] [] t54735 = true := by
  decide +kernel
def t54734 : CertTree := (.dual 8 [(1,p 0x2a49cc3462904922082),(1,p 0x39ce34629048a1082)] [])
theorem t54734_ok : checkTreeNode 11 72 9 [1,0,0,6,0,3,0,4,5,2] [8] [] t54734 = true := by
  decide +kernel
def t54733 : CertTree := (.conflictDup 5 7 7 10)
theorem t54733_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,8,4,5,2] [] [] t54733 = true := by
  decide +kernel
def t54732 : CertTree := (.conflictDup 4 6 7 10)
theorem t54732_ok : checkTreeNode 11 72 9 [1,0,6,0,8,3,0,4,5,2] [] [] t54732 = true := by
  decide +kernel
def t54731 : CertTree := (.advance 7 9 t90734)
theorem t54731_ok : checkTreeNode 11 72 9 [1,0,6,8,0,3,0,4,5,2] [] [] t54731 = true := by
  dsimp only [t54731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90734_ok]
  decide +kernel
def t54730 : CertTree := (.conflictDup 0 2 7 9)
theorem t54730_ok : checkTreeNode 11 72 9 [1,8,6,0,0,3,0,4,5,2] [] [] t54730 = true := by
  decide +kernel
def t54729 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t54729_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,0,4,5,2] [8] [] t54729 = true := by
  decide +kernel
def t54728 : CertTree := (.advance 6 8 t90733)
theorem t54728_ok : checkTreeNode 11 72 9 [1,0,6,7,0,3,5,4,0,2] [] [] t54728 = true := by
  dsimp only [t54728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90733_ok]
  decide +kernel
def t54727 : CertTree := (.advance 6 8 t90732)
theorem t54727_ok : checkTreeNode 11 72 9 [1,6,0,0,0,3,5,4,0,2] [] [] t54727 = true := by
  dsimp only [t54727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90732_ok]
  decide +kernel
def t54726 : CertTree := (.branch false t90728 [(1,t90729),(6,t90730),(8,t90731)])
theorem t54726_ok : checkTreeNode 11 72 9 [1,0,7,6,5,3,0,4,0,2] [] [] t54726 = true := by
  dsimp only [t54726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90728_ok,t90729_ok,t90730_ok,t90731_ok]
  decide +kernel
def t54725 : CertTree := (.advance 8 10 t90727)
theorem t54725_ok : checkTreeNode 11 72 9 [1,0,6,0,5,3,0,4,7,2] [] [] t54725 = true := by
  dsimp only [t54725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90727_ok]
  decide +kernel
def t54724 : CertTree := (.branch false t90723 [(1,t90724),(6,t90725),(8,t90726)])
theorem t54724_ok : checkTreeNode 11 72 9 [1,0,6,7,5,3,0,4,0,2] [] [] t54724 = true := by
  dsimp only [t54724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90723_ok,t90724_ok,t90725_ok,t90726_ok]
  decide +kernel
def t54723 : CertTree := (.branch false t90718 [(2,t90719),(3,t90720),(6,t90721),(8,t90722)])
theorem t54723_ok : checkTreeNode 11 72 9 [1,6,0,0,5,3,0,4,0,2] [] [] t54723 = true := by
  dsimp only [t54723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90718_ok,t90719_ok,t90720_ok,t90721_ok,t90722_ok]
  decide +kernel
def t54722 : CertTree := (.conflictDup 6 8 8 10)
theorem t54722_ok : checkTreeNode 11 72 9 [1,0,7,5,0,3,6,4,8,2] [] [] t54722 = true := by
  decide +kernel
def t54721 : CertTree := (.conflictDup 3 5 5 8)
theorem t54721_ok : checkTreeNode 11 72 9 [1,0,7,5,8,3,6,4,0,2] [] [] t54721 = true := by
  decide +kernel
def t54720 : CertTree := (.conflictDup 0 2 5 7)
theorem t54720_ok : checkTreeNode 11 72 9 [1,8,7,5,0,3,6,4,0,2] [] [] t54720 = true := by
  decide +kernel
def t54719 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t54719_ok : checkTreeNode 11 72 9 [1,0,7,5,0,3,6,4,0,2] [8] [] t54719 = true := by
  decide +kernel
def t54718 : CertTree := (.advance 5 7 t90717)
theorem t54718_ok : checkTreeNode 11 72 9 [1,7,0,5,0,3,6,4,0,2] [] [] t54718 = true := by
  dsimp only [t54718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90717_ok]
  decide +kernel
def t54717 : CertTree := (.conflictDup 3 6 7 10)
theorem t54717_ok : checkTreeNode 11 72 9 [1,0,7,5,6,3,0,4,8,2] [] [] t54717 = true := by
  decide +kernel
def t54716 : CertTree := (.conflictDup 2 4 6 8)
theorem t54716_ok : checkTreeNode 11 72 9 [1,0,7,5,6,3,8,4,0,2] [] [] t54716 = true := by
  decide +kernel
def t54715 : CertTree := (.conflictDup 0 2 4 6)
theorem t54715_ok : checkTreeNode 11 72 9 [1,8,7,5,6,3,0,4,0,2] [] [] t54715 = true := by
  decide +kernel
def t54714 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t54714_ok : checkTreeNode 11 72 9 [1,0,7,5,6,3,0,4,0,2] [8] [] t54714 = true := by
  decide +kernel
def t54713 : CertTree := (.advance 4 6 t90716)
theorem t54713_ok : checkTreeNode 11 72 9 [1,7,0,5,6,3,0,4,0,2] [] [] t54713 = true := by
  dsimp only [t54713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90716_ok]
  decide +kernel
def t54712 : CertTree := (.conflictDup 4 6 8 10)
theorem t54712_ok : checkTreeNode 11 72 9 [1,0,6,5,7,3,0,4,8,2] [] [] t54712 = true := by
  decide +kernel
def t54711 : CertTree := (.conflictDup 3 5 6 8)
theorem t54711_ok : checkTreeNode 11 72 9 [1,0,6,5,7,3,8,4,0,2] [] [] t54711 = true := by
  decide +kernel
def t54710 : CertTree := (.conflictDup 0 3 3 6)
theorem t54710_ok : checkTreeNode 11 72 9 [1,8,6,5,7,3,0,4,0,2] [] [] t54710 = true := by
  decide +kernel
def t54709 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t54709_ok : checkTreeNode 11 72 9 [1,0,6,5,7,3,0,4,0,2] [8] [] t54709 = true := by
  decide +kernel
def t54708 : CertTree := (.branch false t90712 [(4,t90713),(6,t90714),(8,t90715)])
theorem t54708_ok : checkTreeNode 11 72 9 [1,7,6,5,0,3,0,4,0,2] [] [] t54708 = true := by
  dsimp only [t54708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90712_ok,t90713_ok,t90714_ok,t90715_ok]
  decide +kernel
def t54707 : CertTree := (.branch false t90708 [(2,t90709),(4,t90710),(6,t90711)])
theorem t54707_ok : checkTreeNode 11 72 9 [1,6,0,5,0,3,0,4,8,2] [] [] t54707 = true := by
  dsimp only [t54707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90708_ok,t90709_ok,t90710_ok,t90711_ok]
  decide +kernel
def t54706 : CertTree := (.branch false t90704 [(2,t90705),(4,t90706),(8,t90707)])
theorem t54706_ok : checkTreeNode 11 72 9 [1,6,0,5,0,3,8,4,0,2] [] [] t54706 = true := by
  dsimp only [t54706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90704_ok,t90705_ok,t90706_ok,t90707_ok]
  decide +kernel
def t54705 : CertTree := (.branch false t90700 [(2,t90701),(6,t90702),(8,t90703)])
theorem t54705_ok : checkTreeNode 11 72 9 [1,6,0,5,8,3,0,4,0,2] [] [] t54705 = true := by
  dsimp only [t54705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90700_ok,t90701_ok,t90702_ok,t90703_ok]
  decide +kernel
def t54704 : CertTree := (.branch false t90696 [(4,t90697),(6,t90698),(8,t90699)])
theorem t54704_ok : checkTreeNode 11 72 9 [1,6,8,5,0,3,0,4,0,2] [] [] t54704 = true := by
  dsimp only [t54704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90696_ok,t90697_ok,t90698_ok,t90699_ok]
  decide +kernel
def t54703 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t54703_ok : checkTreeNode 11 72 9 [1,6,0,5,0,3,0,4,0,2] [8] [] t54703 = true := by
  decide +kernel
def t54702 : CertTree := (.conflictDup 6 8 8 10)
theorem t54702_ok : checkTreeNode 11 72 9 [1,0,5,7,0,3,6,4,8,2] [] [] t54702 = true := by
  decide +kernel
def t54701 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t54701_ok : checkTreeNode 11 72 9 [1,0,5,7,8,3,6,4,0,2] [] [] t54701 = true := by
  decide +kernel
def t54700 : CertTree := (.conflictDup 1 3 5 8)
theorem t54700_ok : checkTreeNode 11 72 9 [1,8,5,7,0,3,6,4,0,2] [] [] t54700 = true := by
  decide +kernel
def t54699 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t54699_ok : checkTreeNode 11 72 9 [1,0,5,7,0,3,6,4,0,2] [8] [] t54699 = true := by
  decide +kernel
def t54698 : CertTree := (.conflictDup 2 4 7 9)
theorem t54698_ok : checkTreeNode 11 72 9 [1,0,5,7,6,3,0,4,8,2] [] [] t54698 = true := by
  decide +kernel
def t54697 : CertTree := (.conflictDup 2 4 6 8)
theorem t54697_ok : checkTreeNode 11 72 9 [1,0,5,7,6,3,8,4,0,2] [] [] t54697 = true := by
  decide +kernel
def t54696 : CertTree := (.conflictDup 0 2 4 6)
theorem t54696_ok : checkTreeNode 11 72 9 [1,8,5,7,6,3,0,4,0,2] [] [] t54696 = true := by
  decide +kernel
def t54695 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t54695_ok : checkTreeNode 11 72 9 [1,0,5,7,6,3,0,4,0,2] [8] [] t54695 = true := by
  decide +kernel
def t54694 : CertTree := (.advance 4 6 t90695)
theorem t54694_ok : checkTreeNode 11 72 9 [1,7,5,0,6,3,0,4,0,2] [] [] t54694 = true := by
  dsimp only [t54694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90695_ok]
  decide +kernel
def t54693 : CertTree := (.conflictDup 4 6 8 10)
theorem t54693_ok : checkTreeNode 11 72 9 [1,0,5,6,7,3,0,4,8,2] [] [] t54693 = true := by
  decide +kernel
def t54692 : CertTree := (.conflictDup 2 4 5 7)
theorem t54692_ok : checkTreeNode 11 72 9 [1,0,5,6,7,3,8,4,0,2] [] [] t54692 = true := by
  decide +kernel
def t54691 : CertTree := (.conflictDup 1 3 3 5)
theorem t54691_ok : checkTreeNode 11 72 9 [1,8,5,6,7,3,0,4,0,2] [] [] t54691 = true := by
  decide +kernel
def t54690 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t54690_ok : checkTreeNode 11 72 9 [1,0,5,6,7,3,0,4,0,2] [8] [] t54690 = true := by
  decide +kernel
def t54689 : CertTree := (.branch false t90691 [(4,t90692),(6,t90693),(8,t90694)])
theorem t54689_ok : checkTreeNode 11 72 9 [1,7,5,6,0,3,0,4,0,2] [] [] t54689 = true := by
  dsimp only [t54689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90691_ok,t90692_ok,t90693_ok,t90694_ok]
  decide +kernel
def t54688 : CertTree := (.conflictDup 0 3 7 9)
theorem t54688_ok : checkTreeNode 11 72 9 [1,6,5,0,0,3,0,4,8,2] [] [] t54688 = true := by
  decide +kernel
def t54687 : CertTree := (.conflictDup 0 3 6 8)
theorem t54687_ok : checkTreeNode 11 72 9 [1,6,5,0,0,3,8,4,0,2] [] [] t54687 = true := by
  decide +kernel
def t54686 : CertTree := (.conflictDup 1 3 4 6)
theorem t54686_ok : checkTreeNode 11 72 9 [1,6,5,0,8,3,0,4,0,2] [] [] t54686 = true := by
  decide +kernel
def t54685 : CertTree := (.branch false t90687 [(4,t90688),(6,t90689),(8,t90690)])
theorem t54685_ok : checkTreeNode 11 72 9 [1,6,5,8,0,3,0,4,0,2] [] [] t54685 = true := by
  dsimp only [t54685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90687_ok,t90688_ok,t90689_ok,t90690_ok]
  decide +kernel
def t54684 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t54684_ok : checkTreeNode 11 72 9 [1,6,5,0,0,3,0,4,0,2] [8] [] t54684 = true := by
  decide +kernel
def t28185 : CertTree := (.branch false t54734 [(1,t54735),(2,t54736),(4,t54737),(6,t54738)])
theorem t28185_ok : checkTreeNode 11 72 8 [1,0,0,6,0,3,0,4,5,2] [] [] t28185 = true := by
  dsimp only [t28185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54734_ok,t54735_ok,t54736_ok,t54737_ok,t54738_ok]
  decide +kernel
def t28184 : CertTree := (.branch false t54729 [(1,t54730),(3,t54731),(4,t54732),(6,t54733)])
theorem t28184_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,0,4,5,2] [] [] t28184 = true := by
  dsimp only [t28184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54729_ok,t54730_ok,t54731_ok,t54732_ok,t54733_ok]
  decide +kernel
def t28183 : CertTree := (.conflictDup 6 8 8 10)
theorem t28183_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,5,4,7,2] [] [] t28183 = true := by
  decide +kernel
def t28182 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t28182_ok : checkTreeNode 11 72 8 [1,0,6,0,7,3,5,4,0,2] [] [] t28182 = true := by
  decide +kernel
def t28181 : CertTree := (.advance 5 7 t54728)
theorem t28181_ok : checkTreeNode 11 72 8 [1,0,6,7,0,3,5,4,0,2] [] [] t28181 = true := by
  dsimp only [t28181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54728_ok]
  decide +kernel
def t28180 : CertTree := (.conflictDup 0 2 5 7)
theorem t28180_ok : checkTreeNode 11 72 8 [1,7,6,0,0,3,5,4,0,2] [] [] t28180 = true := by
  decide +kernel
def t28179 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28179_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,5,4,0,2] [7] [] t28179 = true := by
  decide +kernel
def t28178 : CertTree := (.advance 5 7 t54727)
theorem t28178_ok : checkTreeNode 11 72 8 [1,6,0,0,0,3,5,4,0,2] [] [] t28178 = true := by
  dsimp only [t28178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54727_ok]
  decide +kernel
def t28177 : CertTree := (.conflictDup 3 5 7 9)
theorem t28177_ok : checkTreeNode 11 72 8 [1,0,0,6,5,3,0,4,7,2] [] [] t28177 = true := by
  decide +kernel
def t28176 : CertTree := (.conflictDup 3 5 6 8)
theorem t28176_ok : checkTreeNode 11 72 8 [1,0,0,6,5,3,7,4,0,2] [] [] t28176 = true := by
  decide +kernel
def t28175 : CertTree := (.advance 4 6 t54726)
theorem t28175_ok : checkTreeNode 11 72 8 [1,0,7,6,5,3,0,4,0,2] [] [] t28175 = true := by
  dsimp only [t28175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54726_ok]
  decide +kernel
def t28174 : CertTree := (.conflictDup 0 2 4 6)
theorem t28174_ok : checkTreeNode 11 72 8 [1,7,0,6,5,3,0,4,0,2] [] [] t28174 = true := by
  decide +kernel
def t28173 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28173_ok : checkTreeNode 11 72 8 [1,0,0,6,5,3,0,4,0,2] [7] [] t28173 = true := by
  decide +kernel
def t28172 : CertTree := (.advance 4 6 t54725)
theorem t28172_ok : checkTreeNode 11 72 8 [1,0,6,0,5,3,0,4,7,2] [] [] t28172 = true := by
  dsimp only [t28172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54725_ok]
  decide +kernel
def t28171 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t28171_ok : checkTreeNode 11 72 8 [1,0,6,0,5,3,7,4,0,2] [] [] t28171 = true := by
  decide +kernel
def t28170 : CertTree := (.advance 4 6 t54724)
theorem t28170_ok : checkTreeNode 11 72 8 [1,0,6,7,5,3,0,4,0,2] [] [] t28170 = true := by
  dsimp only [t28170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54724_ok]
  decide +kernel
def t28169 : CertTree := (.conflictDup 0 2 4 6)
theorem t28169_ok : checkTreeNode 11 72 8 [1,7,6,0,5,3,0,4,0,2] [] [] t28169 = true := by
  decide +kernel
def t28168 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t28168_ok : checkTreeNode 11 72 8 [1,0,6,0,5,3,0,4,0,2] [7] [] t28168 = true := by
  decide +kernel
def t28167 : CertTree := (.advance 4 6 t54723)
theorem t28167_ok : checkTreeNode 11 72 8 [1,6,0,0,5,3,0,4,0,2] [] [] t28167 = true := by
  dsimp only [t28167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54723_ok]
  decide +kernel
def t28166 : CertTree := (.conflictDup 5 7 7 9)
theorem t28166_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,7,4,6,2] [] [] t28166 = true := by
  decide +kernel
def t28165 : CertTree := (.conflictDup 3 5 7 10)
theorem t28165_ok : checkTreeNode 11 72 8 [1,0,0,5,7,3,0,4,6,2] [] [] t28165 = true := by
  decide +kernel
def t28164 : CertTree := (.conflictDup 2 4 7 10)
theorem t28164_ok : checkTreeNode 11 72 8 [1,0,7,5,0,3,0,4,6,2] [] [] t28164 = true := by
  decide +kernel
def t28163 : CertTree := (.conflictDup 0 2 8 10)
theorem t28163_ok : checkTreeNode 11 72 8 [1,7,0,5,0,3,0,4,6,2] [] [] t28163 = true := by
  decide +kernel
def t28162 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t28162_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,4,6,2] [7] [] t28162 = true := by
  decide +kernel
def t28161 : CertTree := (.conflictDup 5 7 8 10)
theorem t28161_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,6,4,7,2] [] [] t28161 = true := by
  decide +kernel
def t28160 : CertTree := (.conflictDup 4 6 6 8)
theorem t28160_ok : checkTreeNode 11 72 8 [1,0,0,5,7,3,6,4,0,2] [] [] t28160 = true := by
  decide +kernel
def t28159 : CertTree := (.branch false t54719 [(1,t54720),(4,t54721),(8,t54722)])
theorem t28159_ok : checkTreeNode 11 72 8 [1,0,7,5,0,3,6,4,0,2] [] [] t28159 = true := by
  dsimp only [t28159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54719_ok,t54720_ok,t54721_ok,t54722_ok]
  decide +kernel
def t28158 : CertTree := (.advance 0 2 t54718)
theorem t28158_ok : checkTreeNode 11 72 8 [1,7,0,5,0,3,6,4,0,2] [] [] t28158 = true := by
  dsimp only [t28158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54718_ok]
  decide +kernel
def t28157 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t28157_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,6,4,0,2] [7] [] t28157 = true := by
  decide +kernel
def t28156 : CertTree := (.conflictDup 4 6 8 10)
theorem t28156_ok : checkTreeNode 11 72 8 [1,0,0,5,6,3,0,4,7,2] [] [] t28156 = true := by
  decide +kernel
def t28155 : CertTree := (.conflictDup 3 5 6 8)
theorem t28155_ok : checkTreeNode 11 72 8 [1,0,0,5,6,3,7,4,0,2] [] [] t28155 = true := by
  decide +kernel
def t28154 : CertTree := (.branch false t54714 [(1,t54715),(6,t54716),(8,t54717)])
theorem t28154_ok : checkTreeNode 11 72 8 [1,0,7,5,6,3,0,4,0,2] [] [] t28154 = true := by
  dsimp only [t28154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54714_ok,t54715_ok,t54716_ok,t54717_ok]
  decide +kernel
def t28153 : CertTree := (.advance 0 2 t54713)
theorem t28153_ok : checkTreeNode 11 72 8 [1,7,0,5,6,3,0,4,0,2] [] [] t28153 = true := by
  dsimp only [t28153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54713_ok]
  decide +kernel
def t28152 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28152_ok : checkTreeNode 11 72 8 [1,0,0,5,6,3,0,4,0,2] [7] [] t28152 = true := by
  decide +kernel
def t28151 : CertTree := (.conflictDup 2 4 7 9)
theorem t28151_ok : checkTreeNode 11 72 8 [1,0,6,5,0,3,0,4,7,2] [] [] t28151 = true := by
  decide +kernel
def t28150 : CertTree := (.conflictDup 2 4 6 8)
theorem t28150_ok : checkTreeNode 11 72 8 [1,0,6,5,0,3,7,4,0,2] [] [] t28150 = true := by
  decide +kernel
def t28149 : CertTree := (.branch false t54709 [(1,t54710),(6,t54711),(8,t54712)])
theorem t28149_ok : checkTreeNode 11 72 8 [1,0,6,5,7,3,0,4,0,2] [] [] t28149 = true := by
  dsimp only [t28149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54709_ok,t54710_ok,t54711_ok,t54712_ok]
  decide +kernel
def t28148 : CertTree := (.advance 0 2 t54708)
theorem t28148_ok : checkTreeNode 11 72 8 [1,7,6,5,0,3,0,4,0,2] [] [] t28148 = true := by
  dsimp only [t28148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54708_ok]
  decide +kernel
def t28147 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28147_ok : checkTreeNode 11 72 8 [1,0,6,5,0,3,0,4,0,2] [7] [] t28147 = true := by
  decide +kernel
def t28146 : CertTree := (.branch false t54703 [(2,t54704),(4,t54705),(6,t54706),(8,t54707)])
theorem t28146_ok : checkTreeNode 11 72 8 [1,6,0,5,0,3,0,4,0,2] [] [] t28146 = true := by
  dsimp only [t28146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54703_ok,t54704_ok,t54705_ok,t54706_ok,t54707_ok]
  decide +kernel
def t28145 : CertTree := (.conflictDup 5 7 7 9)
theorem t28145_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,7,4,6,2] [] [] t28145 = true := by
  decide +kernel
def t28144 : CertTree := (.conflictDup 4 6 7 9)
theorem t28144_ok : checkTreeNode 11 72 8 [1,0,5,0,7,3,0,4,6,2] [] [] t28144 = true := by
  decide +kernel
def t28143 : CertTree := (.conflictDup 2 4 7 10)
theorem t28143_ok : checkTreeNode 11 72 8 [1,0,5,7,0,3,0,4,6,2] [] [] t28143 = true := by
  decide +kernel
def t28142 : CertTree := (.conflictDup 0 2 8 10)
theorem t28142_ok : checkTreeNode 11 72 8 [1,7,5,0,0,3,0,4,6,2] [] [] t28142 = true := by
  decide +kernel
def t28141 : CertTree := (.dual 10 [(1,p 0x2a49cc3cd1883122082),(1,p 0x1e39cc34910830e1882)] [])
theorem t28141_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,4,6,2] [7] [] t28141 = true := by
  decide +kernel
def t28140 : CertTree := (.conflictDup 5 7 8 10)
theorem t28140_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,6,4,7,2] [] [] t28140 = true := by
  decide +kernel
def t28139 : CertTree := (.conflictDup 4 6 6 8)
theorem t28139_ok : checkTreeNode 11 72 8 [1,0,5,0,7,3,6,4,0,2] [] [] t28139 = true := by
  decide +kernel
def t28138 : CertTree := (.branch false t54699 [(1,t54700),(4,t54701),(8,t54702)])
theorem t28138_ok : checkTreeNode 11 72 8 [1,0,5,7,0,3,6,4,0,2] [] [] t28138 = true := by
  dsimp only [t28138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54699_ok,t54700_ok,t54701_ok,t54702_ok]
  decide +kernel
def t28137 : CertTree := (.conflictDup 0 3 5 8)
theorem t28137_ok : checkTreeNode 11 72 8 [1,7,5,0,0,3,6,4,0,2] [] [] t28137 = true := by
  decide +kernel
def t28136 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28136_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,6,4,0,2] [7] [] t28136 = true := by
  decide +kernel
def t28135 : CertTree := (.conflictDup 4 6 8 10)
theorem t28135_ok : checkTreeNode 11 72 8 [1,0,5,0,6,3,0,4,7,2] [] [] t28135 = true := by
  decide +kernel
def t28134 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t28134_ok : checkTreeNode 11 72 8 [1,0,5,0,6,3,7,4,0,2] [] [] t28134 = true := by
  decide +kernel
def t28133 : CertTree := (.branch false t54695 [(1,t54696),(6,t54697),(8,t54698)])
theorem t28133_ok : checkTreeNode 11 72 8 [1,0,5,7,6,3,0,4,0,2] [] [] t28133 = true := by
  dsimp only [t28133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54695_ok,t54696_ok,t54697_ok,t54698_ok]
  decide +kernel
def t28132 : CertTree := (.advance 0 2 t54694)
theorem t28132_ok : checkTreeNode 11 72 8 [1,7,5,0,6,3,0,4,0,2] [] [] t28132 = true := by
  dsimp only [t28132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54694_ok]
  decide +kernel
def t28131 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t28131_ok : checkTreeNode 11 72 8 [1,0,5,0,6,3,0,4,0,2] [7] [] t28131 = true := by
  decide +kernel
def t28130 : CertTree := (.conflictDup 2 4 7 9)
theorem t28130_ok : checkTreeNode 11 72 8 [1,0,5,6,0,3,0,4,7,2] [] [] t28130 = true := by
  decide +kernel
def t28129 : CertTree := (.conflictDup 2 4 6 8)
theorem t28129_ok : checkTreeNode 11 72 8 [1,0,5,6,0,3,7,4,0,2] [] [] t28129 = true := by
  decide +kernel
def t28128 : CertTree := (.branch false t54690 [(1,t54691),(6,t54692),(8,t54693)])
theorem t28128_ok : checkTreeNode 11 72 8 [1,0,5,6,7,3,0,4,0,2] [] [] t28128 = true := by
  dsimp only [t28128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54690_ok,t54691_ok,t54692_ok,t54693_ok]
  decide +kernel
def t28127 : CertTree := (.advance 0 2 t54689)
theorem t28127_ok : checkTreeNode 11 72 8 [1,7,5,6,0,3,0,4,0,2] [] [] t28127 = true := by
  dsimp only [t28127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54689_ok]
  decide +kernel
def t28126 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28126_ok : checkTreeNode 11 72 8 [1,0,5,6,0,3,0,4,0,2] [7] [] t28126 = true := by
  decide +kernel
def t28125 : CertTree := (.branch false t54684 [(3,t54685),(4,t54686),(6,t54687),(8,t54688)])
theorem t28125_ok : checkTreeNode 11 72 8 [1,6,5,0,0,3,0,4,0,2] [] [] t28125 = true := by
  dsimp only [t28125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54684_ok,t54685_ok,t54686_ok,t54687_ok,t54688_ok]
  decide +kernel
def t11726 : CertTree := (.conflictDup 5 7 7 9)
theorem t11726_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,6,4,5,2] [] [] t11726 = true := by
  decide +kernel
def t11725 : CertTree := (.conflictDup 4 6 7 9)
theorem t11725_ok : checkTreeNode 11 72 7 [1,0,0,0,6,3,0,4,5,2] [] [] t11725 = true := by
  decide +kernel
def t11724 : CertTree := (.advance 8 10 t28185)
theorem t11724_ok : checkTreeNode 11 72 7 [1,0,0,6,0,3,0,4,5,2] [] [] t11724 = true := by
  dsimp only [t11724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28185_ok]
  decide +kernel
def t11723 : CertTree := (.advance 8 10 t28184)
theorem t11723_ok : checkTreeNode 11 72 7 [1,0,6,0,0,3,0,4,5,2] [] [] t11723 = true := by
  dsimp only [t11723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28184_ok]
  decide +kernel
def t11722 : CertTree := (.conflictDup 0 2 8 10)
theorem t11722_ok : checkTreeNode 11 72 7 [1,6,0,0,0,3,0,4,5,2] [] [] t11722 = true := by
  decide +kernel
def t11721 : CertTree := (.dual 10000 [(641,p 0x54a39879e6922082),(256,p 0x3c739869a48e1882),(641,p 0x3c739869648e1882),(513,p 0x3c739869238a1082),(770,p 0x739c59238a1082)] [])
theorem t11721_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,0,4,5,2] [6] [] t11721 = true := by
  decide +kernel
def t11720 : CertTree := (.conflictDup 5 7 8 10)
theorem t11720_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,5,4,6,2] [] [] t11720 = true := by
  decide +kernel
def t11719 : CertTree := (.conflictDup 4 6 6 8)
theorem t11719_ok : checkTreeNode 11 72 7 [1,0,0,0,6,3,5,4,0,2] [] [] t11719 = true := by
  decide +kernel
def t11718 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t11718_ok : checkTreeNode 11 72 7 [1,0,0,6,0,3,5,4,0,2] [] [] t11718 = true := by
  decide +kernel
def t11717 : CertTree := (.branch false t28179 [(1,t28180),(3,t28181),(4,t28182),(8,t28183)])
theorem t11717_ok : checkTreeNode 11 72 7 [1,0,6,0,0,3,5,4,0,2] [] [] t11717 = true := by
  dsimp only [t11717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28179_ok,t28180_ok,t28181_ok,t28182_ok,t28183_ok]
  decide +kernel
def t11716 : CertTree := (.advance 0 2 t28178)
theorem t11716_ok : checkTreeNode 11 72 7 [1,6,0,0,0,3,5,4,0,2] [] [] t11716 = true := by
  dsimp only [t11716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28178_ok]
  decide +kernel
def t11715 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e6962882),(2,p 0xa94940a49c79a5922082),(2,p 0x54a4a069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t11715_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,5,4,0,2] [6] [] t11715 = true := by
  decide +kernel
def t11714 : CertTree := (.conflictDup 4 6 8 10)
theorem t11714_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,0,4,6,2] [] [] t11714 = true := by
  decide +kernel
def t11713 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11713_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,6,4,0,2] [] [] t11713 = true := by
  decide +kernel
def t11712 : CertTree := (.branch false t28173 [(1,t28174),(2,t28175),(6,t28176),(8,t28177)])
theorem t11712_ok : checkTreeNode 11 72 7 [1,0,0,6,5,3,0,4,0,2] [] [] t11712 = true := by
  dsimp only [t11712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28173_ok,t28174_ok,t28175_ok,t28176_ok,t28177_ok]
  decide +kernel
def t11711 : CertTree := (.branch false t28168 [(1,t28169),(3,t28170),(6,t28171),(8,t28172)])
theorem t11711_ok : checkTreeNode 11 72 7 [1,0,6,0,5,3,0,4,0,2] [] [] t11711 = true := by
  dsimp only [t11711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28168_ok,t28169_ok,t28170_ok,t28171_ok,t28172_ok]
  decide +kernel
def t11710 : CertTree := (.advance 0 2 t28167)
theorem t11710_ok : checkTreeNode 11 72 7 [1,6,0,0,5,3,0,4,0,2] [] [] t11710 = true := by
  dsimp only [t11710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28167_ok]
  decide +kernel
def t11709 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e51e69a3082),(555,p 0x1529281e39cc1ce51a38e1882),(556,p 0xa94940f1ce61638e1882)] [])
theorem t11709_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,0,4,0,2] [6] [] t11709 = true := by
  decide +kernel
def t11708 : CertTree := (.branch false t28162 [(1,t28163),(2,t28164),(4,t28165),(6,t28166)])
theorem t11708_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,0,4,6,2] [] [] t11708 = true := by
  dsimp only [t11708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28162_ok,t28163_ok,t28164_ok,t28165_ok,t28166_ok]
  decide +kernel
def t11707 : CertTree := (.branch false t28157 [(1,t28158),(2,t28159),(4,t28160),(8,t28161)])
theorem t11707_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,6,4,0,2] [] [] t11707 = true := by
  dsimp only [t11707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28157_ok,t28158_ok,t28159_ok,t28160_ok,t28161_ok]
  decide +kernel
def t11706 : CertTree := (.branch false t28152 [(1,t28153),(2,t28154),(6,t28155),(8,t28156)])
theorem t11706_ok : checkTreeNode 11 72 7 [1,0,0,5,6,3,0,4,0,2] [] [] t11706 = true := by
  dsimp only [t11706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28152_ok,t28153_ok,t28154_ok,t28155_ok,t28156_ok]
  decide +kernel
def t11705 : CertTree := (.branch false t28147 [(1,t28148),(4,t28149),(6,t28150),(8,t28151)])
theorem t11705_ok : checkTreeNode 11 72 7 [1,0,6,5,0,3,0,4,0,2] [] [] t11705 = true := by
  dsimp only [t11705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28147_ok,t28148_ok,t28149_ok,t28150_ok,t28151_ok]
  decide +kernel
def t11704 : CertTree := (.advance 0 2 t28146)
theorem t11704_ok : checkTreeNode 11 72 7 [1,6,0,5,0,3,0,4,0,2] [] [] t11704 = true := by
  dsimp only [t11704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28146_ok]
  decide +kernel
def t11703 : CertTree := (.dual 10001 [(185,p 0x1529282a51cc4472906962882),(741,p 0x1529282a41cc3c62905922082),(741,p 0x1529282239cc34629048e1882),(555,p 0xa4a439ce14a50a1082)] [])
theorem t11703_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,0,4,0,2] [6] [] t11703 = true := by
  decide +kernel
def t11702 : CertTree := (.branch false t28141 [(1,t28142),(3,t28143),(4,t28144),(6,t28145)])
theorem t11702_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,0,4,6,2] [] [] t11702 = true := by
  dsimp only [t11702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28141_ok,t28142_ok,t28143_ok,t28144_ok,t28145_ok]
  decide +kernel
def t11701 : CertTree := (.branch false t28136 [(1,t28137),(3,t28138),(4,t28139),(8,t28140)])
theorem t11701_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,6,4,0,2] [] [] t11701 = true := by
  dsimp only [t11701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28136_ok,t28137_ok,t28138_ok,t28139_ok,t28140_ok]
  decide +kernel
def t11700 : CertTree := (.branch false t28131 [(1,t28132),(3,t28133),(6,t28134),(8,t28135)])
theorem t11700_ok : checkTreeNode 11 72 7 [1,0,5,0,6,3,0,4,0,2] [] [] t11700 = true := by
  dsimp only [t11700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28131_ok,t28132_ok,t28133_ok,t28134_ok,t28135_ok]
  decide +kernel
def t11699 : CertTree := (.branch false t28126 [(1,t28127),(4,t28128),(6,t28129),(8,t28130)])
theorem t11699_ok : checkTreeNode 11 72 7 [1,0,5,6,0,3,0,4,0,2] [] [] t11699 = true := by
  dsimp only [t11699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28126_ok,t28127_ok,t28128_ok,t28129_ok,t28130_ok]
  decide +kernel
def t11698 : CertTree := (.advance 0 2 t28125)
theorem t11698_ok : checkTreeNode 11 72 7 [1,6,5,0,0,3,0,4,0,2] [] [] t11698 = true := by
  dsimp only [t11698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28125_ok]
  decide +kernel
def t11697 : CertTree := (.dual 16 [(2,p 0x1529282a41cc3cd1483122082),(1,p 0x54a4a078e730d14840e1882)] [])
theorem t11697_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,0,4,0,2] [6] [] t11697 = true := by
  decide +kernel
def t3704 : CertTree := (.conflictDup 0 2 8 10)
theorem t3704_ok : checkTreeNode 11 72 6 [1,5,0,0,0,3,0,0,4,2] [] [] t3704 = true := by
  decide +kernel
def t3703 : CertTree := (.dual 10003 [(455,p 0x1554a39879e6922082),(909,p 0x1544739869a48e1882),(454,p 0x153c739869648e1882),(455,p 0x113c739869238a1082),(454,p 0x113c739859238a1082)] [])
theorem t3703_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,0,4,2] [5] [] t3703 = true := by
  decide +kernel
def t3702 : CertTree := (.branch false t11721 [(1,t11722),(2,t11723),(3,t11724),(4,t11725),(6,t11726)])
theorem t3702_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,4,5,2] [] [] t3702 = true := by
  dsimp only [t3702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11721_ok,t11722_ok,t11723_ok,t11724_ok,t11725_ok,t11726_ok]
  decide +kernel
def t3701 : CertTree := (.branch false t11715 [(1,t11716),(2,t11717),(3,t11718),(4,t11719),(8,t11720)])
theorem t3701_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,5,4,0,2] [] [] t3701 = true := by
  dsimp only [t3701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11715_ok,t11716_ok,t11717_ok,t11718_ok,t11719_ok,t11720_ok]
  decide +kernel
def t3700 : CertTree := (.branch false t11709 [(1,t11710),(2,t11711),(3,t11712),(6,t11713),(8,t11714)])
theorem t3700_ok : checkTreeNode 11 72 6 [1,0,0,0,5,3,0,4,0,2] [] [] t3700 = true := by
  dsimp only [t3700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11709_ok,t11710_ok,t11711_ok,t11712_ok,t11713_ok,t11714_ok]
  decide +kernel
def t3699 : CertTree := (.branch false t11703 [(1,t11704),(2,t11705),(4,t11706),(6,t11707),(8,t11708)])
theorem t3699_ok : checkTreeNode 11 72 6 [1,0,0,5,0,3,0,4,0,2] [] [] t3699 = true := by
  dsimp only [t3699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11703_ok,t11704_ok,t11705_ok,t11706_ok,t11707_ok,t11708_ok]
  decide +kernel
def t3698 : CertTree := (.branch false t11697 [(1,t11698),(3,t11699),(4,t11700),(6,t11701),(8,t11702)])
theorem t3698_ok : checkTreeNode 11 72 6 [1,0,5,0,0,3,0,4,0,2] [] [] t3698 = true := by
  dsimp only [t3698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11697_ok,t11698_ok,t11699_ok,t11700_ok,t11701_ok,t11702_ok]
  decide +kernel
end Pure11L72
