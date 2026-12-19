import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230331 : CertTree := (.conflictDup 0 3 7 10)
theorem t230331_ok : checkTreeNode 11 72 19 [1,2,18,8,5,9,6,10,7,4] [12] [] t230331 = true := by
  decide +kernel
def t230330 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230330_ok : checkTreeNode 11 72 19 [1,2,0,8,5,9,6,10,7,4] [18,12] [] t230330 = true := by
  decide +kernel
def t229842 : CertTree := (.branch false t230330 [(2,t230331)])
theorem t229842_ok : checkTreeNode 11 72 18 [1,2,0,8,5,9,6,10,7,4] [12] [] t229842 = true := by
  dsimp only [t229842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230330_ok,t230331_ok]
  decide +kernel
def t229841 : CertTree := (.conflictDup 2 4 6 9)
theorem t229841_ok : checkTreeNode 11 72 18 [1,2,8,17,5,9,6,7,12,4] [] [] t229841 = true := by
  decide +kernel
def t229840 : CertTree := (.dual 1 [] [])
theorem t229840_ok : checkTreeNode 11 72 18 [1,2,8,0,5,9,6,7,12,4] [17] [] t229840 = true := by
  decide +kernel
def t228481 : CertTree := (.advance 7 9 t229842)
theorem t228481_ok : checkTreeNode 11 72 17 [1,2,0,8,5,9,6,10,7,4] [12] [] t228481 = true := by
  dsimp only [t228481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229842_ok]
  decide +kernel
def t228480 : CertTree := (.branch false t229840 [(3,t229841)])
theorem t228480_ok : checkTreeNode 11 72 17 [1,2,8,0,5,9,6,7,12,4] [] [] t228480 = true := by
  dsimp only [t228480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229840_ok,t229841_ok]
  decide +kernel
def t225863 : CertTree := (.advance 6 8 t228481)
theorem t225863_ok : checkTreeNode 11 72 16 [1,2,0,8,5,9,6,10,7,4] [12] [] t225863 = true := by
  dsimp only [t225863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228481_ok]
  decide +kernel
def t225862 : CertTree := (.advance 8 10 t228480)
theorem t225862_ok : checkTreeNode 11 72 16 [1,2,8,0,5,9,6,7,12,4] [] [] t225862 = true := by
  dsimp only [t225862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228480_ok]
  decide +kernel
def t225861 : CertTree := (.conflictDup 2 5 7 10)
theorem t225861_ok : checkTreeNode 11 72 16 [1,2,7,15,5,8,6,11,12,4] [] [] t225861 = true := by
  decide +kernel
def t225860 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225860_ok : checkTreeNode 11 72 16 [1,2,7,0,5,8,6,11,12,4] [15] [] t225860 = true := by
  decide +kernel
def t220429 : CertTree := (.conflictDup 3 5 7 9)
theorem t220429_ok : checkTreeNode 11 72 15 [1,2,8,14,5,7,9,6,13,4] [] [] t220429 = true := by
  decide +kernel
def t220428 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220428_ok : checkTreeNode 11 72 15 [1,2,8,0,5,7,9,6,13,4] [14] [] t220428 = true := by
  decide +kernel
def t220427 : CertTree := (.conflictDup 2 4 7 10)
theorem t220427_ok : checkTreeNode 11 72 15 [1,2,7,14,5,8,12,6,11,4] [] [] t220427 = true := by
  decide +kernel
def t220426 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t220426_ok : checkTreeNode 11 72 15 [1,2,7,0,5,8,12,6,11,4] [14] [] t220426 = true := by
  decide +kernel
def t220425 : CertTree := (.conflictDup 0 5 6 9)
theorem t220425_ok : checkTreeNode 11 72 15 [1,2,7,14,5,8,11,6,12,4] [] [] t220425 = true := by
  decide +kernel
def t220424 : CertTree := (.dual 10 [(1,p 0x68c41852082902)] [])
theorem t220424_ok : checkTreeNode 11 72 15 [1,2,7,0,5,8,11,6,12,4] [14] [] t220424 = true := by
  decide +kernel
def t220423 : CertTree := (.advance 5 7 t225863)
theorem t220423_ok : checkTreeNode 11 72 15 [1,2,0,8,5,9,6,10,7,4] [12] [] t220423 = true := by
  dsimp only [t220423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225863_ok]
  decide +kernel
def t220422 : CertTree := (.advance 5 7 t225862)
theorem t220422_ok : checkTreeNode 11 72 15 [1,2,8,0,5,9,6,7,12,4] [] [] t220422 = true := by
  dsimp only [t220422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225862_ok]
  decide +kernel
def t220421 : CertTree := (.conflictDup 2 4 7 9)
theorem t220421_ok : checkTreeNode 11 72 15 [1,2,7,14,5,11,6,13,8,4] [] [] t220421 = true := by
  decide +kernel
def t220420 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t220420_ok : checkTreeNode 11 72 15 [1,2,7,0,5,11,6,13,8,4] [14] [] t220420 = true := by
  decide +kernel
def t220419 : CertTree := (.branch false t225860 [(3,t225861)])
theorem t220419_ok : checkTreeNode 11 72 15 [1,2,7,0,5,8,6,11,12,4] [] [] t220419 = true := by
  dsimp only [t220419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225860_ok,t225861_ok]
  decide +kernel
def t207920 : CertTree := (.branch false t220428 [(3,t220429)])
theorem t207920_ok : checkTreeNode 11 72 14 [1,2,8,0,5,7,9,6,13,4] [] [] t207920 = true := by
  dsimp only [t207920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220428_ok,t220429_ok]
  decide +kernel
def t207919 : CertTree := (.conflictDup 2 4 4 7)
theorem t207919_ok : checkTreeNode 11 72 14 [1,2,8,13,5,7,9,6,0,4] [] [] t207919 = true := by
  decide +kernel
def t207918 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207918_ok : checkTreeNode 11 72 14 [1,2,8,0,5,7,9,6,0,4] [13] [] t207918 = true := by
  decide +kernel
def t207917 : CertTree := (.branch false t220426 [(3,t220427)])
theorem t207917_ok : checkTreeNode 11 72 14 [1,2,7,0,5,8,12,6,11,4] [] [] t207917 = true := by
  dsimp only [t207917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220426_ok,t220427_ok]
  decide +kernel
def t207916 : CertTree := (.branch false t220424 [(3,t220425)])
theorem t207916_ok : checkTreeNode 11 72 14 [1,2,7,0,5,8,11,6,12,4] [] [] t207916 = true := by
  dsimp only [t207916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220424_ok,t220425_ok]
  decide +kernel
def t207915 : CertTree := (.advance 4 6 t220423)
theorem t207915_ok : checkTreeNode 11 72 14 [1,2,0,8,5,9,6,10,7,4] [12] [] t207915 = true := by
  dsimp only [t207915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220423_ok]
  decide +kernel
def t207914 : CertTree := (.advance 4 6 t220422)
theorem t207914_ok : checkTreeNode 11 72 14 [1,2,8,0,5,9,6,7,12,4] [] [] t207914 = true := by
  dsimp only [t207914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220422_ok]
  decide +kernel
def t207913 : CertTree := (.conflictDup 5 7 7 9)
theorem t207913_ok : checkTreeNode 11 72 14 [1,2,7,0,5,13,6,11,8,4] [] [] t207913 = true := by
  decide +kernel
def t207912 : CertTree := (.conflictDup 0 4 7 10)
theorem t207912_ok : checkTreeNode 11 72 14 [1,2,7,13,5,0,6,11,8,4] [] [] t207912 = true := by
  decide +kernel
def t207911 : CertTree := (.dual 1 [] [])
theorem t207911_ok : checkTreeNode 11 72 14 [1,2,7,0,5,0,6,11,8,4] [13] [] t207911 = true := by
  decide +kernel
def t207910 : CertTree := (.branch false t220420 [(3,t220421)])
theorem t207910_ok : checkTreeNode 11 72 14 [1,2,7,0,5,11,6,13,8,4] [] [] t207910 = true := by
  dsimp only [t207910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220420_ok,t220421_ok]
  decide +kernel
def t207909 : CertTree := (.conflictDup 1 4 4 7)
theorem t207909_ok : checkTreeNode 11 72 14 [1,2,7,13,5,11,6,0,8,4] [] [] t207909 = true := by
  decide +kernel
def t207908 : CertTree := (.dual 1 [] [])
theorem t207908_ok : checkTreeNode 11 72 14 [1,2,7,0,5,11,6,0,8,4] [13] [] t207908 = true := by
  decide +kernel
def t207907 : CertTree := (.conflictDup 1 5 7 10)
theorem t207907_ok : checkTreeNode 11 72 14 [1,2,7,11,5,0,6,13,8,4] [] [] t207907 = true := by
  decide +kernel
def t207906 : CertTree := (.conflictDup 2 4 4 6)
theorem t207906_ok : checkTreeNode 11 72 14 [1,2,7,11,5,13,6,0,8,4] [] [] t207906 = true := by
  decide +kernel
def t207905 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207905_ok : checkTreeNode 11 72 14 [1,2,7,11,5,0,6,0,8,4] [13] [] t207905 = true := by
  decide +kernel
def t207904 : CertTree := (.advance 5 7 t220419)
theorem t207904_ok : checkTreeNode 11 72 14 [1,2,7,0,5,8,6,11,12,4] [] [] t207904 = true := by
  dsimp only [t207904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220419_ok]
  decide +kernel
def t184118 : CertTree := (.conflictDup 5 7 8 10)
theorem t184118_ok : checkTreeNode 11 72 13 [1,2,8,0,5,9,7,6,12,4] [] [] t184118 = true := by
  decide +kernel
def t184117 : CertTree := (.conflictDup 1 4 5 8)
theorem t184117_ok : checkTreeNode 11 72 13 [1,2,8,12,5,9,7,6,0,4] [] [] t184117 = true := by
  decide +kernel
def t184116 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184116_ok : checkTreeNode 11 72 13 [1,2,8,0,5,9,7,6,0,4] [12] [] t184116 = true := by
  decide +kernel
def t184115 : CertTree := (.branch false t207918 [(3,t207919),(8,t207920)])
theorem t184115_ok : checkTreeNode 11 72 13 [1,2,8,0,5,7,9,6,0,4] [] [] t184115 = true := by
  dsimp only [t184115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207918_ok,t207919_ok,t207920_ok]
  decide +kernel
def t184114 : CertTree := (.conflictDup 4 6 7 9)
theorem t184114_ok : checkTreeNode 11 72 13 [1,2,7,0,5,12,8,6,11,4] [] [] t184114 = true := by
  decide +kernel
def t184113 : CertTree := (.conflictDup 1 4 7 10)
theorem t184113_ok : checkTreeNode 11 72 13 [1,2,7,12,5,0,8,6,11,4] [] [] t184113 = true := by
  decide +kernel
def t184112 : CertTree := (.dual 7 [(1,p 0x44731458a41852082102)] [])
theorem t184112_ok : checkTreeNode 11 72 13 [1,2,7,0,5,0,8,6,11,4] [12] [] t184112 = true := by
  decide +kernel
def t184111 : CertTree := (.conflictDup 4 6 8 10)
theorem t184111_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,8,6,12,4] [] [] t184111 = true := by
  decide +kernel
def t184110 : CertTree := (.conflictDup 2 4 5 7)
theorem t184110_ok : checkTreeNode 11 72 13 [1,2,7,12,5,11,8,6,0,4] [] [] t184110 = true := by
  decide +kernel
def t184109 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184109_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,8,6,0,4] [12] [] t184109 = true := by
  decide +kernel
def t184108 : CertTree := (.conflictDup 3 5 8 10)
theorem t184108_ok : checkTreeNode 11 72 13 [1,2,7,11,5,0,8,6,12,4] [] [] t184108 = true := by
  decide +kernel
def t184107 : CertTree := (.conflictDup 0 5 5 8)
theorem t184107_ok : checkTreeNode 11 72 13 [1,2,7,11,5,12,8,6,0,4] [] [] t184107 = true := by
  decide +kernel
def t184106 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t184106_ok : checkTreeNode 11 72 13 [1,2,7,11,5,0,8,6,0,4] [12] [] t184106 = true := by
  decide +kernel
def t184105 : CertTree := (.advance 4 6 t207917)
theorem t184105_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,12,6,11,4] [] [] t184105 = true := by
  dsimp only [t184105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207917_ok]
  decide +kernel
def t184104 : CertTree := (.conflictDup 1 4 7 10)
theorem t184104_ok : checkTreeNode 11 72 13 [1,2,7,12,5,8,0,6,11,4] [] [] t184104 = true := by
  decide +kernel
def t184103 : CertTree := (.dual 10000 [(667,p 0xa90730839468a41852082902),(666,p 0x4c739839ca2c520c2904),(1334,p 0x39ce)] [])
theorem t184103_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,0,6,11,4] [12] [] t184103 = true := by
  decide +kernel
def t184102 : CertTree := (.advance 4 6 t207916)
theorem t184102_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,11,6,12,4] [] [] t184102 = true := by
  dsimp only [t184102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207916_ok]
  decide +kernel
def t184101 : CertTree := (.conflictDup 3 5 6 8)
theorem t184101_ok : checkTreeNode 11 72 13 [1,2,7,12,5,8,11,6,0,4] [] [] t184101 = true := by
  decide +kernel
def t184100 : CertTree := (.dual 4999 [(357,p 0x2a5250292712930949478e41862083102),(2143,p 0x4a52)] [])
theorem t184100_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,11,6,0,4] [12] [] t184100 = true := by
  decide +kernel
def t184099 : CertTree := (.conflictDup 3 5 8 10)
theorem t184099_ok : checkTreeNode 11 72 13 [1,2,7,11,5,8,0,6,12,4] [] [] t184099 = true := by
  decide +kernel
def t184098 : CertTree := (.conflictDup 2 4 6 8)
theorem t184098_ok : checkTreeNode 11 72 13 [1,2,7,11,5,8,12,6,0,4] [] [] t184098 = true := by
  decide +kernel
def t184097 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184097_ok : checkTreeNode 11 72 13 [1,2,7,11,5,8,0,6,0,4] [12] [] t184097 = true := by
  decide +kernel
def t184096 : CertTree := (.conflictDup 1 5 6 10)
theorem t184096_ok : checkTreeNode 11 72 13 [1,2,12,8,5,9,6,10,7,4] [] [] t184096 = true := by
  decide +kernel
def t184095 : CertTree := (.advance 3 5 t207915)
theorem t184095_ok : checkTreeNode 11 72 13 [1,2,0,8,5,9,6,10,7,4] [12] [] t184095 = true := by
  dsimp only [t184095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207915_ok]
  decide +kernel
def t184094 : CertTree := (.advance 6 8 t207914)
theorem t184094_ok : checkTreeNode 11 72 13 [1,2,8,0,5,9,6,7,12,4] [] [] t184094 = true := by
  dsimp only [t184094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207914_ok]
  decide +kernel
def t184093 : CertTree := (.conflictDup 1 4 5 8)
theorem t184093_ok : checkTreeNode 11 72 13 [1,2,8,12,5,9,6,7,0,4] [] [] t184093 = true := by
  decide +kernel
def t184092 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184092_ok : checkTreeNode 11 72 13 [1,2,8,0,5,9,6,7,0,4] [12] [] t184092 = true := by
  decide +kernel
def t184091 : CertTree := (.branch false t207911 [(3,t207912),(5,t207913)])
theorem t184091_ok : checkTreeNode 11 72 13 [1,2,7,0,5,0,6,11,8,4] [] [] t184091 = true := by
  dsimp only [t184091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207911_ok,t207912_ok,t207913_ok]
  decide +kernel
def t184090 : CertTree := (.branch false t207908 [(3,t207909),(7,t207910)])
theorem t184090_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,6,0,8,4] [] [] t184090 = true := by
  dsimp only [t184090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207908_ok,t207909_ok,t207910_ok]
  decide +kernel
def t184089 : CertTree := (.branch false t207905 [(5,t207906),(7,t207907)])
theorem t184089_ok : checkTreeNode 11 72 13 [1,2,7,11,5,0,6,0,8,4] [] [] t184089 = true := by
  dsimp only [t184089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207905_ok,t207906_ok,t207907_ok]
  decide +kernel
def t184088 : CertTree := (.conflictDup 4 7 7 10)
theorem t184088_ok : checkTreeNode 11 72 13 [1,2,7,0,5,12,6,8,11,4] [] [] t184088 = true := by
  decide +kernel
def t184087 : CertTree := (.conflictDup 2 4 7 9)
theorem t184087_ok : checkTreeNode 11 72 13 [1,2,7,12,5,0,6,8,11,4] [] [] t184087 = true := by
  decide +kernel
def t184086 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184086_ok : checkTreeNode 11 72 13 [1,2,7,0,5,0,6,8,11,4] [12] [] t184086 = true := by
  decide +kernel
def t184085 : CertTree := (.conflictDup 4 6 8 10)
theorem t184085_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,6,8,12,4] [] [] t184085 = true := by
  decide +kernel
def t184084 : CertTree := (.conflictDup 3 5 5 7)
theorem t184084_ok : checkTreeNode 11 72 13 [1,2,7,12,5,11,6,8,0,4] [] [] t184084 = true := by
  decide +kernel
def t184083 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184083_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,6,8,0,4] [12] [] t184083 = true := by
  decide +kernel
def t184082 : CertTree := (.conflictDup 3 5 8 10)
theorem t184082_ok : checkTreeNode 11 72 13 [1,2,7,11,5,0,6,8,12,4] [] [] t184082 = true := by
  decide +kernel
def t184081 : CertTree := (.conflictDup 0 5 5 8)
theorem t184081_ok : checkTreeNode 11 72 13 [1,2,7,11,5,12,6,8,0,4] [] [] t184081 = true := by
  decide +kernel
def t184080 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t184080_ok : checkTreeNode 11 72 13 [1,2,7,11,5,0,6,8,0,4] [12] [] t184080 = true := by
  decide +kernel
def t184079 : CertTree := (.advance 4 6 t207904)
theorem t184079_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,6,11,12,4] [] [] t184079 = true := by
  dsimp only [t184079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207904_ok]
  decide +kernel
def t184078 : CertTree := (.conflictDup 3 5 6 8)
theorem t184078_ok : checkTreeNode 11 72 13 [1,2,7,12,5,8,6,11,0,4] [] [] t184078 = true := by
  decide +kernel
def t184077 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184077_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,6,11,0,4] [12] [] t184077 = true := by
  decide +kernel
def t152010 : CertTree := (.branch false t184116 [(3,t184117),(8,t184118)])
theorem t152010_ok : checkTreeNode 11 72 12 [1,2,8,0,5,9,7,6,0,4] [] [] t152010 = true := by
  dsimp only [t152010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184116_ok,t184117_ok,t184118_ok]
  decide +kernel
def t152009 : CertTree := (.advance 4 6 t184115)
theorem t152009_ok : checkTreeNode 11 72 12 [1,2,8,0,5,7,9,6,0,4] [] [] t152009 = true := by
  dsimp only [t152009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184115_ok]
  decide +kernel
def t152008 : CertTree := (.branch false t184112 [(3,t184113),(5,t184114)])
theorem t152008_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,8,6,11,4] [] [] t152008 = true := by
  dsimp only [t152008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184112_ok,t184113_ok,t184114_ok]
  decide +kernel
def t152007 : CertTree := (.branch false t184109 [(3,t184110),(8,t184111)])
theorem t152007_ok : checkTreeNode 11 72 12 [1,2,7,0,5,11,8,6,0,4] [] [] t152007 = true := by
  dsimp only [t152007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184109_ok,t184110_ok,t184111_ok]
  decide +kernel
def t152006 : CertTree := (.branch false t184106 [(5,t184107),(8,t184108)])
theorem t152006_ok : checkTreeNode 11 72 12 [1,2,7,11,5,0,8,6,0,4] [] [] t152006 = true := by
  dsimp only [t152006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184106_ok,t184107_ok,t184108_ok]
  decide +kernel
def t152005 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152005_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,8,6,0,4] [11] [] t152005 = true := by
  decide +kernel
def t152004 : CertTree := (.branch false t184103 [(3,t184104),(6,t184105)])
theorem t152004_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,0,6,11,4] [] [] t152004 = true := by
  dsimp only [t152004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184103_ok,t184104_ok,t184105_ok]
  decide +kernel
def t152003 : CertTree := (.branch false t184100 [(3,t184101),(8,t184102)])
theorem t152003_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,11,6,0,4] [] [] t152003 = true := by
  dsimp only [t152003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184100_ok,t184101_ok,t184102_ok]
  decide +kernel
def t152002 : CertTree := (.branch false t184097 [(6,t184098),(8,t184099)])
theorem t152002_ok : checkTreeNode 11 72 12 [1,2,7,11,5,8,0,6,0,4] [] [] t152002 = true := by
  dsimp only [t152002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184097_ok,t184098_ok,t184099_ok]
  decide +kernel
def t152001 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152001_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,0,6,0,4] [11] [] t152001 = true := by
  decide +kernel
def t152000 : CertTree := (.branch false t184095 [(2,t184096)])
theorem t152000_ok : checkTreeNode 11 72 12 [1,2,0,8,5,9,6,10,7,4] [] [] t152000 = true := by
  dsimp only [t152000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184095_ok,t184096_ok]
  decide +kernel
def t151999 : CertTree := (.branch false t184092 [(3,t184093),(8,t184094)])
theorem t151999_ok : checkTreeNode 11 72 12 [1,2,8,0,5,9,6,7,0,4] [] [] t151999 = true := by
  dsimp only [t151999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184092_ok,t184093_ok,t184094_ok]
  decide +kernel
def t151998 : CertTree := (.advance 8 10 t184091)
theorem t151998_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,6,11,8,4] [] [] t151998 = true := by
  dsimp only [t151998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184091_ok]
  decide +kernel
def t151997 : CertTree := (.advance 8 10 t184090)
theorem t151997_ok : checkTreeNode 11 72 12 [1,2,7,0,5,11,6,0,8,4] [] [] t151997 = true := by
  dsimp only [t151997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184090_ok]
  decide +kernel
def t151996 : CertTree := (.advance 8 10 t184089)
theorem t151996_ok : checkTreeNode 11 72 12 [1,2,7,11,5,0,6,0,8,4] [] [] t151996 = true := by
  dsimp only [t151996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184089_ok]
  decide +kernel
def t151995 : CertTree := (.dual 2 [(1,p 0x421018c6122106),(1,p 0x8420318c)] [])
theorem t151995_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,6,0,8,4] [11] [] t151995 = true := by
  decide +kernel
def t151994 : CertTree := (.branch false t184086 [(3,t184087),(5,t184088)])
theorem t151994_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,6,8,11,4] [] [] t151994 = true := by
  dsimp only [t151994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184086_ok,t184087_ok,t184088_ok]
  decide +kernel
def t151993 : CertTree := (.branch false t184083 [(3,t184084),(8,t184085)])
theorem t151993_ok : checkTreeNode 11 72 12 [1,2,7,0,5,11,6,8,0,4] [] [] t151993 = true := by
  dsimp only [t151993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184083_ok,t184084_ok,t184085_ok]
  decide +kernel
def t151992 : CertTree := (.branch false t184080 [(5,t184081),(8,t184082)])
theorem t151992_ok : checkTreeNode 11 72 12 [1,2,7,11,5,0,6,8,0,4] [] [] t151992 = true := by
  dsimp only [t151992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184080_ok,t184081_ok,t184082_ok]
  decide +kernel
def t151991 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t151991_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,6,8,0,4] [11] [] t151991 = true := by
  decide +kernel
def t151990 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t151990_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,6,0,11,4] [] [] t151990 = true := by
  decide +kernel
def t151989 : CertTree := (.branch false t184077 [(3,t184078),(8,t184079)])
theorem t151989_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,6,11,0,4] [] [] t151989 = true := by
  dsimp only [t151989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184077_ok,t184078_ok,t184079_ok]
  decide +kernel
def t151988 : CertTree := (.dual 10000 [(3333,p 0xaa2420e),(3334,p 0x264210)] [])
theorem t151988_ok : checkTreeNode 11 72 12 [1,2,7,11,5,8,6,0,0,4] [] [] t151988 = true := by
  decide +kernel
def t151987 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t151987_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,6,0,0,4] [11] [] t151987 = true := by
  decide +kernel
def t113864 : CertTree := (.advance 0 3 t152010)
theorem t113864_ok : checkTreeNode 11 72 11 [1,2,8,0,5,9,7,6,0,4] [] [] t113864 = true := by
  dsimp only [t113864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152010_ok]
  decide +kernel
def t113863 : CertTree := (.conflictDup 3 6 7 10)
theorem t113863_ok : checkTreeNode 11 72 11 [1,2,0,8,5,7,9,6,10,4] [] [] t113863 = true := by
  decide +kernel
def t113862 : CertTree := (.conflictDup 0 4 4 7)
theorem t113862_ok : checkTreeNode 11 72 11 [1,2,10,8,5,7,9,6,0,4] [] [] t113862 = true := by
  decide +kernel
def t113861 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113861_ok : checkTreeNode 11 72 11 [1,2,0,8,5,7,9,6,0,4] [10] [] t113861 = true := by
  decide +kernel
def t113860 : CertTree := (.advance 0 3 t152009)
theorem t113860_ok : checkTreeNode 11 72 11 [1,2,8,0,5,7,9,6,0,4] [] [] t113860 = true := by
  dsimp only [t113860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152009_ok]
  decide +kernel
def t113859 : CertTree := (.conflictDup 4 6 7 9)
theorem t113859_ok : checkTreeNode 11 72 11 [1,2,0,7,5,10,8,6,9,4] [] [] t113859 = true := by
  decide +kernel
def t113858 : CertTree := (.conflictDup 0 3 8 10)
theorem t113858_ok : checkTreeNode 11 72 11 [1,2,10,7,5,0,8,6,9,4] [] [] t113858 = true := by
  decide +kernel
def t113857 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t113857_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,8,6,9,4] [10] [] t113857 = true := by
  decide +kernel
def t113856 : CertTree := (.conflictDup 3 6 7 10)
theorem t113856_ok : checkTreeNode 11 72 11 [1,2,0,7,5,8,9,6,10,4] [] [] t113856 = true := by
  decide +kernel
def t113855 : CertTree := (.conflictDup 2 4 5 7)
theorem t113855_ok : checkTreeNode 11 72 11 [1,2,10,7,5,8,9,6,0,4] [] [] t113855 = true := by
  decide +kernel
def t113854 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113854_ok : checkTreeNode 11 72 11 [1,2,0,7,5,8,9,6,0,4] [10] [] t113854 = true := by
  decide +kernel
def t113853 : CertTree := (.branch false t152005 [(3,t152006),(5,t152007),(8,t152008)])
theorem t113853_ok : checkTreeNode 11 72 11 [1,2,7,0,5,0,8,6,0,4] [] [] t113853 = true := by
  dsimp only [t113853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152005_ok,t152006_ok,t152007_ok,t152008_ok]
  decide +kernel
def t113852 : CertTree := (.branch false t152001 [(3,t152002),(6,t152003),(8,t152004)])
theorem t113852_ok : checkTreeNode 11 72 11 [1,2,7,0,5,8,0,6,0,4] [] [] t113852 = true := by
  dsimp only [t113852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152001_ok,t152002_ok,t152003_ok,t152004_ok]
  decide +kernel
def t113851 : CertTree := (.conflictDup 3 5 6 8)
theorem t113851_ok : checkTreeNode 11 72 11 [1,2,0,10,5,8,6,9,7,4] [] [] t113851 = true := by
  decide +kernel
def t113850 : CertTree := (.conflictDup 0 3 4 6)
theorem t113850_ok : checkTreeNode 11 72 11 [1,2,10,0,5,8,6,9,7,4] [] [] t113850 = true := by
  decide +kernel
def t113849 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113849_ok : checkTreeNode 11 72 11 [1,2,0,0,5,8,6,9,7,4] [10] [] t113849 = true := by
  decide +kernel
def t113848 : CertTree := (.conflictDup 5 7 7 9)
theorem t113848_ok : checkTreeNode 11 72 11 [1,2,0,8,5,10,6,9,7,4] [] [] t113848 = true := by
  decide +kernel
def t113847 : CertTree := (.conflictDup 1 4 7 10)
theorem t113847_ok : checkTreeNode 11 72 11 [1,2,10,8,5,0,6,9,7,4] [] [] t113847 = true := by
  decide +kernel
def t113846 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t113846_ok : checkTreeNode 11 72 11 [1,2,0,8,5,0,6,9,7,4] [10] [] t113846 = true := by
  decide +kernel
def t113845 : CertTree := (.advance 8 10 t152000)
theorem t113845_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,6,10,7,4] [] [] t113845 = true := by
  dsimp only [t113845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152000_ok]
  decide +kernel
def t113844 : CertTree := (.conflictDup 1 4 4 7)
theorem t113844_ok : checkTreeNode 11 72 11 [1,2,10,8,5,9,6,0,7,4] [] [] t113844 = true := by
  decide +kernel
def t113843 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t113843_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,6,0,7,4] [10] [] t113843 = true := by
  decide +kernel
def t113842 : CertTree := (.conflictDup 4 6 7 9)
theorem t113842_ok : checkTreeNode 11 72 11 [1,2,0,9,5,10,6,7,8,4] [] [] t113842 = true := by
  decide +kernel
def t113841 : CertTree := (.conflictDup 1 3 8 10)
theorem t113841_ok : checkTreeNode 11 72 11 [1,2,10,9,5,0,6,7,8,4] [] [] t113841 = true := by
  decide +kernel
def t113840 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t113840_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,6,7,8,4] [10] [] t113840 = true := by
  decide +kernel
def t113839 : CertTree := (.advance 0 3 t151999)
theorem t113839_ok : checkTreeNode 11 72 11 [1,2,8,0,5,9,6,7,0,4] [] [] t113839 = true := by
  dsimp only [t113839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151999_ok]
  decide +kernel
def t113838 : CertTree := (.conflictDup 4 7 7 10)
theorem t113838_ok : checkTreeNode 11 72 11 [1,2,0,7,5,10,6,8,9,4] [] [] t113838 = true := by
  decide +kernel
def t113837 : CertTree := (.conflictDup 0 3 8 10)
theorem t113837_ok : checkTreeNode 11 72 11 [1,2,10,7,5,0,6,8,9,4] [] [] t113837 = true := by
  decide +kernel
def t113836 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t113836_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,6,8,9,4] [10] [] t113836 = true := by
  decide +kernel
def t113835 : CertTree := (.conflictDup 5 7 8 10)
theorem t113835_ok : checkTreeNode 11 72 11 [1,2,0,7,5,8,6,9,10,4] [] [] t113835 = true := by
  decide +kernel
def t113834 : CertTree := (.conflictDup 1 4 4 7)
theorem t113834_ok : checkTreeNode 11 72 11 [1,2,10,7,5,8,6,9,0,4] [] [] t113834 = true := by
  decide +kernel
def t113833 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113833_ok : checkTreeNode 11 72 11 [1,2,0,7,5,8,6,9,0,4] [10] [] t113833 = true := by
  decide +kernel
def t113832 : CertTree := (.branch false t151995 [(3,t151996),(5,t151997),(7,t151998)])
theorem t113832_ok : checkTreeNode 11 72 11 [1,2,7,0,5,0,6,0,8,4] [] [] t113832 = true := by
  dsimp only [t113832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151995_ok,t151996_ok,t151997_ok,t151998_ok]
  decide +kernel
def t113831 : CertTree := (.branch false t151991 [(3,t151992),(5,t151993),(8,t151994)])
theorem t113831_ok : checkTreeNode 11 72 11 [1,2,7,0,5,0,6,8,0,4] [] [] t113831 = true := by
  dsimp only [t113831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151991_ok,t151992_ok,t151993_ok,t151994_ok]
  decide +kernel
def t113830 : CertTree := (.branch false t151987 [(3,t151988),(7,t151989),(8,t151990)])
theorem t113830_ok : checkTreeNode 11 72 11 [1,2,7,0,5,8,6,0,0,4] [] [] t113830 = true := by
  dsimp only [t113830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151987_ok,t151988_ok,t151989_ok,t151990_ok]
  decide +kernel
def t74930 : CertTree := (.conflictDup 5 7 7 10)
theorem t74930_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,8,6,7,4] [] [] t74930 = true := by
  decide +kernel
def t74929 : CertTree := (.conflictDup 3 5 6 8)
theorem t74929_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,8,6,7,4] [] [] t74929 = true := by
  decide +kernel
def t74928 : CertTree := (.conflictDup 1 3 8 10)
theorem t74928_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,8,6,7,4] [] [] t74928 = true := by
  decide +kernel
def t74927 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74927_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,8,6,7,4] [9] [] t74927 = true := by
  decide +kernel
def t74926 : CertTree := (.conflictDup 4 6 7 9)
theorem t74926_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,7,6,8,4] [] [] t74926 = true := by
  decide +kernel
def t74925 : CertTree := (.conflictDup 3 5 7 9)
theorem t74925_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,7,6,8,4] [] [] t74925 = true := by
  decide +kernel
def t74924 : CertTree := (.conflictDup 0 3 8 10)
theorem t74924_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,7,6,8,4] [] [] t74924 = true := by
  decide +kernel
def t74923 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74923_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,7,6,8,4] [9] [] t74923 = true := by
  decide +kernel
def t74922 : CertTree := (.conflictDup 6 8 8 10)
theorem t74922_ok : checkTreeNode 11 72 10 [1,2,8,0,5,0,7,6,9,4] [] [] t74922 = true := by
  decide +kernel
def t74921 : CertTree := (.advance 1 3 t113864)
theorem t74921_ok : checkTreeNode 11 72 10 [1,2,8,0,5,9,7,6,0,4] [] [] t74921 = true := by
  dsimp only [t74921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113864_ok]
  decide +kernel
def t74920 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t74920_ok : checkTreeNode 11 72 10 [1,2,8,9,5,0,7,6,0,4] [] [] t74920 = true := by
  decide +kernel
def t74919 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t74919_ok : checkTreeNode 11 72 10 [1,2,8,0,5,0,7,6,0,4] [9] [] t74919 = true := by
  decide +kernel
def t74918 : CertTree := (.conflictDup 5 7 7 9)
theorem t74918_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,8,6,9,4] [] [] t74918 = true := by
  decide +kernel
def t74917 : CertTree := (.conflictDup 3 5 6 8)
theorem t74917_ok : checkTreeNode 11 72 10 [1,2,0,9,5,7,8,6,0,4] [] [] t74917 = true := by
  decide +kernel
def t74916 : CertTree := (.conflictDup 0 3 4 6)
theorem t74916_ok : checkTreeNode 11 72 10 [1,2,9,0,5,7,8,6,0,4] [] [] t74916 = true := by
  decide +kernel
def t74915 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t74915_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,8,6,0,4] [9] [] t74915 = true := by
  decide +kernel
def t74914 : CertTree := (.conflictDup 3 5 8 10)
theorem t74914_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,6,9,4] [] [] t74914 = true := by
  decide +kernel
def t74913 : CertTree := (.branch false t113861 [(2,t113862),(8,t113863)])
theorem t74913_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,9,6,0,4] [] [] t74913 = true := by
  dsimp only [t74913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113861_ok,t113862_ok,t113863_ok]
  decide +kernel
def t74912 : CertTree := (.conflictDup 0 3 4 6)
theorem t74912_ok : checkTreeNode 11 72 10 [1,2,9,8,5,7,0,6,0,4] [] [] t74912 = true := by
  decide +kernel
def t74911 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t74911_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,6,0,4] [9] [] t74911 = true := by
  decide +kernel
def t74910 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t74910_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,0,6,9,4] [] [] t74910 = true := by
  decide +kernel
def t74909 : CertTree := (.advance 1 3 t113860)
theorem t74909_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,9,6,0,4] [] [] t74909 = true := by
  dsimp only [t74909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113860_ok]
  decide +kernel
def t74908 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t74908_ok : checkTreeNode 11 72 10 [1,2,8,9,5,7,0,6,0,4] [] [] t74908 = true := by
  decide +kernel
def t74907 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t74907_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,0,6,0,4] [9] [] t74907 = true := by
  decide +kernel
def t74906 : CertTree := (.branch false t113857 [(2,t113858),(5,t113859)])
theorem t74906_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,8,6,9,4] [] [] t74906 = true := by
  dsimp only [t74906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113857_ok,t113858_ok,t113859_ok]
  decide +kernel
def t74905 : CertTree := (.conflictDup 4 6 6 8)
theorem t74905_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,8,6,0,4] [] [] t74905 = true := by
  decide +kernel
def t74904 : CertTree := (.conflictDup 0 3 3 5)
theorem t74904_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,8,6,0,4] [] [] t74904 = true := by
  decide +kernel
def t74903 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t74903_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,8,6,0,4] [9] [] t74903 = true := by
  decide +kernel
def t74902 : CertTree := (.conflictDup 4 6 8 10)
theorem t74902_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,6,9,4] [] [] t74902 = true := by
  decide +kernel
def t74901 : CertTree := (.branch false t113854 [(2,t113855),(8,t113856)])
theorem t74901_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,9,6,0,4] [] [] t74901 = true := by
  dsimp only [t74901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113854_ok,t113855_ok,t113856_ok]
  decide +kernel
def t74900 : CertTree := (.conflictDup 0 3 3 5)
theorem t74900_ok : checkTreeNode 11 72 10 [1,2,9,7,5,8,0,6,0,4] [] [] t74900 = true := by
  decide +kernel
def t74899 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t74899_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,6,0,4] [9] [] t74899 = true := by
  decide +kernel
def t74898 : CertTree := (.advance 0 3 t113853)
theorem t74898_ok : checkTreeNode 11 72 10 [1,2,7,0,5,0,8,6,0,4] [] [] t74898 = true := by
  dsimp only [t74898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113853_ok]
  decide +kernel
def t74897 : CertTree := (.advance 0 3 t113852)
theorem t74897_ok : checkTreeNode 11 72 10 [1,2,7,0,5,8,0,6,0,4] [] [] t74897 = true := by
  dsimp only [t74897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113852_ok]
  decide +kernel
def t74896 : CertTree := (.conflictDup 5 7 7 9)
theorem t74896_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,6,8,7,4] [] [] t74896 = true := by
  decide +kernel
def t74895 : CertTree := (.conflictDup 3 5 6 8)
theorem t74895_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,6,8,7,4] [] [] t74895 = true := by
  decide +kernel
def t74894 : CertTree := (.conflictDup 1 3 8 10)
theorem t74894_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,6,8,7,4] [] [] t74894 = true := by
  decide +kernel
def t74893 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(1667,p 0x2908)] [])
theorem t74893_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,6,8,7,4] [9] [] t74893 = true := by
  decide +kernel
def t74892 : CertTree := (.branch false t113849 [(2,t113850),(3,t113851)])
theorem t74892_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,6,9,7,4] [] [] t74892 = true := by
  dsimp only [t74892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113849_ok,t113850_ok,t113851_ok]
  decide +kernel
def t74891 : CertTree := (.conflictDup 3 5 5 7)
theorem t74891_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,6,0,7,4] [] [] t74891 = true := by
  decide +kernel
def t74890 : CertTree := (.conflictDup 1 3 8 10)
theorem t74890_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,6,0,7,4] [] [] t74890 = true := by
  decide +kernel
def t74889 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t74889_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,6,0,7,4] [9] [] t74889 = true := by
  decide +kernel
def t74888 : CertTree := (.branch false t113846 [(2,t113847),(5,t113848)])
theorem t74888_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,6,9,7,4] [] [] t74888 = true := by
  dsimp only [t74888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113846_ok,t113847_ok,t113848_ok]
  decide +kernel
def t74887 : CertTree := (.branch false t113843 [(2,t113844),(7,t113845)])
theorem t74887_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,6,0,7,4] [] [] t74887 = true := by
  dsimp only [t74887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113843_ok,t113844_ok,t113845_ok]
  decide +kernel
def t74886 : CertTree := (.conflictDup 1 3 8 10)
theorem t74886_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,6,0,7,4] [] [] t74886 = true := by
  decide +kernel
def t74885 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t74885_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,6,0,7,4] [9] [] t74885 = true := by
  decide +kernel
def t74884 : CertTree := (.conflictDup 5 7 7 9)
theorem t74884_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,6,7,8,4] [] [] t74884 = true := by
  decide +kernel
def t74883 : CertTree := (.branch false t113840 [(2,t113841),(5,t113842)])
theorem t74883_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,6,7,8,4] [] [] t74883 = true := by
  dsimp only [t74883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113840_ok,t113841_ok,t113842_ok]
  decide +kernel
def t74882 : CertTree := (.conflictDup 0 3 8 10)
theorem t74882_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,6,7,8,4] [] [] t74882 = true := by
  decide +kernel
def t74881 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74881_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,6,7,8,4] [9] [] t74881 = true := by
  decide +kernel
def t74880 : CertTree := (.conflictDup 6 8 8 10)
theorem t74880_ok : checkTreeNode 11 72 10 [1,2,8,0,5,0,6,7,9,4] [] [] t74880 = true := by
  decide +kernel
def t74879 : CertTree := (.advance 1 3 t113839)
theorem t74879_ok : checkTreeNode 11 72 10 [1,2,8,0,5,9,6,7,0,4] [] [] t74879 = true := by
  dsimp only [t74879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113839_ok]
  decide +kernel
def t74878 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t74878_ok : checkTreeNode 11 72 10 [1,2,8,9,5,0,6,7,0,4] [] [] t74878 = true := by
  decide +kernel
def t74877 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t74877_ok : checkTreeNode 11 72 10 [1,2,8,0,5,0,6,7,0,4] [9] [] t74877 = true := by
  decide +kernel
def t74876 : CertTree := (.conflictDup 5 7 8 10)
theorem t74876_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,6,8,9,4] [] [] t74876 = true := by
  decide +kernel
def t74875 : CertTree := (.conflictDup 3 5 6 8)
theorem t74875_ok : checkTreeNode 11 72 10 [1,2,0,9,5,7,6,8,0,4] [] [] t74875 = true := by
  decide +kernel
def t74874 : CertTree := (.conflictDup 0 3 4 6)
theorem t74874_ok : checkTreeNode 11 72 10 [1,2,9,0,5,7,6,8,0,4] [] [] t74874 = true := by
  decide +kernel
def t74873 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t74873_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,6,8,0,4] [9] [] t74873 = true := by
  decide +kernel
def t74872 : CertTree := (.conflictDup 5 7 8 10)
theorem t74872_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,6,0,9,4] [] [] t74872 = true := by
  decide +kernel
def t74871 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t74871_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,6,9,0,4] [] [] t74871 = true := by
  decide +kernel
def t74870 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t74870_ok : checkTreeNode 11 72 10 [1,2,8,9,5,7,6,0,0,4] [] [] t74870 = true := by
  decide +kernel
def t74869 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t74869_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,6,0,0,4] [9] [] t74869 = true := by
  decide +kernel
def t74868 : CertTree := (.branch false t113836 [(2,t113837),(5,t113838)])
theorem t74868_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,6,8,9,4] [] [] t74868 = true := by
  dsimp only [t74868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113836_ok,t113837_ok,t113838_ok]
  decide +kernel
def t74867 : CertTree := (.conflictDup 4 6 6 8)
theorem t74867_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,6,8,0,4] [] [] t74867 = true := by
  decide +kernel
def t74866 : CertTree := (.conflictDup 0 3 3 5)
theorem t74866_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,6,8,0,4] [] [] t74866 = true := by
  decide +kernel
def t74865 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t74865_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,6,8,0,4] [9] [] t74865 = true := by
  decide +kernel
def t74864 : CertTree := (.conflictDup 4 6 8 10)
theorem t74864_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,6,0,9,4] [] [] t74864 = true := by
  decide +kernel
def t74863 : CertTree := (.branch false t113833 [(2,t113834),(8,t113835)])
theorem t74863_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,6,9,0,4] [] [] t74863 = true := by
  dsimp only [t74863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113833_ok,t113834_ok,t113835_ok]
  decide +kernel
def t74862 : CertTree := (.conflictDup 0 4 4 7)
theorem t74862_ok : checkTreeNode 11 72 10 [1,2,9,7,5,8,6,0,0,4] [] [] t74862 = true := by
  decide +kernel
def t74861 : CertTree := (.dual 10004 [(667,p 0x5552907108308414420834618830c2),(2000,p 0x54842018c6),(2000,p 0x264210)] [])
theorem t74861_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,6,0,0,4] [9] [] t74861 = true := by
  decide +kernel
def t74860 : CertTree := (.advance 0 3 t113832)
theorem t74860_ok : checkTreeNode 11 72 10 [1,2,7,0,5,0,6,0,8,4] [] [] t74860 = true := by
  dsimp only [t74860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113832_ok]
  decide +kernel
def t74859 : CertTree := (.advance 0 3 t113831)
theorem t74859_ok : checkTreeNode 11 72 10 [1,2,7,0,5,0,6,8,0,4] [] [] t74859 = true := by
  dsimp only [t74859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113831_ok]
  decide +kernel
def t74858 : CertTree := (.advance 0 3 t113830)
theorem t74858_ok : checkTreeNode 11 72 10 [1,2,7,0,5,8,6,0,0,4] [] [] t74858 = true := by
  dsimp only [t74858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113830_ok]
  decide +kernel
def t42180 : CertTree := (.branch false t74927 [(2,t74928),(3,t74929),(5,t74930)])
theorem t42180_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,8,6,7,4] [] [] t42180 = true := by
  dsimp only [t42180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74927_ok,t74928_ok,t74929_ok,t74930_ok]
  decide +kernel
def t42179 : CertTree := (.conflictDup 4 6 7 9)
theorem t42179_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,0,6,7,4] [] [] t42179 = true := by
  decide +kernel
def t42178 : CertTree := (.conflictDup 3 5 7 9)
theorem t42178_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,0,6,7,4] [] [] t42178 = true := by
  decide +kernel
def t42177 : CertTree := (.conflictDup 0 3 8 10)
theorem t42177_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,0,6,7,4] [] [] t42177 = true := by
  decide +kernel
def t42176 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t42176_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,0,6,7,4] [8] [] t42176 = true := by
  decide +kernel
def t42175 : CertTree := (.branch false t74923 [(2,t74924),(3,t74925),(5,t74926)])
theorem t42175_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,6,8,4] [] [] t42175 = true := by
  dsimp only [t42175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74923_ok,t74924_ok,t74925_ok,t74926_ok]
  decide +kernel
def t42174 : CertTree := (.conflictDup 4 6 6 8)
theorem t42174_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,7,6,0,4] [] [] t42174 = true := by
  decide +kernel
def t42173 : CertTree := (.conflictDup 3 5 6 8)
theorem t42173_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,7,6,0,4] [] [] t42173 = true := by
  decide +kernel
def t42172 : CertTree := (.branch false t74919 [(3,t74920),(5,t74921),(8,t74922)])
theorem t42172_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,7,6,0,4] [] [] t42172 = true := by
  dsimp only [t42172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74919_ok,t74920_ok,t74921_ok,t74922_ok]
  decide +kernel
def t42171 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t42171_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,6,0,4] [8] [] t42171 = true := by
  decide +kernel
def t42170 : CertTree := (.conflictDup 4 6 8 10)
theorem t42170_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,6,8,4] [] [] t42170 = true := by
  decide +kernel
def t42169 : CertTree := (.branch false t74915 [(2,t74916),(3,t74917),(8,t74918)])
theorem t42169_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,8,6,0,4] [] [] t42169 = true := by
  dsimp only [t42169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74915_ok,t74916_ok,t74917_ok,t74918_ok]
  decide +kernel
def t42168 : CertTree := (.branch false t74911 [(2,t74912),(6,t74913),(8,t74914)])
theorem t42168_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,0,6,0,4] [] [] t42168 = true := by
  dsimp only [t42168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74911_ok,t74912_ok,t74913_ok,t74914_ok]
  decide +kernel
def t42167 : CertTree := (.branch false t74907 [(3,t74908),(6,t74909),(8,t74910)])
theorem t42167_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,0,6,0,4] [] [] t42167 = true := by
  dsimp only [t42167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74907_ok,t74908_ok,t74909_ok,t74910_ok]
  decide +kernel
def t42166 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t42166_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,6,0,4] [8] [] t42166 = true := by
  decide +kernel
def t42165 : CertTree := (.conflictDup 3 5 8 10)
theorem t42165_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,6,8,4] [] [] t42165 = true := by
  decide +kernel
def t42164 : CertTree := (.branch false t74903 [(2,t74904),(5,t74905),(8,t74906)])
theorem t42164_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,8,6,0,4] [] [] t42164 = true := by
  dsimp only [t42164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74903_ok,t74904_ok,t74905_ok,t74906_ok]
  decide +kernel
def t42163 : CertTree := (.branch false t74899 [(2,t74900),(6,t74901),(8,t74902)])
theorem t42163_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,0,6,0,4] [] [] t42163 = true := by
  dsimp only [t42163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74899_ok,t74900_ok,t74901_ok,t74902_ok]
  decide +kernel
def t42162 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t42162_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,0,6,0,4] [] [] t42162 = true := by
  decide +kernel
def t42161 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t42161_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,6,0,4] [8] [] t42161 = true := by
  decide +kernel
def t42160 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t42160_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,0,6,8,4] [] [] t42160 = true := by
  decide +kernel
def t42159 : CertTree := (.advance 1 3 t74898)
theorem t42159_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,8,6,0,4] [] [] t42159 = true := by
  dsimp only [t42159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74898_ok]
  decide +kernel
def t42158 : CertTree := (.advance 1 3 t74897)
theorem t42158_ok : checkTreeNode 11 72 9 [1,2,7,0,5,8,0,6,0,4] [] [] t42158 = true := by
  dsimp only [t42158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74897_ok]
  decide +kernel
def t42157 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t42157_ok : checkTreeNode 11 72 9 [1,2,7,8,5,0,0,6,0,4] [] [] t42157 = true := by
  decide +kernel
def t42156 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t42156_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,0,6,0,4] [8] [] t42156 = true := by
  decide +kernel
def t42155 : CertTree := (.branch false t74893 [(2,t74894),(3,t74895),(5,t74896)])
theorem t42155_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,8,7,4] [] [] t42155 = true := by
  dsimp only [t42155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74893_ok,t74894_ok,t74895_ok,t74896_ok]
  decide +kernel
def t42154 : CertTree := (.branch false t74889 [(2,t74890),(3,t74891),(7,t74892)])
theorem t42154_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,6,0,7,4] [] [] t42154 = true := by
  dsimp only [t42154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74889_ok,t74890_ok,t74891_ok,t74892_ok]
  decide +kernel
def t42153 : CertTree := (.branch false t74885 [(2,t74886),(5,t74887),(7,t74888)])
theorem t42153_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,6,0,7,4] [] [] t42153 = true := by
  dsimp only [t42153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74885_ok,t74886_ok,t74887_ok,t74888_ok]
  decide +kernel
def t42152 : CertTree := (.conflictDup 0 3 8 10)
theorem t42152_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,6,0,7,4] [] [] t42152 = true := by
  decide +kernel
def t42151 : CertTree := (.dual 10001 [(526,p 0x54a41c990628f2c518828c2),(527,p 0x54a41c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] [])
theorem t42151_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,0,7,4] [8] [] t42151 = true := by
  decide +kernel
def t42150 : CertTree := (.branch false t74881 [(2,t74882),(3,t74883),(5,t74884)])
theorem t42150_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,7,8,4] [] [] t42150 = true := by
  dsimp only [t42150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74881_ok,t74882_ok,t74883_ok,t74884_ok]
  decide +kernel
def t42149 : CertTree := (.conflictDup 4 6 6 8)
theorem t42149_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,6,7,0,4] [] [] t42149 = true := by
  decide +kernel
def t42148 : CertTree := (.conflictDup 3 5 6 8)
theorem t42148_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,6,7,0,4] [] [] t42148 = true := by
  decide +kernel
def t42147 : CertTree := (.branch false t74877 [(3,t74878),(5,t74879),(8,t74880)])
theorem t42147_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,6,7,0,4] [] [] t42147 = true := by
  dsimp only [t42147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74877_ok,t74878_ok,t74879_ok,t74880_ok]
  decide +kernel
def t42146 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t42146_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,7,0,4] [8] [] t42146 = true := by
  decide +kernel
def t42145 : CertTree := (.conflictDup 4 6 8 10)
theorem t42145_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,6,0,8,4] [] [] t42145 = true := by
  decide +kernel
def t42144 : CertTree := (.branch false t74873 [(2,t74874),(3,t74875),(8,t74876)])
theorem t42144_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,6,8,0,4] [] [] t42144 = true := by
  dsimp only [t42144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74873_ok,t74874_ok,t74875_ok,t74876_ok]
  decide +kernel
def t42143 : CertTree := (.conflictDup 3 5 5 7)
theorem t42143_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,6,0,0,4] [] [] t42143 = true := by
  decide +kernel
def t42142 : CertTree := (.branch false t74869 [(3,t74870),(7,t74871),(8,t74872)])
theorem t42142_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,6,0,0,4] [] [] t42142 = true := by
  dsimp only [t42142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74869_ok,t74870_ok,t74871_ok,t74872_ok]
  decide +kernel
def t42141 : CertTree := (.dual 13 [(1,p 0xaaa520e290610828f34518828c2),(1,p 0xa94840b1c318818c2)] [])
theorem t42141_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,6,0,0,4] [8] [] t42141 = true := by
  decide +kernel
def t42140 : CertTree := (.conflictDup 3 5 8 10)
theorem t42140_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,6,0,8,4] [] [] t42140 = true := by
  decide +kernel
def t42139 : CertTree := (.branch false t74865 [(2,t74866),(5,t74867),(8,t74868)])
theorem t42139_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,6,8,0,4] [] [] t42139 = true := by
  dsimp only [t42139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74865_ok,t74866_ok,t74867_ok,t74868_ok]
  decide +kernel
def t42138 : CertTree := (.branch false t74861 [(2,t74862),(7,t74863),(8,t74864)])
theorem t42138_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,6,0,0,4] [] [] t42138 = true := by
  dsimp only [t42138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74861_ok,t74862_ok,t74863_ok,t74864_ok]
  decide +kernel
def t42137 : CertTree := (.dual 10001 [(333,p 0xaaa520e4473143988),(1000,p 0xaaa520e4473143188),(334,p 0xaa2420e3c73143188)] [])
theorem t42137_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,6,0,0,4] [] [] t42137 = true := by
  decide +kernel
def t42136 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t42136_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,6,0,0,4] [8] [] t42136 = true := by
  decide +kernel
def t42135 : CertTree := (.advance 1 3 t74860)
theorem t42135_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,6,0,8,4] [] [] t42135 = true := by
  dsimp only [t42135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74860_ok]
  decide +kernel
def t42134 : CertTree := (.advance 1 3 t74859)
theorem t42134_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,6,8,0,4] [] [] t42134 = true := by
  dsimp only [t42134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74859_ok]
  decide +kernel
def t42133 : CertTree := (.advance 1 3 t74858)
theorem t42133_ok : checkTreeNode 11 72 9 [1,2,7,0,5,8,6,0,0,4] [] [] t42133 = true := by
  dsimp only [t42133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74858_ok]
  decide +kernel
def t42132 : CertTree := (.dual 8 [(1,p 0xaaa520e4473143188),(1,p 0x1521081a318a)] [])
theorem t42132_ok : checkTreeNode 11 72 9 [1,2,7,8,5,0,6,0,0,4] [] [] t42132 = true := by
  decide +kernel
def t42131 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t42131_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,6,0,0,4] [8] [] t42131 = true := by
  decide +kernel
def t20105 : CertTree := (.branch false t42176 [(2,t42177),(3,t42178),(5,t42179),(6,t42180)])
theorem t20105_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,6,7,4] [] [] t20105 = true := by
  dsimp only [t20105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42176_ok,t42177_ok,t42178_ok,t42179_ok,t42180_ok]
  decide +kernel
def t20104 : CertTree := (.branch false t42171 [(2,t42172),(3,t42173),(5,t42174),(8,t42175)])
theorem t20104_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,7,6,0,4] [] [] t20104 = true := by
  dsimp only [t20104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42171_ok,t42172_ok,t42173_ok,t42174_ok,t42175_ok]
  decide +kernel
def t20103 : CertTree := (.branch false t42166 [(2,t42167),(3,t42168),(6,t42169),(8,t42170)])
theorem t20103_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,0,6,0,4] [] [] t20103 = true := by
  dsimp only [t20103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42166_ok,t42167_ok,t42168_ok,t42169_ok,t42170_ok]
  decide +kernel
def t20102 : CertTree := (.branch false t42161 [(2,t42162),(5,t42163),(6,t42164),(8,t42165)])
theorem t20102_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,0,6,0,4] [] [] t20102 = true := by
  dsimp only [t20102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42161_ok,t42162_ok,t42163_ok,t42164_ok,t42165_ok]
  decide +kernel
def t20101 : CertTree := (.branch false t42156 [(3,t42157),(5,t42158),(6,t42159),(8,t42160)])
theorem t20101_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,0,6,0,4] [] [] t20101 = true := by
  dsimp only [t20101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42156_ok,t42157_ok,t42158_ok,t42159_ok,t42160_ok]
  decide +kernel
def t20100 : CertTree := (.dual 10 [(1,p 0x1529282a88e628d2c418820c2),(1,p 0x1529282278c628d1c318818c2)] [])
theorem t20100_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,6,0,4] [7] [] t20100 = true := by
  decide +kernel
def t20099 : CertTree := (.branch false t42151 [(2,t42152),(3,t42153),(5,t42154),(7,t42155)])
theorem t20099_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,0,7,4] [] [] t20099 = true := by
  dsimp only [t20099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42151_ok,t42152_ok,t42153_ok,t42154_ok,t42155_ok]
  decide +kernel
def t20098 : CertTree := (.branch false t42146 [(2,t42147),(3,t42148),(5,t42149),(8,t42150)])
theorem t20098_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,7,0,4] [] [] t20098 = true := by
  dsimp only [t20098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42146_ok,t42147_ok,t42148_ok,t42149_ok,t42150_ok]
  decide +kernel
def t20097 : CertTree := (.branch false t42141 [(2,t42142),(3,t42143),(7,t42144),(8,t42145)])
theorem t20097_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,6,0,0,4] [] [] t20097 = true := by
  dsimp only [t20097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42141_ok,t42142_ok,t42143_ok,t42144_ok,t42145_ok]
  decide +kernel
def t20096 : CertTree := (.branch false t42136 [(2,t42137),(5,t42138),(7,t42139),(8,t42140)])
theorem t20096_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,6,0,0,4] [] [] t20096 = true := by
  dsimp only [t20096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42136_ok,t42137_ok,t42138_ok,t42139_ok,t42140_ok]
  decide +kernel
def t20095 : CertTree := (.branch false t42131 [(3,t42132),(5,t42133),(7,t42134),(8,t42135)])
theorem t20095_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,6,0,0,4] [] [] t20095 = true := by
  dsimp only [t20095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42131_ok,t42132_ok,t42133_ok,t42134_ok,t42135_ok]
  decide +kernel
def t20094 : CertTree := (.dual 10000 [(143,p 0x1554a41c990628f34518828c2),(286,p 0x1554a41c890628f34518828c2),(142,p 0x1554a41c890628f2c418820c2),(429,p 0x1554a41c88e628d2c418820c2),(571,p 0x1554841c78e628b1c318818c2)] [])
theorem t20094_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,0,0,4] [7] [] t20094 = true := by
  decide +kernel
def t7183 : CertTree := (.branch false t20100 [(2,t20101),(3,t20102),(5,t20103),(6,t20104),(8,t20105)])
theorem t7183_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,6,0,4] [] [] t7183 = true := by
  dsimp only [t7183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20100_ok,t20101_ok,t20102_ok,t20103_ok,t20104_ok,t20105_ok]
  decide +kernel
def t7182 : CertTree := (.branch false t20094 [(2,t20095),(3,t20096),(5,t20097),(7,t20098),(8,t20099)])
theorem t7182_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,6,0,0,4] [] [] t7182 = true := by
  dsimp only [t7182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20094_ok,t20095_ok,t20096_ok,t20097_ok,t20098_ok,t20099_ok]
  decide +kernel
end Pure11L72
