import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227655 : CertTree := (.conflictDup 0 3 5 8)
theorem t227655_ok : checkTreeNode 11 72 16 [3,1,15,8,10,6,11,2,7,5] [] [] t227655 = true := by
  decide +kernel
def t227654 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227654_ok : checkTreeNode 11 72 16 [3,1,0,8,10,6,11,2,7,5] [15] [] t227654 = true := by
  decide +kernel
def t227653 : CertTree := (.conflictDup 1 3 7 10)
theorem t227653_ok : checkTreeNode 11 72 16 [3,1,15,7,6,12,8,2,9,5] [] [] t227653 = true := by
  decide +kernel
def t227652 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227652_ok : checkTreeNode 11 72 16 [3,1,0,7,6,12,8,2,9,5] [15] [] t227652 = true := by
  decide +kernel
def t227651 : CertTree := (.conflictDup 0 4 6 10)
theorem t227651_ok : checkTreeNode 11 72 16 [3,1,15,6,10,8,11,2,7,5] [] [] t227651 = true := by
  decide +kernel
def t227650 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227650_ok : checkTreeNode 11 72 16 [3,1,0,6,10,8,11,2,7,5] [15] [] t227650 = true := by
  decide +kernel
def t224252 : CertTree := (.branch false t227654 [(2,t227655)])
theorem t224252_ok : checkTreeNode 11 72 15 [3,1,0,8,10,6,11,2,7,5] [] [] t224252 = true := by
  dsimp only [t224252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227654_ok,t227655_ok]
  decide +kernel
def t224251 : CertTree := (.conflictDup 1 4 7 10)
theorem t224251_ok : checkTreeNode 11 72 15 [3,1,7,13,9,6,10,2,14,5] [] [] t224251 = true := by
  decide +kernel
def t224250 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t224250_ok : checkTreeNode 11 72 15 [3,1,7,13,9,6,10,2,0,5] [14] [] t224250 = true := by
  decide +kernel
def t224249 : CertTree := (.branch false t227652 [(2,t227653)])
theorem t224249_ok : checkTreeNode 11 72 15 [3,1,0,7,6,12,8,2,9,5] [] [] t224249 = true := by
  dsimp only [t224249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227652_ok,t227653_ok]
  decide +kernel
def t224248 : CertTree := (.branch false t227650 [(2,t227651)])
theorem t224248_ok : checkTreeNode 11 72 15 [3,1,0,6,10,8,11,2,7,5] [] [] t224248 = true := by
  dsimp only [t224248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227650_ok,t227651_ok]
  decide +kernel
def t216363 : CertTree := (.advance 7 10 t224252)
theorem t216363_ok : checkTreeNode 11 72 14 [3,1,0,8,10,6,11,2,7,5] [] [] t216363 = true := by
  dsimp only [t216363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224252_ok]
  decide +kernel
def t216362 : CertTree := (.conflictDup 5 8 8 10)
theorem t216362_ok : checkTreeNode 11 72 14 [3,1,7,0,9,6,10,2,13,5] [] [] t216362 = true := by
  decide +kernel
def t216361 : CertTree := (.branch false t224250 [(8,t224251)])
theorem t216361_ok : checkTreeNode 11 72 14 [3,1,7,13,9,6,10,2,0,5] [] [] t216361 = true := by
  dsimp only [t216361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224250_ok,t224251_ok]
  decide +kernel
def t216360 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216360_ok : checkTreeNode 11 72 14 [3,1,7,0,9,6,10,2,0,5] [13] [] t216360 = true := by
  decide +kernel
def t216359 : CertTree := (.advance 8 10 t224249)
theorem t216359_ok : checkTreeNode 11 72 14 [3,1,0,7,6,12,8,2,9,5] [] [] t216359 = true := by
  dsimp only [t216359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224249_ok]
  decide +kernel
def t216358 : CertTree := (.conflictDup 4 6 7 9)
theorem t216358_ok : checkTreeNode 11 72 14 [3,1,7,0,6,9,10,2,13,5] [] [] t216358 = true := by
  decide +kernel
def t216357 : CertTree := (.conflictDup 1 4 5 8)
theorem t216357_ok : checkTreeNode 11 72 14 [3,1,7,13,6,9,10,2,0,5] [] [] t216357 = true := by
  decide +kernel
def t216356 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216356_ok : checkTreeNode 11 72 14 [3,1,7,0,6,9,10,2,0,5] [13] [] t216356 = true := by
  decide +kernel
def t216355 : CertTree := (.advance 7 10 t224248)
theorem t216355_ok : checkTreeNode 11 72 14 [3,1,0,6,10,8,11,2,7,5] [] [] t216355 = true := by
  dsimp only [t216355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224248_ok]
  decide +kernel
def t200152 : CertTree := (.advance 6 8 t216363)
theorem t200152_ok : checkTreeNode 11 72 13 [3,1,0,8,10,6,11,2,7,5] [] [] t200152 = true := by
  dsimp only [t200152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216363_ok]
  decide +kernel
def t200151 : CertTree := (.branch false t216360 [(3,t216361),(8,t216362)])
theorem t200151_ok : checkTreeNode 11 72 13 [3,1,7,0,9,6,10,2,0,5] [] [] t200151 = true := by
  dsimp only [t200151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216360_ok,t216361_ok,t216362_ok]
  decide +kernel
def t200150 : CertTree := (.advance 3 5 t216359)
theorem t200150_ok : checkTreeNode 11 72 13 [3,1,0,7,6,12,8,2,9,5] [] [] t200150 = true := by
  dsimp only [t200150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216359_ok]
  decide +kernel
def t200149 : CertTree := (.conflictDup 0 3 7 10)
theorem t200149_ok : checkTreeNode 11 72 13 [3,1,12,7,6,0,8,2,9,5] [] [] t200149 = true := by
  decide +kernel
def t200148 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200148_ok : checkTreeNode 11 72 13 [3,1,0,7,6,0,8,2,9,5] [12] [] t200148 = true := by
  decide +kernel
def t200147 : CertTree := (.branch false t216356 [(3,t216357),(8,t216358)])
theorem t200147_ok : checkTreeNode 11 72 13 [3,1,7,0,6,9,10,2,0,5] [] [] t200147 = true := by
  dsimp only [t200147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216356_ok,t216357_ok,t216358_ok]
  decide +kernel
def t200146 : CertTree := (.advance 6 8 t216355)
theorem t200146_ok : checkTreeNode 11 72 13 [3,1,0,6,10,8,11,2,7,5] [] [] t200146 = true := by
  dsimp only [t200146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216355_ok]
  decide +kernel
def t200145 : CertTree := (.conflictDup 4 6 6 9)
theorem t200145_ok : checkTreeNode 11 72 13 [3,1,0,6,12,7,9,2,8,5] [] [] t200145 = true := by
  decide +kernel
def t200144 : CertTree := (.conflictDup 1 3 8 10)
theorem t200144_ok : checkTreeNode 11 72 13 [3,1,12,6,0,7,9,2,8,5] [] [] t200144 = true := by
  decide +kernel
def t200143 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200143_ok : checkTreeNode 11 72 13 [3,1,0,6,0,7,9,2,8,5] [12] [] t200143 = true := by
  decide +kernel
def t200142 : CertTree := (.conflictDup 4 6 6 9)
theorem t200142_ok : checkTreeNode 11 72 13 [3,1,0,6,7,12,8,2,9,5] [] [] t200142 = true := by
  decide +kernel
def t200141 : CertTree := (.conflictDup 0 3 7 10)
theorem t200141_ok : checkTreeNode 11 72 13 [3,1,12,6,7,0,8,2,9,5] [] [] t200141 = true := by
  decide +kernel
def t200140 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200140_ok : checkTreeNode 11 72 13 [3,1,0,6,7,0,8,2,9,5] [12] [] t200140 = true := by
  decide +kernel
def t200139 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t200139_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,12,2,11,5] [] [] t200139 = true := by
  decide +kernel
def t200138 : CertTree := (.conflictDup 2 4 7 10)
theorem t200138_ok : checkTreeNode 11 72 13 [3,1,6,12,8,9,0,2,11,5] [] [] t200138 = true := by
  decide +kernel
def t200137 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t200137_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,0,2,11,5] [12] [] t200137 = true := by
  decide +kernel
def t200136 : CertTree := (.conflictDup 4 6 8 10)
theorem t200136_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,11,2,12,5] [] [] t200136 = true := by
  decide +kernel
def t200135 : CertTree := (.conflictDup 0 4 5 8)
theorem t200135_ok : checkTreeNode 11 72 13 [3,1,6,12,8,9,11,2,0,5] [] [] t200135 = true := by
  decide +kernel
def t200134 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t200134_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,11,2,0,5] [12] [] t200134 = true := by
  decide +kernel
def t173057 : CertTree := (.advance 8 10 t200152)
theorem t173057_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,11,2,7,5] [] [] t173057 = true := by
  dsimp only [t173057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200152_ok]
  decide +kernel
def t173056 : CertTree := (.conflictDup 1 3 8 10)
theorem t173056_ok : checkTreeNode 11 72 12 [3,1,11,8,10,6,0,2,7,5] [] [] t173056 = true := by
  decide +kernel
def t173055 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173055_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,0,2,7,5] [11] [] t173055 = true := by
  decide +kernel
def t173054 : CertTree := (.advance 6 8 t200151)
theorem t173054_ok : checkTreeNode 11 72 12 [3,1,7,0,9,6,10,2,0,5] [] [] t173054 = true := by
  dsimp only [t173054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200151_ok]
  decide +kernel
def t173053 : CertTree := (.conflictDup 4 6 7 10)
theorem t173053_ok : checkTreeNode 11 72 12 [3,1,0,8,6,11,7,2,10,5] [] [] t173053 = true := by
  decide +kernel
def t173052 : CertTree := (.conflictDup 0 3 8 10)
theorem t173052_ok : checkTreeNode 11 72 12 [3,1,11,8,6,0,7,2,10,5] [] [] t173052 = true := by
  decide +kernel
def t173051 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173051_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,7,2,10,5] [11] [] t173051 = true := by
  decide +kernel
def t173050 : CertTree := (.conflictDup 4 6 8 10)
theorem t173050_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,7,2,11,5] [] [] t173050 = true := by
  decide +kernel
def t173049 : CertTree := (.conflictDup 2 4 5 8)
theorem t173049_ok : checkTreeNode 11 72 12 [3,1,11,8,6,10,7,2,0,5] [] [] t173049 = true := by
  decide +kernel
def t173048 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173048_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,7,2,0,5] [11] [] t173048 = true := by
  decide +kernel
def t173047 : CertTree := (.branch false t200148 [(2,t200149),(5,t200150)])
theorem t173047_ok : checkTreeNode 11 72 12 [3,1,0,7,6,0,8,2,9,5] [] [] t173047 = true := by
  dsimp only [t173047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200148_ok,t200149_ok,t200150_ok]
  decide +kernel
def t173046 : CertTree := (.conflictDup 3 5 7 9)
theorem t173046_ok : checkTreeNode 11 72 12 [3,1,0,7,6,9,8,2,11,5] [] [] t173046 = true := by
  decide +kernel
def t173045 : CertTree := (.conflictDup 1 4 5 8)
theorem t173045_ok : checkTreeNode 11 72 12 [3,1,11,7,6,9,8,2,0,5] [] [] t173045 = true := by
  decide +kernel
def t173044 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173044_ok : checkTreeNode 11 72 12 [3,1,0,7,6,9,8,2,0,5] [11] [] t173044 = true := by
  decide +kernel
def t173043 : CertTree := (.advance 6 8 t200147)
theorem t173043_ok : checkTreeNode 11 72 12 [3,1,7,0,6,9,10,2,0,5] [] [] t173043 = true := by
  dsimp only [t173043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200147_ok]
  decide +kernel
def t173042 : CertTree := (.advance 8 10 t200146)
theorem t173042_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,11,2,7,5] [] [] t173042 = true := by
  dsimp only [t173042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200146_ok]
  decide +kernel
def t173041 : CertTree := (.conflictDup 1 3 8 10)
theorem t173041_ok : checkTreeNode 11 72 12 [3,1,11,6,10,8,0,2,7,5] [] [] t173041 = true := by
  decide +kernel
def t173040 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173040_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,0,2,7,5] [11] [] t173040 = true := by
  decide +kernel
def t173039 : CertTree := (.conflictDup 3 5 8 10)
theorem t173039_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,7,2,11,5] [] [] t173039 = true := by
  decide +kernel
def t173038 : CertTree := (.conflictDup 2 4 5 8)
theorem t173038_ok : checkTreeNode 11 72 12 [3,1,11,6,10,8,7,2,0,5] [] [] t173038 = true := by
  decide +kernel
def t173037 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173037_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,7,2,0,5] [11] [] t173037 = true := by
  decide +kernel
def t173036 : CertTree := (.conflictDup 4 6 6 9)
theorem t173036_ok : checkTreeNode 11 72 12 [3,1,0,6,8,11,7,2,10,5] [] [] t173036 = true := by
  decide +kernel
def t173035 : CertTree := (.conflictDup 0 3 8 10)
theorem t173035_ok : checkTreeNode 11 72 12 [3,1,11,6,8,0,7,2,10,5] [] [] t173035 = true := by
  decide +kernel
def t173034 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173034_ok : checkTreeNode 11 72 12 [3,1,0,6,8,0,7,2,10,5] [11] [] t173034 = true := by
  decide +kernel
def t173033 : CertTree := (.conflictDup 4 6 7 10)
theorem t173033_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,7,2,11,5] [] [] t173033 = true := by
  decide +kernel
def t173032 : CertTree := (.conflictDup 2 4 5 7)
theorem t173032_ok : checkTreeNode 11 72 12 [3,1,11,6,8,10,7,2,0,5] [] [] t173032 = true := by
  decide +kernel
def t173031 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173031_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,7,2,0,5] [11] [] t173031 = true := by
  decide +kernel
def t173030 : CertTree := (.branch false t200143 [(2,t200144),(4,t200145)])
theorem t173030_ok : checkTreeNode 11 72 12 [3,1,0,6,0,7,9,2,8,5] [] [] t173030 = true := by
  dsimp only [t173030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200143_ok,t200144_ok,t200145_ok]
  decide +kernel
def t173029 : CertTree := (.branch false t200140 [(2,t200141),(5,t200142)])
theorem t173029_ok : checkTreeNode 11 72 12 [3,1,0,6,7,0,8,2,9,5] [] [] t173029 = true := by
  dsimp only [t173029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200140_ok,t200141_ok,t200142_ok]
  decide +kernel
def t173028 : CertTree := (.conflictDup 4 6 8 10)
theorem t173028_ok : checkTreeNode 11 72 12 [3,1,0,6,7,9,8,2,11,5] [] [] t173028 = true := by
  decide +kernel
def t173027 : CertTree := (.conflictDup 2 4 5 7)
theorem t173027_ok : checkTreeNode 11 72 12 [3,1,11,6,7,9,8,2,0,5] [] [] t173027 = true := by
  decide +kernel
def t173026 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173026_ok : checkTreeNode 11 72 12 [3,1,0,6,7,9,8,2,0,5] [11] [] t173026 = true := by
  decide +kernel
def t173025 : CertTree := (.branch false t200137 [(3,t200138),(6,t200139)])
theorem t173025_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,0,2,11,5] [] [] t173025 = true := by
  dsimp only [t173025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200137_ok,t200138_ok,t200139_ok]
  decide +kernel
def t173024 : CertTree := (.branch false t200134 [(3,t200135),(8,t200136)])
theorem t173024_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,11,2,0,5] [] [] t173024 = true := by
  dsimp only [t173024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200134_ok,t200135_ok,t200136_ok]
  decide +kernel
def t173023 : CertTree := (.conflictDup 2 4 4 6)
theorem t173023_ok : checkTreeNode 11 72 12 [3,1,6,11,8,9,0,2,0,5] [] [] t173023 = true := by
  decide +kernel
def t173022 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t173022_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,0,2,0,5] [11] [] t173022 = true := by
  decide +kernel
def t138162 : CertTree := (.conflictDup 6 8 8 10)
theorem t138162_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,10,2,7,5] [] [] t138162 = true := by
  decide +kernel
def t138161 : CertTree := (.branch false t173055 [(2,t173056),(6,t173057)])
theorem t138161_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,0,2,7,5] [] [] t138161 = true := by
  dsimp only [t138161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173055_ok,t173056_ok,t173057_ok]
  decide +kernel
def t138160 : CertTree := (.conflictDup 0 3 7 10)
theorem t138160_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,0,2,7,5] [] [] t138160 = true := by
  decide +kernel
def t138159 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138159_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,0,2,7,5] [10] [] t138159 = true := by
  decide +kernel
def t138158 : CertTree := (.conflictDup 5 7 7 10)
theorem t138158_ok : checkTreeNode 11 72 11 [3,1,0,8,7,6,10,2,9,5] [] [] t138158 = true := by
  decide +kernel
def t138157 : CertTree := (.conflictDup 0 3 8 10)
theorem t138157_ok : checkTreeNode 11 72 11 [3,1,10,8,7,6,0,2,9,5] [] [] t138157 = true := by
  decide +kernel
def t138156 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138156_ok : checkTreeNode 11 72 11 [3,1,0,8,7,6,0,2,9,5] [10] [] t138156 = true := by
  decide +kernel
def t138155 : CertTree := (.conflictDup 0 3 7 9)
theorem t138155_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,0,2,10,5] [] [] t138155 = true := by
  decide +kernel
def t138154 : CertTree := (.conflictDup 0 3 6 8)
theorem t138154_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,10,2,0,5] [] [] t138154 = true := by
  decide +kernel
def t138153 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t138153_ok : checkTreeNode 11 72 11 [3,1,8,10,7,6,0,2,0,5] [] [] t138153 = true := by
  decide +kernel
def t138152 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138152_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,0,2,0,5] [10] [] t138152 = true := by
  decide +kernel
def t138151 : CertTree := (.conflictDup 4 6 8 10)
theorem t138151_ok : checkTreeNode 11 72 11 [3,1,7,0,9,6,0,2,10,5] [] [] t138151 = true := by
  decide +kernel
def t138150 : CertTree := (.advance 0 3 t173054)
theorem t138150_ok : checkTreeNode 11 72 11 [3,1,7,0,9,6,10,2,0,5] [] [] t138150 = true := by
  dsimp only [t138150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173054_ok]
  decide +kernel
def t138149 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t138149_ok : checkTreeNode 11 72 11 [3,1,7,10,9,6,0,2,0,5] [] [] t138149 = true := by
  decide +kernel
def t138148 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138148_ok : checkTreeNode 11 72 11 [3,1,7,0,9,6,0,2,0,5] [10] [] t138148 = true := by
  decide +kernel
def t138147 : CertTree := (.conflictDup 5 7 8 10)
theorem t138147_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,7,2,10,5] [] [] t138147 = true := by
  decide +kernel
def t138146 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t138146_ok : checkTreeNode 11 72 11 [3,1,0,10,6,8,7,2,0,5] [] [] t138146 = true := by
  decide +kernel
def t138145 : CertTree := (.conflictDup 0 3 4 6)
theorem t138145_ok : checkTreeNode 11 72 11 [3,1,10,0,6,8,7,2,0,5] [] [] t138145 = true := by
  decide +kernel
def t138144 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t138144_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,7,2,0,5] [10] [] t138144 = true := by
  decide +kernel
def t138143 : CertTree := (.branch false t173051 [(2,t173052),(5,t173053)])
theorem t138143_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,7,2,10,5] [] [] t138143 = true := by
  dsimp only [t138143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173051_ok,t173052_ok,t173053_ok]
  decide +kernel
def t138142 : CertTree := (.branch false t173048 [(2,t173049),(8,t173050)])
theorem t138142_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,7,2,0,5] [] [] t138142 = true := by
  dsimp only [t138142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173048_ok,t173049_ok,t173050_ok]
  decide +kernel
def t138141 : CertTree := (.conflictDup 0 3 3 5)
theorem t138141_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,7,2,0,5] [] [] t138141 = true := by
  decide +kernel
def t138140 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138140_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,7,2,0,5] [10] [] t138140 = true := by
  decide +kernel
def t138139 : CertTree := (.conflictDup 3 6 6 9)
theorem t138139_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,9,2,10,5] [] [] t138139 = true := by
  decide +kernel
def t138138 : CertTree := (.conflictDup 1 3 6 8)
theorem t138138_ok : checkTreeNode 11 72 11 [3,1,10,8,6,7,9,2,0,5] [] [] t138138 = true := by
  decide +kernel
def t138137 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138137_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,9,2,0,5] [10] [] t138137 = true := by
  decide +kernel
def t138136 : CertTree := (.conflictDup 0 3 7 9)
theorem t138136_ok : checkTreeNode 11 72 11 [3,1,8,0,6,7,0,2,10,5] [] [] t138136 = true := by
  decide +kernel
def t138135 : CertTree := (.conflictDup 0 3 6 8)
theorem t138135_ok : checkTreeNode 11 72 11 [3,1,8,0,6,7,10,2,0,5] [] [] t138135 = true := by
  decide +kernel
def t138134 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t138134_ok : checkTreeNode 11 72 11 [3,1,8,10,6,7,0,2,0,5] [] [] t138134 = true := by
  decide +kernel
def t138133 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138133_ok : checkTreeNode 11 72 11 [3,1,8,0,6,7,0,2,0,5] [10] [] t138133 = true := by
  decide +kernel
def t138132 : CertTree := (.advance 7 9 t173047)
theorem t138132_ok : checkTreeNode 11 72 11 [3,1,0,7,6,0,8,2,9,5] [] [] t138132 = true := by
  dsimp only [t138132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173047_ok]
  decide +kernel
def t138131 : CertTree := (.branch false t173044 [(2,t173045),(8,t173046)])
theorem t138131_ok : checkTreeNode 11 72 11 [3,1,0,7,6,9,8,2,0,5] [] [] t138131 = true := by
  dsimp only [t138131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173044_ok,t173045_ok,t173046_ok]
  decide +kernel
def t138130 : CertTree := (.conflictDup 5 7 7 10)
theorem t138130_ok : checkTreeNode 11 72 11 [3,1,0,7,6,8,9,2,10,5] [] [] t138130 = true := by
  decide +kernel
def t138129 : CertTree := (.conflictDup 1 3 6 8)
theorem t138129_ok : checkTreeNode 11 72 11 [3,1,10,7,6,8,9,2,0,5] [] [] t138129 = true := by
  decide +kernel
def t138128 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138128_ok : checkTreeNode 11 72 11 [3,1,0,7,6,8,9,2,0,5] [10] [] t138128 = true := by
  decide +kernel
def t138127 : CertTree := (.conflictDup 4 6 8 10)
theorem t138127_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,0,2,10,5] [] [] t138127 = true := by
  decide +kernel
def t138126 : CertTree := (.advance 0 3 t173043)
theorem t138126_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,10,2,0,5] [] [] t138126 = true := by
  dsimp only [t138126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173043_ok]
  decide +kernel
def t138125 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t138125_ok : checkTreeNode 11 72 11 [3,1,7,10,6,9,0,2,0,5] [] [] t138125 = true := by
  decide +kernel
def t138124 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138124_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,0,2,0,5] [10] [] t138124 = true := by
  decide +kernel
def t138123 : CertTree := (.conflictDup 6 8 8 10)
theorem t138123_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,10,2,7,5] [] [] t138123 = true := by
  decide +kernel
def t138122 : CertTree := (.branch false t173040 [(2,t173041),(6,t173042)])
theorem t138122_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,0,2,7,5] [] [] t138122 = true := by
  dsimp only [t138122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173040_ok,t173041_ok,t173042_ok]
  decide +kernel
def t138121 : CertTree := (.conflictDup 0 3 7 10)
theorem t138121_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,0,2,7,5] [] [] t138121 = true := by
  decide +kernel
def t138120 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138120_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,0,2,7,5] [10] [] t138120 = true := by
  decide +kernel
def t138119 : CertTree := (.conflictDup 5 7 8 10)
theorem t138119_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,7,2,10,5] [] [] t138119 = true := by
  decide +kernel
def t138118 : CertTree := (.branch false t173037 [(2,t173038),(8,t173039)])
theorem t138118_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,7,2,0,5] [] [] t138118 = true := by
  dsimp only [t138118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173037_ok,t173038_ok,t173039_ok]
  decide +kernel
def t138117 : CertTree := (.conflictDup 1 4 5 8)
theorem t138117_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,7,2,0,5] [] [] t138117 = true := by
  decide +kernel
def t138116 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t138116_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,7,2,0,5] [10] [] t138116 = true := by
  decide +kernel
def t138115 : CertTree := (.branch false t173034 [(2,t173035),(5,t173036)])
theorem t138115_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,7,2,10,5] [] [] t138115 = true := by
  dsimp only [t138115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173034_ok,t173035_ok,t173036_ok]
  decide +kernel
def t138114 : CertTree := (.branch false t173031 [(2,t173032),(8,t173033)])
theorem t138114_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,7,2,0,5] [] [] t138114 = true := by
  dsimp only [t138114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173031_ok,t173032_ok,t173033_ok]
  decide +kernel
def t138113 : CertTree := (.conflictDup 0 3 3 5)
theorem t138113_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,7,2,0,5] [] [] t138113 = true := by
  decide +kernel
def t138112 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138112_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,7,2,0,5] [10] [] t138112 = true := by
  decide +kernel
def t138111 : CertTree := (.advance 6 8 t173030)
theorem t138111_ok : checkTreeNode 11 72 11 [3,1,0,6,0,7,9,2,8,5] [] [] t138111 = true := by
  dsimp only [t138111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173030_ok]
  decide +kernel
def t138110 : CertTree := (.conflictDup 4 6 8 10)
theorem t138110_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,9,2,10,5] [] [] t138110 = true := by
  decide +kernel
def t138109 : CertTree := (.conflictDup 1 3 6 8)
theorem t138109_ok : checkTreeNode 11 72 11 [3,1,10,6,8,7,9,2,0,5] [] [] t138109 = true := by
  decide +kernel
def t138108 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138108_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,9,2,0,5] [10] [] t138108 = true := by
  decide +kernel
def t138107 : CertTree := (.advance 7 9 t173029)
theorem t138107_ok : checkTreeNode 11 72 11 [3,1,0,6,7,0,8,2,9,5] [] [] t138107 = true := by
  dsimp only [t138107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173029_ok]
  decide +kernel
def t138106 : CertTree := (.branch false t173026 [(2,t173027),(8,t173028)])
theorem t138106_ok : checkTreeNode 11 72 11 [3,1,0,6,7,9,8,2,0,5] [] [] t138106 = true := by
  dsimp only [t138106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173026_ok,t173027_ok,t173028_ok]
  decide +kernel
def t138105 : CertTree := (.conflictDup 3 6 6 9)
theorem t138105_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,10,2,9,5] [] [] t138105 = true := by
  decide +kernel
def t138104 : CertTree := (.conflictDup 0 3 8 10)
theorem t138104_ok : checkTreeNode 11 72 11 [3,1,10,6,7,8,0,2,9,5] [] [] t138104 = true := by
  decide +kernel
def t138103 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138103_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,0,2,9,5] [10] [] t138103 = true := by
  decide +kernel
def t138102 : CertTree := (.conflictDup 4 6 8 10)
theorem t138102_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,9,2,10,5] [] [] t138102 = true := by
  decide +kernel
def t138101 : CertTree := (.conflictDup 1 3 6 8)
theorem t138101_ok : checkTreeNode 11 72 11 [3,1,10,6,7,8,9,2,0,5] [] [] t138101 = true := by
  decide +kernel
def t138100 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138100_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,9,2,0,5] [10] [] t138100 = true := by
  decide +kernel
def t138099 : CertTree := (.branch false t173022 [(3,t173023),(6,t173024),(8,t173025)])
theorem t138099_ok : checkTreeNode 11 72 11 [3,1,6,0,8,9,0,2,0,5] [] [] t138099 = true := by
  dsimp only [t138099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173022_ok,t173023_ok,t173024_ok,t173025_ok]
  decide +kernel
def t99343 : CertTree := (.branch false t138159 [(2,t138160),(4,t138161),(6,t138162)])
theorem t99343_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,0,2,7,5] [] [] t99343 = true := by
  dsimp only [t99343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138159_ok,t138160_ok,t138161_ok,t138162_ok]
  decide +kernel
def t99342 : CertTree := (.conflictDup 5 7 8 10)
theorem t99342_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,8,2,9,5] [] [] t99342 = true := by
  decide +kernel
def t99341 : CertTree := (.conflictDup 3 5 5 8)
theorem t99341_ok : checkTreeNode 11 72 10 [3,1,0,9,7,6,8,2,0,5] [] [] t99341 = true := by
  decide +kernel
def t99340 : CertTree := (.conflictDup 1 3 6 8)
theorem t99340_ok : checkTreeNode 11 72 10 [3,1,9,0,7,6,8,2,0,5] [] [] t99340 = true := by
  decide +kernel
def t99339 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t99339_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,8,2,0,5] [9] [] t99339 = true := by
  decide +kernel
def t99338 : CertTree := (.branch false t138156 [(2,t138157),(6,t138158)])
theorem t99338_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,0,2,9,5] [] [] t99338 = true := by
  dsimp only [t99338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138156_ok,t138157_ok,t138158_ok]
  decide +kernel
def t99337 : CertTree := (.conflictDup 3 5 5 7)
theorem t99337_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,9,2,0,5] [] [] t99337 = true := by
  decide +kernel
def t99336 : CertTree := (.conflictDup 0 3 4 6)
theorem t99336_ok : checkTreeNode 11 72 10 [3,1,9,8,7,6,0,2,0,5] [] [] t99336 = true := by
  decide +kernel
def t99335 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99335_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,0,2,0,5] [9] [] t99335 = true := by
  decide +kernel
def t99334 : CertTree := (.branch false t138152 [(3,t138153),(6,t138154),(8,t138155)])
theorem t99334_ok : checkTreeNode 11 72 10 [3,1,8,0,7,6,0,2,0,5] [] [] t99334 = true := by
  dsimp only [t99334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138152_ok,t138153_ok,t138154_ok,t138155_ok]
  decide +kernel
def t99333 : CertTree := (.conflictDup 5 7 7 10)
theorem t99333_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,9,2,8,5] [] [] t99333 = true := by
  decide +kernel
def t99332 : CertTree := (.conflictDup 4 6 7 10)
theorem t99332_ok : checkTreeNode 11 72 10 [3,1,0,7,9,6,0,2,8,5] [] [] t99332 = true := by
  decide +kernel
def t99331 : CertTree := (.conflictDup 0 3 8 10)
theorem t99331_ok : checkTreeNode 11 72 10 [3,1,9,7,0,6,0,2,8,5] [] [] t99331 = true := by
  decide +kernel
def t99330 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99330_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,0,2,8,5] [9] [] t99330 = true := by
  decide +kernel
def t99329 : CertTree := (.conflictDup 5 7 8 10)
theorem t99329_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,8,2,9,5] [] [] t99329 = true := by
  decide +kernel
def t99328 : CertTree := (.conflictDup 3 5 5 8)
theorem t99328_ok : checkTreeNode 11 72 10 [3,1,0,7,9,6,8,2,0,5] [] [] t99328 = true := by
  decide +kernel
def t99327 : CertTree := (.conflictDup 1 3 6 8)
theorem t99327_ok : checkTreeNode 11 72 10 [3,1,9,7,0,6,8,2,0,5] [] [] t99327 = true := by
  decide +kernel
def t99326 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t99326_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,8,2,0,5] [9] [] t99326 = true := by
  decide +kernel
def t99325 : CertTree := (.conflictDup 4 6 8 10)
theorem t99325_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,0,2,9,5] [] [] t99325 = true := by
  decide +kernel
def t99324 : CertTree := (.conflictDup 3 5 5 7)
theorem t99324_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,9,2,0,5] [] [] t99324 = true := by
  decide +kernel
def t99323 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t99323_ok : checkTreeNode 11 72 10 [3,1,9,7,8,6,0,2,0,5] [] [] t99323 = true := by
  decide +kernel
def t99322 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99322_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,0,2,0,5] [9] [] t99322 = true := by
  decide +kernel
def t99321 : CertTree := (.conflictDup 0 3 7 9)
theorem t99321_ok : checkTreeNode 11 72 10 [3,1,7,0,0,6,0,2,9,5] [] [] t99321 = true := by
  decide +kernel
def t99320 : CertTree := (.conflictDup 0 3 6 8)
theorem t99320_ok : checkTreeNode 11 72 10 [3,1,7,0,0,6,9,2,0,5] [] [] t99320 = true := by
  decide +kernel
def t99319 : CertTree := (.branch false t138148 [(3,t138149),(6,t138150),(8,t138151)])
theorem t99319_ok : checkTreeNode 11 72 10 [3,1,7,0,9,6,0,2,0,5] [] [] t99319 = true := by
  dsimp only [t99319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138148_ok,t138149_ok,t138150_ok,t138151_ok]
  decide +kernel
def t99318 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t99318_ok : checkTreeNode 11 72 10 [3,1,7,9,0,6,0,2,0,5] [] [] t99318 = true := by
  decide +kernel
def t99317 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t99317_ok : checkTreeNode 11 72 10 [3,1,7,0,0,6,0,2,0,5] [9] [] t99317 = true := by
  decide +kernel
def t99316 : CertTree := (.branch false t138144 [(2,t138145),(3,t138146),(8,t138147)])
theorem t99316_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,7,2,0,5] [] [] t99316 = true := by
  dsimp only [t99316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138144_ok,t138145_ok,t138146_ok,t138147_ok]
  decide +kernel
def t99315 : CertTree := (.branch false t138140 [(2,t138141),(5,t138142),(8,t138143)])
theorem t99315_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,7,2,0,5] [] [] t99315 = true := by
  dsimp only [t99315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138140_ok,t138141_ok,t138142_ok,t138143_ok]
  decide +kernel
def t99314 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t99314_ok : checkTreeNode 11 72 10 [3,1,0,0,6,7,8,2,9,5] [] [] t99314 = true := by
  decide +kernel
def t99313 : CertTree := (.conflictDup 3 5 5 7)
theorem t99313_ok : checkTreeNode 11 72 10 [3,1,0,9,6,7,8,2,0,5] [] [] t99313 = true := by
  decide +kernel
def t99312 : CertTree := (.conflictDup 1 3 6 8)
theorem t99312_ok : checkTreeNode 11 72 10 [3,1,9,0,6,7,8,2,0,5] [] [] t99312 = true := by
  decide +kernel
def t99311 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t99311_ok : checkTreeNode 11 72 10 [3,1,0,0,6,7,8,2,0,5] [9] [] t99311 = true := by
  decide +kernel
def t99310 : CertTree := (.conflictDup 3 5 8 10)
theorem t99310_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,0,2,9,5] [] [] t99310 = true := by
  decide +kernel
def t99309 : CertTree := (.branch false t138137 [(2,t138138),(8,t138139)])
theorem t99309_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,9,2,0,5] [] [] t99309 = true := by
  dsimp only [t99309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138137_ok,t138138_ok,t138139_ok]
  decide +kernel
def t99308 : CertTree := (.conflictDup 0 3 4 6)
theorem t99308_ok : checkTreeNode 11 72 10 [3,1,9,8,6,7,0,2,0,5] [] [] t99308 = true := by
  decide +kernel
def t99307 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99307_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,0,2,0,5] [9] [] t99307 = true := by
  decide +kernel
def t99306 : CertTree := (.branch false t138133 [(3,t138134),(6,t138135),(8,t138136)])
theorem t99306_ok : checkTreeNode 11 72 10 [3,1,8,0,6,7,0,2,0,5] [] [] t99306 = true := by
  dsimp only [t99306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138133_ok,t138134_ok,t138135_ok,t138136_ok]
  decide +kernel
def t99305 : CertTree := (.advance 6 8 t138132)
theorem t99305_ok : checkTreeNode 11 72 10 [3,1,0,7,6,0,8,2,9,5] [] [] t99305 = true := by
  dsimp only [t99305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138132_ok]
  decide +kernel
def t99304 : CertTree := (.advance 6 8 t138131)
theorem t99304_ok : checkTreeNode 11 72 10 [3,1,0,7,6,9,8,2,0,5] [] [] t99304 = true := by
  dsimp only [t99304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138131_ok]
  decide +kernel
def t99303 : CertTree := (.conflictDup 1 3 6 8)
theorem t99303_ok : checkTreeNode 11 72 10 [3,1,9,7,6,0,8,2,0,5] [] [] t99303 = true := by
  decide +kernel
def t99302 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99302_ok : checkTreeNode 11 72 10 [3,1,0,7,6,0,8,2,0,5] [9] [] t99302 = true := by
  decide +kernel
def t99301 : CertTree := (.conflictDup 4 6 8 10)
theorem t99301_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,0,2,9,5] [] [] t99301 = true := by
  decide +kernel
def t99300 : CertTree := (.branch false t138128 [(2,t138129),(8,t138130)])
theorem t99300_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,9,2,0,5] [] [] t99300 = true := by
  dsimp only [t99300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138128_ok,t138129_ok,t138130_ok]
  decide +kernel
def t99299 : CertTree := (.conflictDup 0 3 3 5)
theorem t99299_ok : checkTreeNode 11 72 10 [3,1,9,7,6,8,0,2,0,5] [] [] t99299 = true := by
  decide +kernel
def t99298 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99298_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,0,2,0,5] [9] [] t99298 = true := by
  decide +kernel
def t99297 : CertTree := (.conflictDup 0 3 7 9)
theorem t99297_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,0,2,9,5] [] [] t99297 = true := by
  decide +kernel
def t99296 : CertTree := (.conflictDup 0 3 6 8)
theorem t99296_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,9,2,0,5] [] [] t99296 = true := by
  decide +kernel
def t99295 : CertTree := (.branch false t138124 [(3,t138125),(6,t138126),(8,t138127)])
theorem t99295_ok : checkTreeNode 11 72 10 [3,1,7,0,6,9,0,2,0,5] [] [] t99295 = true := by
  dsimp only [t99295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138124_ok,t138125_ok,t138126_ok,t138127_ok]
  decide +kernel
def t99294 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t99294_ok : checkTreeNode 11 72 10 [3,1,7,9,6,0,0,2,0,5] [] [] t99294 = true := by
  decide +kernel
def t99293 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t99293_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,0,2,0,5] [9] [] t99293 = true := by
  decide +kernel
def t99292 : CertTree := (.branch false t138120 [(2,t138121),(4,t138122),(6,t138123)])
theorem t99292_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,0,2,7,5] [] [] t99292 = true := by
  dsimp only [t99292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138120_ok,t138121_ok,t138122_ok,t138123_ok]
  decide +kernel
def t99291 : CertTree := (.branch false t138116 [(2,t138117),(4,t138118),(8,t138119)])
theorem t99291_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,7,2,0,5] [] [] t99291 = true := by
  dsimp only [t99291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138116_ok,t138117_ok,t138118_ok,t138119_ok]
  decide +kernel
def t99290 : CertTree := (.branch false t138112 [(2,t138113),(5,t138114),(8,t138115)])
theorem t99290_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,7,2,0,5] [] [] t99290 = true := by
  dsimp only [t99290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138112_ok,t138113_ok,t138114_ok,t138115_ok]
  decide +kernel
def t99289 : CertTree := (.advance 7 9 t138111)
theorem t99289_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,9,2,8,5] [] [] t99289 = true := by
  dsimp only [t99289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138111_ok]
  decide +kernel
def t99288 : CertTree := (.conflictDup 3 5 7 10)
theorem t99288_ok : checkTreeNode 11 72 10 [3,1,0,6,9,7,0,2,8,5] [] [] t99288 = true := by
  decide +kernel
def t99287 : CertTree := (.conflictDup 0 3 8 10)
theorem t99287_ok : checkTreeNode 11 72 10 [3,1,9,6,0,7,0,2,8,5] [] [] t99287 = true := by
  decide +kernel
def t99286 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99286_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,0,2,8,5] [9] [] t99286 = true := by
  decide +kernel
def t99285 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t99285_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,8,2,9,5] [] [] t99285 = true := by
  decide +kernel
def t99284 : CertTree := (.conflictDup 3 5 5 7)
theorem t99284_ok : checkTreeNode 11 72 10 [3,1,0,6,9,7,8,2,0,5] [] [] t99284 = true := by
  decide +kernel
def t99283 : CertTree := (.conflictDup 1 3 6 8)
theorem t99283_ok : checkTreeNode 11 72 10 [3,1,9,6,0,7,8,2,0,5] [] [] t99283 = true := by
  decide +kernel
def t99282 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t99282_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,8,2,0,5] [9] [] t99282 = true := by
  decide +kernel
def t99281 : CertTree := (.conflictDup 3 5 8 10)
theorem t99281_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,0,2,9,5] [] [] t99281 = true := by
  decide +kernel
def t99280 : CertTree := (.branch false t138108 [(2,t138109),(8,t138110)])
theorem t99280_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,9,2,0,5] [] [] t99280 = true := by
  dsimp only [t99280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138108_ok,t138109_ok,t138110_ok]
  decide +kernel
def t99279 : CertTree := (.conflictDup 2 4 4 6)
theorem t99279_ok : checkTreeNode 11 72 10 [3,1,9,6,8,7,0,2,0,5] [] [] t99279 = true := by
  decide +kernel
def t99278 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99278_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,0,2,0,5] [9] [] t99278 = true := by
  decide +kernel
def t99277 : CertTree := (.advance 6 8 t138107)
theorem t99277_ok : checkTreeNode 11 72 10 [3,1,0,6,7,0,8,2,9,5] [] [] t99277 = true := by
  dsimp only [t99277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138107_ok]
  decide +kernel
def t99276 : CertTree := (.advance 6 8 t138106)
theorem t99276_ok : checkTreeNode 11 72 10 [3,1,0,6,7,9,8,2,0,5] [] [] t99276 = true := by
  dsimp only [t99276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138106_ok]
  decide +kernel
def t99275 : CertTree := (.conflictDup 1 3 6 8)
theorem t99275_ok : checkTreeNode 11 72 10 [3,1,9,6,7,0,8,2,0,5] [] [] t99275 = true := by
  decide +kernel
def t99274 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99274_ok : checkTreeNode 11 72 10 [3,1,0,6,7,0,8,2,0,5] [9] [] t99274 = true := by
  decide +kernel
def t99273 : CertTree := (.branch false t138103 [(2,t138104),(6,t138105)])
theorem t99273_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,0,2,9,5] [] [] t99273 = true := by
  dsimp only [t99273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138103_ok,t138104_ok,t138105_ok]
  decide +kernel
def t99272 : CertTree := (.branch false t138100 [(2,t138101),(8,t138102)])
theorem t99272_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,9,2,0,5] [] [] t99272 = true := by
  dsimp only [t99272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138100_ok,t138101_ok,t138102_ok]
  decide +kernel
def t99271 : CertTree := (.conflictDup 2 4 4 6)
theorem t99271_ok : checkTreeNode 11 72 10 [3,1,9,6,7,8,0,2,0,5] [] [] t99271 = true := by
  decide +kernel
def t99270 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99270_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,0,2,0,5] [9] [] t99270 = true := by
  decide +kernel
def t99269 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t99269_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,0,2,9,5] [] [] t99269 = true := by
  decide +kernel
def t99268 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x99294063182108)] [])
theorem t99268_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,9,2,0,5] [] [] t99268 = true := by
  decide +kernel
def t99267 : CertTree := (.advance 0 3 t138099)
theorem t99267_ok : checkTreeNode 11 72 10 [3,1,6,0,8,9,0,2,0,5] [] [] t99267 = true := by
  dsimp only [t99267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138099_ok]
  decide +kernel
def t99266 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t99266_ok : checkTreeNode 11 72 10 [3,1,6,9,8,0,0,2,0,5] [] [] t99266 = true := by
  decide +kernel
def t99265 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t99265_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,0,2,0,5] [9] [] t99265 = true := by
  decide +kernel
def t61188 : CertTree := (.conflictDup 5 7 7 10)
theorem t61188_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,8,2,7,5] [] [] t61188 = true := by
  decide +kernel
def t61187 : CertTree := (.conflictDup 4 6 7 10)
theorem t61187_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,0,2,7,5] [] [] t61187 = true := by
  decide +kernel
def t61186 : CertTree := (.advance 7 9 t99343)
theorem t61186_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,0,2,7,5] [] [] t61186 = true := by
  dsimp only [t61186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99343_ok]
  decide +kernel
def t61185 : CertTree := (.conflictDup 0 3 8 10)
theorem t61185_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,0,2,7,5] [] [] t61185 = true := by
  decide +kernel
def t61184 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t61184_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,2,7,5] [8] [] t61184 = true := by
  decide +kernel
def t61183 : CertTree := (.conflictDup 4 6 8 10)
theorem t61183_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,0,2,8,5] [] [] t61183 = true := by
  decide +kernel
def t61182 : CertTree := (.branch false t99339 [(2,t99340),(3,t99341),(8,t99342)])
theorem t61182_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,8,2,0,5] [] [] t61182 = true := by
  dsimp only [t61182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99339_ok,t99340_ok,t99341_ok,t99342_ok]
  decide +kernel
def t61181 : CertTree := (.branch false t99335 [(2,t99336),(6,t99337),(8,t99338)])
theorem t61181_ok : checkTreeNode 11 72 9 [3,1,0,8,7,6,0,2,0,5] [] [] t61181 = true := by
  dsimp only [t61181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99335_ok,t99336_ok,t99337_ok,t99338_ok]
  decide +kernel
def t61180 : CertTree := (.advance 1 3 t99334)
theorem t61180_ok : checkTreeNode 11 72 9 [3,1,8,0,7,6,0,2,0,5] [] [] t61180 = true := by
  dsimp only [t61180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99334_ok]
  decide +kernel
def t61179 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61179_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,0,2,0,5] [8] [] t61179 = true := by
  decide +kernel
def t61178 : CertTree := (.branch false t99330 [(2,t99331),(4,t99332),(6,t99333)])
theorem t61178_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,0,2,8,5] [] [] t61178 = true := by
  dsimp only [t61178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99330_ok,t99331_ok,t99332_ok,t99333_ok]
  decide +kernel
def t61177 : CertTree := (.branch false t99326 [(2,t99327),(4,t99328),(8,t99329)])
theorem t61177_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,8,2,0,5] [] [] t61177 = true := by
  dsimp only [t61177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99326_ok,t99327_ok,t99328_ok,t99329_ok]
  decide +kernel
def t61176 : CertTree := (.branch false t99322 [(2,t99323),(6,t99324),(8,t99325)])
theorem t61176_ok : checkTreeNode 11 72 9 [3,1,0,7,8,6,0,2,0,5] [] [] t61176 = true := by
  dsimp only [t61176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99322_ok,t99323_ok,t99324_ok,t99325_ok]
  decide +kernel
def t61175 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61175_ok : checkTreeNode 11 72 9 [3,1,8,7,0,6,0,2,0,5] [] [] t61175 = true := by
  decide +kernel
def t61174 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61174_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,0,2,0,5] [8] [] t61174 = true := by
  decide +kernel
def t61173 : CertTree := (.branch false t99317 [(3,t99318),(4,t99319),(6,t99320),(8,t99321)])
theorem t61173_ok : checkTreeNode 11 72 9 [3,1,7,0,0,6,0,2,0,5] [] [] t61173 = true := by
  dsimp only [t61173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99317_ok,t99318_ok,t99319_ok,t99320_ok,t99321_ok]
  decide +kernel
def t61172 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t61172_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,8,2,7,5] [] [] t61172 = true := by
  decide +kernel
def t61171 : CertTree := (.conflictDup 4 6 7 10)
theorem t61171_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,0,2,7,5] [] [] t61171 = true := by
  decide +kernel
def t61170 : CertTree := (.conflictDup 3 5 7 10)
theorem t61170_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,0,2,7,5] [] [] t61170 = true := by
  decide +kernel
def t61169 : CertTree := (.conflictDup 0 3 8 10)
theorem t61169_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,0,2,7,5] [] [] t61169 = true := by
  decide +kernel
def t61168 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t61168_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,2,7,5] [8] [] t61168 = true := by
  decide +kernel
def t61167 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t61167_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,7,2,8,5] [] [] t61167 = true := by
  decide +kernel
def t61166 : CertTree := (.advance 6 8 t99316)
theorem t61166_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,7,2,0,5] [] [] t61166 = true := by
  dsimp only [t61166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99316_ok]
  decide +kernel
def t61165 : CertTree := (.advance 6 8 t99315)
theorem t61165_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,7,2,0,5] [] [] t61165 = true := by
  dsimp only [t61165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99315_ok]
  decide +kernel
def t61164 : CertTree := (.conflictDup 1 3 6 8)
theorem t61164_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,7,2,0,5] [] [] t61164 = true := by
  decide +kernel
def t61163 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t61163_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,7,2,0,5] [8] [] t61163 = true := by
  decide +kernel
def t61162 : CertTree := (.conflictDup 4 6 8 10)
theorem t61162_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,0,2,8,5] [] [] t61162 = true := by
  decide +kernel
def t61161 : CertTree := (.branch false t99311 [(2,t99312),(3,t99313),(8,t99314)])
theorem t61161_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,8,2,0,5] [] [] t61161 = true := by
  dsimp only [t61161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99311_ok,t99312_ok,t99313_ok,t99314_ok]
  decide +kernel
def t61160 : CertTree := (.branch false t99307 [(2,t99308),(6,t99309),(8,t99310)])
theorem t61160_ok : checkTreeNode 11 72 9 [3,1,0,8,6,7,0,2,0,5] [] [] t61160 = true := by
  dsimp only [t61160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99307_ok,t99308_ok,t99309_ok,t99310_ok]
  decide +kernel
def t61159 : CertTree := (.advance 1 3 t99306)
theorem t61159_ok : checkTreeNode 11 72 9 [3,1,8,0,6,7,0,2,0,5] [] [] t61159 = true := by
  dsimp only [t61159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99306_ok]
  decide +kernel
def t61158 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61158_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,0,2,0,5] [8] [] t61158 = true := by
  decide +kernel
def t61157 : CertTree := (.conflictDup 3 5 8 10)
theorem t61157_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,0,2,8,5] [] [] t61157 = true := by
  decide +kernel
def t61156 : CertTree := (.branch false t99302 [(2,t99303),(5,t99304),(8,t99305)])
theorem t61156_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,8,2,0,5] [] [] t61156 = true := by
  dsimp only [t61156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99302_ok,t99303_ok,t99304_ok,t99305_ok]
  decide +kernel
def t61155 : CertTree := (.branch false t99298 [(2,t99299),(6,t99300),(8,t99301)])
theorem t61155_ok : checkTreeNode 11 72 9 [3,1,0,7,6,8,0,2,0,5] [] [] t61155 = true := by
  dsimp only [t61155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99298_ok,t99299_ok,t99300_ok,t99301_ok]
  decide +kernel
def t61154 : CertTree := (.dual 10000 [(1081,p 0xa9494154473143188),(270,p 0xa9494134463143188),(541,p 0x54a4a089a318a)] [])
theorem t61154_ok : checkTreeNode 11 72 9 [3,1,8,7,6,0,0,2,0,5] [] [] t61154 = true := by
  decide +kernel
def t61153 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61153_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,0,2,0,5] [8] [] t61153 = true := by
  decide +kernel
def t61152 : CertTree := (.branch false t99293 [(3,t99294),(5,t99295),(6,t99296),(8,t99297)])
theorem t61152_ok : checkTreeNode 11 72 9 [3,1,7,0,6,0,0,2,0,5] [] [] t61152 = true := by
  dsimp only [t61152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99293_ok,t99294_ok,t99295_ok,t99296_ok,t99297_ok]
  decide +kernel
def t61151 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61151_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,8,2,7,5] [] [] t61151 = true := by
  decide +kernel
def t61150 : CertTree := (.advance 7 9 t99292)
theorem t61150_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,0,2,7,5] [] [] t61150 = true := by
  dsimp only [t61150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99292_ok]
  decide +kernel
def t61149 : CertTree := (.conflictDup 3 5 7 10)
theorem t61149_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,0,2,7,5] [] [] t61149 = true := by
  decide +kernel
def t61148 : CertTree := (.conflictDup 0 3 8 10)
theorem t61148_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,0,2,7,5] [] [] t61148 = true := by
  decide +kernel
def t61147 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61147_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,2,7,5] [8] [] t61147 = true := by
  decide +kernel
def t61146 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61146_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,7,2,8,5] [] [] t61146 = true := by
  decide +kernel
def t61145 : CertTree := (.advance 6 8 t99291)
theorem t61145_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,7,2,0,5] [] [] t61145 = true := by
  dsimp only [t61145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99291_ok]
  decide +kernel
def t61144 : CertTree := (.advance 6 8 t99290)
theorem t61144_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,7,2,0,5] [] [] t61144 = true := by
  dsimp only [t61144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99290_ok]
  decide +kernel
def t61143 : CertTree := (.conflictDup 1 3 6 8)
theorem t61143_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,7,2,0,5] [] [] t61143 = true := by
  decide +kernel
def t61142 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t61142_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,7,2,0,5] [8] [] t61142 = true := by
  decide +kernel
def t61141 : CertTree := (.branch false t99286 [(2,t99287),(4,t99288),(6,t99289)])
theorem t61141_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,0,2,8,5] [] [] t61141 = true := by
  dsimp only [t61141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99286_ok,t99287_ok,t99288_ok,t99289_ok]
  decide +kernel
def t61140 : CertTree := (.branch false t99282 [(2,t99283),(4,t99284),(8,t99285)])
theorem t61140_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,8,2,0,5] [] [] t61140 = true := by
  dsimp only [t61140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99282_ok,t99283_ok,t99284_ok,t99285_ok]
  decide +kernel
def t61139 : CertTree := (.branch false t99278 [(2,t99279),(6,t99280),(8,t99281)])
theorem t61139_ok : checkTreeNode 11 72 9 [3,1,0,6,8,7,0,2,0,5] [] [] t61139 = true := by
  dsimp only [t61139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99278_ok,t99279_ok,t99280_ok,t99281_ok]
  decide +kernel
def t61138 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61138_ok : checkTreeNode 11 72 9 [3,1,8,6,0,7,0,2,0,5] [] [] t61138 = true := by
  decide +kernel
def t61137 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61137_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,0,2,0,5] [8] [] t61137 = true := by
  decide +kernel
def t61136 : CertTree := (.conflictDup 3 5 8 10)
theorem t61136_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,0,2,8,5] [] [] t61136 = true := by
  decide +kernel
def t61135 : CertTree := (.branch false t99274 [(2,t99275),(5,t99276),(8,t99277)])
theorem t61135_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,8,2,0,5] [] [] t61135 = true := by
  dsimp only [t61135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99274_ok,t99275_ok,t99276_ok,t99277_ok]
  decide +kernel
def t61134 : CertTree := (.branch false t99270 [(2,t99271),(6,t99272),(8,t99273)])
theorem t61134_ok : checkTreeNode 11 72 9 [3,1,0,6,7,8,0,2,0,5] [] [] t61134 = true := by
  dsimp only [t61134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99270_ok,t99271_ok,t99272_ok,t99273_ok]
  decide +kernel
def t61133 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t61133_ok : checkTreeNode 11 72 9 [3,1,8,6,7,0,0,2,0,5] [] [] t61133 = true := by
  decide +kernel
def t61132 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61132_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,0,2,0,5] [8] [] t61132 = true := by
  decide +kernel
def t61131 : CertTree := (.conflictDup 0 3 7 9)
theorem t61131_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,0,2,8,5] [] [] t61131 = true := by
  decide +kernel
def t61130 : CertTree := (.conflictDup 0 3 6 8)
theorem t61130_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,8,2,0,5] [] [] t61130 = true := by
  decide +kernel
def t61129 : CertTree := (.dual 10001 [(1667,p 0xa94941120e61a58841842082102),(1666,p 0x264a5020e7162108)] [])
theorem t61129_ok : checkTreeNode 11 72 9 [3,1,6,0,0,8,0,2,0,5] [] [] t61129 = true := by
  decide +kernel
def t61128 : CertTree := (.branch false t99265 [(3,t99266),(5,t99267),(6,t99268),(8,t99269)])
theorem t61128_ok : checkTreeNode 11 72 9 [3,1,6,0,8,0,0,2,0,5] [] [] t61128 = true := by
  dsimp only [t61128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99265_ok,t99266_ok,t99267_ok,t99268_ok,t99269_ok]
  decide +kernel
def t61127 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t61127_ok : checkTreeNode 11 72 9 [3,1,6,8,0,0,0,2,0,5] [] [] t61127 = true := by
  decide +kernel
def t61126 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t61126_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,0,2,0,5] [8] [] t61126 = true := by
  decide +kernel
def t31222 : CertTree := (.branch false t61184 [(2,t61185),(3,t61186),(4,t61187),(6,t61188)])
theorem t31222_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,0,2,7,5] [] [] t31222 = true := by
  dsimp only [t31222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61184_ok,t61185_ok,t61186_ok,t61187_ok,t61188_ok]
  decide +kernel
def t31221 : CertTree := (.dual 10002 [(833,p 0xa94940a49c4a4c44d24418820c2),(834,p 0x54a4a04a4e44d24418820c2)] [])
theorem t31221_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,7,2,0,5] [] [] t31221 = true := by
  decide +kernel
def t31220 : CertTree := (.branch false t61179 [(2,t61180),(3,t61181),(6,t61182),(8,t61183)])
theorem t31220_ok : checkTreeNode 11 72 8 [3,1,0,0,7,6,0,2,0,5] [] [] t31220 = true := by
  dsimp only [t31220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61179_ok,t61180_ok,t61181_ok,t61182_ok,t61183_ok]
  decide +kernel
def t31219 : CertTree := (.branch false t61174 [(2,t61175),(4,t61176),(6,t61177),(8,t61178)])
theorem t31219_ok : checkTreeNode 11 72 8 [3,1,0,7,0,6,0,2,0,5] [] [] t31219 = true := by
  dsimp only [t31219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61174_ok,t61175_ok,t61176_ok,t61177_ok,t61178_ok]
  decide +kernel
def t31218 : CertTree := (.advance 1 3 t61173)
theorem t31218_ok : checkTreeNode 11 72 8 [3,1,7,0,0,6,0,2,0,5] [] [] t31218 = true := by
  dsimp only [t31218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61173_ok]
  decide +kernel
def t31217 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t31217_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,0,2,0,5] [7] [] t31217 = true := by
  decide +kernel
def t31216 : CertTree := (.branch false t61168 [(2,t61169),(3,t61170),(5,t61171),(6,t61172)])
theorem t31216_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,0,2,7,5] [] [] t31216 = true := by
  dsimp only [t31216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61168_ok,t61169_ok,t61170_ok,t61171_ok,t61172_ok]
  decide +kernel
def t31215 : CertTree := (.branch false t61163 [(2,t61164),(3,t61165),(5,t61166),(8,t61167)])
theorem t31215_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,7,2,0,5] [] [] t31215 = true := by
  dsimp only [t31215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61163_ok,t61164_ok,t61165_ok,t61166_ok,t61167_ok]
  decide +kernel
def t31214 : CertTree := (.branch false t61158 [(2,t61159),(3,t61160),(6,t61161),(8,t61162)])
theorem t31214_ok : checkTreeNode 11 72 8 [3,1,0,0,6,7,0,2,0,5] [] [] t31214 = true := by
  dsimp only [t31214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61158_ok,t61159_ok,t61160_ok,t61161_ok,t61162_ok]
  decide +kernel
def t31213 : CertTree := (.branch false t61153 [(2,t61154),(5,t61155),(6,t61156),(8,t61157)])
theorem t31213_ok : checkTreeNode 11 72 8 [3,1,0,7,6,0,0,2,0,5] [] [] t31213 = true := by
  dsimp only [t31213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61153_ok,t61154_ok,t61155_ok,t61156_ok,t61157_ok]
  decide +kernel
def t31212 : CertTree := (.advance 1 3 t61152)
theorem t31212_ok : checkTreeNode 11 72 8 [3,1,7,0,6,0,0,2,0,5] [] [] t31212 = true := by
  dsimp only [t31212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61152_ok]
  decide +kernel
def t31211 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t31211_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,0,2,0,5] [7] [] t31211 = true := by
  decide +kernel
def t31210 : CertTree := (.branch false t61147 [(2,t61148),(4,t61149),(5,t61150),(6,t61151)])
theorem t31210_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,0,2,7,5] [] [] t31210 = true := by
  dsimp only [t31210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61147_ok,t61148_ok,t61149_ok,t61150_ok,t61151_ok]
  decide +kernel
def t31209 : CertTree := (.branch false t61142 [(2,t61143),(4,t61144),(5,t61145),(8,t61146)])
theorem t31209_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,7,2,0,5] [] [] t31209 = true := by
  dsimp only [t31209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61142_ok,t61143_ok,t61144_ok,t61145_ok,t61146_ok]
  decide +kernel
def t31208 : CertTree := (.branch false t61137 [(2,t61138),(4,t61139),(6,t61140),(8,t61141)])
theorem t31208_ok : checkTreeNode 11 72 8 [3,1,0,6,0,7,0,2,0,5] [] [] t31208 = true := by
  dsimp only [t31208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61137_ok,t61138_ok,t61139_ok,t61140_ok,t61141_ok]
  decide +kernel
def t31207 : CertTree := (.branch false t61132 [(2,t61133),(5,t61134),(6,t61135),(8,t61136)])
theorem t31207_ok : checkTreeNode 11 72 8 [3,1,0,6,7,0,0,2,0,5] [] [] t31207 = true := by
  dsimp only [t31207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61132_ok,t61133_ok,t61134_ok,t61135_ok,t61136_ok]
  decide +kernel
def t31206 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t31206_ok : checkTreeNode 11 72 8 [3,1,7,6,0,0,0,2,0,5] [] [] t31206 = true := by
  decide +kernel
def t31205 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t31205_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,0,2,0,5] [7] [] t31205 = true := by
  decide +kernel
def t31204 : CertTree := (.branch false t61126 [(3,t61127),(4,t61128),(5,t61129),(6,t61130),(8,t61131)])
theorem t31204_ok : checkTreeNode 11 72 8 [3,1,6,0,0,0,0,2,0,5] [] [] t31204 = true := by
  dsimp only [t31204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61126_ok,t61127_ok,t61128_ok,t61129_ok,t61130_ok,t61131_ok]
  decide +kernel
def t13070 : CertTree := (.branch false t31217 [(2,t31218),(3,t31219),(4,t31220),(6,t31221),(8,t31222)])
theorem t13070_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,0,2,0,5] [] [] t13070 = true := by
  dsimp only [t13070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31217_ok,t31218_ok,t31219_ok,t31220_ok,t31221_ok,t31222_ok]
  decide +kernel
def t13069 : CertTree := (.branch false t31211 [(2,t31212),(3,t31213),(5,t31214),(6,t31215),(8,t31216)])
theorem t13069_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,0,2,0,5] [] [] t13069 = true := by
  dsimp only [t13069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31211_ok,t31212_ok,t31213_ok,t31214_ok,t31215_ok,t31216_ok]
  decide +kernel
def t13068 : CertTree := (.branch false t31205 [(2,t31206),(4,t31207),(5,t31208),(6,t31209),(8,t31210)])
theorem t13068_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,0,2,0,5] [] [] t13068 = true := by
  dsimp only [t13068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31205_ok,t31206_ok,t31207_ok,t31208_ok,t31209_ok,t31210_ok]
  decide +kernel
def t13067 : CertTree := (.advance 1 3 t31204)
theorem t13067_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,0,2,0,5] [] [] t13067 = true := by
  dsimp only [t13067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31204_ok]
  decide +kernel
end Pure11L72
