import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230427 : CertTree := (.conflictDup 1 4 6 10)
theorem t230427_ok : checkTreeNode 11 72 19 [1,3,18,7,6,8,11,5,10,2] [9] [] t230427 = true := by
  decide +kernel
def t230426 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230426_ok : checkTreeNode 11 72 19 [1,3,0,7,6,8,11,5,10,2] [18,9] [] t230426 = true := by
  decide +kernel
def t230023 : CertTree := (.branch false t230426 [(2,t230427)])
theorem t230023_ok : checkTreeNode 11 72 18 [1,3,0,7,6,8,11,5,10,2] [9] [] t230023 = true := by
  dsimp only [t230023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230426_ok,t230427_ok]
  decide +kernel
def t229061 : CertTree := (.advance 7 10 t230023)
theorem t229061_ok : checkTreeNode 11 72 17 [1,3,0,7,6,8,11,5,10,2] [9] [] t229061 = true := by
  dsimp only [t229061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230023_ok]
  decide +kernel
def t226848 : CertTree := (.conflictDup 2 5 5 10)
theorem t226848_ok : checkTreeNode 11 72 16 [1,3,15,11,6,10,8,5,7,2] [] [] t226848 = true := by
  decide +kernel
def t226847 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226847_ok : checkTreeNode 11 72 16 [1,3,0,11,6,10,8,5,7,2] [15] [] t226847 = true := by
  decide +kernel
def t226846 : CertTree := (.conflictDup 2 5 5 9)
theorem t226846_ok : checkTreeNode 11 72 16 [1,3,15,10,6,11,8,5,7,2] [] [] t226846 = true := by
  decide +kernel
def t226845 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t226845_ok : checkTreeNode 11 72 16 [1,3,0,10,6,11,8,5,7,2] [15] [] t226845 = true := by
  decide +kernel
def t226844 : CertTree := (.advance 6 8 t229061)
theorem t226844_ok : checkTreeNode 11 72 16 [1,3,0,7,6,8,11,5,10,2] [9] [] t226844 = true := by
  dsimp only [t226844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229061_ok]
  decide +kernel
def t222599 : CertTree := (.branch false t226847 [(2,t226848)])
theorem t222599_ok : checkTreeNode 11 72 15 [1,3,0,11,6,10,8,5,7,2] [] [] t222599 = true := by
  dsimp only [t222599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226847_ok,t226848_ok]
  decide +kernel
def t222598 : CertTree := (.branch false t226845 [(2,t226846)])
theorem t222598_ok : checkTreeNode 11 72 15 [1,3,0,10,6,11,8,5,7,2] [] [] t222598 = true := by
  dsimp only [t222598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226845_ok,t226846_ok]
  decide +kernel
def t222597 : CertTree := (.advance 7 9 t226844)
theorem t222597_ok : checkTreeNode 11 72 15 [1,3,0,7,6,8,11,5,10,2] [9] [] t222597 = true := by
  dsimp only [t222597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226844_ok]
  decide +kernel
def t212691 : CertTree := (.conflictDup 1 4 6 10)
theorem t212691_ok : checkTreeNode 11 72 14 [1,3,13,8,11,6,10,5,7,2] [] [] t212691 = true := by
  decide +kernel
def t212690 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t212690_ok : checkTreeNode 11 72 14 [1,3,0,8,11,6,10,5,7,2] [13] [] t212690 = true := by
  decide +kernel
def t212689 : CertTree := (.conflictDup 3 5 6 8)
theorem t212689_ok : checkTreeNode 11 72 14 [1,3,0,8,10,6,13,5,7,2] [11] [] t212689 = true := by
  decide +kernel
def t212688 : CertTree := (.conflictDup 1 3 4 6)
theorem t212688_ok : checkTreeNode 11 72 14 [1,3,13,8,10,6,0,5,7,2] [11] [] t212688 = true := by
  decide +kernel
def t212687 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212687_ok : checkTreeNode 11 72 14 [1,3,0,8,10,6,0,5,7,2] [13,11] [] t212687 = true := by
  decide +kernel
def t212686 : CertTree := (.advance 7 10 t222599)
theorem t212686_ok : checkTreeNode 11 72 14 [1,3,0,11,6,10,8,5,7,2] [] [] t212686 = true := by
  dsimp only [t212686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222599_ok]
  decide +kernel
def t212685 : CertTree := (.advance 7 10 t222598)
theorem t212685_ok : checkTreeNode 11 72 14 [1,3,0,10,6,11,8,5,7,2] [] [] t212685 = true := by
  dsimp only [t212685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222598_ok]
  decide +kernel
def t212684 : CertTree := (.advance 4 6 t222597)
theorem t212684_ok : checkTreeNode 11 72 14 [1,3,0,7,6,8,11,5,10,2] [9] [] t212684 = true := by
  dsimp only [t212684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222597_ok]
  decide +kernel
def t193093 : CertTree := (.branch false t212690 [(2,t212691)])
theorem t193093_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,10,5,7,2] [] [] t193093 = true := by
  dsimp only [t193093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212690_ok,t212691_ok]
  decide +kernel
def t193092 : CertTree := (.branch false t212687 [(2,t212688),(6,t212689)])
theorem t193092_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,0,5,7,2] [11] [] t193092 = true := by
  dsimp only [t193092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212687_ok,t212688_ok,t212689_ok]
  decide +kernel
def t193091 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t193091_ok : checkTreeNode 11 72 13 [1,3,0,8,7,6,12,5,9,2] [10] [] t193091 = true := by
  decide +kernel
def t193090 : CertTree := (.conflictDup 0 3 7 10)
theorem t193090_ok : checkTreeNode 11 72 13 [1,3,12,8,7,6,0,5,9,2] [10] [] t193090 = true := by
  decide +kernel
def t193089 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193089_ok : checkTreeNode 11 72 13 [1,3,0,8,7,6,0,5,9,2] [12,10] [] t193089 = true := by
  decide +kernel
def t193088 : CertTree := (.conflictDup 4 6 6 8)
theorem t193088_ok : checkTreeNode 11 72 13 [1,3,0,7,11,6,12,5,8,2] [9] [] t193088 = true := by
  decide +kernel
def t193087 : CertTree := (.conflictDup 1 3 7 10)
theorem t193087_ok : checkTreeNode 11 72 13 [1,3,12,7,11,6,0,5,8,2] [9] [] t193087 = true := by
  decide +kernel
def t193086 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193086_ok : checkTreeNode 11 72 13 [1,3,0,7,11,6,0,5,8,2] [12,9] [] t193086 = true := by
  decide +kernel
def t193085 : CertTree := (.conflictDup 5 7 8 10)
theorem t193085_ok : checkTreeNode 11 72 13 [1,3,7,0,9,6,8,5,12,2] [] [] t193085 = true := by
  decide +kernel
def t193084 : CertTree := (.conflictDup 2 4 5 8)
theorem t193084_ok : checkTreeNode 11 72 13 [1,3,7,12,9,6,8,5,0,2] [] [] t193084 = true := by
  decide +kernel
def t193083 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t193083_ok : checkTreeNode 11 72 13 [1,3,7,0,9,6,8,5,0,2] [12] [] t193083 = true := by
  decide +kernel
def t193082 : CertTree := (.conflictDup 4 6 8 10)
theorem t193082_ok : checkTreeNode 11 72 13 [1,3,7,9,8,6,0,5,12,2] [] [] t193082 = true := by
  decide +kernel
def t193081 : CertTree := (.conflictDup 3 5 6 8)
theorem t193081_ok : checkTreeNode 11 72 13 [1,3,7,9,8,6,12,5,0,2] [] [] t193081 = true := by
  decide +kernel
def t193080 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193080_ok : checkTreeNode 11 72 13 [1,3,7,9,8,6,0,5,0,2] [12] [] t193080 = true := by
  decide +kernel
def t193079 : CertTree := (.advance 6 8 t212686)
theorem t193079_ok : checkTreeNode 11 72 13 [1,3,0,11,6,10,8,5,7,2] [] [] t193079 = true := by
  dsimp only [t193079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212686_ok]
  decide +kernel
def t193078 : CertTree := (.advance 6 8 t212685)
theorem t193078_ok : checkTreeNode 11 72 13 [1,3,0,10,6,11,8,5,7,2] [] [] t193078 = true := by
  dsimp only [t193078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212685_ok]
  decide +kernel
def t193077 : CertTree := (.advance 3 5 t212684)
theorem t193077_ok : checkTreeNode 11 72 13 [1,3,0,7,6,8,11,5,10,2] [9] [] t193077 = true := by
  dsimp only [t193077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212684_ok]
  decide +kernel
def t193076 : CertTree := (.conflictDup 5 7 7 9)
theorem t193076_ok : checkTreeNode 11 72 13 [1,3,7,0,6,9,8,5,12,2] [] [] t193076 = true := by
  decide +kernel
def t193075 : CertTree := (.conflictDup 1 4 5 8)
theorem t193075_ok : checkTreeNode 11 72 13 [1,3,7,12,6,9,8,5,0,2] [] [] t193075 = true := by
  decide +kernel
def t193074 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193074_ok : checkTreeNode 11 72 13 [1,3,7,0,6,9,8,5,0,2] [12] [] t193074 = true := by
  decide +kernel
def t193073 : CertTree := (.conflictDup 1 4 7 10)
theorem t193073_ok : checkTreeNode 11 72 13 [1,3,7,9,6,0,8,5,12,2] [] [] t193073 = true := by
  decide +kernel
def t193072 : CertTree := (.conflictDup 1 5 5 8)
theorem t193072_ok : checkTreeNode 11 72 13 [1,3,7,9,6,12,8,5,0,2] [] [] t193072 = true := by
  decide +kernel
def t193071 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t193071_ok : checkTreeNode 11 72 13 [1,3,7,9,6,0,8,5,0,2] [12] [] t193071 = true := by
  decide +kernel
def t193070 : CertTree := (.conflictDup 4 6 8 10)
theorem t193070_ok : checkTreeNode 11 72 13 [1,3,7,9,6,8,0,5,12,2] [] [] t193070 = true := by
  decide +kernel
def t193069 : CertTree := (.conflictDup 1 5 5 8)
theorem t193069_ok : checkTreeNode 11 72 13 [1,3,7,9,6,8,12,5,0,2] [] [] t193069 = true := by
  decide +kernel
def t193068 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193068_ok : checkTreeNode 11 72 13 [1,3,7,9,6,8,0,5,0,2] [12] [] t193068 = true := by
  decide +kernel
def t164046 : CertTree := (.advance 7 9 t193093)
theorem t164046_ok : checkTreeNode 11 72 12 [1,3,0,8,11,6,10,5,7,2] [] [] t164046 = true := by
  dsimp only [t164046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193093_ok]
  decide +kernel
def t164045 : CertTree := (.conflictDup 1 3 7 10)
theorem t164045_ok : checkTreeNode 11 72 12 [1,3,11,8,0,6,10,5,7,2] [] [] t164045 = true := by
  decide +kernel
def t164044 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t164044_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,10,5,7,2] [11] [] t164044 = true := by
  decide +kernel
def t164043 : CertTree := (.conflictDup 4 6 6 8)
theorem t164043_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,11,5,7,2] [] [] t164043 = true := by
  decide +kernel
def t164042 : CertTree := (.conflictDup 1 3 7 10)
theorem t164042_ok : checkTreeNode 11 72 12 [1,3,11,8,10,6,0,5,7,2] [] [] t164042 = true := by
  decide +kernel
def t164041 : CertTree := (.advance 7 9 t193092)
theorem t164041_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,0,5,7,2] [11] [] t164041 = true := by
  dsimp only [t164041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193092_ok]
  decide +kernel
def t164040 : CertTree := (.branch false t193089 [(2,t193090),(6,t193091)])
theorem t164040_ok : checkTreeNode 11 72 12 [1,3,0,8,7,6,0,5,9,2] [10] [] t164040 = true := by
  dsimp only [t164040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193089_ok,t193090_ok,t193091_ok]
  decide +kernel
def t164039 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t164039_ok : checkTreeNode 11 72 12 [1,3,0,7,0,6,11,5,8,2] [9] [] t164039 = true := by
  decide +kernel
def t164038 : CertTree := (.branch false t193086 [(2,t193087),(6,t193088)])
theorem t164038_ok : checkTreeNode 11 72 12 [1,3,0,7,11,6,0,5,8,2] [9] [] t164038 = true := by
  dsimp only [t164038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193086_ok,t193087_ok,t193088_ok]
  decide +kernel
def t164037 : CertTree := (.conflictDup 0 3 7 10)
theorem t164037_ok : checkTreeNode 11 72 12 [1,3,11,7,0,6,0,5,8,2] [9] [] t164037 = true := by
  decide +kernel
def t164036 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164036_ok : checkTreeNode 11 72 12 [1,3,0,7,0,6,0,5,8,2] [11,9] [] t164036 = true := by
  decide +kernel
def t164035 : CertTree := (.branch false t193083 [(3,t193084),(8,t193085)])
theorem t164035_ok : checkTreeNode 11 72 12 [1,3,7,0,9,6,8,5,0,2] [] [] t164035 = true := by
  dsimp only [t164035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193083_ok,t193084_ok,t193085_ok]
  decide +kernel
def t164034 : CertTree := (.branch false t193080 [(6,t193081),(8,t193082)])
theorem t164034_ok : checkTreeNode 11 72 12 [1,3,7,9,8,6,0,5,0,2] [] [] t164034 = true := by
  dsimp only [t164034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193080_ok,t193081_ok,t193082_ok]
  decide +kernel
def t164033 : CertTree := (.advance 7 9 t193079)
theorem t164033_ok : checkTreeNode 11 72 12 [1,3,0,11,6,10,8,5,7,2] [] [] t164033 = true := by
  dsimp only [t164033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193079_ok]
  decide +kernel
def t164032 : CertTree := (.conflictDup 1 3 7 10)
theorem t164032_ok : checkTreeNode 11 72 12 [1,3,11,0,6,10,8,5,7,2] [] [] t164032 = true := by
  decide +kernel
def t164031 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x1618c6),(1,p 0x1218c6)] [])
theorem t164031_ok : checkTreeNode 11 72 12 [1,3,0,0,6,10,8,5,7,2] [11] [] t164031 = true := by
  decide +kernel
def t164030 : CertTree := (.advance 7 9 t193078)
theorem t164030_ok : checkTreeNode 11 72 12 [1,3,0,10,6,11,8,5,7,2] [] [] t164030 = true := by
  dsimp only [t164030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193078_ok]
  decide +kernel
def t164029 : CertTree := (.conflictDup 1 3 7 10)
theorem t164029_ok : checkTreeNode 11 72 12 [1,3,11,10,6,0,8,5,7,2] [] [] t164029 = true := by
  decide +kernel
def t164028 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t164028_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,8,5,7,2] [11] [] t164028 = true := by
  decide +kernel
def t164027 : CertTree := (.dual 5 [(1,p 0x1c318818c2),(2,p 0x18c6)] [])
theorem t164027_ok : checkTreeNode 11 72 12 [1,3,0,8,6,7,11,5,10,2] [9] [] t164027 = true := by
  decide +kernel
def t164026 : CertTree := (.conflictDup 0 3 7 9)
theorem t164026_ok : checkTreeNode 11 72 12 [1,3,11,8,6,7,0,5,10,2] [9] [] t164026 = true := by
  decide +kernel
def t164025 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164025_ok : checkTreeNode 11 72 12 [1,3,0,8,6,7,0,5,10,2] [11,9] [] t164025 = true := by
  decide +kernel
def t164024 : CertTree := (.conflictDup 4 6 8 10)
theorem t164024_ok : checkTreeNode 11 72 12 [1,3,0,8,6,7,10,5,11,2] [9] [] t164024 = true := by
  decide +kernel
def t164023 : CertTree := (.conflictDup 0 3 6 8)
theorem t164023_ok : checkTreeNode 11 72 12 [1,3,11,8,6,7,10,5,0,2] [9] [] t164023 = true := by
  decide +kernel
def t164022 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t164022_ok : checkTreeNode 11 72 12 [1,3,0,8,6,7,10,5,0,2] [11,9] [] t164022 = true := by
  decide +kernel
def t164021 : CertTree := (.advance 8 10 t193077)
theorem t164021_ok : checkTreeNode 11 72 12 [1,3,0,7,6,8,11,5,10,2] [9] [] t164021 = true := by
  dsimp only [t164021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193077_ok]
  decide +kernel
def t164020 : CertTree := (.conflictDup 0 3 7 9)
theorem t164020_ok : checkTreeNode 11 72 12 [1,3,11,7,6,8,0,5,10,2] [9] [] t164020 = true := by
  decide +kernel
def t164019 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164019_ok : checkTreeNode 11 72 12 [1,3,0,7,6,8,0,5,10,2] [11,9] [] t164019 = true := by
  decide +kernel
def t164018 : CertTree := (.conflictDup 3 5 8 10)
theorem t164018_ok : checkTreeNode 11 72 12 [1,3,0,7,6,8,10,5,11,2] [9] [] t164018 = true := by
  decide +kernel
def t164017 : CertTree := (.conflictDup 0 3 6 8)
theorem t164017_ok : checkTreeNode 11 72 12 [1,3,11,7,6,8,10,5,0,2] [9] [] t164017 = true := by
  decide +kernel
def t164016 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t164016_ok : checkTreeNode 11 72 12 [1,3,0,7,6,8,10,5,0,2] [11,9] [] t164016 = true := by
  decide +kernel
def t164015 : CertTree := (.conflictDup 4 6 7 10)
theorem t164015_ok : checkTreeNode 11 72 12 [1,3,0,7,6,11,9,5,10,2] [8] [] t164015 = true := by
  decide +kernel
def t164014 : CertTree := (.conflictDup 0 3 7 9)
theorem t164014_ok : checkTreeNode 11 72 12 [1,3,11,7,6,0,9,5,10,2] [8] [] t164014 = true := by
  decide +kernel
def t164013 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164013_ok : checkTreeNode 11 72 12 [1,3,0,7,6,0,9,5,10,2] [11,8] [] t164013 = true := by
  decide +kernel
def t164012 : CertTree := (.conflictDup 3 5 8 10)
theorem t164012_ok : checkTreeNode 11 72 12 [1,3,0,7,6,10,9,5,11,2] [8] [] t164012 = true := by
  decide +kernel
def t164011 : CertTree := (.conflictDup 1 3 6 8)
theorem t164011_ok : checkTreeNode 11 72 12 [1,3,11,7,6,10,9,5,0,2] [8] [] t164011 = true := by
  decide +kernel
def t164010 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t164010_ok : checkTreeNode 11 72 12 [1,3,0,7,6,10,9,5,0,2] [11,8] [] t164010 = true := by
  decide +kernel
def t164009 : CertTree := (.branch false t193074 [(3,t193075),(8,t193076)])
theorem t164009_ok : checkTreeNode 11 72 12 [1,3,7,0,6,9,8,5,0,2] [] [] t164009 = true := by
  dsimp only [t164009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193074_ok,t193075_ok,t193076_ok]
  decide +kernel
def t164008 : CertTree := (.branch false t193071 [(5,t193072),(8,t193073)])
theorem t164008_ok : checkTreeNode 11 72 12 [1,3,7,9,6,0,8,5,0,2] [] [] t164008 = true := by
  dsimp only [t164008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193071_ok,t193072_ok,t193073_ok]
  decide +kernel
def t164007 : CertTree := (.branch false t193068 [(6,t193069),(8,t193070)])
theorem t164007_ok : checkTreeNode 11 72 12 [1,3,7,9,6,8,0,5,0,2] [] [] t164007 = true := by
  dsimp only [t164007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193068_ok,t193069_ok,t193070_ok]
  decide +kernel
def t127575 : CertTree := (.branch false t164044 [(2,t164045),(4,t164046)])
theorem t127575_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,10,5,7,2] [] [] t127575 = true := by
  dsimp only [t127575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164044_ok,t164045_ok,t164046_ok]
  decide +kernel
def t127574 : CertTree := (.branch false t164041 [(2,t164042),(6,t164043)])
theorem t127574_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,0,5,7,2] [] [] t127574 = true := by
  dsimp only [t127574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164041_ok,t164042_ok,t164043_ok]
  decide +kernel
def t127573 : CertTree := (.conflictDup 0 3 7 10)
theorem t127573_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,0,5,7,2] [] [] t127573 = true := by
  decide +kernel
def t127572 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t127572_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,0,5,7,2] [10] [] t127572 = true := by
  decide +kernel
def t127571 : CertTree := (.conflictDup 6 8 8 10)
theorem t127571_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,7,5,10,2] [] [] t127571 = true := by
  decide +kernel
def t127570 : CertTree := (.conflictDup 1 3 5 7)
theorem t127570_ok : checkTreeNode 11 72 11 [1,3,10,9,8,6,7,5,0,2] [] [] t127570 = true := by
  decide +kernel
def t127569 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127569_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,7,5,0,2] [10] [] t127569 = true := by
  decide +kernel
def t127568 : CertTree := (.conflictDup 4 6 7 10)
theorem t127568_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,7,5,9,2] [] [] t127568 = true := by
  decide +kernel
def t127567 : CertTree := (.conflictDup 0 3 7 9)
theorem t127567_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,7,5,9,2] [] [] t127567 = true := by
  decide +kernel
def t127566 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127566_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,7,5,9,2] [10] [] t127566 = true := by
  decide +kernel
def t127565 : CertTree := (.conflictDup 6 8 8 10)
theorem t127565_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,7,5,10,2] [] [] t127565 = true := by
  decide +kernel
def t127564 : CertTree := (.conflictDup 2 4 5 8)
theorem t127564_ok : checkTreeNode 11 72 11 [1,3,10,8,9,6,7,5,0,2] [] [] t127564 = true := by
  decide +kernel
def t127563 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127563_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,7,5,0,2] [10] [] t127563 = true := by
  decide +kernel
def t127562 : CertTree := (.conflictDup 5 7 7 10)
theorem t127562_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,10,5,9,2] [] [] t127562 = true := by
  decide +kernel
def t127561 : CertTree := (.conflictDup 0 3 7 9)
theorem t127561_ok : checkTreeNode 11 72 11 [1,3,10,8,7,6,0,5,9,2] [] [] t127561 = true := by
  decide +kernel
def t127560 : CertTree := (.advance 8 10 t164040)
theorem t127560_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,0,5,9,2] [10] [] t127560 = true := by
  dsimp only [t127560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164040_ok]
  decide +kernel
def t127559 : CertTree := (.conflictDup 3 5 7 9)
theorem t127559_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,0,5,10,2] [9] [] t127559 = true := by
  decide +kernel
def t127558 : CertTree := (.conflictDup 3 5 6 8)
theorem t127558_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,10,5,0,2] [9] [] t127558 = true := by
  decide +kernel
def t127557 : CertTree := (.conflictDup 1 3 4 6)
theorem t127557_ok : checkTreeNode 11 72 11 [1,3,10,8,7,6,0,5,0,2] [9] [] t127557 = true := by
  decide +kernel
def t127556 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127556_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,0,5,0,2] [10,9] [] t127556 = true := by
  decide +kernel
def t127555 : CertTree := (.conflictDup 0 3 8 10)
theorem t127555_ok : checkTreeNode 11 72 11 [1,3,8,0,7,6,9,5,10,2] [] [] t127555 = true := by
  decide +kernel
def t127554 : CertTree := (.conflictDup 0 4 4 7)
theorem t127554_ok : checkTreeNode 11 72 11 [1,3,8,10,7,6,9,5,0,2] [] [] t127554 = true := by
  decide +kernel
def t127553 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t127553_ok : checkTreeNode 11 72 11 [1,3,8,0,7,6,9,5,0,2] [10] [] t127553 = true := by
  decide +kernel
def t127552 : CertTree := (.conflictDup 0 3 8 10)
theorem t127552_ok : checkTreeNode 11 72 11 [1,3,8,9,7,6,0,5,10,2] [] [] t127552 = true := by
  decide +kernel
def t127551 : CertTree := (.conflictDup 0 4 5 8)
theorem t127551_ok : checkTreeNode 11 72 11 [1,3,8,9,7,6,10,5,0,2] [] [] t127551 = true := by
  decide +kernel
def t127550 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127550_ok : checkTreeNode 11 72 11 [1,3,8,9,7,6,0,5,0,2] [10] [] t127550 = true := by
  decide +kernel
def t127549 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t127549_ok : checkTreeNode 11 72 11 [1,3,0,9,7,6,0,5,10,2] [8] [] t127549 = true := by
  decide +kernel
def t127548 : CertTree := (.conflictDup 3 5 5 7)
theorem t127548_ok : checkTreeNode 11 72 11 [1,3,0,9,7,6,10,5,0,2] [8] [] t127548 = true := by
  decide +kernel
def t127547 : CertTree := (.conflictDup 1 3 4 6)
theorem t127547_ok : checkTreeNode 11 72 11 [1,3,10,9,7,6,0,5,0,2] [8] [] t127547 = true := by
  decide +kernel
def t127546 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127546_ok : checkTreeNode 11 72 11 [1,3,0,9,7,6,0,5,0,2] [10,8] [] t127546 = true := by
  decide +kernel
def t127545 : CertTree := (.branch false t164036 [(2,t164037),(4,t164038),(6,t164039)])
theorem t127545_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,0,5,8,2] [9] [] t127545 = true := by
  dsimp only [t127545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164036_ok,t164037_ok,t164038_ok,t164039_ok]
  decide +kernel
def t127544 : CertTree := (.conflictDup 4 6 7 9)
theorem t127544_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,8,5,10,2] [] [] t127544 = true := by
  decide +kernel
def t127543 : CertTree := (.conflictDup 1 3 6 8)
theorem t127543_ok : checkTreeNode 11 72 11 [1,3,10,7,9,6,8,5,0,2] [] [] t127543 = true := by
  decide +kernel
def t127542 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127542_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,8,5,0,2] [10] [] t127542 = true := by
  decide +kernel
def t127541 : CertTree := (.conflictDup 1 3 8 10)
theorem t127541_ok : checkTreeNode 11 72 11 [1,3,9,7,8,6,0,5,10,2] [] [] t127541 = true := by
  decide +kernel
def t127540 : CertTree := (.conflictDup 3 5 6 8)
theorem t127540_ok : checkTreeNode 11 72 11 [1,3,9,7,8,6,10,5,0,2] [] [] t127540 = true := by
  decide +kernel
def t127539 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127539_ok : checkTreeNode 11 72 11 [1,3,9,7,8,6,0,5,0,2] [10] [] t127539 = true := by
  decide +kernel
def t127538 : CertTree := (.conflictDup 3 5 7 9)
theorem t127538_ok : checkTreeNode 11 72 11 [1,3,0,7,8,6,0,5,10,2] [9] [] t127538 = true := by
  decide +kernel
def t127537 : CertTree := (.conflictDup 3 5 6 8)
theorem t127537_ok : checkTreeNode 11 72 11 [1,3,0,7,8,6,10,5,0,2] [9] [] t127537 = true := by
  decide +kernel
def t127536 : CertTree := (.conflictDup 0 3 4 6)
theorem t127536_ok : checkTreeNode 11 72 11 [1,3,10,7,8,6,0,5,0,2] [9] [] t127536 = true := by
  decide +kernel
def t127535 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127535_ok : checkTreeNode 11 72 11 [1,3,0,7,8,6,0,5,0,2] [10,9] [] t127535 = true := by
  decide +kernel
def t127534 : CertTree := (.conflictDup 5 7 7 10)
theorem t127534_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,10,5,9,2] [8] [] t127534 = true := by
  decide +kernel
def t127533 : CertTree := (.conflictDup 4 6 7 10)
theorem t127533_ok : checkTreeNode 11 72 11 [1,3,0,7,10,6,0,5,9,2] [8] [] t127533 = true := by
  decide +kernel
def t127532 : CertTree := (.conflictDup 0 3 7 9)
theorem t127532_ok : checkTreeNode 11 72 11 [1,3,10,7,0,6,0,5,9,2] [8] [] t127532 = true := by
  decide +kernel
def t127531 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127531_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,0,5,9,2] [10,8] [] t127531 = true := by
  decide +kernel
def t127530 : CertTree := (.conflictDup 4 6 7 9)
theorem t127530_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,0,5,10,2] [8] [] t127530 = true := by
  decide +kernel
def t127529 : CertTree := (.conflictDup 4 6 6 8)
theorem t127529_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,10,5,0,2] [8] [] t127529 = true := by
  decide +kernel
def t127528 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127528_ok : checkTreeNode 11 72 11 [1,3,10,7,9,6,0,5,0,2] [8] [] t127528 = true := by
  decide +kernel
def t127527 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127527_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,0,5,0,2] [10,8] [] t127527 = true := by
  decide +kernel
def t127526 : CertTree := (.advance 0 3 t164035)
theorem t127526_ok : checkTreeNode 11 72 11 [1,3,7,0,9,6,8,5,0,2] [] [] t127526 = true := by
  dsimp only [t127526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164035_ok]
  decide +kernel
def t127525 : CertTree := (.advance 0 3 t164034)
theorem t127525_ok : checkTreeNode 11 72 11 [1,3,7,9,8,6,0,5,0,2] [] [] t127525 = true := by
  dsimp only [t127525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164034_ok]
  decide +kernel
def t127524 : CertTree := (.branch false t164031 [(2,t164032),(3,t164033)])
theorem t127524_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,8,5,7,2] [] [] t127524 = true := by
  dsimp only [t127524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164031_ok,t164032_ok,t164033_ok]
  decide +kernel
def t127523 : CertTree := (.branch false t164028 [(2,t164029),(5,t164030)])
theorem t127523_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,8,5,7,2] [] [] t127523 = true := by
  dsimp only [t127523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164028_ok,t164029_ok,t164030_ok]
  decide +kernel
def t127522 : CertTree := (.conflictDup 0 3 7 10)
theorem t127522_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,8,5,7,2] [] [] t127522 = true := by
  decide +kernel
def t127521 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127521_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,8,5,7,2] [10] [] t127521 = true := by
  decide +kernel
def t127520 : CertTree := (.conflictDup 6 8 8 10)
theorem t127520_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,7,5,10,2] [] [] t127520 = true := by
  decide +kernel
def t127519 : CertTree := (.conflictDup 1 4 5 8)
theorem t127519_ok : checkTreeNode 11 72 11 [1,3,10,8,6,9,7,5,0,2] [] [] t127519 = true := by
  decide +kernel
def t127518 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127518_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,7,5,0,2] [10] [] t127518 = true := by
  decide +kernel
def t127517 : CertTree := (.conflictDup 6 8 8 10)
theorem t127517_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,7,5,10,2] [9] [] t127517 = true := by
  decide +kernel
def t127516 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t127516_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,7,5,0,2] [9] [] t127516 = true := by
  decide +kernel
def t127515 : CertTree := (.conflictDup 0 3 3 5)
theorem t127515_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,7,5,0,2] [9] [] t127515 = true := by
  decide +kernel
def t127514 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t127514_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,7,5,0,2] [10,9] [] t127514 = true := by
  decide +kernel
def t127513 : CertTree := (.branch false t164025 [(2,t164026),(6,t164027)])
theorem t127513_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,0,5,10,2] [9] [] t127513 = true := by
  dsimp only [t127513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164025_ok,t164026_ok,t164027_ok]
  decide +kernel
def t127512 : CertTree := (.branch false t164022 [(2,t164023),(8,t164024)])
theorem t127512_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,10,5,0,2] [9] [] t127512 = true := by
  dsimp only [t127512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164022_ok,t164023_ok,t164024_ok]
  decide +kernel
def t127511 : CertTree := (.conflictDup 1 3 4 6)
theorem t127511_ok : checkTreeNode 11 72 11 [1,3,10,8,6,7,0,5,0,2] [9] [] t127511 = true := by
  decide +kernel
def t127510 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127510_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,0,5,0,2] [10,9] [] t127510 = true := by
  decide +kernel
def t127509 : CertTree := (.conflictDup 0 3 8 10)
theorem t127509_ok : checkTreeNode 11 72 11 [1,3,8,0,6,7,9,5,10,2] [] [] t127509 = true := by
  decide +kernel
def t127508 : CertTree := (.conflictDup 1 4 5 8)
theorem t127508_ok : checkTreeNode 11 72 11 [1,3,8,10,6,7,9,5,0,2] [] [] t127508 = true := by
  decide +kernel
def t127507 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t127507_ok : checkTreeNode 11 72 11 [1,3,8,0,6,7,9,5,0,2] [10] [] t127507 = true := by
  decide +kernel
def t127506 : CertTree := (.conflictDup 0 3 8 10)
theorem t127506_ok : checkTreeNode 11 72 11 [1,3,8,9,6,7,0,5,10,2] [] [] t127506 = true := by
  decide +kernel
def t127505 : CertTree := (.conflictDup 3 5 6 8)
theorem t127505_ok : checkTreeNode 11 72 11 [1,3,8,9,6,7,10,5,0,2] [] [] t127505 = true := by
  decide +kernel
def t127504 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127504_ok : checkTreeNode 11 72 11 [1,3,8,9,6,7,0,5,0,2] [10] [] t127504 = true := by
  decide +kernel
def t127503 : CertTree := (.conflictDup 3 5 7 9)
theorem t127503_ok : checkTreeNode 11 72 11 [1,3,0,9,6,7,0,5,10,2] [8] [] t127503 = true := by
  decide +kernel
def t127502 : CertTree := (.conflictDup 3 5 6 8)
theorem t127502_ok : checkTreeNode 11 72 11 [1,3,0,9,6,7,10,5,0,2] [8] [] t127502 = true := by
  decide +kernel
def t127501 : CertTree := (.conflictDup 1 3 4 6)
theorem t127501_ok : checkTreeNode 11 72 11 [1,3,10,9,6,7,0,5,0,2] [8] [] t127501 = true := by
  decide +kernel
def t127500 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127500_ok : checkTreeNode 11 72 11 [1,3,0,9,6,7,0,5,0,2] [10,8] [] t127500 = true := by
  decide +kernel
def t127499 : CertTree := (.branch false t164019 [(2,t164020),(6,t164021)])
theorem t127499_ok : checkTreeNode 11 72 11 [1,3,0,7,6,8,0,5,10,2] [9] [] t127499 = true := by
  dsimp only [t127499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164019_ok,t164020_ok,t164021_ok]
  decide +kernel
def t127498 : CertTree := (.branch false t164016 [(2,t164017),(8,t164018)])
theorem t127498_ok : checkTreeNode 11 72 11 [1,3,0,7,6,8,10,5,0,2] [9] [] t127498 = true := by
  dsimp only [t127498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164016_ok,t164017_ok,t164018_ok]
  decide +kernel
def t127497 : CertTree := (.conflictDup 0 3 4 6)
theorem t127497_ok : checkTreeNode 11 72 11 [1,3,10,7,6,8,0,5,0,2] [9] [] t127497 = true := by
  decide +kernel
def t127496 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127496_ok : checkTreeNode 11 72 11 [1,3,0,7,6,8,0,5,0,2] [10,9] [] t127496 = true := by
  decide +kernel
def t127495 : CertTree := (.conflictDup 0 3 8 10)
theorem t127495_ok : checkTreeNode 11 72 11 [1,3,8,7,6,0,9,5,10,2] [] [] t127495 = true := by
  decide +kernel
def t127494 : CertTree := (.conflictDup 1 5 5 8)
theorem t127494_ok : checkTreeNode 11 72 11 [1,3,8,7,6,10,9,5,0,2] [] [] t127494 = true := by
  decide +kernel
def t127493 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t127493_ok : checkTreeNode 11 72 11 [1,3,8,7,6,0,9,5,0,2] [10] [] t127493 = true := by
  decide +kernel
def t127492 : CertTree := (.branch false t164013 [(2,t164014),(5,t164015)])
theorem t127492_ok : checkTreeNode 11 72 11 [1,3,0,7,6,0,9,5,10,2] [8] [] t127492 = true := by
  dsimp only [t127492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164013_ok,t164014_ok,t164015_ok]
  decide +kernel
def t127491 : CertTree := (.branch false t164010 [(2,t164011),(8,t164012)])
theorem t127491_ok : checkTreeNode 11 72 11 [1,3,0,7,6,10,9,5,0,2] [8] [] t127491 = true := by
  dsimp only [t127491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164010_ok,t164011_ok,t164012_ok]
  decide +kernel
def t127490 : CertTree := (.conflictDup 0 3 6 8)
theorem t127490_ok : checkTreeNode 11 72 11 [1,3,10,7,6,0,9,5,0,2] [8] [] t127490 = true := by
  decide +kernel
def t127489 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t127489_ok : checkTreeNode 11 72 11 [1,3,0,7,6,0,9,5,0,2] [10,8] [] t127489 = true := by
  decide +kernel
def t127488 : CertTree := (.conflictDup 4 6 7 9)
theorem t127488_ok : checkTreeNode 11 72 11 [1,3,0,7,6,9,0,5,10,2] [8] [] t127488 = true := by
  decide +kernel
def t127487 : CertTree := (.conflictDup 4 6 6 8)
theorem t127487_ok : checkTreeNode 11 72 11 [1,3,0,7,6,9,10,5,0,2] [8] [] t127487 = true := by
  decide +kernel
def t127486 : CertTree := (.conflictDup 1 3 3 5)
theorem t127486_ok : checkTreeNode 11 72 11 [1,3,10,7,6,9,0,5,0,2] [8] [] t127486 = true := by
  decide +kernel
def t127485 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127485_ok : checkTreeNode 11 72 11 [1,3,0,7,6,9,0,5,0,2] [10,8] [] t127485 = true := by
  decide +kernel
def t127484 : CertTree := (.advance 0 3 t164009)
theorem t127484_ok : checkTreeNode 11 72 11 [1,3,7,0,6,9,8,5,0,2] [] [] t127484 = true := by
  dsimp only [t127484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164009_ok]
  decide +kernel
def t127483 : CertTree := (.advance 0 3 t164008)
theorem t127483_ok : checkTreeNode 11 72 11 [1,3,7,9,6,0,8,5,0,2] [] [] t127483 = true := by
  dsimp only [t127483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164008_ok]
  decide +kernel
def t127482 : CertTree := (.advance 0 3 t164007)
theorem t127482_ok : checkTreeNode 11 72 11 [1,3,7,9,6,8,0,5,0,2] [] [] t127482 = true := by
  dsimp only [t127482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164007_ok]
  decide +kernel
def t127481 : CertTree := (.conflictDup 3 5 7 9)
theorem t127481_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,5,10,2] [7] [] t127481 = true := by
  decide +kernel
def t127480 : CertTree := (.conflictDup 3 5 6 8)
theorem t127480_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,10,5,0,2] [7] [] t127480 = true := by
  decide +kernel
def t127479 : CertTree := (.conflictDup 0 3 4 6)
theorem t127479_ok : checkTreeNode 11 72 11 [1,3,10,9,6,8,0,5,0,2] [7] [] t127479 = true := by
  decide +kernel
def t127478 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127478_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,5,0,2] [10,7] [] t127478 = true := by
  decide +kernel
def t127477 : CertTree := (.conflictDup 4 6 7 9)
theorem t127477_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,5,10,2] [7] [] t127477 = true := by
  decide +kernel
def t127476 : CertTree := (.conflictDup 4 6 6 8)
theorem t127476_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,10,5,0,2] [7] [] t127476 = true := by
  decide +kernel
def t127475 : CertTree := (.conflictDup 0 3 3 5)
theorem t127475_ok : checkTreeNode 11 72 11 [1,3,10,8,6,9,0,5,0,2] [7] [] t127475 = true := by
  decide +kernel
def t127474 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127474_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,5,0,2] [10,7] [] t127474 = true := by
  decide +kernel
def t88302 : CertTree := (.branch false t127572 [(2,t127573),(4,t127574),(6,t127575)])
theorem t88302_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,5,7,2] [] [] t88302 = true := by
  dsimp only [t88302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127572_ok,t127573_ok,t127574_ok,t127575_ok]
  decide +kernel
def t88301 : CertTree := (.conflictDup 4 6 7 9)
theorem t88301_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,7,5,9,2] [] [] t88301 = true := by
  decide +kernel
def t88300 : CertTree := (.branch false t127569 [(2,t127570),(8,t127571)])
theorem t88300_ok : checkTreeNode 11 72 10 [1,3,0,9,8,6,7,5,0,2] [] [] t88300 = true := by
  dsimp only [t88300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127569_ok,t127570_ok,t127571_ok]
  decide +kernel
def t88299 : CertTree := (.conflictDup 1 3 6 8)
theorem t88299_ok : checkTreeNode 11 72 10 [1,3,9,0,8,6,7,5,0,2] [] [] t88299 = true := by
  decide +kernel
def t88298 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88298_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,7,5,0,2] [9] [] t88298 = true := by
  decide +kernel
def t88297 : CertTree := (.branch false t127566 [(2,t127567),(4,t127568)])
theorem t88297_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,7,5,9,2] [] [] t88297 = true := by
  dsimp only [t88297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127566_ok,t127567_ok,t127568_ok]
  decide +kernel
def t88296 : CertTree := (.branch false t127563 [(2,t127564),(8,t127565)])
theorem t88296_ok : checkTreeNode 11 72 10 [1,3,0,8,9,6,7,5,0,2] [] [] t88296 = true := by
  dsimp only [t88296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127563_ok,t127564_ok,t127565_ok]
  decide +kernel
def t88295 : CertTree := (.conflictDup 1 3 6 8)
theorem t88295_ok : checkTreeNode 11 72 10 [1,3,9,8,0,6,7,5,0,2] [] [] t88295 = true := by
  decide +kernel
def t88294 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t88294_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,7,5,0,2] [9] [] t88294 = true := by
  decide +kernel
def t88293 : CertTree := (.branch false t127560 [(2,t127561),(6,t127562)])
theorem t88293_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,0,5,9,2] [] [] t88293 = true := by
  dsimp only [t88293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127560_ok,t127561_ok,t127562_ok]
  decide +kernel
def t88292 : CertTree := (.conflictDup 3 5 5 7)
theorem t88292_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,9,5,0,2] [] [] t88292 = true := by
  decide +kernel
def t88291 : CertTree := (.conflictDup 0 3 4 6)
theorem t88291_ok : checkTreeNode 11 72 10 [1,3,9,8,7,6,0,5,0,2] [] [] t88291 = true := by
  decide +kernel
def t88290 : CertTree := (.branch false t127556 [(2,t127557),(6,t127558),(8,t127559)])
theorem t88290_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,0,5,0,2] [9] [] t88290 = true := by
  dsimp only [t88290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127556_ok,t127557_ok,t127558_ok,t127559_ok]
  decide +kernel
def t88289 : CertTree := (.conflictDup 1 3 8 10)
theorem t88289_ok : checkTreeNode 11 72 10 [1,3,8,0,7,6,0,5,9,2] [] [] t88289 = true := by
  decide +kernel
def t88288 : CertTree := (.branch false t127553 [(3,t127554),(8,t127555)])
theorem t88288_ok : checkTreeNode 11 72 10 [1,3,8,0,7,6,9,5,0,2] [] [] t88288 = true := by
  dsimp only [t88288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127553_ok,t127554_ok,t127555_ok]
  decide +kernel
def t88287 : CertTree := (.branch false t127550 [(6,t127551),(8,t127552)])
theorem t88287_ok : checkTreeNode 11 72 10 [1,3,8,9,7,6,0,5,0,2] [] [] t88287 = true := by
  dsimp only [t88287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127550_ok,t127551_ok,t127552_ok]
  decide +kernel
def t88286 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t88286_ok : checkTreeNode 11 72 10 [1,3,8,0,7,6,0,5,0,2] [9] [] t88286 = true := by
  decide +kernel
def t88285 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t88285_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,0,5,9,2] [8] [] t88285 = true := by
  decide +kernel
def t88284 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88284_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,9,5,0,2] [8] [] t88284 = true := by
  decide +kernel
def t88283 : CertTree := (.branch false t127546 [(2,t127547),(6,t127548),(8,t127549)])
theorem t88283_ok : checkTreeNode 11 72 10 [1,3,0,9,7,6,0,5,0,2] [8] [] t88283 = true := by
  dsimp only [t88283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127546_ok,t127547_ok,t127548_ok,t127549_ok]
  decide +kernel
def t88282 : CertTree := (.conflictDup 0 3 4 6)
theorem t88282_ok : checkTreeNode 11 72 10 [1,3,9,0,7,6,0,5,0,2] [8] [] t88282 = true := by
  decide +kernel
def t88281 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t88281_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,0,5,0,2] [9,8] [] t88281 = true := by
  decide +kernel
def t88280 : CertTree := (.conflictDup 5 7 7 10)
theorem t88280_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,9,5,8,2] [] [] t88280 = true := by
  decide +kernel
def t88279 : CertTree := (.conflictDup 4 6 7 10)
theorem t88279_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,0,5,8,2] [] [] t88279 = true := by
  decide +kernel
def t88278 : CertTree := (.conflictDup 0 3 7 9)
theorem t88278_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,0,5,8,2] [] [] t88278 = true := by
  decide +kernel
def t88277 : CertTree := (.advance 8 10 t127545)
theorem t88277_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,0,5,8,2] [9] [] t88277 = true := by
  dsimp only [t88277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127545_ok]
  decide +kernel
def t88276 : CertTree := (.conflictDup 5 7 7 9)
theorem t88276_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,8,5,9,2] [] [] t88276 = true := by
  decide +kernel
def t88275 : CertTree := (.branch false t127542 [(2,t127543),(8,t127544)])
theorem t88275_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,8,5,0,2] [] [] t88275 = true := by
  dsimp only [t88275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127542_ok,t127543_ok,t127544_ok]
  decide +kernel
def t88274 : CertTree := (.conflictDup 0 3 6 8)
theorem t88274_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,8,5,0,2] [] [] t88274 = true := by
  decide +kernel
def t88273 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t88273_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,8,5,0,2] [9] [] t88273 = true := by
  decide +kernel
def t88272 : CertTree := (.conflictDup 4 6 7 9)
theorem t88272_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,0,5,9,2] [] [] t88272 = true := by
  decide +kernel
def t88271 : CertTree := (.conflictDup 4 6 6 8)
theorem t88271_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,9,5,0,2] [] [] t88271 = true := by
  decide +kernel
def t88270 : CertTree := (.branch false t127539 [(6,t127540),(8,t127541)])
theorem t88270_ok : checkTreeNode 11 72 10 [1,3,9,7,8,6,0,5,0,2] [] [] t88270 = true := by
  dsimp only [t88270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127539_ok,t127540_ok,t127541_ok]
  decide +kernel
def t88269 : CertTree := (.branch false t127535 [(2,t127536),(6,t127537),(8,t127538)])
theorem t88269_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,0,5,0,2] [9] [] t88269 = true := by
  dsimp only [t88269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127535_ok,t127536_ok,t127537_ok,t127538_ok]
  decide +kernel
def t88268 : CertTree := (.conflictDup 1 3 8 10)
theorem t88268_ok : checkTreeNode 11 72 10 [1,3,8,7,0,6,0,5,9,2] [] [] t88268 = true := by
  decide +kernel
def t88267 : CertTree := (.conflictDup 2 4 5 7)
theorem t88267_ok : checkTreeNode 11 72 10 [1,3,8,7,0,6,9,5,0,2] [] [] t88267 = true := by
  decide +kernel
def t88266 : CertTree := (.conflictDup 2 4 4 6)
theorem t88266_ok : checkTreeNode 11 72 10 [1,3,8,7,9,6,0,5,0,2] [] [] t88266 = true := by
  decide +kernel
def t88265 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t88265_ok : checkTreeNode 11 72 10 [1,3,8,7,0,6,0,5,0,2] [9] [] t88265 = true := by
  decide +kernel
def t88264 : CertTree := (.branch false t127531 [(2,t127532),(4,t127533),(6,t127534)])
theorem t88264_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,0,5,9,2] [8] [] t88264 = true := by
  dsimp only [t88264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127531_ok,t127532_ok,t127533_ok,t127534_ok]
  decide +kernel
def t88263 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t88263_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,9,5,0,2] [8] [] t88263 = true := by
  decide +kernel
def t88262 : CertTree := (.branch false t127527 [(2,t127528),(6,t127529),(8,t127530)])
theorem t88262_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,0,5,0,2] [8] [] t88262 = true := by
  dsimp only [t88262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127527_ok,t127528_ok,t127529_ok,t127530_ok]
  decide +kernel
def t88261 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t88261_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,0,5,0,2] [8] [] t88261 = true := by
  decide +kernel
def t88260 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t88260_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,0,5,0,2] [9,8] [] t88260 = true := by
  decide +kernel
def t88259 : CertTree := (.conflictDup 0 3 8 10)
theorem t88259_ok : checkTreeNode 11 72 10 [1,3,7,0,0,6,8,5,9,2] [] [] t88259 = true := by
  decide +kernel
def t88258 : CertTree := (.advance 1 3 t127526)
theorem t88258_ok : checkTreeNode 11 72 10 [1,3,7,0,9,6,8,5,0,2] [] [] t88258 = true := by
  dsimp only [t88258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127526_ok]
  decide +kernel
def t88257 : CertTree := (.conflictDup 1 4 5 8)
theorem t88257_ok : checkTreeNode 11 72 10 [1,3,7,9,0,6,8,5,0,2] [] [] t88257 = true := by
  decide +kernel
def t88256 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t88256_ok : checkTreeNode 11 72 10 [1,3,7,0,0,6,8,5,0,2] [9] [] t88256 = true := by
  decide +kernel
def t88255 : CertTree := (.conflictDup 0 3 8 10)
theorem t88255_ok : checkTreeNode 11 72 10 [1,3,7,0,8,6,0,5,9,2] [] [] t88255 = true := by
  decide +kernel
def t88254 : CertTree := (.conflictDup 4 6 6 8)
theorem t88254_ok : checkTreeNode 11 72 10 [1,3,7,0,8,6,9,5,0,2] [] [] t88254 = true := by
  decide +kernel
def t88253 : CertTree := (.advance 1 3 t127525)
theorem t88253_ok : checkTreeNode 11 72 10 [1,3,7,9,8,6,0,5,0,2] [] [] t88253 = true := by
  dsimp only [t88253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127525_ok]
  decide +kernel
def t88252 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t88252_ok : checkTreeNode 11 72 10 [1,3,7,0,8,6,0,5,0,2] [9] [] t88252 = true := by
  decide +kernel
def t88251 : CertTree := (.conflictDup 0 3 8 10)
theorem t88251_ok : checkTreeNode 11 72 10 [1,3,7,8,0,6,0,5,9,2] [] [] t88251 = true := by
  decide +kernel
def t88250 : CertTree := (.conflictDup 2 4 5 7)
theorem t88250_ok : checkTreeNode 11 72 10 [1,3,7,8,0,6,9,5,0,2] [] [] t88250 = true := by
  decide +kernel
def t88249 : CertTree := (.conflictDup 2 4 4 6)
theorem t88249_ok : checkTreeNode 11 72 10 [1,3,7,8,9,6,0,5,0,2] [] [] t88249 = true := by
  decide +kernel
def t88248 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t88248_ok : checkTreeNode 11 72 10 [1,3,7,8,0,6,0,5,0,2] [9] [] t88248 = true := by
  decide +kernel
def t88247 : CertTree := (.branch false t127521 [(2,t127522),(3,t127523),(5,t127524)])
theorem t88247_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,8,5,7,2] [] [] t88247 = true := by
  dsimp only [t88247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127521_ok,t127522_ok,t127523_ok,t127524_ok]
  decide +kernel
def t88246 : CertTree := (.conflictDup 4 6 7 10)
theorem t88246_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,7,5,8,2] [] [] t88246 = true := by
  decide +kernel
def t88245 : CertTree := (.conflictDup 3 5 7 10)
theorem t88245_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,7,5,8,2] [] [] t88245 = true := by
  decide +kernel
def t88244 : CertTree := (.conflictDup 0 3 7 9)
theorem t88244_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,7,5,8,2] [] [] t88244 = true := by
  decide +kernel
def t88243 : CertTree := (.dual 10000 [(1429,p 0x78c628b24318818c2),(1428,p 0x68c628b1c318818c2),(2857,p 0x63182108)] [])
theorem t88243_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,7,5,8,2] [9] [] t88243 = true := by
  decide +kernel
def t88242 : CertTree := (.conflictDup 4 6 7 9)
theorem t88242_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,7,5,9,2] [] [] t88242 = true := by
  decide +kernel
def t88241 : CertTree := (.conflictDup 3 5 5 7)
theorem t88241_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,7,5,0,2] [] [] t88241 = true := by
  decide +kernel
def t88240 : CertTree := (.conflictDup 1 3 6 8)
theorem t88240_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,7,5,0,2] [] [] t88240 = true := by
  decide +kernel
def t88239 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88239_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,7,5,0,2] [9] [] t88239 = true := by
  decide +kernel
def t88238 : CertTree := (.conflictDup 3 5 7 9)
theorem t88238_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,7,5,9,2] [] [] t88238 = true := by
  decide +kernel
def t88237 : CertTree := (.branch false t127518 [(2,t127519),(8,t127520)])
theorem t88237_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,7,5,0,2] [] [] t88237 = true := by
  dsimp only [t88237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127518_ok,t127519_ok,t127520_ok]
  decide +kernel
def t88236 : CertTree := (.conflictDup 1 3 6 8)
theorem t88236_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,7,5,0,2] [] [] t88236 = true := by
  decide +kernel
def t88235 : CertTree := (.branch false t127514 [(2,t127515),(5,t127516),(8,t127517)])
theorem t88235_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,7,5,0,2] [9] [] t88235 = true := by
  dsimp only [t88235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127514_ok,t127515_ok,t127516_ok,t127517_ok]
  decide +kernel
def t88234 : CertTree := (.conflictDup 3 5 7 9)
theorem t88234_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,0,5,9,2] [] [] t88234 = true := by
  decide +kernel
def t88233 : CertTree := (.conflictDup 3 5 6 8)
theorem t88233_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,9,5,0,2] [] [] t88233 = true := by
  decide +kernel
def t88232 : CertTree := (.conflictDup 0 3 4 6)
theorem t88232_ok : checkTreeNode 11 72 10 [1,3,9,8,6,7,0,5,0,2] [] [] t88232 = true := by
  decide +kernel
def t88231 : CertTree := (.branch false t127510 [(2,t127511),(6,t127512),(8,t127513)])
theorem t88231_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,0,5,0,2] [9] [] t88231 = true := by
  dsimp only [t88231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127510_ok,t127511_ok,t127512_ok,t127513_ok]
  decide +kernel
def t88230 : CertTree := (.conflictDup 1 3 8 10)
theorem t88230_ok : checkTreeNode 11 72 10 [1,3,8,0,6,7,0,5,9,2] [] [] t88230 = true := by
  decide +kernel
def t88229 : CertTree := (.branch false t127507 [(3,t127508),(8,t127509)])
theorem t88229_ok : checkTreeNode 11 72 10 [1,3,8,0,6,7,9,5,0,2] [] [] t88229 = true := by
  dsimp only [t88229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127507_ok,t127508_ok,t127509_ok]
  decide +kernel
def t88228 : CertTree := (.branch false t127504 [(6,t127505),(8,t127506)])
theorem t88228_ok : checkTreeNode 11 72 10 [1,3,8,9,6,7,0,5,0,2] [] [] t88228 = true := by
  dsimp only [t88228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127504_ok,t127505_ok,t127506_ok]
  decide +kernel
def t88227 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t88227_ok : checkTreeNode 11 72 10 [1,3,8,0,6,7,0,5,0,2] [9] [] t88227 = true := by
  decide +kernel
def t88226 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t88226_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,0,5,9,2] [8] [] t88226 = true := by
  decide +kernel
def t88225 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88225_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,9,5,0,2] [8] [] t88225 = true := by
  decide +kernel
def t88224 : CertTree := (.branch false t127500 [(2,t127501),(6,t127502),(8,t127503)])
theorem t88224_ok : checkTreeNode 11 72 10 [1,3,0,9,6,7,0,5,0,2] [8] [] t88224 = true := by
  dsimp only [t88224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127500_ok,t127501_ok,t127502_ok,t127503_ok]
  decide +kernel
def t88223 : CertTree := (.conflictDup 0 3 4 6)
theorem t88223_ok : checkTreeNode 11 72 10 [1,3,9,0,6,7,0,5,0,2] [8] [] t88223 = true := by
  decide +kernel
def t88222 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t88222_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,0,5,0,2] [9,8] [] t88222 = true := by
  decide +kernel
def t88221 : CertTree := (.conflictDup 4 6 7 9)
theorem t88221_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,0,5,9,2] [] [] t88221 = true := by
  decide +kernel
def t88220 : CertTree := (.conflictDup 4 6 6 8)
theorem t88220_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,9,5,0,2] [] [] t88220 = true := by
  decide +kernel
def t88219 : CertTree := (.conflictDup 0 3 3 5)
theorem t88219_ok : checkTreeNode 11 72 10 [1,3,9,7,6,8,0,5,0,2] [] [] t88219 = true := by
  decide +kernel
def t88218 : CertTree := (.branch false t127496 [(2,t127497),(6,t127498),(8,t127499)])
theorem t88218_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,0,5,0,2] [9] [] t88218 = true := by
  dsimp only [t88218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127496_ok,t127497_ok,t127498_ok,t127499_ok]
  decide +kernel
def t88217 : CertTree := (.conflictDup 1 3 8 10)
theorem t88217_ok : checkTreeNode 11 72 10 [1,3,8,7,6,0,0,5,9,2] [] [] t88217 = true := by
  decide +kernel
def t88216 : CertTree := (.branch false t127493 [(5,t127494),(8,t127495)])
theorem t88216_ok : checkTreeNode 11 72 10 [1,3,8,7,6,0,9,5,0,2] [] [] t88216 = true := by
  dsimp only [t88216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127493_ok,t127494_ok,t127495_ok]
  decide +kernel
def t88215 : CertTree := (.conflictDup 2 4 4 6)
theorem t88215_ok : checkTreeNode 11 72 10 [1,3,8,7,6,9,0,5,0,2] [] [] t88215 = true := by
  decide +kernel
def t88214 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t88214_ok : checkTreeNode 11 72 10 [1,3,8,7,6,0,0,5,0,2] [9] [] t88214 = true := by
  decide +kernel
def t88213 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t88213_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,0,5,9,2] [8] [] t88213 = true := by
  decide +kernel
def t88212 : CertTree := (.branch false t127489 [(2,t127490),(5,t127491),(8,t127492)])
theorem t88212_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,9,5,0,2] [8] [] t88212 = true := by
  dsimp only [t88212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127489_ok,t127490_ok,t127491_ok,t127492_ok]
  decide +kernel
def t88211 : CertTree := (.branch false t127485 [(2,t127486),(6,t127487),(8,t127488)])
theorem t88211_ok : checkTreeNode 11 72 10 [1,3,0,7,6,9,0,5,0,2] [8] [] t88211 = true := by
  dsimp only [t88211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127485_ok,t127486_ok,t127487_ok,t127488_ok]
  decide +kernel
def t88210 : CertTree := (.conflictDup 0 3 3 5)
theorem t88210_ok : checkTreeNode 11 72 10 [1,3,9,7,6,0,0,5,0,2] [8] [] t88210 = true := by
  decide +kernel
def t88209 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t88209_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,0,5,0,2] [9,8] [] t88209 = true := by
  decide +kernel
def t88208 : CertTree := (.conflictDup 0 3 8 10)
theorem t88208_ok : checkTreeNode 11 72 10 [1,3,7,0,6,0,8,5,9,2] [] [] t88208 = true := by
  decide +kernel
def t88207 : CertTree := (.advance 1 3 t127484)
theorem t88207_ok : checkTreeNode 11 72 10 [1,3,7,0,6,9,8,5,0,2] [] [] t88207 = true := by
  dsimp only [t88207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127484_ok]
  decide +kernel
def t88206 : CertTree := (.advance 1 3 t127483)
theorem t88206_ok : checkTreeNode 11 72 10 [1,3,7,9,6,0,8,5,0,2] [] [] t88206 = true := by
  dsimp only [t88206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127483_ok]
  decide +kernel
def t88205 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t88205_ok : checkTreeNode 11 72 10 [1,3,7,0,6,0,8,5,0,2] [9] [] t88205 = true := by
  decide +kernel
def t88204 : CertTree := (.conflictDup 0 3 8 10)
theorem t88204_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,0,5,9,2] [] [] t88204 = true := by
  decide +kernel
def t88203 : CertTree := (.conflictDup 4 6 6 8)
theorem t88203_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,9,5,0,2] [] [] t88203 = true := by
  decide +kernel
def t88202 : CertTree := (.advance 1 3 t127482)
theorem t88202_ok : checkTreeNode 11 72 10 [1,3,7,9,6,8,0,5,0,2] [] [] t88202 = true := by
  dsimp only [t88202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127482_ok]
  decide +kernel
def t88201 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t88201_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,0,5,0,2] [9] [] t88201 = true := by
  decide +kernel
def t88200 : CertTree := (.conflictDup 0 3 8 10)
theorem t88200_ok : checkTreeNode 11 72 10 [1,3,7,8,6,0,0,5,9,2] [] [] t88200 = true := by
  decide +kernel
def t88199 : CertTree := (.conflictDup 3 5 6 8)
theorem t88199_ok : checkTreeNode 11 72 10 [1,3,7,8,6,0,9,5,0,2] [] [] t88199 = true := by
  decide +kernel
def t88198 : CertTree := (.conflictDup 2 4 4 6)
theorem t88198_ok : checkTreeNode 11 72 10 [1,3,7,8,6,9,0,5,0,2] [] [] t88198 = true := by
  decide +kernel
def t88197 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t88197_ok : checkTreeNode 11 72 10 [1,3,7,8,6,0,0,5,0,2] [9] [] t88197 = true := by
  decide +kernel
def t88196 : CertTree := (.conflictDup 4 6 7 9)
theorem t88196_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,5,9,2] [7] [] t88196 = true := by
  decide +kernel
def t88195 : CertTree := (.conflictDup 4 6 6 8)
theorem t88195_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,9,5,0,2] [7] [] t88195 = true := by
  decide +kernel
def t88194 : CertTree := (.branch false t127478 [(2,t127479),(6,t127480),(8,t127481)])
theorem t88194_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,0,5,0,2] [7] [] t88194 = true := by
  dsimp only [t88194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127478_ok,t127479_ok,t127480_ok,t127481_ok]
  decide +kernel
def t88193 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t88193_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,0,5,0,2] [7] [] t88193 = true := by
  decide +kernel
def t88192 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t88192_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,5,0,2] [9,7] [] t88192 = true := by
  decide +kernel
def t88191 : CertTree := (.conflictDup 3 5 7 9)
theorem t88191_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,5,9,2] [7] [] t88191 = true := by
  decide +kernel
def t88190 : CertTree := (.conflictDup 3 5 6 8)
theorem t88190_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,9,5,0,2] [7] [] t88190 = true := by
  decide +kernel
def t88189 : CertTree := (.branch false t127474 [(2,t127475),(6,t127476),(8,t127477)])
theorem t88189_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,0,5,0,2] [7] [] t88189 = true := by
  dsimp only [t88189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127474_ok,t127475_ok,t127476_ok,t127477_ok]
  decide +kernel
def t88188 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t88188_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,0,5,0,2] [7] [] t88188 = true := by
  decide +kernel
def t88187 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t88187_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,5,0,2] [9,7] [] t88187 = true := by
  decide +kernel
def t52961 : CertTree := (.conflictDup 5 7 7 10)
theorem t52961_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,8,5,7,2] [] [] t52961 = true := by
  decide +kernel
def t52960 : CertTree := (.conflictDup 4 6 7 10)
theorem t52960_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,0,5,7,2] [] [] t52960 = true := by
  decide +kernel
def t52959 : CertTree := (.advance 8 10 t88302)
theorem t52959_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,0,5,7,2] [] [] t52959 = true := by
  dsimp only [t52959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88302_ok]
  decide +kernel
def t52958 : CertTree := (.conflictDup 0 3 7 9)
theorem t52958_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,0,5,7,2] [] [] t52958 = true := by
  decide +kernel
def t52957 : CertTree := (.dual 10000 [(1667,p 0x2239cc34b1c318818c2),(1666,p 0x1e39cc3491c318818c2),(1667,p 0x1ce7162108)] [])
theorem t52957_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,5,7,2] [8] [] t52957 = true := by
  decide +kernel
def t52956 : CertTree := (.conflictDup 5 7 7 9)
theorem t52956_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,7,5,8,2] [] [] t52956 = true := by
  decide +kernel
def t52955 : CertTree := (.branch false t88298 [(2,t88299),(3,t88300),(8,t88301)])
theorem t52955_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,7,5,0,2] [] [] t52955 = true := by
  dsimp only [t52955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88298_ok,t88299_ok,t88300_ok,t88301_ok]
  decide +kernel
def t52954 : CertTree := (.branch false t88294 [(2,t88295),(4,t88296),(8,t88297)])
theorem t52954_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,7,5,0,2] [] [] t52954 = true := by
  dsimp only [t52954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88294_ok,t88295_ok,t88296_ok,t88297_ok]
  decide +kernel
def t52953 : CertTree := (.conflictDup 0 3 6 8)
theorem t52953_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,7,5,0,2] [] [] t52953 = true := by
  decide +kernel
def t52952 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t52952_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,7,5,0,2] [8] [] t52952 = true := by
  decide +kernel
def t52951 : CertTree := (.conflictDup 4 6 7 9)
theorem t52951_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,0,5,8,2] [] [] t52951 = true := by
  decide +kernel
def t52950 : CertTree := (.conflictDup 4 6 6 8)
theorem t52950_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,8,5,0,2] [] [] t52950 = true := by
  decide +kernel
def t52949 : CertTree := (.branch false t88290 [(2,t88291),(6,t88292),(8,t88293)])
theorem t52949_ok : checkTreeNode 11 72 9 [1,3,0,8,7,6,0,5,0,2] [] [] t52949 = true := by
  dsimp only [t52949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88290_ok,t88291_ok,t88292_ok,t88293_ok]
  decide +kernel
def t52948 : CertTree := (.branch false t88286 [(3,t88287),(6,t88288),(8,t88289)])
theorem t52948_ok : checkTreeNode 11 72 9 [1,3,8,0,7,6,0,5,0,2] [] [] t52948 = true := by
  dsimp only [t52948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88286_ok,t88287_ok,t88288_ok,t88289_ok]
  decide +kernel
def t52947 : CertTree := (.branch false t88281 [(2,t88282),(3,t88283),(6,t88284),(8,t88285)])
theorem t52947_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,0,5,0,2] [8] [] t52947 = true := by
  dsimp only [t52947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88281_ok,t88282_ok,t88283_ok,t88284_ok,t88285_ok]
  decide +kernel
def t52946 : CertTree := (.branch false t88277 [(2,t88278),(4,t88279),(6,t88280)])
theorem t52946_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,0,5,8,2] [] [] t52946 = true := by
  dsimp only [t52946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88277_ok,t88278_ok,t88279_ok,t88280_ok]
  decide +kernel
def t52945 : CertTree := (.branch false t88273 [(2,t88274),(4,t88275),(8,t88276)])
theorem t52945_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,8,5,0,2] [] [] t52945 = true := by
  dsimp only [t52945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88273_ok,t88274_ok,t88275_ok,t88276_ok]
  decide +kernel
def t52944 : CertTree := (.branch false t88269 [(2,t88270),(6,t88271),(8,t88272)])
theorem t52944_ok : checkTreeNode 11 72 9 [1,3,0,7,8,6,0,5,0,2] [] [] t52944 = true := by
  dsimp only [t52944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88269_ok,t88270_ok,t88271_ok,t88272_ok]
  decide +kernel
def t52943 : CertTree := (.branch false t88265 [(4,t88266),(6,t88267),(8,t88268)])
theorem t52943_ok : checkTreeNode 11 72 9 [1,3,8,7,0,6,0,5,0,2] [] [] t52943 = true := by
  dsimp only [t52943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88265_ok,t88266_ok,t88267_ok,t88268_ok]
  decide +kernel
def t52942 : CertTree := (.branch false t88260 [(2,t88261),(4,t88262),(6,t88263),(8,t88264)])
theorem t52942_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,0,5,0,2] [8] [] t52942 = true := by
  dsimp only [t52942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88260_ok,t88261_ok,t88262_ok,t88263_ok,t88264_ok]
  decide +kernel
def t52941 : CertTree := (.conflictDup 1 3 8 10)
theorem t52941_ok : checkTreeNode 11 72 9 [1,3,7,0,0,6,0,5,8,2] [] [] t52941 = true := by
  decide +kernel
def t52940 : CertTree := (.branch false t88256 [(3,t88257),(4,t88258),(8,t88259)])
theorem t52940_ok : checkTreeNode 11 72 9 [1,3,7,0,0,6,8,5,0,2] [] [] t52940 = true := by
  dsimp only [t52940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88256_ok,t88257_ok,t88258_ok,t88259_ok]
  decide +kernel
def t52939 : CertTree := (.branch false t88252 [(3,t88253),(6,t88254),(8,t88255)])
theorem t52939_ok : checkTreeNode 11 72 9 [1,3,7,0,8,6,0,5,0,2] [] [] t52939 = true := by
  dsimp only [t52939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88252_ok,t88253_ok,t88254_ok,t88255_ok]
  decide +kernel
def t52938 : CertTree := (.branch false t88248 [(4,t88249),(6,t88250),(8,t88251)])
theorem t52938_ok : checkTreeNode 11 72 9 [1,3,7,8,0,6,0,5,0,2] [] [] t52938 = true := by
  dsimp only [t52938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88248_ok,t88249_ok,t88250_ok,t88251_ok]
  decide +kernel
def t52937 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t52937_ok : checkTreeNode 11 72 9 [1,3,7,0,0,6,0,5,0,2] [8] [] t52937 = true := by
  decide +kernel
def t52936 : CertTree := (.advance 8 10 t88247)
theorem t52936_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,8,5,7,2] [] [] t52936 = true := by
  dsimp only [t52936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88247_ok]
  decide +kernel
def t52935 : CertTree := (.conflictDup 4 6 7 10)
theorem t52935_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,0,5,7,2] [] [] t52935 = true := by
  decide +kernel
def t52934 : CertTree := (.conflictDup 3 5 7 10)
theorem t52934_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,0,5,7,2] [] [] t52934 = true := by
  decide +kernel
def t52933 : CertTree := (.conflictDup 0 3 7 9)
theorem t52933_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,0,5,7,2] [] [] t52933 = true := by
  decide +kernel
def t52932 : CertTree := (.dual 5 [(1,p 0x1e68c628b1c318818c2),(1,p 0x3cd18c51618c6),(1,p 0xf18c61218c6)] [])
theorem t52932_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,5,7,2] [8] [] t52932 = true := by
  decide +kernel
def t52931 : CertTree := (.branch false t88243 [(2,t88244),(3,t88245),(5,t88246)])
theorem t52931_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,7,5,8,2] [] [] t52931 = true := by
  dsimp only [t52931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88243_ok,t88244_ok,t88245_ok,t88246_ok]
  decide +kernel
def t52930 : CertTree := (.branch false t88239 [(2,t88240),(3,t88241),(8,t88242)])
theorem t52930_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,7,5,0,2] [] [] t52930 = true := by
  dsimp only [t52930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88239_ok,t88240_ok,t88241_ok,t88242_ok]
  decide +kernel
def t52929 : CertTree := (.branch false t88235 [(2,t88236),(5,t88237),(8,t88238)])
theorem t52929_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,7,5,0,2] [] [] t52929 = true := by
  dsimp only [t52929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88235_ok,t88236_ok,t88237_ok,t88238_ok]
  decide +kernel
def t52928 : CertTree := (.conflictDup 0 3 6 8)
theorem t52928_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,7,5,0,2] [] [] t52928 = true := by
  decide +kernel
def t52927 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c88e628d2c418820c2),(556,p 0xa94940a49c88e628d24318818c2)] [])
theorem t52927_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,7,5,0,2] [8] [] t52927 = true := by
  decide +kernel
def t52926 : CertTree := (.conflictDup 4 6 7 9)
theorem t52926_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,0,5,8,2] [] [] t52926 = true := by
  decide +kernel
def t52925 : CertTree := (.conflictDup 4 6 6 8)
theorem t52925_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,8,5,0,2] [] [] t52925 = true := by
  decide +kernel
def t52924 : CertTree := (.branch false t88231 [(2,t88232),(6,t88233),(8,t88234)])
theorem t52924_ok : checkTreeNode 11 72 9 [1,3,0,8,6,7,0,5,0,2] [] [] t52924 = true := by
  dsimp only [t52924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88231_ok,t88232_ok,t88233_ok,t88234_ok]
  decide +kernel
def t52923 : CertTree := (.branch false t88227 [(3,t88228),(6,t88229),(8,t88230)])
theorem t52923_ok : checkTreeNode 11 72 9 [1,3,8,0,6,7,0,5,0,2] [] [] t52923 = true := by
  dsimp only [t52923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88227_ok,t88228_ok,t88229_ok,t88230_ok]
  decide +kernel
def t52922 : CertTree := (.branch false t88222 [(2,t88223),(3,t88224),(6,t88225),(8,t88226)])
theorem t52922_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,0,5,0,2] [8] [] t52922 = true := by
  dsimp only [t52922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88222_ok,t88223_ok,t88224_ok,t88225_ok,t88226_ok]
  decide +kernel
def t52921 : CertTree := (.conflictDup 3 5 7 9)
theorem t52921_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,0,5,8,2] [] [] t52921 = true := by
  decide +kernel
def t52920 : CertTree := (.conflictDup 3 5 6 8)
theorem t52920_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,8,5,0,2] [] [] t52920 = true := by
  decide +kernel
def t52919 : CertTree := (.branch false t88218 [(2,t88219),(6,t88220),(8,t88221)])
theorem t52919_ok : checkTreeNode 11 72 9 [1,3,0,7,6,8,0,5,0,2] [] [] t52919 = true := by
  dsimp only [t52919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88218_ok,t88219_ok,t88220_ok,t88221_ok]
  decide +kernel
def t52918 : CertTree := (.branch false t88214 [(5,t88215),(6,t88216),(8,t88217)])
theorem t52918_ok : checkTreeNode 11 72 9 [1,3,8,7,6,0,0,5,0,2] [] [] t52918 = true := by
  dsimp only [t52918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88214_ok,t88215_ok,t88216_ok,t88217_ok]
  decide +kernel
def t52917 : CertTree := (.branch false t88209 [(2,t88210),(5,t88211),(6,t88212),(8,t88213)])
theorem t52917_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,0,5,0,2] [8] [] t52917 = true := by
  dsimp only [t52917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88209_ok,t88210_ok,t88211_ok,t88212_ok,t88213_ok]
  decide +kernel
def t52916 : CertTree := (.conflictDup 1 3 8 10)
theorem t52916_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,0,5,8,2] [] [] t52916 = true := by
  decide +kernel
def t52915 : CertTree := (.branch false t88205 [(3,t88206),(5,t88207),(8,t88208)])
theorem t52915_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,8,5,0,2] [] [] t52915 = true := by
  dsimp only [t52915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88205_ok,t88206_ok,t88207_ok,t88208_ok]
  decide +kernel
def t52914 : CertTree := (.branch false t88201 [(3,t88202),(6,t88203),(8,t88204)])
theorem t52914_ok : checkTreeNode 11 72 9 [1,3,7,0,6,8,0,5,0,2] [] [] t52914 = true := by
  dsimp only [t52914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88201_ok,t88202_ok,t88203_ok,t88204_ok]
  decide +kernel
def t52913 : CertTree := (.branch false t88197 [(5,t88198),(6,t88199),(8,t88200)])
theorem t52913_ok : checkTreeNode 11 72 9 [1,3,7,8,6,0,0,5,0,2] [] [] t52913 = true := by
  dsimp only [t52913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88197_ok,t88198_ok,t88199_ok,t88200_ok]
  decide +kernel
def t52912 : CertTree := (.dual 8 [(1,p 0xa94941544731468a41842082102),(1,p 0x14948f3463142108)] [])
theorem t52912_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,0,5,0,2] [8] [] t52912 = true := by
  decide +kernel
def t52911 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t52911_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,5,8,2] [7] [] t52911 = true := by
  decide +kernel
def t52910 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c88e628d2c418820c2),(556,p 0xa94940a49c88e628d24318818c2)] [])
theorem t52910_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,8,5,0,2] [7] [] t52910 = true := by
  decide +kernel
def t52909 : CertTree := (.branch false t88192 [(2,t88193),(3,t88194),(6,t88195),(8,t88196)])
theorem t52909_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,0,5,0,2] [7] [] t52909 = true := by
  dsimp only [t52909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88192_ok,t88193_ok,t88194_ok,t88195_ok,t88196_ok]
  decide +kernel
def t52908 : CertTree := (.branch false t88187 [(2,t88188),(5,t88189),(6,t88190),(8,t88191)])
theorem t52908_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,0,5,0,2] [7] [] t52908 = true := by
  dsimp only [t52908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88187_ok,t88188_ok,t88189_ok,t88190_ok,t88191_ok]
  decide +kernel
def t52907 : CertTree := (.dual 8 [(1,p 0xa94941544731468a41842082102),(1,p 0x14948f3463142108)] [])
theorem t52907_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,0,5,0,2] [7] [] t52907 = true := by
  decide +kernel
def t52906 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t52906_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,5,0,2] [8,7] [] t52906 = true := by
  decide +kernel
def t27048 : CertTree := (.branch false t52957 [(2,t52958),(3,t52959),(4,t52960),(6,t52961)])
theorem t27048_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,0,5,7,2] [] [] t27048 = true := by
  dsimp only [t27048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52957_ok,t52958_ok,t52959_ok,t52960_ok,t52961_ok]
  decide +kernel
def t27047 : CertTree := (.branch false t52952 [(2,t52953),(3,t52954),(4,t52955),(8,t52956)])
theorem t27047_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,7,5,0,2] [] [] t27047 = true := by
  dsimp only [t27047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52952_ok,t52953_ok,t52954_ok,t52955_ok,t52956_ok]
  decide +kernel
def t27046 : CertTree := (.branch false t52947 [(2,t52948),(3,t52949),(6,t52950),(8,t52951)])
theorem t27046_ok : checkTreeNode 11 72 8 [1,3,0,0,7,6,0,5,0,2] [] [] t27046 = true := by
  dsimp only [t27046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52947_ok,t52948_ok,t52949_ok,t52950_ok,t52951_ok]
  decide +kernel
def t27045 : CertTree := (.branch false t52942 [(2,t52943),(4,t52944),(6,t52945),(8,t52946)])
theorem t27045_ok : checkTreeNode 11 72 8 [1,3,0,7,0,6,0,5,0,2] [] [] t27045 = true := by
  dsimp only [t27045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52942_ok,t52943_ok,t52944_ok,t52945_ok,t52946_ok]
  decide +kernel
def t27044 : CertTree := (.branch false t52937 [(3,t52938),(4,t52939),(6,t52940),(8,t52941)])
theorem t27044_ok : checkTreeNode 11 72 8 [1,3,7,0,0,6,0,5,0,2] [] [] t27044 = true := by
  dsimp only [t27044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52937_ok,t52938_ok,t52939_ok,t52940_ok,t52941_ok]
  decide +kernel
def t27043 : CertTree := (.dual 4 [(1,p 0x1529282241cc34d24318818c2)] [])
theorem t27043_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,0,5,0,2] [7] [] t27043 = true := by
  decide +kernel
def t27042 : CertTree := (.branch false t52932 [(2,t52933),(3,t52934),(5,t52935),(6,t52936)])
theorem t27042_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,5,7,2] [] [] t27042 = true := by
  dsimp only [t27042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52932_ok,t52933_ok,t52934_ok,t52935_ok,t52936_ok]
  decide +kernel
def t27041 : CertTree := (.branch false t52927 [(2,t52928),(3,t52929),(5,t52930),(8,t52931)])
theorem t27041_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,7,5,0,2] [] [] t27041 = true := by
  dsimp only [t27041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52927_ok,t52928_ok,t52929_ok,t52930_ok,t52931_ok]
  decide +kernel
def t27040 : CertTree := (.branch false t52922 [(2,t52923),(3,t52924),(6,t52925),(8,t52926)])
theorem t27040_ok : checkTreeNode 11 72 8 [1,3,0,0,6,7,0,5,0,2] [] [] t27040 = true := by
  dsimp only [t27040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52922_ok,t52923_ok,t52924_ok,t52925_ok,t52926_ok]
  decide +kernel
def t27039 : CertTree := (.branch false t52917 [(2,t52918),(5,t52919),(6,t52920),(8,t52921)])
theorem t27039_ok : checkTreeNode 11 72 8 [1,3,0,7,6,0,0,5,0,2] [] [] t27039 = true := by
  dsimp only [t27039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52917_ok,t52918_ok,t52919_ok,t52920_ok,t52921_ok]
  decide +kernel
def t27038 : CertTree := (.branch false t52912 [(3,t52913),(5,t52914),(6,t52915),(8,t52916)])
theorem t27038_ok : checkTreeNode 11 72 8 [1,3,7,0,6,0,0,5,0,2] [] [] t27038 = true := by
  dsimp only [t27038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52912_ok,t52913_ok,t52914_ok,t52915_ok,t52916_ok]
  decide +kernel
def t27037 : CertTree := (.branch false t52906 [(2,t52907),(3,t52908),(5,t52909),(6,t52910),(8,t52911)])
theorem t27037_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,5,0,2] [7] [] t27037 = true := by
  dsimp only [t27037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52906_ok,t52907_ok,t52908_ok,t52909_ok,t52910_ok,t52911_ok]
  decide +kernel
def t11098 : CertTree := (.branch false t27043 [(2,t27044),(3,t27045),(4,t27046),(6,t27047),(8,t27048)])
theorem t11098_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,0,5,0,2] [] [] t11098 = true := by
  dsimp only [t11098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27043_ok,t27044_ok,t27045_ok,t27046_ok,t27047_ok,t27048_ok]
  decide +kernel
def t11097 : CertTree := (.branch false t27037 [(2,t27038),(3,t27039),(5,t27040),(6,t27041),(8,t27042)])
theorem t11097_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,0,5,0,2] [] [] t11097 = true := by
  dsimp only [t11097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27037_ok,t27038_ok,t27039_ok,t27040_ok,t27041_ok,t27042_ok]
  decide +kernel
end Pure11L72
