import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230507 : CertTree := (.conflictDup 0 4 6 10)
theorem t230507_ok : checkTreeNode 11 72 19 [3,1,18,6,7,8,12,5,9,2] [10] [] t230507 = true := by
  decide +kernel
def t230506 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230506_ok : checkTreeNode 11 72 19 [3,1,0,6,7,8,12,5,9,2] [18,10] [] t230506 = true := by
  decide +kernel
def t230195 : CertTree := (.branch false t230506 [(2,t230507)])
theorem t230195_ok : checkTreeNode 11 72 18 [3,1,0,6,7,8,12,5,9,2] [10] [] t230195 = true := by
  dsimp only [t230195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230506_ok,t230507_ok]
  decide +kernel
def t229526 : CertTree := (.advance 6 8 t230195)
theorem t229526_ok : checkTreeNode 11 72 17 [3,1,0,6,7,8,12,5,9,2] [10] [] t229526 = true := by
  dsimp only [t229526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230195_ok]
  decide +kernel
def t227804 : CertTree := (.conflictDup 2 5 5 10)
theorem t227804_ok : checkTreeNode 11 72 16 [3,1,15,11,6,10,8,5,7,2] [] [] t227804 = true := by
  decide +kernel
def t227803 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227803_ok : checkTreeNode 11 72 16 [3,1,0,11,6,10,8,5,7,2] [15] [] t227803 = true := by
  decide +kernel
def t227802 : CertTree := (.conflictDup 2 5 5 9)
theorem t227802_ok : checkTreeNode 11 72 16 [3,1,15,10,6,11,8,5,7,2] [] [] t227802 = true := by
  decide +kernel
def t227801 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t227801_ok : checkTreeNode 11 72 16 [3,1,0,10,6,11,8,5,7,2] [15] [] t227801 = true := by
  decide +kernel
def t227800 : CertTree := (.conflictDup 1 4 6 10)
theorem t227800_ok : checkTreeNode 11 72 16 [3,1,15,6,11,10,8,5,7,2] [] [] t227800 = true := by
  decide +kernel
def t227799 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t227799_ok : checkTreeNode 11 72 16 [3,1,0,6,11,10,8,5,7,2] [15] [] t227799 = true := by
  decide +kernel
def t227798 : CertTree := (.conflictDup 1 4 6 10)
theorem t227798_ok : checkTreeNode 11 72 16 [3,1,15,6,10,11,8,5,7,2] [] [] t227798 = true := by
  decide +kernel
def t227797 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t227797_ok : checkTreeNode 11 72 16 [3,1,0,6,10,11,8,5,7,2] [15] [] t227797 = true := by
  decide +kernel
def t227796 : CertTree := (.advance 7 10 t229526)
theorem t227796_ok : checkTreeNode 11 72 16 [3,1,0,6,7,8,12,5,9,2] [10] [] t227796 = true := by
  dsimp only [t227796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229526_ok]
  decide +kernel
def t224510 : CertTree := (.branch false t227803 [(2,t227804)])
theorem t224510_ok : checkTreeNode 11 72 15 [3,1,0,11,6,10,8,5,7,2] [] [] t224510 = true := by
  dsimp only [t224510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227803_ok,t227804_ok]
  decide +kernel
def t224509 : CertTree := (.branch false t227801 [(2,t227802)])
theorem t224509_ok : checkTreeNode 11 72 15 [3,1,0,10,6,11,8,5,7,2] [] [] t224509 = true := by
  dsimp only [t224509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227801_ok,t227802_ok]
  decide +kernel
def t224508 : CertTree := (.branch false t227799 [(2,t227800)])
theorem t224508_ok : checkTreeNode 11 72 15 [3,1,0,6,11,10,8,5,7,2] [] [] t224508 = true := by
  dsimp only [t224508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227799_ok,t227800_ok]
  decide +kernel
def t224507 : CertTree := (.branch false t227797 [(2,t227798)])
theorem t224507_ok : checkTreeNode 11 72 15 [3,1,0,6,10,11,8,5,7,2] [] [] t224507 = true := by
  dsimp only [t224507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227797_ok,t227798_ok]
  decide +kernel
def t224506 : CertTree := (.advance 4 6 t227796)
theorem t224506_ok : checkTreeNode 11 72 15 [3,1,0,6,7,8,12,5,9,2] [10] [] t224506 = true := by
  dsimp only [t224506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227796_ok]
  decide +kernel
def t216983 : CertTree := (.conflictDup 1 3 7 10)
theorem t216983_ok : checkTreeNode 11 72 14 [3,1,13,8,11,6,10,5,7,2] [] [] t216983 = true := by
  decide +kernel
def t216982 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t216982_ok : checkTreeNode 11 72 14 [3,1,0,8,11,6,10,5,7,2] [13] [] t216982 = true := by
  decide +kernel
def t216981 : CertTree := (.advance 7 10 t224510)
theorem t216981_ok : checkTreeNode 11 72 14 [3,1,0,11,6,10,8,5,7,2] [] [] t216981 = true := by
  dsimp only [t216981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224510_ok]
  decide +kernel
def t216980 : CertTree := (.advance 7 10 t224509)
theorem t216980_ok : checkTreeNode 11 72 14 [3,1,0,10,6,11,8,5,7,2] [] [] t216980 = true := by
  dsimp only [t216980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224509_ok]
  decide +kernel
def t216979 : CertTree := (.advance 7 10 t224508)
theorem t216979_ok : checkTreeNode 11 72 14 [3,1,0,6,11,10,8,5,7,2] [] [] t216979 = true := by
  dsimp only [t216979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224508_ok]
  decide +kernel
def t216978 : CertTree := (.advance 7 10 t224507)
theorem t216978_ok : checkTreeNode 11 72 14 [3,1,0,6,10,11,8,5,7,2] [] [] t216978 = true := by
  dsimp only [t216978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224507_ok]
  decide +kernel
def t216977 : CertTree := (.conflictDup 1 3 7 10)
theorem t216977_ok : checkTreeNode 11 72 14 [3,1,13,6,11,8,10,5,7,2] [] [] t216977 = true := by
  decide +kernel
def t216976 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t216976_ok : checkTreeNode 11 72 14 [3,1,0,6,11,8,10,5,7,2] [13] [] t216976 = true := by
  decide +kernel
def t216975 : CertTree := (.advance 7 9 t224506)
theorem t216975_ok : checkTreeNode 11 72 14 [3,1,0,6,7,8,12,5,9,2] [10] [] t216975 = true := by
  dsimp only [t216975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224506_ok]
  decide +kernel
def t201540 : CertTree := (.branch false t216982 [(2,t216983)])
theorem t201540_ok : checkTreeNode 11 72 13 [3,1,0,8,11,6,10,5,7,2] [] [] t201540 = true := by
  dsimp only [t201540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216982_ok,t216983_ok]
  decide +kernel
def t201539 : CertTree := (.conflictDup 6 8 8 10)
theorem t201539_ok : checkTreeNode 11 72 13 [3,1,7,0,10,6,9,5,12,2] [] [] t201539 = true := by
  decide +kernel
def t201538 : CertTree := (.conflictDup 1 4 5 8)
theorem t201538_ok : checkTreeNode 11 72 13 [3,1,7,12,10,6,9,5,0,2] [] [] t201538 = true := by
  decide +kernel
def t201537 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201537_ok : checkTreeNode 11 72 13 [3,1,7,0,10,6,9,5,0,2] [12] [] t201537 = true := by
  decide +kernel
def t201536 : CertTree := (.conflictDup 6 8 8 10)
theorem t201536_ok : checkTreeNode 11 72 13 [3,1,7,10,0,6,9,5,12,2] [] [] t201536 = true := by
  decide +kernel
def t201535 : CertTree := (.conflictDup 1 4 4 6)
theorem t201535_ok : checkTreeNode 11 72 13 [3,1,7,10,12,6,9,5,0,2] [] [] t201535 = true := by
  decide +kernel
def t201534 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t201534_ok : checkTreeNode 11 72 13 [3,1,7,10,0,6,9,5,0,2] [12] [] t201534 = true := by
  decide +kernel
def t201533 : CertTree := (.conflictDup 3 5 7 10)
theorem t201533_ok : checkTreeNode 11 72 13 [3,1,7,10,9,6,0,5,12,2] [] [] t201533 = true := by
  decide +kernel
def t201532 : CertTree := (.conflictDup 2 4 6 8)
theorem t201532_ok : checkTreeNode 11 72 13 [3,1,7,10,9,6,12,5,0,2] [] [] t201532 = true := by
  decide +kernel
def t201531 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t201531_ok : checkTreeNode 11 72 13 [3,1,7,10,9,6,0,5,0,2] [12] [] t201531 = true := by
  decide +kernel
def t201530 : CertTree := (.advance 6 8 t216981)
theorem t201530_ok : checkTreeNode 11 72 13 [3,1,0,11,6,10,8,5,7,2] [] [] t201530 = true := by
  dsimp only [t201530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216981_ok]
  decide +kernel
def t201529 : CertTree := (.advance 6 8 t216980)
theorem t201529_ok : checkTreeNode 11 72 13 [3,1,0,10,6,11,8,5,7,2] [] [] t201529 = true := by
  dsimp only [t201529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216980_ok]
  decide +kernel
def t201528 : CertTree := (.conflictDup 6 8 8 10)
theorem t201528_ok : checkTreeNode 11 72 13 [3,1,7,0,6,10,9,5,12,2] [] [] t201528 = true := by
  decide +kernel
def t201527 : CertTree := (.conflictDup 2 4 5 7)
theorem t201527_ok : checkTreeNode 11 72 13 [3,1,7,12,6,10,9,5,0,2] [] [] t201527 = true := by
  decide +kernel
def t201526 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201526_ok : checkTreeNode 11 72 13 [3,1,7,0,6,10,9,5,0,2] [12] [] t201526 = true := by
  decide +kernel
def t201525 : CertTree := (.conflictDup 6 8 8 10)
theorem t201525_ok : checkTreeNode 11 72 13 [3,1,7,10,6,0,9,5,12,2] [] [] t201525 = true := by
  decide +kernel
def t201524 : CertTree := (.conflictDup 0 4 5 7)
theorem t201524_ok : checkTreeNode 11 72 13 [3,1,7,10,6,12,9,5,0,2] [] [] t201524 = true := by
  decide +kernel
def t201523 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201523_ok : checkTreeNode 11 72 13 [3,1,7,10,6,0,9,5,0,2] [12] [] t201523 = true := by
  decide +kernel
def t201522 : CertTree := (.conflictDup 2 4 7 9)
theorem t201522_ok : checkTreeNode 11 72 13 [3,1,7,10,6,9,0,5,12,2] [] [] t201522 = true := by
  decide +kernel
def t201521 : CertTree := (.conflictDup 2 4 6 8)
theorem t201521_ok : checkTreeNode 11 72 13 [3,1,7,10,6,9,12,5,0,2] [] [] t201521 = true := by
  decide +kernel
def t201520 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t201520_ok : checkTreeNode 11 72 13 [3,1,7,10,6,9,0,5,0,2] [12] [] t201520 = true := by
  decide +kernel
def t201519 : CertTree := (.advance 6 8 t216979)
theorem t201519_ok : checkTreeNode 11 72 13 [3,1,0,6,11,10,8,5,7,2] [] [] t201519 = true := by
  dsimp only [t201519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216979_ok]
  decide +kernel
def t201518 : CertTree := (.advance 6 8 t216978)
theorem t201518_ok : checkTreeNode 11 72 13 [3,1,0,6,10,11,8,5,7,2] [] [] t201518 = true := by
  dsimp only [t201518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216978_ok]
  decide +kernel
def t201517 : CertTree := (.branch false t216976 [(2,t216977)])
theorem t201517_ok : checkTreeNode 11 72 13 [3,1,0,6,11,8,10,5,7,2] [] [] t201517 = true := by
  dsimp only [t201517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216976_ok,t216977_ok]
  decide +kernel
def t201516 : CertTree := (.advance 3 5 t216975)
theorem t201516_ok : checkTreeNode 11 72 13 [3,1,0,6,7,8,12,5,9,2] [10] [] t201516 = true := by
  dsimp only [t201516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216975_ok]
  decide +kernel
def t201515 : CertTree := (.conflictDup 0 3 7 10)
theorem t201515_ok : checkTreeNode 11 72 13 [3,1,12,6,7,8,0,5,9,2] [10] [] t201515 = true := by
  decide +kernel
def t201514 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t201514_ok : checkTreeNode 11 72 13 [3,1,0,6,7,8,0,5,9,2] [12,10] [] t201514 = true := by
  decide +kernel
def t175056 : CertTree := (.advance 7 9 t201540)
theorem t175056_ok : checkTreeNode 11 72 12 [3,1,0,8,11,6,10,5,7,2] [] [] t175056 = true := by
  dsimp only [t175056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201540_ok]
  decide +kernel
def t175055 : CertTree := (.conflictDup 1 3 7 9)
theorem t175055_ok : checkTreeNode 11 72 12 [3,1,11,8,0,6,10,5,7,2] [] [] t175055 = true := by
  decide +kernel
def t175054 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175054_ok : checkTreeNode 11 72 12 [3,1,0,8,0,6,10,5,7,2] [11] [] t175054 = true := by
  decide +kernel
def t175053 : CertTree := (.conflictDup 4 6 6 8)
theorem t175053_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,11,5,7,2] [] [] t175053 = true := by
  decide +kernel
def t175052 : CertTree := (.conflictDup 1 3 7 9)
theorem t175052_ok : checkTreeNode 11 72 12 [3,1,11,8,10,6,0,5,7,2] [] [] t175052 = true := by
  decide +kernel
def t175051 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t175051_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,0,5,7,2] [11] [] t175051 = true := by
  decide +kernel
def t175050 : CertTree := (.conflictDup 4 6 8 10)
theorem t175050_ok : checkTreeNode 11 72 12 [3,1,8,0,7,6,10,5,11,2] [] [] t175050 = true := by
  decide +kernel
def t175049 : CertTree := (.conflictDup 0 4 4 7)
theorem t175049_ok : checkTreeNode 11 72 12 [3,1,8,11,7,6,10,5,0,2] [] [] t175049 = true := by
  decide +kernel
def t175048 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175048_ok : checkTreeNode 11 72 12 [3,1,8,0,7,6,10,5,0,2] [11] [] t175048 = true := by
  decide +kernel
def t175047 : CertTree := (.conflictDup 4 6 8 10)
theorem t175047_ok : checkTreeNode 11 72 12 [3,1,8,10,7,6,0,5,11,2] [] [] t175047 = true := by
  decide +kernel
def t175046 : CertTree := (.conflictDup 0 4 5 8)
theorem t175046_ok : checkTreeNode 11 72 12 [3,1,8,10,7,6,11,5,0,2] [] [] t175046 = true := by
  decide +kernel
def t175045 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t175045_ok : checkTreeNode 11 72 12 [3,1,8,10,7,6,0,5,0,2] [11] [] t175045 = true := by
  decide +kernel
def t175044 : CertTree := (.branch false t201537 [(3,t201538),(8,t201539)])
theorem t175044_ok : checkTreeNode 11 72 12 [3,1,7,0,10,6,9,5,0,2] [] [] t175044 = true := by
  dsimp only [t175044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201537_ok,t201538_ok,t201539_ok]
  decide +kernel
def t175043 : CertTree := (.branch false t201534 [(4,t201535),(8,t201536)])
theorem t175043_ok : checkTreeNode 11 72 12 [3,1,7,10,0,6,9,5,0,2] [] [] t175043 = true := by
  dsimp only [t175043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201534_ok,t201535_ok,t201536_ok]
  decide +kernel
def t175042 : CertTree := (.branch false t201531 [(6,t201532),(8,t201533)])
theorem t175042_ok : checkTreeNode 11 72 12 [3,1,7,10,9,6,0,5,0,2] [] [] t175042 = true := by
  dsimp only [t175042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201531_ok,t201532_ok,t201533_ok]
  decide +kernel
def t175041 : CertTree := (.advance 7 9 t201530)
theorem t175041_ok : checkTreeNode 11 72 12 [3,1,0,11,6,10,8,5,7,2] [] [] t175041 = true := by
  dsimp only [t175041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201530_ok]
  decide +kernel
def t175040 : CertTree := (.conflictDup 1 3 7 9)
theorem t175040_ok : checkTreeNode 11 72 12 [3,1,11,0,6,10,8,5,7,2] [] [] t175040 = true := by
  decide +kernel
def t175039 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t175039_ok : checkTreeNode 11 72 12 [3,1,0,0,6,10,8,5,7,2] [11] [] t175039 = true := by
  decide +kernel
def t175038 : CertTree := (.advance 7 9 t201529)
theorem t175038_ok : checkTreeNode 11 72 12 [3,1,0,10,6,11,8,5,7,2] [] [] t175038 = true := by
  dsimp only [t175038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201529_ok]
  decide +kernel
def t175037 : CertTree := (.conflictDup 1 3 7 9)
theorem t175037_ok : checkTreeNode 11 72 12 [3,1,11,10,6,0,8,5,7,2] [] [] t175037 = true := by
  decide +kernel
def t175036 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t175036_ok : checkTreeNode 11 72 12 [3,1,0,10,6,0,8,5,7,2] [11] [] t175036 = true := by
  decide +kernel
def t175035 : CertTree := (.conflictDup 0 3 8 10)
theorem t175035_ok : checkTreeNode 11 72 12 [3,1,9,0,6,8,7,5,11,2] [] [] t175035 = true := by
  decide +kernel
def t175034 : CertTree := (.conflictDup 2 4 5 8)
theorem t175034_ok : checkTreeNode 11 72 12 [3,1,9,11,6,8,7,5,0,2] [] [] t175034 = true := by
  decide +kernel
def t175033 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175033_ok : checkTreeNode 11 72 12 [3,1,9,0,6,8,7,5,0,2] [11] [] t175033 = true := by
  decide +kernel
def t175032 : CertTree := (.conflictDup 0 3 8 10)
theorem t175032_ok : checkTreeNode 11 72 12 [3,1,9,8,6,0,7,5,11,2] [] [] t175032 = true := by
  decide +kernel
def t175031 : CertTree := (.conflictDup 2 5 5 8)
theorem t175031_ok : checkTreeNode 11 72 12 [3,1,9,8,6,11,7,5,0,2] [] [] t175031 = true := by
  decide +kernel
def t175030 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t175030_ok : checkTreeNode 11 72 12 [3,1,9,8,6,0,7,5,0,2] [11] [] t175030 = true := by
  decide +kernel
def t175029 : CertTree := (.conflictDup 4 6 8 10)
theorem t175029_ok : checkTreeNode 11 72 12 [3,1,8,0,6,7,10,5,11,2] [] [] t175029 = true := by
  decide +kernel
def t175028 : CertTree := (.conflictDup 3 5 5 7)
theorem t175028_ok : checkTreeNode 11 72 12 [3,1,8,11,6,7,10,5,0,2] [] [] t175028 = true := by
  decide +kernel
def t175027 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175027_ok : checkTreeNode 11 72 12 [3,1,8,0,6,7,10,5,0,2] [11] [] t175027 = true := by
  decide +kernel
def t175026 : CertTree := (.conflictDup 4 6 8 10)
theorem t175026_ok : checkTreeNode 11 72 12 [3,1,8,10,6,7,0,5,11,2] [] [] t175026 = true := by
  decide +kernel
def t175025 : CertTree := (.conflictDup 3 5 6 8)
theorem t175025_ok : checkTreeNode 11 72 12 [3,1,8,10,6,7,11,5,0,2] [] [] t175025 = true := by
  decide +kernel
def t175024 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t175024_ok : checkTreeNode 11 72 12 [3,1,8,10,6,7,0,5,0,2] [11] [] t175024 = true := by
  decide +kernel
def t175023 : CertTree := (.branch false t201526 [(3,t201527),(8,t201528)])
theorem t175023_ok : checkTreeNode 11 72 12 [3,1,7,0,6,10,9,5,0,2] [] [] t175023 = true := by
  dsimp only [t175023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201526_ok,t201527_ok,t201528_ok]
  decide +kernel
def t175022 : CertTree := (.branch false t201523 [(5,t201524),(8,t201525)])
theorem t175022_ok : checkTreeNode 11 72 12 [3,1,7,10,6,0,9,5,0,2] [] [] t175022 = true := by
  dsimp only [t175022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201523_ok,t201524_ok,t201525_ok]
  decide +kernel
def t175021 : CertTree := (.branch false t201520 [(6,t201521),(8,t201522)])
theorem t175021_ok : checkTreeNode 11 72 12 [3,1,7,10,6,9,0,5,0,2] [] [] t175021 = true := by
  dsimp only [t175021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201520_ok,t201521_ok,t201522_ok]
  decide +kernel
def t175020 : CertTree := (.advance 7 9 t201519)
theorem t175020_ok : checkTreeNode 11 72 12 [3,1,0,6,11,10,8,5,7,2] [] [] t175020 = true := by
  dsimp only [t175020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201519_ok]
  decide +kernel
def t175019 : CertTree := (.conflictDup 1 3 7 9)
theorem t175019_ok : checkTreeNode 11 72 12 [3,1,11,6,0,10,8,5,7,2] [] [] t175019 = true := by
  decide +kernel
def t175018 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175018_ok : checkTreeNode 11 72 12 [3,1,0,6,0,10,8,5,7,2] [11] [] t175018 = true := by
  decide +kernel
def t175017 : CertTree := (.advance 7 9 t201518)
theorem t175017_ok : checkTreeNode 11 72 12 [3,1,0,6,10,11,8,5,7,2] [] [] t175017 = true := by
  dsimp only [t175017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201518_ok]
  decide +kernel
def t175016 : CertTree := (.conflictDup 1 3 7 9)
theorem t175016_ok : checkTreeNode 11 72 12 [3,1,11,6,10,0,8,5,7,2] [] [] t175016 = true := by
  decide +kernel
def t175015 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t175015_ok : checkTreeNode 11 72 12 [3,1,0,6,10,0,8,5,7,2] [11] [] t175015 = true := by
  decide +kernel
def t175014 : CertTree := (.advance 7 9 t201517)
theorem t175014_ok : checkTreeNode 11 72 12 [3,1,0,6,11,8,10,5,7,2] [] [] t175014 = true := by
  dsimp only [t175014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201517_ok]
  decide +kernel
def t175013 : CertTree := (.conflictDup 1 3 7 9)
theorem t175013_ok : checkTreeNode 11 72 12 [3,1,11,6,0,8,10,5,7,2] [] [] t175013 = true := by
  decide +kernel
def t175012 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175012_ok : checkTreeNode 11 72 12 [3,1,0,6,0,8,10,5,7,2] [11] [] t175012 = true := by
  decide +kernel
def t175011 : CertTree := (.conflictDup 3 5 6 8)
theorem t175011_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,11,5,7,2] [] [] t175011 = true := by
  decide +kernel
def t175010 : CertTree := (.conflictDup 1 3 7 9)
theorem t175010_ok : checkTreeNode 11 72 12 [3,1,11,6,10,8,0,5,7,2] [] [] t175010 = true := by
  decide +kernel
def t175009 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t175009_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,0,5,7,2] [11] [] t175009 = true := by
  decide +kernel
def t175008 : CertTree := (.conflictDup 4 6 6 9)
theorem t175008_ok : checkTreeNode 11 72 12 [3,1,0,6,11,9,7,5,8,2] [] [] t175008 = true := by
  decide +kernel
def t175007 : CertTree := (.conflictDup 0 3 7 10)
theorem t175007_ok : checkTreeNode 11 72 12 [3,1,11,6,0,9,7,5,8,2] [] [] t175007 = true := by
  decide +kernel
def t175006 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175006_ok : checkTreeNode 11 72 12 [3,1,0,6,0,9,7,5,8,2] [11] [] t175006 = true := by
  decide +kernel
def t175005 : CertTree := (.conflictDup 3 6 6 10)
theorem t175005_ok : checkTreeNode 11 72 12 [3,1,0,6,11,7,9,5,8,2] [] [] t175005 = true := by
  decide +kernel
def t175004 : CertTree := (.conflictDup 0 3 7 10)
theorem t175004_ok : checkTreeNode 11 72 12 [3,1,11,6,0,7,9,5,8,2] [] [] t175004 = true := by
  decide +kernel
def t175003 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175003_ok : checkTreeNode 11 72 12 [3,1,0,6,0,7,9,5,8,2] [11] [] t175003 = true := by
  decide +kernel
def t175002 : CertTree := (.branch false t201514 [(2,t201515),(6,t201516)])
theorem t175002_ok : checkTreeNode 11 72 12 [3,1,0,6,7,8,0,5,9,2] [10] [] t175002 = true := by
  dsimp only [t175002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201514_ok,t201515_ok,t201516_ok]
  decide +kernel
def t140441 : CertTree := (.branch false t175054 [(2,t175055),(4,t175056)])
theorem t140441_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,10,5,7,2] [] [] t140441 = true := by
  dsimp only [t140441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175054_ok,t175055_ok,t175056_ok]
  decide +kernel
def t140440 : CertTree := (.branch false t175051 [(2,t175052),(6,t175053)])
theorem t140440_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,0,5,7,2] [] [] t140440 = true := by
  dsimp only [t140440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175051_ok,t175052_ok,t175053_ok]
  decide +kernel
def t140439 : CertTree := (.conflictDup 0 3 7 10)
theorem t140439_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,0,5,7,2] [] [] t140439 = true := by
  decide +kernel
def t140438 : CertTree := (.dual 3 [(1,p 0x447398314a1c318818c2)] [])
theorem t140438_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,0,5,7,2] [10] [] t140438 = true := by
  decide +kernel
def t140437 : CertTree := (.conflictDup 6 8 8 10)
theorem t140437_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,7,5,10,2] [] [] t140437 = true := by
  decide +kernel
def t140436 : CertTree := (.conflictDup 0 3 4 6)
theorem t140436_ok : checkTreeNode 11 72 11 [3,1,10,9,8,6,7,5,0,2] [] [] t140436 = true := by
  decide +kernel
def t140435 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140435_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,7,5,0,2] [10] [] t140435 = true := by
  decide +kernel
def t140434 : CertTree := (.conflictDup 4 6 7 10)
theorem t140434_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,7,5,9,2] [] [] t140434 = true := by
  decide +kernel
def t140433 : CertTree := (.conflictDup 1 3 8 10)
theorem t140433_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,7,5,9,2] [] [] t140433 = true := by
  decide +kernel
def t140432 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140432_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,7,5,9,2] [10] [] t140432 = true := by
  decide +kernel
def t140431 : CertTree := (.conflictDup 6 8 8 10)
theorem t140431_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,7,5,10,2] [] [] t140431 = true := by
  decide +kernel
def t140430 : CertTree := (.conflictDup 2 4 5 8)
theorem t140430_ok : checkTreeNode 11 72 11 [3,1,10,8,9,6,7,5,0,2] [] [] t140430 = true := by
  decide +kernel
def t140429 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140429_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,7,5,0,2] [10] [] t140429 = true := by
  decide +kernel
def t140428 : CertTree := (.conflictDup 5 7 7 10)
theorem t140428_ok : checkTreeNode 11 72 11 [3,1,0,8,7,6,10,5,9,2] [] [] t140428 = true := by
  decide +kernel
def t140427 : CertTree := (.conflictDup 1 3 8 10)
theorem t140427_ok : checkTreeNode 11 72 11 [3,1,10,8,7,6,0,5,9,2] [] [] t140427 = true := by
  decide +kernel
def t140426 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t140426_ok : checkTreeNode 11 72 11 [3,1,0,8,7,6,0,5,9,2] [10] [] t140426 = true := by
  decide +kernel
def t140425 : CertTree := (.conflictDup 0 3 8 10)
theorem t140425_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,0,5,10,2] [] [] t140425 = true := by
  decide +kernel
def t140424 : CertTree := (.branch false t175048 [(3,t175049),(8,t175050)])
theorem t140424_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,10,5,0,2] [] [] t140424 = true := by
  dsimp only [t140424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175048_ok,t175049_ok,t175050_ok]
  decide +kernel
def t140423 : CertTree := (.branch false t175045 [(6,t175046),(8,t175047)])
theorem t140423_ok : checkTreeNode 11 72 11 [3,1,8,10,7,6,0,5,0,2] [] [] t140423 = true := by
  dsimp only [t140423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175045_ok,t175046_ok,t175047_ok]
  decide +kernel
def t140422 : CertTree := (.dual 9999 [(833,p 0x54a4a0a90730839468c41852082902),(1667,p 0x14948739c2108),(1667,p 0x94a439ce)] [])
theorem t140422_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,0,5,0,2] [10] [] t140422 = true := by
  decide +kernel
def t140421 : CertTree := (.conflictDup 4 6 7 9)
theorem t140421_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,8,5,10,2] [] [] t140421 = true := by
  decide +kernel
def t140420 : CertTree := (.conflictDup 0 3 5 7)
theorem t140420_ok : checkTreeNode 11 72 11 [3,1,10,7,9,6,8,5,0,2] [] [] t140420 = true := by
  decide +kernel
def t140419 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140419_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,8,5,0,2] [10] [] t140419 = true := by
  decide +kernel
def t140418 : CertTree := (.conflictDup 0 3 8 10)
theorem t140418_ok : checkTreeNode 11 72 11 [3,1,8,7,0,6,0,5,10,2] [] [] t140418 = true := by
  decide +kernel
def t140417 : CertTree := (.conflictDup 2 4 6 8)
theorem t140417_ok : checkTreeNode 11 72 11 [3,1,8,7,0,6,10,5,0,2] [] [] t140417 = true := by
  decide +kernel
def t140416 : CertTree := (.conflictDup 1 4 4 6)
theorem t140416_ok : checkTreeNode 11 72 11 [3,1,8,7,10,6,0,5,0,2] [] [] t140416 = true := by
  decide +kernel
def t140415 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t140415_ok : checkTreeNode 11 72 11 [3,1,8,7,0,6,0,5,0,2] [10] [] t140415 = true := by
  decide +kernel
def t140414 : CertTree := (.conflictDup 5 7 7 9)
theorem t140414_ok : checkTreeNode 11 72 11 [3,1,7,0,0,6,9,5,10,2] [] [] t140414 = true := by
  decide +kernel
def t140413 : CertTree := (.advance 0 3 t175044)
theorem t140413_ok : checkTreeNode 11 72 11 [3,1,7,0,10,6,9,5,0,2] [] [] t140413 = true := by
  dsimp only [t140413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175044_ok]
  decide +kernel
def t140412 : CertTree := (.advance 0 3 t175043)
theorem t140412_ok : checkTreeNode 11 72 11 [3,1,7,10,0,6,9,5,0,2] [] [] t140412 = true := by
  dsimp only [t140412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175043_ok]
  decide +kernel
def t140411 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t140411_ok : checkTreeNode 11 72 11 [3,1,7,0,0,6,9,5,0,2] [10] [] t140411 = true := by
  decide +kernel
def t140410 : CertTree := (.conflictDup 4 6 7 9)
theorem t140410_ok : checkTreeNode 11 72 11 [3,1,7,0,9,6,0,5,10,2] [] [] t140410 = true := by
  decide +kernel
def t140409 : CertTree := (.conflictDup 4 6 6 8)
theorem t140409_ok : checkTreeNode 11 72 11 [3,1,7,0,9,6,10,5,0,2] [] [] t140409 = true := by
  decide +kernel
def t140408 : CertTree := (.advance 0 3 t175042)
theorem t140408_ok : checkTreeNode 11 72 11 [3,1,7,10,9,6,0,5,0,2] [] [] t140408 = true := by
  dsimp only [t140408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175042_ok]
  decide +kernel
def t140407 : CertTree := (.dual 9999 [(833,p 0x54a4a0a90730839468c41852082902),(1667,p 0x14948739c2108),(1667,p 0x94a439ce)] [])
theorem t140407_ok : checkTreeNode 11 72 11 [3,1,7,0,9,6,0,5,0,2] [10] [] t140407 = true := by
  decide +kernel
def t140406 : CertTree := (.conflictDup 1 4 7 10)
theorem t140406_ok : checkTreeNode 11 72 11 [3,1,7,9,0,6,0,5,10,2] [] [] t140406 = true := by
  decide +kernel
def t140405 : CertTree := (.conflictDup 2 4 5 7)
theorem t140405_ok : checkTreeNode 11 72 11 [3,1,7,9,0,6,10,5,0,2] [] [] t140405 = true := by
  decide +kernel
def t140404 : CertTree := (.conflictDup 2 4 4 6)
theorem t140404_ok : checkTreeNode 11 72 11 [3,1,7,9,10,6,0,5,0,2] [] [] t140404 = true := by
  decide +kernel
def t140403 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t140403_ok : checkTreeNode 11 72 11 [3,1,7,9,0,6,0,5,0,2] [10] [] t140403 = true := by
  decide +kernel
def t140402 : CertTree := (.branch false t175039 [(2,t175040),(3,t175041)])
theorem t140402_ok : checkTreeNode 11 72 11 [3,1,0,0,6,10,8,5,7,2] [] [] t140402 = true := by
  dsimp only [t140402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175039_ok,t175040_ok,t175041_ok]
  decide +kernel
def t140401 : CertTree := (.branch false t175036 [(2,t175037),(5,t175038)])
theorem t140401_ok : checkTreeNode 11 72 11 [3,1,0,10,6,0,8,5,7,2] [] [] t140401 = true := by
  dsimp only [t140401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175036_ok,t175037_ok,t175038_ok]
  decide +kernel
def t140400 : CertTree := (.conflictDup 0 3 7 10)
theorem t140400_ok : checkTreeNode 11 72 11 [3,1,10,0,6,0,8,5,7,2] [] [] t140400 = true := by
  decide +kernel
def t140399 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140399_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,8,5,7,2] [10] [] t140399 = true := by
  decide +kernel
def t140398 : CertTree := (.branch false t175033 [(3,t175034),(8,t175035)])
theorem t140398_ok : checkTreeNode 11 72 11 [3,1,9,0,6,8,7,5,0,2] [] [] t140398 = true := by
  dsimp only [t140398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175033_ok,t175034_ok,t175035_ok]
  decide +kernel
def t140397 : CertTree := (.conflictDup 6 8 8 10)
theorem t140397_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,7,5,10,2] [] [] t140397 = true := by
  decide +kernel
def t140396 : CertTree := (.conflictDup 0 4 4 7)
theorem t140396_ok : checkTreeNode 11 72 11 [3,1,10,8,6,9,7,5,0,2] [] [] t140396 = true := by
  decide +kernel
def t140395 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140395_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,7,5,0,2] [10] [] t140395 = true := by
  decide +kernel
def t140394 : CertTree := (.branch false t175030 [(5,t175031),(8,t175032)])
theorem t140394_ok : checkTreeNode 11 72 11 [3,1,9,8,6,0,7,5,0,2] [] [] t140394 = true := by
  dsimp only [t140394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175030_ok,t175031_ok,t175032_ok]
  decide +kernel
def t140393 : CertTree := (.conflictDup 0 3 8 10)
theorem t140393_ok : checkTreeNode 11 72 11 [3,1,8,0,6,7,0,5,10,2] [] [] t140393 = true := by
  decide +kernel
def t140392 : CertTree := (.branch false t175027 [(3,t175028),(8,t175029)])
theorem t140392_ok : checkTreeNode 11 72 11 [3,1,8,0,6,7,10,5,0,2] [] [] t140392 = true := by
  dsimp only [t140392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175027_ok,t175028_ok,t175029_ok]
  decide +kernel
def t140391 : CertTree := (.branch false t175024 [(6,t175025),(8,t175026)])
theorem t140391_ok : checkTreeNode 11 72 11 [3,1,8,10,6,7,0,5,0,2] [] [] t140391 = true := by
  dsimp only [t140391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175024_ok,t175025_ok,t175026_ok]
  decide +kernel
def t140390 : CertTree := (.dual 9999 [(833,p 0x54a4a0a90730839468c41852082902),(1667,p 0x14948739c2108),(1667,p 0x94a439ce)] [])
theorem t140390_ok : checkTreeNode 11 72 11 [3,1,8,0,6,7,0,5,0,2] [10] [] t140390 = true := by
  decide +kernel
def t140389 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t140389_ok : checkTreeNode 11 72 11 [3,1,7,0,6,0,9,5,10,2] [] [] t140389 = true := by
  decide +kernel
def t140388 : CertTree := (.advance 0 3 t175023)
theorem t140388_ok : checkTreeNode 11 72 11 [3,1,7,0,6,10,9,5,0,2] [] [] t140388 = true := by
  dsimp only [t140388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175023_ok]
  decide +kernel
def t140387 : CertTree := (.advance 0 3 t175022)
theorem t140387_ok : checkTreeNode 11 72 11 [3,1,7,10,6,0,9,5,0,2] [] [] t140387 = true := by
  dsimp only [t140387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175022_ok]
  decide +kernel
def t140386 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t140386_ok : checkTreeNode 11 72 11 [3,1,7,0,6,0,9,5,0,2] [10] [] t140386 = true := by
  decide +kernel
def t140385 : CertTree := (.conflictDup 4 6 7 9)
theorem t140385_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,0,5,10,2] [] [] t140385 = true := by
  decide +kernel
def t140384 : CertTree := (.conflictDup 4 6 6 8)
theorem t140384_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,10,5,0,2] [] [] t140384 = true := by
  decide +kernel
def t140383 : CertTree := (.advance 0 3 t175021)
theorem t140383_ok : checkTreeNode 11 72 11 [3,1,7,10,6,9,0,5,0,2] [] [] t140383 = true := by
  dsimp only [t140383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175021_ok]
  decide +kernel
def t140382 : CertTree := (.dual 9999 [(833,p 0x54a4a0a90730839468c41852082902),(1667,p 0x14948739c2108),(1667,p 0x94a439ce)] [])
theorem t140382_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,0,5,0,2] [10] [] t140382 = true := by
  decide +kernel
def t140381 : CertTree := (.branch false t175018 [(2,t175019),(4,t175020)])
theorem t140381_ok : checkTreeNode 11 72 11 [3,1,0,6,0,10,8,5,7,2] [] [] t140381 = true := by
  dsimp only [t140381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175018_ok,t175019_ok,t175020_ok]
  decide +kernel
def t140380 : CertTree := (.branch false t175015 [(2,t175016),(5,t175017)])
theorem t140380_ok : checkTreeNode 11 72 11 [3,1,0,6,10,0,8,5,7,2] [] [] t140380 = true := by
  dsimp only [t140380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175015_ok,t175016_ok,t175017_ok]
  decide +kernel
def t140379 : CertTree := (.conflictDup 0 3 7 10)
theorem t140379_ok : checkTreeNode 11 72 11 [3,1,10,6,0,0,8,5,7,2] [] [] t140379 = true := by
  decide +kernel
def t140378 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140378_ok : checkTreeNode 11 72 11 [3,1,0,6,0,0,8,5,7,2] [10] [] t140378 = true := by
  decide +kernel
def t140377 : CertTree := (.branch false t175012 [(2,t175013),(4,t175014)])
theorem t140377_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,10,5,7,2] [] [] t140377 = true := by
  dsimp only [t140377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175012_ok,t175013_ok,t175014_ok]
  decide +kernel
def t140376 : CertTree := (.branch false t175009 [(2,t175010),(6,t175011)])
theorem t140376_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,0,5,7,2] [] [] t140376 = true := by
  dsimp only [t140376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175009_ok,t175010_ok,t175011_ok]
  decide +kernel
def t140375 : CertTree := (.conflictDup 0 3 7 10)
theorem t140375_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,0,5,7,2] [] [] t140375 = true := by
  decide +kernel
def t140374 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t140374_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,0,5,7,2] [10] [] t140374 = true := by
  decide +kernel
def t140373 : CertTree := (.branch false t175006 [(2,t175007),(4,t175008)])
theorem t140373_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,7,5,8,2] [] [] t140373 = true := by
  dsimp only [t140373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175006_ok,t175007_ok,t175008_ok]
  decide +kernel
def t140372 : CertTree := (.conflictDup 3 5 7 10)
theorem t140372_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,7,5,9,2] [] [] t140372 = true := by
  decide +kernel
def t140371 : CertTree := (.conflictDup 1 3 8 10)
theorem t140371_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,7,5,9,2] [] [] t140371 = true := by
  decide +kernel
def t140370 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140370_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,7,5,9,2] [10] [] t140370 = true := by
  decide +kernel
def t140369 : CertTree := (.conflictDup 6 8 8 10)
theorem t140369_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,7,5,10,2] [] [] t140369 = true := by
  decide +kernel
def t140368 : CertTree := (.conflictDup 2 4 5 7)
theorem t140368_ok : checkTreeNode 11 72 11 [3,1,10,6,8,9,7,5,0,2] [] [] t140368 = true := by
  decide +kernel
def t140367 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140367_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,7,5,0,2] [10] [] t140367 = true := by
  decide +kernel
def t140366 : CertTree := (.branch false t175003 [(2,t175004),(4,t175005)])
theorem t140366_ok : checkTreeNode 11 72 11 [3,1,0,6,0,7,9,5,8,2] [] [] t140366 = true := by
  dsimp only [t140366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175003_ok,t175004_ok,t175005_ok]
  decide +kernel
def t140365 : CertTree := (.conflictDup 3 5 7 10)
theorem t140365_ok : checkTreeNode 11 72 11 [3,1,0,6,10,7,8,5,9,2] [] [] t140365 = true := by
  decide +kernel
def t140364 : CertTree := (.conflictDup 1 3 8 10)
theorem t140364_ok : checkTreeNode 11 72 11 [3,1,10,6,0,7,8,5,9,2] [] [] t140364 = true := by
  decide +kernel
def t140363 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140363_ok : checkTreeNode 11 72 11 [3,1,0,6,0,7,8,5,9,2] [10] [] t140363 = true := by
  decide +kernel
def t140362 : CertTree := (.conflictDup 4 6 6 8)
theorem t140362_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,10,5,9,2] [] [] t140362 = true := by
  decide +kernel
def t140361 : CertTree := (.conflictDup 1 3 8 10)
theorem t140361_ok : checkTreeNode 11 72 11 [3,1,10,6,7,8,0,5,9,2] [] [] t140361 = true := by
  decide +kernel
def t140360 : CertTree := (.advance 8 10 t175002)
theorem t140360_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,0,5,9,2] [10] [] t140360 = true := by
  dsimp only [t140360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175002_ok]
  decide +kernel
def t140359 : CertTree := (.conflictDup 5 7 7 10)
theorem t140359_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,9,5,10,2] [] [] t140359 = true := by
  decide +kernel
def t140358 : CertTree := (.conflictDup 0 3 6 8)
theorem t140358_ok : checkTreeNode 11 72 11 [3,1,10,6,7,8,9,5,0,2] [] [] t140358 = true := by
  decide +kernel
def t140357 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140357_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,9,5,0,2] [10] [] t140357 = true := by
  decide +kernel
def t140356 : CertTree := (.conflictDup 4 6 7 9)
theorem t140356_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,0,5,10,2] [9] [] t140356 = true := by
  decide +kernel
def t140355 : CertTree := (.conflictDup 4 6 6 8)
theorem t140355_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,10,5,0,2] [9] [] t140355 = true := by
  decide +kernel
def t140354 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t140354_ok : checkTreeNode 11 72 11 [3,1,10,6,7,8,0,5,0,2] [9] [] t140354 = true := by
  decide +kernel
def t140353 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t140353_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,0,5,0,2] [10,9] [] t140353 = true := by
  decide +kernel
def t101245 : CertTree := (.branch false t140438 [(2,t140439),(4,t140440),(6,t140441)])
theorem t101245_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,0,5,7,2] [] [] t101245 = true := by
  dsimp only [t101245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140438_ok,t140439_ok,t140440_ok,t140441_ok]
  decide +kernel
def t101244 : CertTree := (.conflictDup 4 6 7 9)
theorem t101244_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,7,5,9,2] [] [] t101244 = true := by
  decide +kernel
def t101243 : CertTree := (.branch false t140435 [(2,t140436),(8,t140437)])
theorem t101243_ok : checkTreeNode 11 72 10 [3,1,0,9,8,6,7,5,0,2] [] [] t101243 = true := by
  dsimp only [t101243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140435_ok,t140436_ok,t140437_ok]
  decide +kernel
def t101242 : CertTree := (.conflictDup 0 3 5 7)
theorem t101242_ok : checkTreeNode 11 72 10 [3,1,9,0,8,6,7,5,0,2] [] [] t101242 = true := by
  decide +kernel
def t101241 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101241_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,7,5,0,2] [9] [] t101241 = true := by
  decide +kernel
def t101240 : CertTree := (.branch false t140432 [(2,t140433),(4,t140434)])
theorem t101240_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,7,5,9,2] [] [] t101240 = true := by
  dsimp only [t101240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140432_ok,t140433_ok,t140434_ok]
  decide +kernel
def t101239 : CertTree := (.branch false t140429 [(2,t140430),(8,t140431)])
theorem t101239_ok : checkTreeNode 11 72 10 [3,1,0,8,9,6,7,5,0,2] [] [] t101239 = true := by
  dsimp only [t101239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140429_ok,t140430_ok,t140431_ok]
  decide +kernel
def t101238 : CertTree := (.conflictDup 1 4 5 8)
theorem t101238_ok : checkTreeNode 11 72 10 [3,1,9,8,0,6,7,5,0,2] [] [] t101238 = true := by
  decide +kernel
def t101237 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101237_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,7,5,0,2] [9] [] t101237 = true := by
  decide +kernel
def t101236 : CertTree := (.branch false t140426 [(2,t140427),(6,t140428)])
theorem t101236_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,0,5,9,2] [] [] t101236 = true := by
  dsimp only [t101236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140426_ok,t140427_ok,t140428_ok]
  decide +kernel
def t101235 : CertTree := (.conflictDup 3 5 5 7)
theorem t101235_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,9,5,0,2] [] [] t101235 = true := by
  decide +kernel
def t101234 : CertTree := (.conflictDup 0 3 4 6)
theorem t101234_ok : checkTreeNode 11 72 10 [3,1,9,8,7,6,0,5,0,2] [] [] t101234 = true := by
  decide +kernel
def t101233 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t101233_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,0,5,0,2] [9] [] t101233 = true := by
  decide +kernel
def t101232 : CertTree := (.branch false t140422 [(3,t140423),(6,t140424),(8,t140425)])
theorem t101232_ok : checkTreeNode 11 72 10 [3,1,8,0,7,6,0,5,0,2] [] [] t101232 = true := by
  dsimp only [t101232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140422_ok,t140423_ok,t140424_ok,t140425_ok]
  decide +kernel
def t101231 : CertTree := (.conflictDup 5 7 7 10)
theorem t101231_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,9,5,8,2] [] [] t101231 = true := by
  decide +kernel
def t101230 : CertTree := (.conflictDup 4 6 7 10)
theorem t101230_ok : checkTreeNode 11 72 10 [3,1,0,7,9,6,0,5,8,2] [] [] t101230 = true := by
  decide +kernel
def t101229 : CertTree := (.conflictDup 1 3 8 10)
theorem t101229_ok : checkTreeNode 11 72 10 [3,1,9,7,0,6,0,5,8,2] [] [] t101229 = true := by
  decide +kernel
def t101228 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t101228_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,0,5,8,2] [9] [] t101228 = true := by
  decide +kernel
def t101227 : CertTree := (.conflictDup 5 7 7 9)
theorem t101227_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,8,5,9,2] [] [] t101227 = true := by
  decide +kernel
def t101226 : CertTree := (.branch false t140419 [(2,t140420),(8,t140421)])
theorem t101226_ok : checkTreeNode 11 72 10 [3,1,0,7,9,6,8,5,0,2] [] [] t101226 = true := by
  dsimp only [t101226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140419_ok,t140420_ok,t140421_ok]
  decide +kernel
def t101225 : CertTree := (.conflictDup 0 3 6 8)
theorem t101225_ok : checkTreeNode 11 72 10 [3,1,9,7,0,6,8,5,0,2] [] [] t101225 = true := by
  decide +kernel
def t101224 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101224_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,8,5,0,2] [9] [] t101224 = true := by
  decide +kernel
def t101223 : CertTree := (.conflictDup 4 6 7 9)
theorem t101223_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,0,5,9,2] [] [] t101223 = true := by
  decide +kernel
def t101222 : CertTree := (.conflictDup 4 6 6 8)
theorem t101222_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,9,5,0,2] [] [] t101222 = true := by
  decide +kernel
def t101221 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t101221_ok : checkTreeNode 11 72 10 [3,1,9,7,8,6,0,5,0,2] [] [] t101221 = true := by
  decide +kernel
def t101220 : CertTree := (.dual 6 [(1,p 0x2a52504c839839ca24418820c2)] [])
theorem t101220_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,0,5,0,2] [9] [] t101220 = true := by
  decide +kernel
def t101219 : CertTree := (.branch false t140415 [(4,t140416),(6,t140417),(8,t140418)])
theorem t101219_ok : checkTreeNode 11 72 10 [3,1,8,7,0,6,0,5,0,2] [] [] t101219 = true := by
  dsimp only [t101219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140415_ok,t140416_ok,t140417_ok,t140418_ok]
  decide +kernel
def t101218 : CertTree := (.conflictDup 0 3 8 10)
theorem t101218_ok : checkTreeNode 11 72 10 [3,1,7,0,0,6,0,5,9,2] [] [] t101218 = true := by
  decide +kernel
def t101217 : CertTree := (.branch false t140411 [(3,t140412),(4,t140413),(8,t140414)])
theorem t101217_ok : checkTreeNode 11 72 10 [3,1,7,0,0,6,9,5,0,2] [] [] t101217 = true := by
  dsimp only [t101217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140411_ok,t140412_ok,t140413_ok,t140414_ok]
  decide +kernel
def t101216 : CertTree := (.branch false t140407 [(3,t140408),(6,t140409),(8,t140410)])
theorem t101216_ok : checkTreeNode 11 72 10 [3,1,7,0,9,6,0,5,0,2] [] [] t101216 = true := by
  dsimp only [t101216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140407_ok,t140408_ok,t140409_ok,t140410_ok]
  decide +kernel
def t101215 : CertTree := (.branch false t140403 [(4,t140404),(6,t140405),(8,t140406)])
theorem t101215_ok : checkTreeNode 11 72 10 [3,1,7,9,0,6,0,5,0,2] [] [] t101215 = true := by
  dsimp only [t101215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140403_ok,t140404_ok,t140405_ok,t140406_ok]
  decide +kernel
def t101214 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t101214_ok : checkTreeNode 11 72 10 [3,1,7,0,0,6,0,5,0,2] [9] [] t101214 = true := by
  decide +kernel
def t101213 : CertTree := (.branch false t140399 [(2,t140400),(3,t140401),(5,t140402)])
theorem t101213_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,8,5,7,2] [] [] t101213 = true := by
  dsimp only [t101213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140399_ok,t140400_ok,t140401_ok,t140402_ok]
  decide +kernel
def t101212 : CertTree := (.conflictDup 4 6 7 10)
theorem t101212_ok : checkTreeNode 11 72 10 [3,1,0,0,6,9,7,5,8,2] [] [] t101212 = true := by
  decide +kernel
def t101211 : CertTree := (.conflictDup 3 5 7 10)
theorem t101211_ok : checkTreeNode 11 72 10 [3,1,0,9,6,0,7,5,8,2] [] [] t101211 = true := by
  decide +kernel
def t101210 : CertTree := (.conflictDup 1 3 8 10)
theorem t101210_ok : checkTreeNode 11 72 10 [3,1,9,0,6,0,7,5,8,2] [] [] t101210 = true := by
  decide +kernel
def t101209 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t101209_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,7,5,8,2] [9] [] t101209 = true := by
  decide +kernel
def t101208 : CertTree := (.conflictDup 4 6 7 9)
theorem t101208_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,7,5,9,2] [] [] t101208 = true := by
  decide +kernel
def t101207 : CertTree := (.conflictDup 3 5 5 7)
theorem t101207_ok : checkTreeNode 11 72 10 [3,1,0,9,6,8,7,5,0,2] [] [] t101207 = true := by
  decide +kernel
def t101206 : CertTree := (.advance 1 3 t140398)
theorem t101206_ok : checkTreeNode 11 72 10 [3,1,9,0,6,8,7,5,0,2] [] [] t101206 = true := by
  dsimp only [t101206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140398_ok]
  decide +kernel
def t101205 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101205_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,7,5,0,2] [9] [] t101205 = true := by
  decide +kernel
def t101204 : CertTree := (.conflictDup 3 5 7 9)
theorem t101204_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,7,5,9,2] [] [] t101204 = true := by
  decide +kernel
def t101203 : CertTree := (.branch false t140395 [(2,t140396),(8,t140397)])
theorem t101203_ok : checkTreeNode 11 72 10 [3,1,0,8,6,9,7,5,0,2] [] [] t101203 = true := by
  dsimp only [t101203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140395_ok,t140396_ok,t140397_ok]
  decide +kernel
def t101202 : CertTree := (.advance 1 3 t140394)
theorem t101202_ok : checkTreeNode 11 72 10 [3,1,9,8,6,0,7,5,0,2] [] [] t101202 = true := by
  dsimp only [t101202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140394_ok]
  decide +kernel
def t101201 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101201_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,7,5,0,2] [9] [] t101201 = true := by
  decide +kernel
def t101200 : CertTree := (.conflictDup 3 5 7 9)
theorem t101200_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,0,5,9,2] [] [] t101200 = true := by
  decide +kernel
def t101199 : CertTree := (.conflictDup 3 5 6 8)
theorem t101199_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,9,5,0,2] [] [] t101199 = true := by
  decide +kernel
def t101198 : CertTree := (.conflictDup 0 3 4 6)
theorem t101198_ok : checkTreeNode 11 72 10 [3,1,9,8,6,7,0,5,0,2] [] [] t101198 = true := by
  decide +kernel
def t101197 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t101197_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,0,5,0,2] [9] [] t101197 = true := by
  decide +kernel
def t101196 : CertTree := (.branch false t140390 [(3,t140391),(6,t140392),(8,t140393)])
theorem t101196_ok : checkTreeNode 11 72 10 [3,1,8,0,6,7,0,5,0,2] [] [] t101196 = true := by
  dsimp only [t101196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140390_ok,t140391_ok,t140392_ok,t140393_ok]
  decide +kernel
def t101195 : CertTree := (.conflictDup 4 6 7 9)
theorem t101195_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,0,5,9,2] [] [] t101195 = true := by
  decide +kernel
def t101194 : CertTree := (.conflictDup 4 6 6 8)
theorem t101194_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,9,5,0,2] [] [] t101194 = true := by
  decide +kernel
def t101193 : CertTree := (.conflictDup 0 3 3 5)
theorem t101193_ok : checkTreeNode 11 72 10 [3,1,9,7,6,8,0,5,0,2] [] [] t101193 = true := by
  decide +kernel
def t101192 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t101192_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,0,5,0,2] [9] [] t101192 = true := by
  decide +kernel
def t101191 : CertTree := (.conflictDup 0 3 8 10)
theorem t101191_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,0,5,9,2] [] [] t101191 = true := by
  decide +kernel
def t101190 : CertTree := (.branch false t140386 [(3,t140387),(5,t140388),(8,t140389)])
theorem t101190_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,9,5,0,2] [] [] t101190 = true := by
  dsimp only [t101190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140386_ok,t140387_ok,t140388_ok,t140389_ok]
  decide +kernel
def t101189 : CertTree := (.branch false t140382 [(3,t140383),(6,t140384),(8,t140385)])
theorem t101189_ok : checkTreeNode 11 72 10 [3,1,7,0,6,9,0,5,0,2] [] [] t101189 = true := by
  dsimp only [t101189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140382_ok,t140383_ok,t140384_ok,t140385_ok]
  decide +kernel
def t101188 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t101188_ok : checkTreeNode 11 72 10 [3,1,7,9,6,0,0,5,0,2] [] [] t101188 = true := by
  decide +kernel
def t101187 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101187_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,0,5,0,2] [9] [] t101187 = true := by
  decide +kernel
def t101186 : CertTree := (.branch false t140378 [(2,t140379),(4,t140380),(5,t140381)])
theorem t101186_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,8,5,7,2] [] [] t101186 = true := by
  dsimp only [t101186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140378_ok,t140379_ok,t140380_ok,t140381_ok]
  decide +kernel
def t101185 : CertTree := (.branch false t140374 [(2,t140375),(4,t140376),(6,t140377)])
theorem t101185_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,0,5,7,2] [] [] t101185 = true := by
  dsimp only [t101185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140374_ok,t140375_ok,t140376_ok,t140377_ok]
  decide +kernel
def t101184 : CertTree := (.advance 8 10 t140373)
theorem t101184_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,7,5,8,2] [] [] t101184 = true := by
  dsimp only [t101184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140373_ok]
  decide +kernel
def t101183 : CertTree := (.conflictDup 3 5 7 10)
theorem t101183_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,7,5,8,2] [] [] t101183 = true := by
  decide +kernel
def t101182 : CertTree := (.conflictDup 1 3 8 10)
theorem t101182_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,7,5,8,2] [] [] t101182 = true := by
  decide +kernel
def t101181 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101181_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,7,5,8,2] [9] [] t101181 = true := by
  decide +kernel
def t101180 : CertTree := (.branch false t140370 [(2,t140371),(4,t140372)])
theorem t101180_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,7,5,9,2] [] [] t101180 = true := by
  dsimp only [t101180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140370_ok,t140371_ok,t140372_ok]
  decide +kernel
def t101179 : CertTree := (.conflictDup 3 5 5 7)
theorem t101179_ok : checkTreeNode 11 72 10 [3,1,0,6,9,8,7,5,0,2] [] [] t101179 = true := by
  decide +kernel
def t101178 : CertTree := (.conflictDup 2 4 5 7)
theorem t101178_ok : checkTreeNode 11 72 10 [3,1,9,6,0,8,7,5,0,2] [] [] t101178 = true := by
  decide +kernel
def t101177 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101177_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,7,5,0,2] [9] [] t101177 = true := by
  decide +kernel
def t101176 : CertTree := (.conflictDup 3 5 7 9)
theorem t101176_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,7,5,9,2] [] [] t101176 = true := by
  decide +kernel
def t101175 : CertTree := (.branch false t140367 [(2,t140368),(8,t140369)])
theorem t101175_ok : checkTreeNode 11 72 10 [3,1,0,6,8,9,7,5,0,2] [] [] t101175 = true := by
  dsimp only [t101175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140367_ok,t140368_ok,t140369_ok]
  decide +kernel
def t101174 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t101174_ok : checkTreeNode 11 72 10 [3,1,9,6,8,0,7,5,0,2] [] [] t101174 = true := by
  decide +kernel
def t101173 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101173_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,7,5,0,2] [9] [] t101173 = true := by
  decide +kernel
def t101172 : CertTree := (.advance 8 10 t140366)
theorem t101172_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,9,5,8,2] [] [] t101172 = true := by
  dsimp only [t101172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140366_ok]
  decide +kernel
def t101171 : CertTree := (.conflictDup 3 5 7 10)
theorem t101171_ok : checkTreeNode 11 72 10 [3,1,0,6,9,7,0,5,8,2] [] [] t101171 = true := by
  decide +kernel
def t101170 : CertTree := (.conflictDup 1 3 8 10)
theorem t101170_ok : checkTreeNode 11 72 10 [3,1,9,6,0,7,0,5,8,2] [] [] t101170 = true := by
  decide +kernel
def t101169 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t101169_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,0,5,8,2] [9] [] t101169 = true := by
  decide +kernel
def t101168 : CertTree := (.branch false t140363 [(2,t140364),(4,t140365)])
theorem t101168_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,8,5,9,2] [] [] t101168 = true := by
  dsimp only [t101168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140363_ok,t140364_ok,t140365_ok]
  decide +kernel
def t101167 : CertTree := (.conflictDup 3 5 5 7)
theorem t101167_ok : checkTreeNode 11 72 10 [3,1,0,6,9,7,8,5,0,2] [] [] t101167 = true := by
  decide +kernel
def t101166 : CertTree := (.conflictDup 0 3 6 8)
theorem t101166_ok : checkTreeNode 11 72 10 [3,1,9,6,0,7,8,5,0,2] [] [] t101166 = true := by
  decide +kernel
def t101165 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101165_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,8,5,0,2] [9] [] t101165 = true := by
  decide +kernel
def t101164 : CertTree := (.conflictDup 3 5 7 9)
theorem t101164_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,0,5,9,2] [] [] t101164 = true := by
  decide +kernel
def t101163 : CertTree := (.conflictDup 3 5 6 8)
theorem t101163_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,9,5,0,2] [] [] t101163 = true := by
  decide +kernel
def t101162 : CertTree := (.conflictDup 2 4 4 6)
theorem t101162_ok : checkTreeNode 11 72 10 [3,1,9,6,8,7,0,5,0,2] [] [] t101162 = true := by
  decide +kernel
def t101161 : CertTree := (.dual 6 [(1,p 0x2a52504c839839ca24418820c2)] [])
theorem t101161_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,0,5,0,2] [9] [] t101161 = true := by
  decide +kernel
def t101160 : CertTree := (.branch false t140360 [(2,t140361),(6,t140362)])
theorem t101160_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,0,5,9,2] [] [] t101160 = true := by
  dsimp only [t101160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140360_ok,t140361_ok,t140362_ok]
  decide +kernel
def t101159 : CertTree := (.branch false t140357 [(2,t140358),(8,t140359)])
theorem t101159_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,9,5,0,2] [] [] t101159 = true := by
  dsimp only [t101159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140357_ok,t140358_ok,t140359_ok]
  decide +kernel
def t101158 : CertTree := (.conflictDup 2 4 4 6)
theorem t101158_ok : checkTreeNode 11 72 10 [3,1,9,6,7,8,0,5,0,2] [] [] t101158 = true := by
  decide +kernel
def t101157 : CertTree := (.branch false t140353 [(2,t140354),(6,t140355),(8,t140356)])
theorem t101157_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,0,5,0,2] [9] [] t101157 = true := by
  dsimp only [t101157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140353_ok,t140354_ok,t140355_ok,t140356_ok]
  decide +kernel
def t62481 : CertTree := (.conflictDup 5 7 7 10)
theorem t62481_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,8,5,7,2] [] [] t62481 = true := by
  decide +kernel
def t62480 : CertTree := (.conflictDup 4 6 7 10)
theorem t62480_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,0,5,7,2] [] [] t62480 = true := by
  decide +kernel
def t62479 : CertTree := (.advance 8 10 t101245)
theorem t62479_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,0,5,7,2] [] [] t62479 = true := by
  dsimp only [t62479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101245_ok]
  decide +kernel
def t62478 : CertTree := (.conflictDup 1 3 8 10)
theorem t62478_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,0,5,7,2] [] [] t62478 = true := by
  decide +kernel
def t62477 : CertTree := (.dual 10000 [(455,p 0x2a49cc34d24418820c2),(227,p 0x2641cc34d24418820c2),(454,p 0x2641cc34d24418818c2),(1591,p 0x20e71a58e18c4),(228,p 0x1ce71a48e18c4),(227,p 0x162108)] [])
theorem t62477_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,5,7,2] [8] [] t62477 = true := by
  decide +kernel
def t62476 : CertTree := (.conflictDup 5 7 7 9)
theorem t62476_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,7,5,8,2] [] [] t62476 = true := by
  decide +kernel
def t62475 : CertTree := (.branch false t101241 [(2,t101242),(3,t101243),(8,t101244)])
theorem t62475_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,7,5,0,2] [] [] t62475 = true := by
  dsimp only [t62475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101241_ok,t101242_ok,t101243_ok,t101244_ok]
  decide +kernel
def t62474 : CertTree := (.branch false t101237 [(2,t101238),(4,t101239),(8,t101240)])
theorem t62474_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,7,5,0,2] [] [] t62474 = true := by
  dsimp only [t62474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101237_ok,t101238_ok,t101239_ok,t101240_ok]
  decide +kernel
def t62473 : CertTree := (.conflictDup 0 3 6 8)
theorem t62473_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,7,5,0,2] [] [] t62473 = true := by
  decide +kernel
def t62472 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t62472_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,7,5,0,2] [8] [] t62472 = true := by
  decide +kernel
def t62471 : CertTree := (.conflictDup 4 6 7 9)
theorem t62471_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,0,5,8,2] [] [] t62471 = true := by
  decide +kernel
def t62470 : CertTree := (.conflictDup 4 6 6 8)
theorem t62470_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,8,5,0,2] [] [] t62470 = true := by
  decide +kernel
def t62469 : CertTree := (.branch false t101233 [(2,t101234),(6,t101235),(8,t101236)])
theorem t62469_ok : checkTreeNode 11 72 9 [3,1,0,8,7,6,0,5,0,2] [] [] t62469 = true := by
  dsimp only [t62469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101233_ok,t101234_ok,t101235_ok,t101236_ok]
  decide +kernel
def t62468 : CertTree := (.advance 1 3 t101232)
theorem t62468_ok : checkTreeNode 11 72 9 [3,1,8,0,7,6,0,5,0,2] [] [] t62468 = true := by
  dsimp only [t62468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101232_ok]
  decide +kernel
def t62467 : CertTree := (.dual 10 [(1,p 0xa94941520e60e728d2c418820c2),(1,p 0x54a4a088e730b1c318818c2)] [])
theorem t62467_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,0,5,0,2] [8] [] t62467 = true := by
  decide +kernel
def t62466 : CertTree := (.branch false t101228 [(2,t101229),(4,t101230),(6,t101231)])
theorem t62466_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,0,5,8,2] [] [] t62466 = true := by
  dsimp only [t62466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101228_ok,t101229_ok,t101230_ok,t101231_ok]
  decide +kernel
def t62465 : CertTree := (.branch false t101224 [(2,t101225),(4,t101226),(8,t101227)])
theorem t62465_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,8,5,0,2] [] [] t62465 = true := by
  dsimp only [t62465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101224_ok,t101225_ok,t101226_ok,t101227_ok]
  decide +kernel
def t62464 : CertTree := (.branch false t101220 [(2,t101221),(6,t101222),(8,t101223)])
theorem t62464_ok : checkTreeNode 11 72 9 [3,1,0,7,8,6,0,5,0,2] [] [] t62464 = true := by
  dsimp only [t62464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101220_ok,t101221_ok,t101222_ok,t101223_ok]
  decide +kernel
def t62463 : CertTree := (.advance 1 3 t101219)
theorem t62463_ok : checkTreeNode 11 72 9 [3,1,8,7,0,6,0,5,0,2] [] [] t62463 = true := by
  dsimp only [t62463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101219_ok]
  decide +kernel
def t62462 : CertTree := (.dual 11 [(1,p 0xa94941520e61e314824418820c2),(1,p 0xa94941120e61a314824418818c2),(1,p 0x94a4294a)] [])
theorem t62462_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,0,5,0,2] [8] [] t62462 = true := by
  decide +kernel
def t62461 : CertTree := (.branch false t101214 [(3,t101215),(4,t101216),(6,t101217),(8,t101218)])
theorem t62461_ok : checkTreeNode 11 72 9 [3,1,7,0,0,6,0,5,0,2] [] [] t62461 = true := by
  dsimp only [t62461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101214_ok,t101215_ok,t101216_ok,t101217_ok,t101218_ok]
  decide +kernel
def t62460 : CertTree := (.advance 8 10 t101213)
theorem t62460_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,8,5,7,2] [] [] t62460 = true := by
  dsimp only [t62460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101213_ok]
  decide +kernel
def t62459 : CertTree := (.conflictDup 4 6 7 10)
theorem t62459_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,0,5,7,2] [] [] t62459 = true := by
  decide +kernel
def t62458 : CertTree := (.conflictDup 3 5 7 10)
theorem t62458_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,0,5,7,2] [] [] t62458 = true := by
  decide +kernel
def t62457 : CertTree := (.conflictDup 1 3 8 10)
theorem t62457_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,0,5,7,2] [] [] t62457 = true := by
  decide +kernel
def t62456 : CertTree := (.dual 10000 [(3333,p 0x2668c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t62456_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,5,7,2] [8] [] t62456 = true := by
  decide +kernel
def t62455 : CertTree := (.branch false t101209 [(2,t101210),(3,t101211),(5,t101212)])
theorem t62455_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,7,5,8,2] [] [] t62455 = true := by
  dsimp only [t62455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101209_ok,t101210_ok,t101211_ok,t101212_ok]
  decide +kernel
def t62454 : CertTree := (.branch false t101205 [(2,t101206),(3,t101207),(8,t101208)])
theorem t62454_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,7,5,0,2] [] [] t62454 = true := by
  dsimp only [t62454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101205_ok,t101206_ok,t101207_ok,t101208_ok]
  decide +kernel
def t62453 : CertTree := (.branch false t101201 [(2,t101202),(5,t101203),(8,t101204)])
theorem t62453_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,7,5,0,2] [] [] t62453 = true := by
  dsimp only [t62453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101201_ok,t101202_ok,t101203_ok,t101204_ok]
  decide +kernel
def t62452 : CertTree := (.conflictDup 0 3 6 8)
theorem t62452_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,7,5,0,2] [] [] t62452 = true := by
  decide +kernel
def t62451 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62451_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,7,5,0,2] [8] [] t62451 = true := by
  decide +kernel
def t62450 : CertTree := (.conflictDup 4 6 7 9)
theorem t62450_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,0,5,8,2] [] [] t62450 = true := by
  decide +kernel
def t62449 : CertTree := (.conflictDup 4 6 6 8)
theorem t62449_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,8,5,0,2] [] [] t62449 = true := by
  decide +kernel
def t62448 : CertTree := (.branch false t101197 [(2,t101198),(6,t101199),(8,t101200)])
theorem t62448_ok : checkTreeNode 11 72 9 [3,1,0,8,6,7,0,5,0,2] [] [] t62448 = true := by
  dsimp only [t62448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101197_ok,t101198_ok,t101199_ok,t101200_ok]
  decide +kernel
def t62447 : CertTree := (.advance 1 3 t101196)
theorem t62447_ok : checkTreeNode 11 72 9 [3,1,8,0,6,7,0,5,0,2] [] [] t62447 = true := by
  dsimp only [t62447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101196_ok]
  decide +kernel
def t62446 : CertTree := (.dual 10 [(1,p 0xa94941520e60e728d2c418820c2),(1,p 0x54a4a088e730b1c318818c2)] [])
theorem t62446_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,0,5,0,2] [8] [] t62446 = true := by
  decide +kernel
def t62445 : CertTree := (.conflictDup 3 5 7 9)
theorem t62445_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,0,5,8,2] [] [] t62445 = true := by
  decide +kernel
def t62444 : CertTree := (.conflictDup 3 5 6 8)
theorem t62444_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,8,5,0,2] [] [] t62444 = true := by
  decide +kernel
def t62443 : CertTree := (.branch false t101192 [(2,t101193),(6,t101194),(8,t101195)])
theorem t62443_ok : checkTreeNode 11 72 9 [3,1,0,7,6,8,0,5,0,2] [] [] t62443 = true := by
  dsimp only [t62443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101192_ok,t101193_ok,t101194_ok,t101195_ok]
  decide +kernel
def t62442 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t62442_ok : checkTreeNode 11 72 9 [3,1,8,7,6,0,0,5,0,2] [] [] t62442 = true := by
  decide +kernel
def t62441 : CertTree := (.dual 10 [(1,p 0xa94941544731431882c418820c2),(1,p 0xa9494113c631431881c318818c2)] [])
theorem t62441_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,0,5,0,2] [8] [] t62441 = true := by
  decide +kernel
def t62440 : CertTree := (.branch false t101187 [(3,t101188),(5,t101189),(6,t101190),(8,t101191)])
theorem t62440_ok : checkTreeNode 11 72 9 [3,1,7,0,6,0,0,5,0,2] [] [] t62440 = true := by
  dsimp only [t62440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101187_ok,t101188_ok,t101189_ok,t101190_ok,t101191_ok]
  decide +kernel
def t62439 : CertTree := (.advance 8 10 t101186)
theorem t62439_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,8,5,7,2] [] [] t62439 = true := by
  dsimp only [t62439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101186_ok]
  decide +kernel
def t62438 : CertTree := (.advance 8 10 t101185)
theorem t62438_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,0,5,7,2] [] [] t62438 = true := by
  dsimp only [t62438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101185_ok]
  decide +kernel
def t62437 : CertTree := (.conflictDup 3 5 7 10)
theorem t62437_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,0,5,7,2] [] [] t62437 = true := by
  decide +kernel
def t62436 : CertTree := (.conflictDup 1 3 8 10)
theorem t62436_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,0,5,7,2] [] [] t62436 = true := by
  decide +kernel
def t62435 : CertTree := (.dual 5 [(1,p 0x2679a294824418818c2),(1,p 0x79a294a),(1,p 0x1a294a)] [])
theorem t62435_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,5,7,2] [8] [] t62435 = true := by
  decide +kernel
def t62434 : CertTree := (.branch false t101181 [(2,t101182),(4,t101183),(5,t101184)])
theorem t62434_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,7,5,8,2] [] [] t62434 = true := by
  dsimp only [t62434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101181_ok,t101182_ok,t101183_ok,t101184_ok]
  decide +kernel
def t62433 : CertTree := (.branch false t101177 [(2,t101178),(4,t101179),(8,t101180)])
theorem t62433_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,7,5,0,2] [] [] t62433 = true := by
  dsimp only [t62433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101177_ok,t101178_ok,t101179_ok,t101180_ok]
  decide +kernel
def t62432 : CertTree := (.branch false t101173 [(2,t101174),(5,t101175),(8,t101176)])
theorem t62432_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,7,5,0,2] [] [] t62432 = true := by
  dsimp only [t62432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101173_ok,t101174_ok,t101175_ok,t101176_ok]
  decide +kernel
def t62431 : CertTree := (.conflictDup 0 3 6 8)
theorem t62431_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,7,5,0,2] [] [] t62431 = true := by
  decide +kernel
def t62430 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62430_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,7,5,0,2] [8] [] t62430 = true := by
  decide +kernel
def t62429 : CertTree := (.branch false t101169 [(2,t101170),(4,t101171),(6,t101172)])
theorem t62429_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,0,5,8,2] [] [] t62429 = true := by
  dsimp only [t62429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101169_ok,t101170_ok,t101171_ok,t101172_ok]
  decide +kernel
def t62428 : CertTree := (.branch false t101165 [(2,t101166),(4,t101167),(8,t101168)])
theorem t62428_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,8,5,0,2] [] [] t62428 = true := by
  dsimp only [t62428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101165_ok,t101166_ok,t101167_ok,t101168_ok]
  decide +kernel
def t62427 : CertTree := (.branch false t101161 [(2,t101162),(6,t101163),(8,t101164)])
theorem t62427_ok : checkTreeNode 11 72 9 [3,1,0,6,8,7,0,5,0,2] [] [] t62427 = true := by
  dsimp only [t62427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101161_ok,t101162_ok,t101163_ok,t101164_ok]
  decide +kernel
def t62426 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t62426_ok : checkTreeNode 11 72 9 [3,1,8,6,0,7,0,5,0,2] [] [] t62426 = true := by
  decide +kernel
def t62425 : CertTree := (.dual 10004 [(455,p 0xa94941528e622394834518828c2),(909,p 0xa94941120e61a314824418820c2),(1363,p 0x14948739c294a)] [])
theorem t62425_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,0,5,0,2] [8] [] t62425 = true := by
  decide +kernel
def t62424 : CertTree := (.conflictDup 3 5 7 9)
theorem t62424_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,0,5,8,2] [] [] t62424 = true := by
  decide +kernel
def t62423 : CertTree := (.conflictDup 3 5 6 8)
theorem t62423_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,8,5,0,2] [] [] t62423 = true := by
  decide +kernel
def t62422 : CertTree := (.branch false t101157 [(2,t101158),(6,t101159),(8,t101160)])
theorem t62422_ok : checkTreeNode 11 72 9 [3,1,0,6,7,8,0,5,0,2] [] [] t62422 = true := by
  dsimp only [t62422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101157_ok,t101158_ok,t101159_ok,t101160_ok]
  decide +kernel
def t62421 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t62421_ok : checkTreeNode 11 72 9 [3,1,8,6,7,0,0,5,0,2] [] [] t62421 = true := by
  decide +kernel
def t62420 : CertTree := (.dual 7 [(1,p 0xa94941544731431882c418820c2)] [])
theorem t62420_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,0,5,0,2] [8] [] t62420 = true := by
  decide +kernel
def t31889 : CertTree := (.branch false t62477 [(2,t62478),(3,t62479),(4,t62480),(6,t62481)])
theorem t31889_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,0,5,7,2] [] [] t31889 = true := by
  dsimp only [t31889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62477_ok,t62478_ok,t62479_ok,t62480_ok,t62481_ok]
  decide +kernel
def t31888 : CertTree := (.branch false t62472 [(2,t62473),(3,t62474),(4,t62475),(8,t62476)])
theorem t31888_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,7,5,0,2] [] [] t31888 = true := by
  dsimp only [t31888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62472_ok,t62473_ok,t62474_ok,t62475_ok,t62476_ok]
  decide +kernel
def t31887 : CertTree := (.branch false t62467 [(2,t62468),(3,t62469),(6,t62470),(8,t62471)])
theorem t31887_ok : checkTreeNode 11 72 8 [3,1,0,0,7,6,0,5,0,2] [] [] t31887 = true := by
  dsimp only [t31887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62467_ok,t62468_ok,t62469_ok,t62470_ok,t62471_ok]
  decide +kernel
def t31886 : CertTree := (.branch false t62462 [(2,t62463),(4,t62464),(6,t62465),(8,t62466)])
theorem t31886_ok : checkTreeNode 11 72 8 [3,1,0,7,0,6,0,5,0,2] [] [] t31886 = true := by
  dsimp only [t31886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62462_ok,t62463_ok,t62464_ok,t62465_ok,t62466_ok]
  decide +kernel
def t31885 : CertTree := (.advance 1 3 t62461)
theorem t31885_ok : checkTreeNode 11 72 8 [3,1,7,0,0,6,0,5,0,2] [] [] t31885 = true := by
  dsimp only [t31885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62461_ok]
  decide +kernel
def t31884 : CertTree := (.dual 5 [(1,p 0x1529282241cc3cd24418818c2)] [])
theorem t31884_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,0,5,0,2] [7] [] t31884 = true := by
  decide +kernel
def t31883 : CertTree := (.branch false t62456 [(2,t62457),(3,t62458),(5,t62459),(6,t62460)])
theorem t31883_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,0,5,7,2] [] [] t31883 = true := by
  dsimp only [t31883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62456_ok,t62457_ok,t62458_ok,t62459_ok,t62460_ok]
  decide +kernel
def t31882 : CertTree := (.branch false t62451 [(2,t62452),(3,t62453),(5,t62454),(8,t62455)])
theorem t31882_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,7,5,0,2] [] [] t31882 = true := by
  dsimp only [t31882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62451_ok,t62452_ok,t62453_ok,t62454_ok,t62455_ok]
  decide +kernel
def t31881 : CertTree := (.branch false t62446 [(2,t62447),(3,t62448),(6,t62449),(8,t62450)])
theorem t31881_ok : checkTreeNode 11 72 8 [3,1,0,0,6,7,0,5,0,2] [] [] t31881 = true := by
  dsimp only [t31881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62446_ok,t62447_ok,t62448_ok,t62449_ok,t62450_ok]
  decide +kernel
def t31880 : CertTree := (.branch false t62441 [(2,t62442),(5,t62443),(6,t62444),(8,t62445)])
theorem t31880_ok : checkTreeNode 11 72 8 [3,1,0,7,6,0,0,5,0,2] [] [] t31880 = true := by
  dsimp only [t31880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62441_ok,t62442_ok,t62443_ok,t62444_ok,t62445_ok]
  decide +kernel
def t31879 : CertTree := (.advance 1 3 t62440)
theorem t31879_ok : checkTreeNode 11 72 8 [3,1,7,0,6,0,0,5,0,2] [] [] t31879 = true := by
  dsimp only [t31879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62440_ok]
  decide +kernel
def t31878 : CertTree := (.dual 10001 [(1250,p 0x1529282a88e628d2c418820c2),(417,p 0x1529281e78c628b1c318818c2),(416,p 0x52523c63182108)] [])
theorem t31878_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,0,5,0,2] [7] [] t31878 = true := by
  decide +kernel
def t31877 : CertTree := (.branch false t62435 [(2,t62436),(4,t62437),(5,t62438),(6,t62439)])
theorem t31877_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,0,5,7,2] [] [] t31877 = true := by
  dsimp only [t31877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62435_ok,t62436_ok,t62437_ok,t62438_ok,t62439_ok]
  decide +kernel
def t31876 : CertTree := (.branch false t62430 [(2,t62431),(4,t62432),(5,t62433),(8,t62434)])
theorem t31876_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,7,5,0,2] [] [] t31876 = true := by
  dsimp only [t31876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62430_ok,t62431_ok,t62432_ok,t62433_ok,t62434_ok]
  decide +kernel
def t31875 : CertTree := (.branch false t62425 [(2,t62426),(4,t62427),(6,t62428),(8,t62429)])
theorem t31875_ok : checkTreeNode 11 72 8 [3,1,0,6,0,7,0,5,0,2] [] [] t31875 = true := by
  dsimp only [t31875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62425_ok,t62426_ok,t62427_ok,t62428_ok,t62429_ok]
  decide +kernel
def t31874 : CertTree := (.branch false t62420 [(2,t62421),(5,t62422),(6,t62423),(8,t62424)])
theorem t31874_ok : checkTreeNode 11 72 8 [3,1,0,6,7,0,0,5,0,2] [] [] t31874 = true := by
  dsimp only [t31874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62420_ok,t62421_ok,t62422_ok,t62423_ok,t62424_ok]
  decide +kernel
def t31873 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t31873_ok : checkTreeNode 11 72 8 [3,1,7,6,0,0,0,5,0,2] [] [] t31873 = true := by
  decide +kernel
def t31872 : CertTree := (.dual 10001 [(1250,p 0x1529282a89e31482c418820c2),(417,p 0x1529281e79a29481c318818c2),(416,p 0xa4a479a294a)] [])
theorem t31872_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,0,5,0,2] [7] [] t31872 = true := by
  decide +kernel
def t13348 : CertTree := (.branch false t31884 [(2,t31885),(3,t31886),(4,t31887),(6,t31888),(8,t31889)])
theorem t13348_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,0,5,0,2] [] [] t13348 = true := by
  dsimp only [t13348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31884_ok,t31885_ok,t31886_ok,t31887_ok,t31888_ok,t31889_ok]
  decide +kernel
def t13347 : CertTree := (.branch false t31878 [(2,t31879),(3,t31880),(5,t31881),(6,t31882),(8,t31883)])
theorem t13347_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,0,5,0,2] [] [] t13347 = true := by
  dsimp only [t13347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31878_ok,t31879_ok,t31880_ok,t31881_ok,t31882_ok,t31883_ok]
  decide +kernel
def t13346 : CertTree := (.branch false t31872 [(2,t31873),(4,t31874),(5,t31875),(6,t31876),(8,t31877)])
theorem t13346_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,0,5,0,2] [] [] t13346 = true := by
  dsimp only [t13346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31872_ok,t31873_ok,t31874_ok,t31875_ok,t31876_ok,t31877_ok]
  decide +kernel
end Pure11L72
