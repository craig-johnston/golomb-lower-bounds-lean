import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230325 : CertTree := (.conflictDup 0 3 6 9)
theorem t230325_ok : checkTreeNode 11 72 19 [1,2,18,10,5,7,4,9,8,6] [] [] t230325 = true := by
  decide +kernel
def t230324 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230324_ok : checkTreeNode 11 72 19 [1,2,0,10,5,7,4,9,8,6] [18] [] t230324 = true := by
  decide +kernel
def t229835 : CertTree := (.branch false t230324 [(2,t230325)])
theorem t229835_ok : checkTreeNode 11 72 18 [1,2,0,10,5,7,4,9,8,6] [] [] t229835 = true := by
  dsimp only [t229835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230324_ok,t230325_ok]
  decide +kernel
def t229834 : CertTree := (.conflictDup 2 4 7 10)
theorem t229834_ok : checkTreeNode 11 72 18 [1,2,17,8,5,7,4,10,9,6] [] [] t229834 = true := by
  decide +kernel
def t229833 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229833_ok : checkTreeNode 11 72 18 [1,2,0,8,5,7,4,10,9,6] [17] [] t229833 = true := by
  decide +kernel
def t228464 : CertTree := (.advance 7 9 t229835)
theorem t228464_ok : checkTreeNode 11 72 17 [1,2,0,10,5,7,4,9,8,6] [] [] t228464 = true := by
  dsimp only [t228464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229835_ok]
  decide +kernel
def t228463 : CertTree := (.branch false t229833 [(2,t229834)])
theorem t228463_ok : checkTreeNode 11 72 17 [1,2,0,8,5,7,4,10,9,6] [] [] t228463 = true := by
  dsimp only [t228463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229833_ok,t229834_ok]
  decide +kernel
def t225830 : CertTree := (.advance 4 7 t228464)
theorem t225830_ok : checkTreeNode 11 72 16 [1,2,0,10,5,7,4,9,8,6] [] [] t225830 = true := by
  dsimp only [t225830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228464_ok]
  decide +kernel
def t225829 : CertTree := (.advance 4 7 t228463)
theorem t225829_ok : checkTreeNode 11 72 16 [1,2,0,8,5,7,4,10,9,6] [] [] t225829 = true := by
  dsimp only [t225829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228463_ok]
  decide +kernel
def t220345 : CertTree := (.advance 3 5 t225830)
theorem t220345_ok : checkTreeNode 11 72 15 [1,2,0,10,5,7,4,9,8,6] [] [] t220345 = true := by
  dsimp only [t220345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225830_ok]
  decide +kernel
def t220344 : CertTree := (.advance 8 10 t225829)
theorem t220344_ok : checkTreeNode 11 72 15 [1,2,0,8,5,7,4,10,9,6] [] [] t220344 = true := by
  dsimp only [t220344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225829_ok]
  decide +kernel
def t220343 : CertTree := (.conflictDup 3 5 8 10)
theorem t220343_ok : checkTreeNode 11 72 15 [1,2,7,14,5,11,4,8,13,6] [] [] t220343 = true := by
  decide +kernel
def t220342 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220342_ok : checkTreeNode 11 72 15 [1,2,7,0,5,11,4,8,13,6] [14] [] t220342 = true := by
  decide +kernel
def t207725 : CertTree := (.advance 8 10 t220345)
theorem t207725_ok : checkTreeNode 11 72 14 [1,2,0,10,5,7,4,9,8,6] [] [] t207725 = true := by
  dsimp only [t207725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220345_ok]
  decide +kernel
def t207724 : CertTree := (.advance 6 8 t220344)
theorem t207724_ok : checkTreeNode 11 72 14 [1,2,0,8,5,7,4,10,9,6] [] [] t207724 = true := by
  dsimp only [t207724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220344_ok]
  decide +kernel
def t207723 : CertTree := (.conflictDup 2 5 7 10)
theorem t207723_ok : checkTreeNode 11 72 14 [1,2,7,13,5,12,4,11,8,6] [] [] t207723 = true := by
  decide +kernel
def t207722 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207722_ok : checkTreeNode 11 72 14 [1,2,7,0,5,12,4,11,8,6] [13] [] t207722 = true := by
  decide +kernel
def t207721 : CertTree := (.conflictDup 0 5 7 10)
theorem t207721_ok : checkTreeNode 11 72 14 [1,2,7,12,5,11,4,13,8,6] [] [] t207721 = true := by
  decide +kernel
def t207720 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t207720_ok : checkTreeNode 11 72 14 [1,2,7,12,5,11,4,0,8,6] [13] [] t207720 = true := by
  decide +kernel
def t207719 : CertTree := (.conflictDup 5 7 8 10)
theorem t207719_ok : checkTreeNode 11 72 14 [1,2,7,0,5,13,4,8,11,6] [] [] t207719 = true := by
  decide +kernel
def t207718 : CertTree := (.conflictDup 2 5 7 10)
theorem t207718_ok : checkTreeNode 11 72 14 [1,2,7,13,5,0,4,8,11,6] [] [] t207718 = true := by
  decide +kernel
def t207717 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207717_ok : checkTreeNode 11 72 14 [1,2,7,0,5,0,4,8,11,6] [13] [] t207717 = true := by
  decide +kernel
def t207716 : CertTree := (.branch false t220342 [(3,t220343)])
theorem t207716_ok : checkTreeNode 11 72 14 [1,2,7,0,5,11,4,8,13,6] [] [] t207716 = true := by
  dsimp only [t207716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220342_ok,t220343_ok]
  decide +kernel
def t207715 : CertTree := (.conflictDup 0 4 5 8)
theorem t207715_ok : checkTreeNode 11 72 14 [1,2,7,13,5,11,4,8,0,6] [] [] t207715 = true := by
  decide +kernel
def t207714 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207714_ok : checkTreeNode 11 72 14 [1,2,7,0,5,11,4,8,0,6] [13] [] t207714 = true := by
  decide +kernel
def t207713 : CertTree := (.conflictDup 0 5 7 10)
theorem t207713_ok : checkTreeNode 11 72 14 [1,2,7,12,5,11,4,13,6,8] [] [] t207713 = true := by
  decide +kernel
def t207712 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t207712_ok : checkTreeNode 11 72 14 [1,2,7,12,5,11,4,0,6,8] [13] [] t207712 = true := by
  decide +kernel
def t207711 : CertTree := (.conflictDup 4 6 6 9)
theorem t207711_ok : checkTreeNode 11 72 14 [1,2,9,0,5,13,4,6,8,7] [] [] t207711 = true := by
  decide +kernel
def t207710 : CertTree := (.conflictDup 0 4 6 10)
theorem t207710_ok : checkTreeNode 11 72 14 [1,2,9,13,5,0,4,6,8,7] [] [] t207710 = true := by
  decide +kernel
def t207709 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207709_ok : checkTreeNode 11 72 14 [1,2,9,0,5,0,4,6,8,7] [13] [] t207709 = true := by
  decide +kernel
def t183522 : CertTree := (.advance 6 8 t207725)
theorem t183522_ok : checkTreeNode 11 72 13 [1,2,0,10,5,7,4,9,8,6] [] [] t183522 = true := by
  dsimp only [t183522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207725_ok]
  decide +kernel
def t183521 : CertTree := (.advance 3 5 t207724)
theorem t183521_ok : checkTreeNode 11 72 13 [1,2,0,8,5,7,4,10,9,6] [] [] t183521 = true := by
  dsimp only [t183521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207724_ok]
  decide +kernel
def t183520 : CertTree := (.branch false t207722 [(3,t207723)])
theorem t183520_ok : checkTreeNode 11 72 13 [1,2,7,0,5,12,4,11,8,6] [] [] t183520 = true := by
  dsimp only [t183520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207722_ok,t207723_ok]
  decide +kernel
def t183519 : CertTree := (.conflictDup 2 4 7 9)
theorem t183519_ok : checkTreeNode 11 72 13 [1,2,7,12,5,0,4,11,8,6] [] [] t183519 = true := by
  decide +kernel
def t183518 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183518_ok : checkTreeNode 11 72 13 [1,2,7,0,5,0,4,11,8,6] [12] [] t183518 = true := by
  decide +kernel
def t183517 : CertTree := (.conflictDup 4 7 7 9)
theorem t183517_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,4,12,8,6] [] [] t183517 = true := by
  decide +kernel
def t183516 : CertTree := (.branch false t207720 [(7,t207721)])
theorem t183516_ok : checkTreeNode 11 72 13 [1,2,7,12,5,11,4,0,8,6] [] [] t183516 = true := by
  dsimp only [t183516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207720_ok,t207721_ok]
  decide +kernel
def t183515 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t183515_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,4,0,8,6] [12] [] t183515 = true := by
  decide +kernel
def t183514 : CertTree := (.conflictDup 0 5 7 10)
theorem t183514_ok : checkTreeNode 11 72 13 [1,2,7,11,5,0,4,12,8,6] [] [] t183514 = true := by
  decide +kernel
def t183513 : CertTree := (.conflictDup 3 5 5 7)
theorem t183513_ok : checkTreeNode 11 72 13 [1,2,7,11,5,12,4,0,8,6] [] [] t183513 = true := by
  decide +kernel
def t183512 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183512_ok : checkTreeNode 11 72 13 [1,2,7,11,5,0,4,0,8,6] [12] [] t183512 = true := by
  decide +kernel
def t183511 : CertTree := (.branch false t207717 [(3,t207718),(5,t207719)])
theorem t183511_ok : checkTreeNode 11 72 13 [1,2,7,0,5,0,4,8,11,6] [] [] t183511 = true := by
  dsimp only [t183511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207717_ok,t207718_ok,t207719_ok]
  decide +kernel
def t183510 : CertTree := (.branch false t207714 [(3,t207715),(8,t207716)])
theorem t183510_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,4,8,0,6] [] [] t183510 = true := by
  dsimp only [t183510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207714_ok,t207715_ok,t207716_ok]
  decide +kernel
def t183509 : CertTree := (.conflictDup 4 6 7 9)
theorem t183509_ok : checkTreeNode 11 72 13 [1,2,7,0,5,12,4,11,6,8] [] [] t183509 = true := by
  decide +kernel
def t183508 : CertTree := (.conflictDup 3 5 7 9)
theorem t183508_ok : checkTreeNode 11 72 13 [1,2,7,12,5,0,4,11,6,8] [] [] t183508 = true := by
  decide +kernel
def t183507 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183507_ok : checkTreeNode 11 72 13 [1,2,7,0,5,0,4,11,6,8] [12] [] t183507 = true := by
  decide +kernel
def t183506 : CertTree := (.conflictDup 4 6 6 8)
theorem t183506_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,4,12,6,8] [] [] t183506 = true := by
  decide +kernel
def t183505 : CertTree := (.branch false t207712 [(7,t207713)])
theorem t183505_ok : checkTreeNode 11 72 13 [1,2,7,12,5,11,4,0,6,8] [] [] t183505 = true := by
  dsimp only [t183505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207712_ok,t207713_ok]
  decide +kernel
def t183504 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183504_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,4,0,6,8] [12] [] t183504 = true := by
  decide +kernel
def t183503 : CertTree := (.branch false t207709 [(3,t207710),(5,t207711)])
theorem t183503_ok : checkTreeNode 11 72 13 [1,2,9,0,5,0,4,6,8,7] [] [] t183503 = true := by
  dsimp only [t183503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207709_ok,t207710_ok,t207711_ok]
  decide +kernel
def t151067 : CertTree := (.advance 4 6 t183522)
theorem t151067_ok : checkTreeNode 11 72 12 [1,2,0,10,5,7,4,9,8,6] [] [] t151067 = true := by
  dsimp only [t151067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183522_ok]
  decide +kernel
def t151066 : CertTree := (.advance 4 6 t183521)
theorem t151066_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,4,10,9,6] [] [] t151066 = true := by
  dsimp only [t151066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183521_ok]
  decide +kernel
def t151065 : CertTree := (.branch false t183518 [(3,t183519),(5,t183520)])
theorem t151065_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,4,11,8,6] [] [] t151065 = true := by
  dsimp only [t151065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183518_ok,t183519_ok,t183520_ok]
  decide +kernel
def t151064 : CertTree := (.branch false t183515 [(3,t183516),(7,t183517)])
theorem t151064_ok : checkTreeNode 11 72 12 [1,2,7,0,5,11,4,0,8,6] [] [] t151064 = true := by
  dsimp only [t151064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183515_ok,t183516_ok,t183517_ok]
  decide +kernel
def t151063 : CertTree := (.branch false t183512 [(5,t183513),(7,t183514)])
theorem t151063_ok : checkTreeNode 11 72 12 [1,2,7,11,5,0,4,0,8,6] [] [] t151063 = true := by
  dsimp only [t151063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183512_ok,t183513_ok,t183514_ok]
  decide +kernel
def t151062 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t151062_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,4,0,8,6] [11] [] t151062 = true := by
  decide +kernel
def t151061 : CertTree := (.advance 6 8 t183511)
theorem t151061_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,4,8,11,6] [] [] t151061 = true := by
  dsimp only [t151061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183511_ok]
  decide +kernel
def t151060 : CertTree := (.advance 6 8 t183510)
theorem t151060_ok : checkTreeNode 11 72 12 [1,2,7,0,5,11,4,8,0,6] [] [] t151060 = true := by
  dsimp only [t151060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183510_ok]
  decide +kernel
def t151059 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t151059_ok : checkTreeNode 11 72 12 [1,2,7,11,5,0,4,8,0,6] [] [] t151059 = true := by
  decide +kernel
def t151058 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t151058_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,4,8,0,6] [11] [] t151058 = true := by
  decide +kernel
def t151057 : CertTree := (.branch false t183507 [(3,t183508),(5,t183509)])
theorem t151057_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,4,11,6,8] [] [] t151057 = true := by
  dsimp only [t151057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183507_ok,t183508_ok,t183509_ok]
  decide +kernel
def t151056 : CertTree := (.branch false t183504 [(3,t183505),(7,t183506)])
theorem t151056_ok : checkTreeNode 11 72 12 [1,2,7,0,5,11,4,0,6,8] [] [] t151056 = true := by
  dsimp only [t151056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183504_ok,t183505_ok,t183506_ok]
  decide +kernel
def t151055 : CertTree := (.dual 10003 [(556,p 0x2a520e4483143988),(1111,p 0x1525071e398a)] [])
theorem t151055_ok : checkTreeNode 11 72 12 [1,2,7,11,5,0,4,0,6,8] [] [] t151055 = true := by
  decide +kernel
def t151054 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t151054_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,4,0,6,8] [11] [] t151054 = true := by
  decide +kernel
def t151053 : CertTree := (.advance 0 3 t183503)
theorem t151053_ok : checkTreeNode 11 72 12 [1,2,9,0,5,0,4,6,8,7] [] [] t151053 = true := by
  dsimp only [t151053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183503_ok]
  decide +kernel
def t151052 : CertTree := (.conflictDup 4 6 8 10)
theorem t151052_ok : checkTreeNode 11 72 12 [1,2,0,8,5,11,4,6,9,7] [] [] t151052 = true := by
  decide +kernel
def t151051 : CertTree := (.conflictDup 0 4 7 10)
theorem t151051_ok : checkTreeNode 11 72 12 [1,2,11,8,5,0,4,6,9,7] [] [] t151051 = true := by
  decide +kernel
def t151050 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151050_ok : checkTreeNode 11 72 12 [1,2,0,8,5,0,4,6,9,7] [11] [] t151050 = true := by
  decide +kernel
def t151049 : CertTree := (.conflictDup 5 7 8 10)
theorem t151049_ok : checkTreeNode 11 72 12 [1,2,0,9,5,11,4,6,7,8] [] [] t151049 = true := by
  decide +kernel
def t151048 : CertTree := (.conflictDup 1 3 7 9)
theorem t151048_ok : checkTreeNode 11 72 12 [1,2,11,9,5,0,4,6,7,8] [] [] t151048 = true := by
  decide +kernel
def t151047 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151047_ok : checkTreeNode 11 72 12 [1,2,0,9,5,0,4,6,7,8] [11] [] t151047 = true := by
  decide +kernel
def t112431 : CertTree := (.conflictDup 4 6 7 9)
theorem t112431_ok : checkTreeNode 11 72 11 [1,2,0,9,5,10,4,8,7,6] [] [] t112431 = true := by
  decide +kernel
def t112430 : CertTree := (.conflictDup 0 3 8 10)
theorem t112430_ok : checkTreeNode 11 72 11 [1,2,10,9,5,0,4,8,7,6] [] [] t112430 = true := by
  decide +kernel
def t112429 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112429_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,4,8,7,6] [10] [] t112429 = true := by
  decide +kernel
def t112428 : CertTree := (.conflictDup 4 7 7 9)
theorem t112428_ok : checkTreeNode 11 72 11 [1,2,0,9,5,8,4,7,10,6] [] [] t112428 = true := by
  decide +kernel
def t112427 : CertTree := (.conflictDup 2 4 5 8)
theorem t112427_ok : checkTreeNode 11 72 11 [1,2,10,9,5,8,4,7,0,6] [] [] t112427 = true := by
  decide +kernel
def t112426 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112426_ok : checkTreeNode 11 72 11 [1,2,0,9,5,8,4,7,0,6] [10] [] t112426 = true := by
  decide +kernel
def t112425 : CertTree := (.conflictDup 4 6 8 10)
theorem t112425_ok : checkTreeNode 11 72 11 [1,2,0,8,5,10,4,7,9,6] [] [] t112425 = true := by
  decide +kernel
def t112424 : CertTree := (.conflictDup 0 5 6 10)
theorem t112424_ok : checkTreeNode 11 72 11 [1,2,10,8,5,0,4,7,9,6] [] [] t112424 = true := by
  decide +kernel
def t112423 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112423_ok : checkTreeNode 11 72 11 [1,2,0,8,5,0,4,7,9,6] [10] [] t112423 = true := by
  decide +kernel
def t112422 : CertTree := (.advance 5 7 t151067)
theorem t112422_ok : checkTreeNode 11 72 11 [1,2,0,10,5,7,4,9,8,6] [] [] t112422 = true := by
  dsimp only [t112422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151067_ok]
  decide +kernel
def t112421 : CertTree := (.conflictDup 0 3 6 8)
theorem t112421_ok : checkTreeNode 11 72 11 [1,2,10,0,5,7,4,9,8,6] [] [] t112421 = true := by
  decide +kernel
def t112420 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t112420_ok : checkTreeNode 11 72 11 [1,2,0,0,5,7,4,9,8,6] [10] [] t112420 = true := by
  decide +kernel
def t112419 : CertTree := (.advance 5 7 t151066)
theorem t112419_ok : checkTreeNode 11 72 11 [1,2,0,8,5,7,4,10,9,6] [] [] t112419 = true := by
  dsimp only [t112419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151066_ok]
  decide +kernel
def t112418 : CertTree := (.conflictDup 1 3 4 6)
theorem t112418_ok : checkTreeNode 11 72 11 [1,2,10,8,5,7,4,0,9,6] [] [] t112418 = true := by
  decide +kernel
def t112417 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112417_ok : checkTreeNode 11 72 11 [1,2,0,8,5,7,4,0,9,6] [10] [] t112417 = true := by
  decide +kernel
def t112416 : CertTree := (.conflictDup 5 7 8 10)
theorem t112416_ok : checkTreeNode 11 72 11 [1,2,0,7,5,10,4,9,8,6] [] [] t112416 = true := by
  decide +kernel
def t112415 : CertTree := (.conflictDup 2 4 7 9)
theorem t112415_ok : checkTreeNode 11 72 11 [1,2,10,7,5,0,4,9,8,6] [] [] t112415 = true := by
  decide +kernel
def t112414 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112414_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,4,9,8,6] [10] [] t112414 = true := by
  decide +kernel
def t112413 : CertTree := (.branch false t151062 [(3,t151063),(5,t151064),(7,t151065)])
theorem t112413_ok : checkTreeNode 11 72 11 [1,2,7,0,5,0,4,0,8,6] [] [] t112413 = true := by
  dsimp only [t112413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151062_ok,t151063_ok,t151064_ok,t151065_ok]
  decide +kernel
def t112412 : CertTree := (.branch false t151058 [(3,t151059),(5,t151060),(8,t151061)])
theorem t112412_ok : checkTreeNode 11 72 11 [1,2,7,0,5,0,4,8,0,6] [] [] t112412 = true := by
  dsimp only [t112412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151058_ok,t151059_ok,t151060_ok,t151061_ok]
  decide +kernel
def t112411 : CertTree := (.conflictDup 5 7 8 10)
theorem t112411_ok : checkTreeNode 11 72 11 [1,2,0,7,5,10,4,9,6,8] [] [] t112411 = true := by
  decide +kernel
def t112410 : CertTree := (.conflictDup 1 4 6 9)
theorem t112410_ok : checkTreeNode 11 72 11 [1,2,10,7,5,0,4,9,6,8] [] [] t112410 = true := by
  decide +kernel
def t112409 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112409_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,4,9,6,8] [10] [] t112409 = true := by
  decide +kernel
def t112408 : CertTree := (.branch false t151054 [(3,t151055),(5,t151056),(7,t151057)])
theorem t112408_ok : checkTreeNode 11 72 11 [1,2,7,0,5,0,4,0,6,8] [] [] t112408 = true := by
  dsimp only [t112408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151054_ok,t151055_ok,t151056_ok,t151057_ok]
  decide +kernel
def t112407 : CertTree := (.advance 1 3 t151053)
theorem t112407_ok : checkTreeNode 11 72 11 [1,2,9,0,5,0,4,6,8,7] [] [] t112407 = true := by
  dsimp only [t112407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151053_ok]
  decide +kernel
def t112406 : CertTree := (.branch false t151050 [(2,t151051),(5,t151052)])
theorem t112406_ok : checkTreeNode 11 72 11 [1,2,0,8,5,0,4,6,9,7] [] [] t112406 = true := by
  dsimp only [t112406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151050_ok,t151051_ok,t151052_ok]
  decide +kernel
def t112405 : CertTree := (.branch false t151047 [(2,t151048),(5,t151049)])
theorem t112405_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,4,6,7,8] [] [] t112405 = true := by
  dsimp only [t112405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151047_ok,t151048_ok,t151049_ok]
  decide +kernel
def t112404 : CertTree := (.conflictDup 4 6 8 10)
theorem t112404_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,4,9,8,7] [] [] t112404 = true := by
  decide +kernel
def t112403 : CertTree := (.conflictDup 0 5 7 10)
theorem t112403_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,4,9,8,7] [] [] t112403 = true := by
  decide +kernel
def t112402 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112402_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,4,9,8,7] [10] [] t112402 = true := by
  decide +kernel
def t112401 : CertTree := (.conflictDup 4 7 7 9)
theorem t112401_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,4,10,8,7] [] [] t112401 = true := by
  decide +kernel
def t112400 : CertTree := (.conflictDup 0 3 5 7)
theorem t112400_ok : checkTreeNode 11 72 11 [1,2,10,6,5,9,4,0,8,7] [] [] t112400 = true := by
  decide +kernel
def t112399 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112399_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,4,0,8,7] [10] [] t112399 = true := by
  decide +kernel
def t112398 : CertTree := (.conflictDup 3 6 6 9)
theorem t112398_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,4,8,9,7] [] [] t112398 = true := by
  decide +kernel
def t112397 : CertTree := (.conflictDup 2 4 8 10)
theorem t112397_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,4,8,9,7] [] [] t112397 = true := by
  decide +kernel
def t112396 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112396_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,4,8,9,7] [10] [] t112396 = true := by
  decide +kernel
def t112395 : CertTree := (.conflictDup 3 6 7 9)
theorem t112395_ok : checkTreeNode 11 72 11 [1,2,0,6,5,8,4,10,9,7] [] [] t112395 = true := by
  decide +kernel
def t112394 : CertTree := (.conflictDup 2 4 8 10)
theorem t112394_ok : checkTreeNode 11 72 11 [1,2,10,6,5,8,4,0,9,7] [] [] t112394 = true := by
  decide +kernel
def t112393 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112393_ok : checkTreeNode 11 72 11 [1,2,0,6,5,8,4,0,9,7] [10] [] t112393 = true := by
  decide +kernel
def t73170 : CertTree := (.conflictDup 5 7 8 10)
theorem t73170_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,4,8,7,6] [] [] t73170 = true := by
  decide +kernel
def t73169 : CertTree := (.branch false t112429 [(2,t112430),(5,t112431)])
theorem t73169_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,4,8,7,6] [] [] t73169 = true := by
  dsimp only [t73169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112429_ok,t112430_ok,t112431_ok]
  decide +kernel
def t73168 : CertTree := (.conflictDup 0 3 6 8)
theorem t73168_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,4,8,7,6] [] [] t73168 = true := by
  decide +kernel
def t73167 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73167_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,4,8,7,6] [9] [] t73167 = true := by
  decide +kernel
def t73166 : CertTree := (.conflictDup 6 8 8 10)
theorem t73166_ok : checkTreeNode 11 72 10 [1,2,8,0,5,0,4,9,7,6] [] [] t73166 = true := by
  decide +kernel
def t73165 : CertTree := (.conflictDup 5 7 8 10)
theorem t73165_ok : checkTreeNode 11 72 10 [1,2,8,0,5,9,4,0,7,6] [] [] t73165 = true := by
  decide +kernel
def t73164 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t73164_ok : checkTreeNode 11 72 10 [1,2,8,9,5,0,4,0,7,6] [] [] t73164 = true := by
  decide +kernel
def t73163 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t73163_ok : checkTreeNode 11 72 10 [1,2,8,0,5,0,4,0,7,6] [9] [] t73163 = true := by
  decide +kernel
def t73162 : CertTree := (.conflictDup 4 6 8 10)
theorem t73162_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,4,7,8,6] [] [] t73162 = true := by
  decide +kernel
def t73161 : CertTree := (.conflictDup 3 5 8 10)
theorem t73161_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,4,7,8,6] [] [] t73161 = true := by
  decide +kernel
def t73160 : CertTree := (.conflictDup 1 3 6 8)
theorem t73160_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,4,7,8,6] [] [] t73160 = true := by
  decide +kernel
def t73159 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73159_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,4,7,8,6] [9] [] t73159 = true := by
  decide +kernel
def t73158 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t73158_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,4,7,9,6] [] [] t73158 = true := by
  decide +kernel
def t73157 : CertTree := (.branch false t112426 [(2,t112427),(8,t112428)])
theorem t73157_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,4,7,0,6] [] [] t73157 = true := by
  dsimp only [t73157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112426_ok,t112427_ok,t112428_ok]
  decide +kernel
def t73156 : CertTree := (.conflictDup 1 3 6 8)
theorem t73156_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,4,7,0,6] [] [] t73156 = true := by
  decide +kernel
def t73155 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73155_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,4,7,0,6] [9] [] t73155 = true := by
  decide +kernel
def t73154 : CertTree := (.branch false t112423 [(2,t112424),(5,t112425)])
theorem t73154_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,4,7,9,6] [] [] t73154 = true := by
  dsimp only [t73154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112423_ok,t112424_ok,t112425_ok]
  decide +kernel
def t73153 : CertTree := (.conflictDup 3 5 5 7)
theorem t73153_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,4,7,0,6] [] [] t73153 = true := by
  decide +kernel
def t73152 : CertTree := (.conflictDup 1 3 6 8)
theorem t73152_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,4,7,0,6] [] [] t73152 = true := by
  decide +kernel
def t73151 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73151_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,4,7,0,6] [9] [] t73151 = true := by
  decide +kernel
def t73150 : CertTree := (.branch false t112420 [(2,t112421),(3,t112422)])
theorem t73150_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,4,9,8,6] [] [] t73150 = true := by
  dsimp only [t73150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112420_ok,t112421_ok,t112422_ok]
  decide +kernel
def t73149 : CertTree := (.conflictDup 3 5 8 10)
theorem t73149_ok : checkTreeNode 11 72 10 [1,2,0,9,5,7,4,0,8,6] [] [] t73149 = true := by
  decide +kernel
def t73148 : CertTree := (.conflictDup 1 3 5 7)
theorem t73148_ok : checkTreeNode 11 72 10 [1,2,9,0,5,7,4,0,8,6] [] [] t73148 = true := by
  decide +kernel
def t73147 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t73147_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,4,0,8,6] [9] [] t73147 = true := by
  decide +kernel
def t73146 : CertTree := (.branch false t112417 [(2,t112418),(7,t112419)])
theorem t73146_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,4,0,9,6] [] [] t73146 = true := by
  dsimp only [t73146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112417_ok,t112418_ok,t112419_ok]
  decide +kernel
def t73145 : CertTree := (.conflictDup 3 5 6 8)
theorem t73145_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,4,9,0,6] [] [] t73145 = true := by
  decide +kernel
def t73144 : CertTree := (.conflictDup 1 3 5 7)
theorem t73144_ok : checkTreeNode 11 72 10 [1,2,9,8,5,7,4,0,0,6] [] [] t73144 = true := by
  decide +kernel
def t73143 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73143_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,4,0,0,6] [9] [] t73143 = true := by
  decide +kernel
def t73142 : CertTree := (.branch false t112414 [(2,t112415),(5,t112416)])
theorem t73142_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,4,9,8,6] [] [] t73142 = true := by
  dsimp only [t73142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112414_ok,t112415_ok,t112416_ok]
  decide +kernel
def t73141 : CertTree := (.conflictDup 4 6 8 10)
theorem t73141_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,4,0,8,6] [] [] t73141 = true := by
  decide +kernel
def t73140 : CertTree := (.conflictDup 0 3 3 5)
theorem t73140_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,4,0,8,6] [] [] t73140 = true := by
  decide +kernel
def t73139 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t73139_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,4,0,8,6] [9] [] t73139 = true := by
  decide +kernel
def t73138 : CertTree := (.advance 0 3 t112413)
theorem t73138_ok : checkTreeNode 11 72 10 [1,2,7,0,5,0,4,0,8,6] [] [] t73138 = true := by
  dsimp only [t73138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112413_ok]
  decide +kernel
def t73137 : CertTree := (.advance 0 3 t112412)
theorem t73137_ok : checkTreeNode 11 72 10 [1,2,7,0,5,0,4,8,0,6] [] [] t73137 = true := by
  dsimp only [t73137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112412_ok]
  decide +kernel
def t73136 : CertTree := (.conflictDup 5 7 8 10)
theorem t73136_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,4,8,6,7] [] [] t73136 = true := by
  decide +kernel
def t73135 : CertTree := (.conflictDup 3 5 7 9)
theorem t73135_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,4,8,6,7] [] [] t73135 = true := by
  decide +kernel
def t73134 : CertTree := (.conflictDup 0 3 6 8)
theorem t73134_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,4,8,6,7] [] [] t73134 = true := by
  decide +kernel
def t73133 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73133_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,4,8,6,7] [9] [] t73133 = true := by
  decide +kernel
def t73132 : CertTree := (.conflictDup 6 8 8 10)
theorem t73132_ok : checkTreeNode 11 72 10 [1,2,8,0,5,0,4,9,6,7] [] [] t73132 = true := by
  decide +kernel
def t73131 : CertTree := (.conflictDup 5 7 8 10)
theorem t73131_ok : checkTreeNode 11 72 10 [1,2,8,0,5,9,4,0,6,7] [] [] t73131 = true := by
  decide +kernel
def t73130 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t73130_ok : checkTreeNode 11 72 10 [1,2,8,9,5,0,4,0,6,7] [] [] t73130 = true := by
  decide +kernel
def t73129 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t73129_ok : checkTreeNode 11 72 10 [1,2,8,0,5,0,4,0,6,7] [9] [] t73129 = true := by
  decide +kernel
def t73128 : CertTree := (.conflictDup 4 6 8 10)
theorem t73128_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,4,7,6,8] [] [] t73128 = true := by
  decide +kernel
def t73127 : CertTree := (.conflictDup 3 5 8 10)
theorem t73127_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,4,7,6,8] [] [] t73127 = true := by
  decide +kernel
def t73126 : CertTree := (.conflictDup 1 3 6 8)
theorem t73126_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,4,7,6,8] [] [] t73126 = true := by
  decide +kernel
def t73125 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73125_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,4,7,6,8] [9] [] t73125 = true := by
  decide +kernel
def t73124 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t73124_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,4,9,6,8] [] [] t73124 = true := by
  decide +kernel
def t73123 : CertTree := (.conflictDup 3 5 8 10)
theorem t73123_ok : checkTreeNode 11 72 10 [1,2,0,9,5,7,4,0,6,8] [] [] t73123 = true := by
  decide +kernel
def t73122 : CertTree := (.conflictDup 1 3 5 7)
theorem t73122_ok : checkTreeNode 11 72 10 [1,2,9,0,5,7,4,0,6,8] [] [] t73122 = true := by
  decide +kernel
def t73121 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t73121_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,4,0,6,8] [9] [] t73121 = true := by
  decide +kernel
def t73120 : CertTree := (.branch false t112409 [(2,t112410),(5,t112411)])
theorem t73120_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,4,9,6,8] [] [] t73120 = true := by
  dsimp only [t73120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112409_ok,t112410_ok,t112411_ok]
  decide +kernel
def t73119 : CertTree := (.conflictDup 4 6 8 10)
theorem t73119_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,4,0,6,8] [] [] t73119 = true := by
  decide +kernel
def t73118 : CertTree := (.conflictDup 0 3 3 5)
theorem t73118_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,4,0,6,8] [] [] t73118 = true := by
  decide +kernel
def t73117 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t73117_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,4,0,6,8] [9] [] t73117 = true := by
  decide +kernel
def t73116 : CertTree := (.advance 0 3 t112408)
theorem t73116_ok : checkTreeNode 11 72 10 [1,2,7,0,5,0,4,0,6,8] [] [] t73116 = true := by
  dsimp only [t73116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112408_ok]
  decide +kernel
def t73115 : CertTree := (.conflictDup 4 6 7 9)
theorem t73115_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,4,6,8,7] [] [] t73115 = true := by
  decide +kernel
def t73114 : CertTree := (.conflictDup 3 5 7 9)
theorem t73114_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,4,6,8,7] [] [] t73114 = true := by
  decide +kernel
def t73113 : CertTree := (.advance 6 8 t112407)
theorem t73113_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,4,6,8,7] [] [] t73113 = true := by
  dsimp only [t73113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112407_ok]
  decide +kernel
def t73112 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73112_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,4,6,8,7] [9] [] t73112 = true := by
  decide +kernel
def t73111 : CertTree := (.advance 6 8 t112406)
theorem t73111_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,4,6,9,7] [] [] t73111 = true := by
  dsimp only [t73111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112406_ok]
  decide +kernel
def t73110 : CertTree := (.conflictDup 3 5 5 7)
theorem t73110_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,4,6,0,7] [] [] t73110 = true := by
  decide +kernel
def t73109 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t73109_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,4,6,0,7] [] [] t73109 = true := by
  decide +kernel
def t73108 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73108_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,4,6,0,7] [9] [] t73108 = true := by
  decide +kernel
def t73107 : CertTree := (.conflictDup 5 7 7 9)
theorem t73107_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,4,6,7,8] [] [] t73107 = true := by
  decide +kernel
def t73106 : CertTree := (.advance 6 8 t112405)
theorem t73106_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,4,6,7,8] [] [] t73106 = true := by
  dsimp only [t73106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112405_ok]
  decide +kernel
def t73105 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t73105_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,4,6,7,8] [] [] t73105 = true := by
  decide +kernel
def t73104 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73104_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,4,6,7,8] [9] [] t73104 = true := by
  decide +kernel
def t73103 : CertTree := (.branch false t112402 [(2,t112403),(5,t112404)])
theorem t73103_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,4,9,8,7] [] [] t73103 = true := by
  dsimp only [t73103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112402_ok,t112403_ok,t112404_ok]
  decide +kernel
def t73102 : CertTree := (.branch false t112399 [(2,t112400),(7,t112401)])
theorem t73102_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,4,0,8,7] [] [] t73102 = true := by
  dsimp only [t73102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112399_ok,t112400_ok,t112401_ok]
  decide +kernel
def t73101 : CertTree := (.conflictDup 2 4 8 10)
theorem t73101_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,4,0,8,7] [] [] t73101 = true := by
  decide +kernel
def t73100 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t73100_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,4,0,8,7] [9] [] t73100 = true := by
  decide +kernel
def t73099 : CertTree := (.branch false t112396 [(2,t112397),(5,t112398)])
theorem t73099_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,4,8,9,7] [] [] t73099 = true := by
  dsimp only [t73099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112396_ok,t112397_ok,t112398_ok]
  decide +kernel
def t73098 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t73098_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,4,8,0,7] [] [] t73098 = true := by
  decide +kernel
def t73097 : CertTree := (.conflictDup 0 3 6 8)
theorem t73097_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,4,8,0,7] [] [] t73097 = true := by
  decide +kernel
def t73096 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73096_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,4,8,0,7] [9] [] t73096 = true := by
  decide +kernel
def t73095 : CertTree := (.branch false t112393 [(2,t112394),(7,t112395)])
theorem t73095_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,4,0,9,7] [] [] t73095 = true := by
  dsimp only [t73095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112393_ok,t112394_ok,t112395_ok]
  decide +kernel
def t73094 : CertTree := (.conflictDup 4 6 6 8)
theorem t73094_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,4,9,0,7] [] [] t73094 = true := by
  decide +kernel
def t73093 : CertTree := (.conflictDup 0 3 5 7)
theorem t73093_ok : checkTreeNode 11 72 10 [1,2,9,6,5,8,4,0,0,7] [] [] t73093 = true := by
  decide +kernel
def t73092 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73092_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,4,0,0,7] [9] [] t73092 = true := by
  decide +kernel
def t40778 : CertTree := (.branch false t73167 [(2,t73168),(3,t73169),(5,t73170)])
theorem t40778_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,8,7,6] [] [] t40778 = true := by
  dsimp only [t40778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73167_ok,t73168_ok,t73169_ok,t73170_ok]
  decide +kernel
def t40777 : CertTree := (.conflictDup 4 6 8 10)
theorem t40777_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,4,0,7,6] [] [] t40777 = true := by
  decide +kernel
def t40776 : CertTree := (.conflictDup 3 5 8 10)
theorem t40776_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,4,0,7,6] [] [] t40776 = true := by
  decide +kernel
def t40775 : CertTree := (.branch false t73163 [(3,t73164),(5,t73165),(7,t73166)])
theorem t40775_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,4,0,7,6] [] [] t40775 = true := by
  dsimp only [t40775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73163_ok,t73164_ok,t73165_ok,t73166_ok]
  decide +kernel
def t40774 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t40774_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,0,7,6] [8] [] t40774 = true := by
  decide +kernel
def t40773 : CertTree := (.branch false t73159 [(2,t73160),(3,t73161),(5,t73162)])
theorem t40773_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,7,8,6] [] [] t40773 = true := by
  dsimp only [t40773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73159_ok,t73160_ok,t73161_ok,t73162_ok]
  decide +kernel
def t40772 : CertTree := (.branch false t73155 [(2,t73156),(3,t73157),(8,t73158)])
theorem t40772_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,4,7,0,6] [] [] t40772 = true := by
  dsimp only [t40772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73155_ok,t73156_ok,t73157_ok,t73158_ok]
  decide +kernel
def t40771 : CertTree := (.branch false t73151 [(2,t73152),(5,t73153),(8,t73154)])
theorem t40771_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,4,7,0,6] [] [] t40771 = true := by
  dsimp only [t40771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73151_ok,t73152_ok,t73153_ok,t73154_ok]
  decide +kernel
def t40770 : CertTree := (.conflictDup 0 3 6 8)
theorem t40770_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,4,7,0,6] [] [] t40770 = true := by
  decide +kernel
def t40769 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t40769_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,7,0,6] [8] [] t40769 = true := by
  decide +kernel
def t40768 : CertTree := (.branch false t73147 [(2,t73148),(3,t73149),(7,t73150)])
theorem t40768_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,4,0,8,6] [] [] t40768 = true := by
  dsimp only [t40768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73147_ok,t73148_ok,t73149_ok,t73150_ok]
  decide +kernel
def t40767 : CertTree := (.conflictDup 4 6 6 8)
theorem t40767_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,4,8,0,6] [] [] t40767 = true := by
  decide +kernel
def t40766 : CertTree := (.branch false t73143 [(2,t73144),(7,t73145),(8,t73146)])
theorem t40766_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,4,0,0,6] [] [] t40766 = true := by
  dsimp only [t40766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73143_ok,t73144_ok,t73145_ok,t73146_ok]
  decide +kernel
def t40765 : CertTree := (.conflictDup 0 3 5 7)
theorem t40765_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,4,0,0,6] [] [] t40765 = true := by
  decide +kernel
def t40764 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40764_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,4,0,0,6] [8] [] t40764 = true := by
  decide +kernel
def t40763 : CertTree := (.branch false t73139 [(2,t73140),(5,t73141),(7,t73142)])
theorem t40763_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,4,0,8,6] [] [] t40763 = true := by
  dsimp only [t40763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73139_ok,t73140_ok,t73141_ok,t73142_ok]
  decide +kernel
def t40762 : CertTree := (.conflictDup 3 5 6 8)
theorem t40762_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,4,8,0,6] [] [] t40762 = true := by
  decide +kernel
def t40761 : CertTree := (.conflictDup 3 5 5 7)
theorem t40761_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,4,0,0,6] [] [] t40761 = true := by
  decide +kernel
def t40760 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t40760_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,4,0,0,6] [] [] t40760 = true := by
  decide +kernel
def t40759 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t40759_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,4,0,0,6] [8] [] t40759 = true := by
  decide +kernel
def t40758 : CertTree := (.advance 1 3 t73138)
theorem t40758_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,4,0,8,6] [] [] t40758 = true := by
  dsimp only [t40758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73138_ok]
  decide +kernel
def t40757 : CertTree := (.advance 1 3 t73137)
theorem t40757_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,4,8,0,6] [] [] t40757 = true := by
  dsimp only [t40757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73137_ok]
  decide +kernel
def t40756 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t40756_ok : checkTreeNode 11 72 9 [1,2,7,0,5,8,4,0,0,6] [] [] t40756 = true := by
  decide +kernel
def t40755 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t40755_ok : checkTreeNode 11 72 9 [1,2,7,8,5,0,4,0,0,6] [] [] t40755 = true := by
  decide +kernel
def t40754 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t40754_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,4,0,0,6] [8] [] t40754 = true := by
  decide +kernel
def t40753 : CertTree := (.branch false t73133 [(2,t73134),(3,t73135),(5,t73136)])
theorem t40753_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,8,6,7] [] [] t40753 = true := by
  dsimp only [t40753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73133_ok,t73134_ok,t73135_ok,t73136_ok]
  decide +kernel
def t40752 : CertTree := (.conflictDup 4 6 8 10)
theorem t40752_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,4,0,6,7] [] [] t40752 = true := by
  decide +kernel
def t40751 : CertTree := (.conflictDup 3 5 8 10)
theorem t40751_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,4,0,6,7] [] [] t40751 = true := by
  decide +kernel
def t40750 : CertTree := (.branch false t73129 [(3,t73130),(5,t73131),(7,t73132)])
theorem t40750_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,4,0,6,7] [] [] t40750 = true := by
  dsimp only [t40750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73129_ok,t73130_ok,t73131_ok,t73132_ok]
  decide +kernel
def t40749 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t40749_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,0,6,7] [8] [] t40749 = true := by
  decide +kernel
def t40748 : CertTree := (.branch false t73125 [(2,t73126),(3,t73127),(5,t73128)])
theorem t40748_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,7,6,8] [] [] t40748 = true := by
  dsimp only [t40748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73125_ok,t73126_ok,t73127_ok,t73128_ok]
  decide +kernel
def t40747 : CertTree := (.conflictDup 4 6 7 9)
theorem t40747_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,4,7,6,0] [] [] t40747 = true := by
  decide +kernel
def t40746 : CertTree := (.conflictDup 3 5 7 9)
theorem t40746_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,4,7,6,0] [] [] t40746 = true := by
  decide +kernel
def t40745 : CertTree := (.conflictDup 0 3 6 8)
theorem t40745_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,4,7,6,0] [] [] t40745 = true := by
  decide +kernel
def t40744 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40744_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,7,6,0] [8] [] t40744 = true := by
  decide +kernel
def t40743 : CertTree := (.branch false t73121 [(2,t73122),(3,t73123),(7,t73124)])
theorem t40743_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,4,0,6,8] [] [] t40743 = true := by
  dsimp only [t40743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73121_ok,t73122_ok,t73123_ok,t73124_ok]
  decide +kernel
def t40742 : CertTree := (.conflictDup 4 6 6 8)
theorem t40742_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,4,8,6,0] [] [] t40742 = true := by
  decide +kernel
def t40741 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t40741_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,4,0,6,0] [] [] t40741 = true := by
  decide +kernel
def t40740 : CertTree := (.conflictDup 0 3 5 7)
theorem t40740_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,4,0,6,0] [] [] t40740 = true := by
  decide +kernel
def t40739 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40739_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,4,0,6,0] [8] [] t40739 = true := by
  decide +kernel
def t40738 : CertTree := (.branch false t73117 [(2,t73118),(5,t73119),(7,t73120)])
theorem t40738_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,4,0,6,8] [] [] t40738 = true := by
  dsimp only [t40738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73117_ok,t73118_ok,t73119_ok,t73120_ok]
  decide +kernel
def t40737 : CertTree := (.conflictDup 3 5 6 8)
theorem t40737_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,4,8,6,0] [] [] t40737 = true := by
  decide +kernel
def t40736 : CertTree := (.conflictDup 3 5 5 7)
theorem t40736_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,4,0,6,0] [] [] t40736 = true := by
  decide +kernel
def t40735 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40735_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,4,0,6,0] [] [] t40735 = true := by
  decide +kernel
def t40734 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40734_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,4,0,6,0] [8] [] t40734 = true := by
  decide +kernel
def t40733 : CertTree := (.advance 1 3 t73116)
theorem t40733_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,4,0,6,8] [] [] t40733 = true := by
  dsimp only [t40733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73116_ok]
  decide +kernel
def t40732 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831468a41852082902),(1,p 0x2a52923c63142908),(5,p 0xa94a4863182108)] [])
theorem t40732_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,4,8,6,0] [] [] t40732 = true := by
  decide +kernel
def t40731 : CertTree := (.dual 9999 [(769,p 0xa94a495290712830941478c41862083102),(2308,p 0xa5284210),(4615,p 0x5294)] [])
theorem t40731_ok : checkTreeNode 11 72 9 [1,2,7,0,5,8,4,0,6,0] [] [] t40731 = true := by
  decide +kernel
def t40730 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40730_ok : checkTreeNode 11 72 9 [1,2,7,8,5,0,4,0,6,0] [] [] t40730 = true := by
  decide +kernel
def t40729 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40729_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,4,0,6,0] [8] [] t40729 = true := by
  decide +kernel
def t40728 : CertTree := (.branch false t73112 [(2,t73113),(3,t73114),(5,t73115)])
theorem t40728_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,6,8,7] [] [] t40728 = true := by
  dsimp only [t40728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73112_ok,t73113_ok,t73114_ok,t73115_ok]
  decide +kernel
def t40727 : CertTree := (.dual 10003 [(667,p 0x54a4a0524e29261292912c518828c2),(1333,p 0xa92940b1c318818c2)] [])
theorem t40727_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,4,6,0,7] [] [] t40727 = true := by
  decide +kernel
def t40726 : CertTree := (.branch false t73108 [(2,t73109),(5,t73110),(8,t73111)])
theorem t40726_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,4,6,0,7] [] [] t40726 = true := by
  dsimp only [t40726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73108_ok,t73109_ok,t73110_ok,t73111_ok]
  decide +kernel
def t40725 : CertTree := (.conflictDup 1 3 6 8)
theorem t40725_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,4,6,0,7] [] [] t40725 = true := by
  decide +kernel
def t40724 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t40724_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,6,0,7] [8] [] t40724 = true := by
  decide +kernel
def t40723 : CertTree := (.branch false t73104 [(2,t73105),(3,t73106),(5,t73107)])
theorem t40723_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,6,7,8] [] [] t40723 = true := by
  dsimp only [t40723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73104_ok,t73105_ok,t73106_ok,t73107_ok]
  decide +kernel
def t40722 : CertTree := (.conflictDup 4 6 7 9)
theorem t40722_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,4,6,7,0] [] [] t40722 = true := by
  decide +kernel
def t40721 : CertTree := (.conflictDup 3 5 7 9)
theorem t40721_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,4,6,7,0] [] [] t40721 = true := by
  decide +kernel
def t40720 : CertTree := (.conflictDup 1 3 6 8)
theorem t40720_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,4,6,7,0] [] [] t40720 = true := by
  decide +kernel
def t40719 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40719_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,4,6,7,0] [8] [] t40719 = true := by
  decide +kernel
def t40718 : CertTree := (.conflictDup 4 7 8 10)
theorem t40718_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,4,0,8,7] [] [] t40718 = true := by
  decide +kernel
def t40717 : CertTree := (.dual 9998 [(444,p 0x54a4a0524e292612929134618830c2),(667,p 0x15292812938d1c318818c2),(889,p 0xa92940b1c318818c2)] [])
theorem t40717_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,4,8,0,7] [] [] t40717 = true := by
  decide +kernel
def t40716 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t40716_ok : checkTreeNode 11 72 9 [1,2,0,8,5,6,4,0,0,7] [] [] t40716 = true := by
  decide +kernel
def t40715 : CertTree := (.conflictDup 1 3 5 7)
theorem t40715_ok : checkTreeNode 11 72 9 [1,2,8,0,5,6,4,0,0,7] [] [] t40715 = true := by
  decide +kernel
def t40714 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40714_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,4,0,0,7] [8] [] t40714 = true := by
  decide +kernel
def t40713 : CertTree := (.conflictDup 4 7 8 10)
theorem t40713_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,4,0,7,8] [] [] t40713 = true := by
  decide +kernel
def t40712 : CertTree := (.conflictDup 4 7 7 9)
theorem t40712_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,4,8,7,0] [] [] t40712 = true := by
  decide +kernel
def t40711 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t40711_ok : checkTreeNode 11 72 9 [1,2,0,8,5,6,4,0,7,0] [] [] t40711 = true := by
  decide +kernel
def t40710 : CertTree := (.conflictDup 1 3 5 7)
theorem t40710_ok : checkTreeNode 11 72 9 [1,2,8,0,5,6,4,0,7,0] [] [] t40710 = true := by
  decide +kernel
def t40709 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40709_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,4,0,7,0] [8] [] t40709 = true := by
  decide +kernel
def t40708 : CertTree := (.branch false t73100 [(2,t73101),(5,t73102),(7,t73103)])
theorem t40708_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,4,0,8,7] [] [] t40708 = true := by
  dsimp only [t40708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73100_ok,t73101_ok,t73102_ok,t73103_ok]
  decide +kernel
def t40707 : CertTree := (.branch false t73096 [(2,t73097),(5,t73098),(8,t73099)])
theorem t40707_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,4,8,0,7] [] [] t40707 = true := by
  dsimp only [t40707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73096_ok,t73097_ok,t73098_ok,t73099_ok]
  decide +kernel
def t40706 : CertTree := (.branch false t73092 [(2,t73093),(7,t73094),(8,t73095)])
theorem t40706_ok : checkTreeNode 11 72 9 [1,2,0,6,5,8,4,0,0,7] [] [] t40706 = true := by
  dsimp only [t40706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73092_ok,t73093_ok,t73094_ok,t73095_ok]
  decide +kernel
def t40705 : CertTree := (.conflictDup 0 3 3 5)
theorem t40705_ok : checkTreeNode 11 72 9 [1,2,8,6,5,0,4,0,0,7] [] [] t40705 = true := by
  decide +kernel
def t40704 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t40704_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,4,0,0,7] [8] [] t40704 = true := by
  decide +kernel
def t19577 : CertTree := (.branch false t40774 [(2,t40775),(3,t40776),(5,t40777),(7,t40778)])
theorem t19577_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,0,7,6] [] [] t19577 = true := by
  dsimp only [t19577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40774_ok,t40775_ok,t40776_ok,t40777_ok,t40778_ok]
  decide +kernel
def t19576 : CertTree := (.branch false t40769 [(2,t40770),(3,t40771),(5,t40772),(8,t40773)])
theorem t19576_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,7,0,6] [] [] t19576 = true := by
  dsimp only [t19576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40769_ok,t40770_ok,t40771_ok,t40772_ok,t40773_ok]
  decide +kernel
def t19575 : CertTree := (.branch false t40764 [(2,t40765),(3,t40766),(7,t40767),(8,t40768)])
theorem t19575_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,4,0,0,6] [] [] t19575 = true := by
  dsimp only [t19575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40764_ok,t40765_ok,t40766_ok,t40767_ok,t40768_ok]
  decide +kernel
def t19574 : CertTree := (.branch false t40759 [(2,t40760),(5,t40761),(7,t40762),(8,t40763)])
theorem t19574_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,4,0,0,6] [] [] t19574 = true := by
  dsimp only [t19574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40759_ok,t40760_ok,t40761_ok,t40762_ok,t40763_ok]
  decide +kernel
def t19573 : CertTree := (.branch false t40754 [(3,t40755),(5,t40756),(7,t40757),(8,t40758)])
theorem t19573_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,4,0,0,6] [] [] t19573 = true := by
  dsimp only [t19573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40754_ok,t40755_ok,t40756_ok,t40757_ok,t40758_ok]
  decide +kernel
def t19572 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t19572_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,0,0,6] [7] [] t19572 = true := by
  decide +kernel
def t19571 : CertTree := (.branch false t40749 [(2,t40750),(3,t40751),(5,t40752),(7,t40753)])
theorem t19571_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,0,6,7] [] [] t19571 = true := by
  dsimp only [t19571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40749_ok,t40750_ok,t40751_ok,t40752_ok,t40753_ok]
  decide +kernel
def t19570 : CertTree := (.branch false t40744 [(2,t40745),(3,t40746),(5,t40747),(9,t40748)])
theorem t19570_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,7,6,0] [] [] t19570 = true := by
  dsimp only [t19570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40744_ok,t40745_ok,t40746_ok,t40747_ok,t40748_ok]
  decide +kernel
def t19569 : CertTree := (.branch false t40739 [(2,t40740),(3,t40741),(7,t40742),(9,t40743)])
theorem t19569_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,4,0,6,0] [] [] t19569 = true := by
  dsimp only [t19569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40739_ok,t40740_ok,t40741_ok,t40742_ok,t40743_ok]
  decide +kernel
def t19568 : CertTree := (.branch false t40734 [(2,t40735),(5,t40736),(7,t40737),(9,t40738)])
theorem t19568_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,4,0,6,0] [] [] t19568 = true := by
  dsimp only [t19568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40734_ok,t40735_ok,t40736_ok,t40737_ok,t40738_ok]
  decide +kernel
def t19567 : CertTree := (.branch false t40729 [(3,t40730),(5,t40731),(7,t40732),(9,t40733)])
theorem t19567_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,4,0,6,0] [] [] t19567 = true := by
  dsimp only [t19567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40729_ok,t40730_ok,t40731_ok,t40732_ok,t40733_ok]
  decide +kernel
def t19566 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t19566_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,0,6,0] [7] [] t19566 = true := by
  decide +kernel
def t19565 : CertTree := (.branch false t40724 [(2,t40725),(3,t40726),(5,t40727),(8,t40728)])
theorem t19565_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,6,0,7] [] [] t19565 = true := by
  dsimp only [t19565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40724_ok,t40725_ok,t40726_ok,t40727_ok,t40728_ok]
  decide +kernel
def t19564 : CertTree := (.branch false t40719 [(2,t40720),(3,t40721),(5,t40722),(9,t40723)])
theorem t19564_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,6,7,0] [] [] t19564 = true := by
  dsimp only [t19564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40719_ok,t40720_ok,t40721_ok,t40722_ok,t40723_ok]
  decide +kernel
def t19563 : CertTree := (.dual 10002 [(244,p 0x1554a4a0524e292612929134518828c2),(244,p 0xaaa5250292714930f34518828c2),(244,p 0xaaa5250292714930f2c518828c2),(975,p 0x2aa94940b1c318818c2)] [])
theorem t19563_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,4,6,0,0] [] [] t19563 = true := by
  decide +kernel
def t19562 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19562_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,4,6,0,0] [] [] t19562 = true := by
  decide +kernel
def t19561 : CertTree := (.conflictDup 0 3 6 8)
theorem t19561_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,4,6,0,0] [] [] t19561 = true := by
  decide +kernel
def t19560 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t19560_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,4,6,0,0] [7] [] t19560 = true := by
  decide +kernel
def t19559 : CertTree := (.branch false t40714 [(2,t40715),(3,t40716),(7,t40717),(8,t40718)])
theorem t19559_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,4,0,0,7] [] [] t19559 = true := by
  dsimp only [t19559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40714_ok,t40715_ok,t40716_ok,t40717_ok,t40718_ok]
  decide +kernel
def t19558 : CertTree := (.branch false t40709 [(2,t40710),(3,t40711),(7,t40712),(9,t40713)])
theorem t19558_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,4,0,7,0] [] [] t19558 = true := by
  dsimp only [t19558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40709_ok,t40710_ok,t40711_ok,t40712_ok,t40713_ok]
  decide +kernel
def t19557 : CertTree := (.conflictDup 4 6 6 8)
theorem t19557_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,4,7,0,0] [] [] t19557 = true := by
  decide +kernel
def t19556 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19556_ok : checkTreeNode 11 72 8 [1,2,0,7,5,6,4,0,0,0] [] [] t19556 = true := by
  decide +kernel
def t19555 : CertTree := (.conflictDup 0 3 5 7)
theorem t19555_ok : checkTreeNode 11 72 8 [1,2,7,0,5,6,4,0,0,0] [] [] t19555 = true := by
  decide +kernel
def t19554 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t19554_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,4,0,0,0] [7] [] t19554 = true := by
  decide +kernel
def t19553 : CertTree := (.branch false t40704 [(2,t40705),(5,t40706),(7,t40707),(8,t40708)])
theorem t19553_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,4,0,0,7] [] [] t19553 = true := by
  dsimp only [t19553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40704_ok,t40705_ok,t40706_ok,t40707_ok,t40708_ok]
  decide +kernel
def t19552 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t19552_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,4,0,7,0] [] [] t19552 = true := by
  decide +kernel
def t19551 : CertTree := (.conflictDup 3 5 6 8)
theorem t19551_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,4,7,0,0] [] [] t19551 = true := by
  decide +kernel
def t19550 : CertTree := (.conflictDup 3 5 5 7)
theorem t19550_ok : checkTreeNode 11 72 8 [1,2,0,6,5,7,4,0,0,0] [] [] t19550 = true := by
  decide +kernel
def t19549 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t19549_ok : checkTreeNode 11 72 8 [1,2,7,6,5,0,4,0,0,0] [] [] t19549 = true := by
  decide +kernel
def t19548 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398834518828c2),(2,p 0x2aaaa520e44731431882c418820c2),(2,p 0x55529081e318a1c318818c2),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t19548_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,4,0,0,0] [7] [] t19548 = true := by
  decide +kernel
def t7074 : CertTree := (.dual 10002 [(1429,p 0x2a52924c941c79e58841842082102),(714,p 0x2a52924c841c7962108),(357,p 0xa94a4884207962108),(1786,p 0xa94a4884206962108),(357,p 0x294a1a294a),(1071,p 0xa528294a)] [])
theorem t7074_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,4,0,5,0] [] [] t7074 = true := by
  decide +kernel
def t7073 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t7073_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,0,5,0] [6] [] t7073 = true := by
  decide +kernel
def t7058 : CertTree := (.branch false t19572 [(2,t19573),(3,t19574),(5,t19575),(7,t19576),(8,t19577)])
theorem t7058_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,4,0,0,6] [] [] t7058 = true := by
  dsimp only [t7058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19572_ok,t19573_ok,t19574_ok,t19575_ok,t19576_ok,t19577_ok]
  decide +kernel
def t7057 : CertTree := (.branch false t19566 [(2,t19567),(3,t19568),(5,t19569),(7,t19570),(9,t19571)])
theorem t7057_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,4,0,6,0] [] [] t7057 = true := by
  dsimp only [t7057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19566_ok,t19567_ok,t19568_ok,t19569_ok,t19570_ok,t19571_ok]
  decide +kernel
def t7056 : CertTree := (.branch false t19560 [(2,t19561),(3,t19562),(5,t19563),(8,t19564),(9,t19565)])
theorem t7056_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,4,6,0,0] [] [] t7056 = true := by
  dsimp only [t7056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19560_ok,t19561_ok,t19562_ok,t19563_ok,t19564_ok,t19565_ok]
  decide +kernel
def t7055 : CertTree := (.branch false t19554 [(2,t19555),(3,t19556),(7,t19557),(8,t19558),(9,t19559)])
theorem t7055_ok : checkTreeNode 11 72 7 [1,2,0,0,5,6,4,0,0,0] [] [] t7055 = true := by
  dsimp only [t7055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19554_ok,t19555_ok,t19556_ok,t19557_ok,t19558_ok,t19559_ok]
  decide +kernel
def t7054 : CertTree := (.branch false t19548 [(2,t19549),(5,t19550),(7,t19551),(8,t19552),(9,t19553)])
theorem t7054_ok : checkTreeNode 11 72 7 [1,2,0,6,5,0,4,0,0,0] [] [] t7054 = true := by
  dsimp only [t7054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19548_ok,t19549_ok,t19550_ok,t19551_ok,t19552_ok,t19553_ok]
  decide +kernel
end Pure11L72
