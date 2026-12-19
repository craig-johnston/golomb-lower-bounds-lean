import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226678 : CertTree := (.conflictDup 5 7 7 9)
theorem t226678_ok : checkTreeNode 11 72 16 [1,6,12,10,4,9,8,15,2,3] [11] [] t226678 = true := by
  decide +kernel
def t226677 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226677_ok : checkTreeNode 11 72 16 [1,6,12,10,4,9,8,0,2,3] [15,11] [] t226677 = true := by
  decide +kernel
def t226676 : CertTree := (.conflictDup 1 3 6 9)
theorem t226676_ok : checkTreeNode 11 72 16 [1,6,15,13,4,8,10,9,2,3] [] [] t226676 = true := by
  decide +kernel
def t226675 : CertTree := (.dual 1 [] [])
theorem t226675_ok : checkTreeNode 11 72 16 [1,6,0,13,4,8,10,9,2,3] [15] [] t226675 = true := by
  decide +kernel
def t226674 : CertTree := (.conflictDup 3 6 6 10)
theorem t226674_ok : checkTreeNode 11 72 16 [1,6,10,15,4,8,13,9,2,3] [] [] t226674 = true := by
  decide +kernel
def t226673 : CertTree := (.dual 1 [] [])
theorem t226673_ok : checkTreeNode 11 72 16 [1,6,10,0,4,8,13,9,2,3] [15] [] t226673 = true := by
  decide +kernel
def t226672 : CertTree := (.conflictDup 0 3 7 10)
theorem t226672_ok : checkTreeNode 11 72 16 [1,6,13,10,4,8,9,15,2,3] [11] [] t226672 = true := by
  decide +kernel
def t226671 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226671_ok : checkTreeNode 11 72 16 [1,6,13,10,4,8,9,0,2,3] [15,11] [] t226671 = true := by
  decide +kernel
def t226670 : CertTree := (.conflictDup 1 3 6 9)
theorem t226670_ok : checkTreeNode 11 72 16 [1,6,15,8,4,13,10,9,2,3] [] [] t226670 = true := by
  decide +kernel
def t226669 : CertTree := (.dual 1 [] [])
theorem t226669_ok : checkTreeNode 11 72 16 [1,6,0,8,4,13,10,9,2,3] [15] [] t226669 = true := by
  decide +kernel
def t222251 : CertTree := (.conflictDup 0 4 5 10)
theorem t222251_ok : checkTreeNode 11 72 15 [1,6,14,12,4,11,9,8,2,3] [] [] t222251 = true := by
  decide +kernel
def t222250 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222250_ok : checkTreeNode 11 72 15 [1,6,0,12,4,11,9,8,2,3] [14] [] t222250 = true := by
  decide +kernel
def t222249 : CertTree := (.conflictDup 1 4 5 9)
theorem t222249_ok : checkTreeNode 11 72 15 [1,6,14,11,4,12,9,8,2,3] [] [] t222249 = true := by
  decide +kernel
def t222248 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222248_ok : checkTreeNode 11 72 15 [1,6,0,11,4,12,9,8,2,3] [14] [] t222248 = true := by
  decide +kernel
def t222247 : CertTree := (.branch false t226677 [(7,t226678)])
theorem t222247_ok : checkTreeNode 11 72 15 [1,6,12,10,4,9,8,0,2,3] [11] [] t222247 = true := by
  dsimp only [t222247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226677_ok,t226678_ok]
  decide +kernel
def t222246 : CertTree := (.conflictDup 0 3 7 10)
theorem t222246_ok : checkTreeNode 11 72 15 [1,6,12,11,4,9,8,14,2,3] [10] [] t222246 = true := by
  decide +kernel
def t222245 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222245_ok : checkTreeNode 11 72 15 [1,6,12,11,4,9,8,0,2,3] [14,10] [] t222245 = true := by
  decide +kernel
def t222244 : CertTree := (.branch false t226675 [(2,t226676)])
theorem t222244_ok : checkTreeNode 11 72 15 [1,6,0,13,4,8,10,9,2,3] [] [] t222244 = true := by
  dsimp only [t222244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226675_ok,t226676_ok]
  decide +kernel
def t222243 : CertTree := (.branch false t226673 [(3,t226674)])
theorem t222243_ok : checkTreeNode 11 72 15 [1,6,10,0,4,8,13,9,2,3] [] [] t222243 = true := by
  dsimp only [t222243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226673_ok,t226674_ok]
  decide +kernel
def t222242 : CertTree := (.branch false t226671 [(7,t226672)])
theorem t222242_ok : checkTreeNode 11 72 15 [1,6,13,10,4,8,9,0,2,3] [11] [] t222242 = true := by
  dsimp only [t222242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226671_ok,t226672_ok]
  decide +kernel
def t222241 : CertTree := (.conflictDup 1 3 7 10)
theorem t222241_ok : checkTreeNode 11 72 15 [1,6,13,11,4,8,9,14,2,3] [10] [] t222241 = true := by
  decide +kernel
def t222240 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222240_ok : checkTreeNode 11 72 15 [1,6,13,11,4,8,9,0,2,3] [14,10] [] t222240 = true := by
  decide +kernel
def t222239 : CertTree := (.branch false t226669 [(2,t226670)])
theorem t222239_ok : checkTreeNode 11 72 15 [1,6,0,8,4,13,10,9,2,3] [] [] t222239 = true := by
  dsimp only [t222239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226669_ok,t226670_ok]
  decide +kernel
def t211945 : CertTree := (.branch false t222250 [(2,t222251)])
theorem t211945_ok : checkTreeNode 11 72 14 [1,6,0,12,4,11,9,8,2,3] [] [] t211945 = true := by
  dsimp only [t211945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222250_ok,t222251_ok]
  decide +kernel
def t211944 : CertTree := (.branch false t222248 [(2,t222249)])
theorem t211944_ok : checkTreeNode 11 72 14 [1,6,0,11,4,12,9,8,2,3] [] [] t211944 = true := by
  dsimp only [t211944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222248_ok,t222249_ok]
  decide +kernel
def t211943 : CertTree := (.advance 3 5 t222247)
theorem t211943_ok : checkTreeNode 11 72 14 [1,6,12,10,4,9,8,0,2,3] [11] [] t211943 = true := by
  dsimp only [t211943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222247_ok]
  decide +kernel
def t211942 : CertTree := (.branch false t222245 [(7,t222246)])
theorem t211942_ok : checkTreeNode 11 72 14 [1,6,12,11,4,9,8,0,2,3] [10] [] t211942 = true := by
  dsimp only [t211942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222245_ok,t222246_ok]
  decide +kernel
def t211941 : CertTree := (.conflictDup 0 3 7 10)
theorem t211941_ok : checkTreeNode 11 72 14 [1,6,11,10,4,12,8,13,2,3] [9] [] t211941 = true := by
  decide +kernel
def t211940 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211940_ok : checkTreeNode 11 72 14 [1,6,11,10,4,12,8,0,2,3] [13,9] [] t211940 = true := by
  decide +kernel
def t211939 : CertTree := (.advance 7 10 t222244)
theorem t211939_ok : checkTreeNode 11 72 14 [1,6,0,13,4,8,10,9,2,3] [] [] t211939 = true := by
  dsimp only [t211939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222244_ok]
  decide +kernel
def t211938 : CertTree := (.conflictDup 1 3 6 8)
theorem t211938_ok : checkTreeNode 11 72 14 [1,6,13,0,4,8,10,9,2,3] [] [] t211938 = true := by
  decide +kernel
def t211937 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t211937_ok : checkTreeNode 11 72 14 [1,6,0,0,4,8,10,9,2,3] [13] [] t211937 = true := by
  decide +kernel
def t211936 : CertTree := (.advance 7 10 t222243)
theorem t211936_ok : checkTreeNode 11 72 14 [1,6,10,0,4,8,13,9,2,3] [] [] t211936 = true := by
  dsimp only [t211936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222243_ok]
  decide +kernel
def t211935 : CertTree := (.conflictDup 0 3 3 5)
theorem t211935_ok : checkTreeNode 11 72 14 [1,6,10,13,4,8,0,9,2,3] [] [] t211935 = true := by
  decide +kernel
def t211934 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211934_ok : checkTreeNode 11 72 14 [1,6,10,0,4,8,0,9,2,3] [13] [] t211934 = true := by
  decide +kernel
def t211933 : CertTree := (.conflictDup 3 6 6 8)
theorem t211933_ok : checkTreeNode 11 72 14 [1,6,0,10,4,8,9,13,2,3] [11] [] t211933 = true := by
  decide +kernel
def t211932 : CertTree := (.advance 3 5 t222242)
theorem t211932_ok : checkTreeNode 11 72 14 [1,6,13,10,4,8,9,0,2,3] [11] [] t211932 = true := by
  dsimp only [t211932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222242_ok]
  decide +kernel
def t211931 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211931_ok : checkTreeNode 11 72 14 [1,6,0,10,4,8,9,0,2,3] [13,11] [] t211931 = true := by
  decide +kernel
def t211930 : CertTree := (.conflictDup 3 5 7 9)
theorem t211930_ok : checkTreeNode 11 72 14 [1,6,0,11,4,8,9,13,2,3] [10] [] t211930 = true := by
  decide +kernel
def t211929 : CertTree := (.branch false t222240 [(7,t222241)])
theorem t211929_ok : checkTreeNode 11 72 14 [1,6,13,11,4,8,9,0,2,3] [10] [] t211929 = true := by
  dsimp only [t211929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222240_ok,t222241_ok]
  decide +kernel
def t211928 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211928_ok : checkTreeNode 11 72 14 [1,6,0,11,4,8,9,0,2,3] [13,10] [] t211928 = true := by
  decide +kernel
def t211927 : CertTree := (.advance 7 10 t222239)
theorem t211927_ok : checkTreeNode 11 72 14 [1,6,0,8,4,13,10,9,2,3] [] [] t211927 = true := by
  dsimp only [t211927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222239_ok]
  decide +kernel
def t211926 : CertTree := (.conflictDup 2 4 6 9)
theorem t211926_ok : checkTreeNode 11 72 14 [1,6,13,8,4,0,10,9,2,3] [] [] t211926 = true := by
  decide +kernel
def t211925 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t211925_ok : checkTreeNode 11 72 14 [1,6,0,8,4,0,10,9,2,3] [13] [] t211925 = true := by
  decide +kernel
def t211924 : CertTree := (.conflictDup 1 4 6 9)
theorem t211924_ok : checkTreeNode 11 72 14 [1,6,10,8,4,0,13,9,2,3] [] [] t211924 = true := by
  decide +kernel
def t211923 : CertTree := (.conflictDup 0 3 4 6)
theorem t211923_ok : checkTreeNode 11 72 14 [1,6,10,8,4,13,0,9,2,3] [] [] t211923 = true := by
  decide +kernel
def t211922 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t211922_ok : checkTreeNode 11 72 14 [1,6,10,8,4,0,0,9,2,3] [13] [] t211922 = true := by
  decide +kernel
def t211921 : CertTree := (.conflictDup 3 6 6 8)
theorem t211921_ok : checkTreeNode 11 72 14 [1,6,0,8,4,10,9,13,2,3] [11] [] t211921 = true := by
  decide +kernel
def t211920 : CertTree := (.conflictDup 1 3 5 7)
theorem t211920_ok : checkTreeNode 11 72 14 [1,6,13,8,4,10,9,0,2,3] [11] [] t211920 = true := by
  decide +kernel
def t211919 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211919_ok : checkTreeNode 11 72 14 [1,6,0,8,4,10,9,0,2,3] [13,11] [] t211919 = true := by
  decide +kernel
def t211918 : CertTree := (.conflictDup 4 6 7 9)
theorem t211918_ok : checkTreeNode 11 72 14 [1,6,0,8,4,11,9,13,2,3] [10] [] t211918 = true := by
  decide +kernel
def t211917 : CertTree := (.conflictDup 0 3 5 7)
theorem t211917_ok : checkTreeNode 11 72 14 [1,6,13,8,4,11,9,0,2,3] [10] [] t211917 = true := by
  decide +kernel
def t211916 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211916_ok : checkTreeNode 11 72 14 [1,6,0,8,4,11,9,0,2,3] [13,10] [] t211916 = true := by
  decide +kernel
def t191560 : CertTree := (.advance 7 10 t211945)
theorem t191560_ok : checkTreeNode 11 72 13 [1,6,0,12,4,11,9,8,2,3] [] [] t191560 = true := by
  dsimp only [t191560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211945_ok]
  decide +kernel
def t191559 : CertTree := (.conflictDup 0 3 6 9)
theorem t191559_ok : checkTreeNode 11 72 13 [1,6,12,0,4,11,9,8,2,3] [] [] t191559 = true := by
  decide +kernel
def t191558 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t191558_ok : checkTreeNode 11 72 13 [1,6,0,0,4,11,9,8,2,3] [12] [] t191558 = true := by
  decide +kernel
def t191557 : CertTree := (.advance 7 10 t211944)
theorem t191557_ok : checkTreeNode 11 72 13 [1,6,0,11,4,12,9,8,2,3] [] [] t191557 = true := by
  dsimp only [t191557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211944_ok]
  decide +kernel
def t191556 : CertTree := (.conflictDup 0 3 6 9)
theorem t191556_ok : checkTreeNode 11 72 13 [1,6,12,11,4,0,9,8,2,3] [] [] t191556 = true := by
  decide +kernel
def t191555 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t191555_ok : checkTreeNode 11 72 13 [1,6,0,11,4,0,9,8,2,3] [12] [] t191555 = true := by
  decide +kernel
def t191554 : CertTree := (.conflictDup 0 3 4 6)
theorem t191554_ok : checkTreeNode 11 72 13 [1,6,9,0,4,12,11,8,2,3] [] [] t191554 = true := by
  decide +kernel
def t191553 : CertTree := (.conflictDup 2 4 6 9)
theorem t191553_ok : checkTreeNode 11 72 13 [1,6,9,12,4,0,11,8,2,3] [] [] t191553 = true := by
  decide +kernel
def t191552 : CertTree := (.dual 10000 [(1667,p 0x1e318a2c420c2104),(1666,p 0x3c63142908)] [])
theorem t191552_ok : checkTreeNode 11 72 13 [1,6,9,0,4,0,11,8,2,3] [12] [] t191552 = true := by
  decide +kernel
def t191551 : CertTree := (.conflictDup 5 7 7 10)
theorem t191551_ok : checkTreeNode 11 72 13 [1,6,0,10,4,9,8,12,2,3] [11] [] t191551 = true := by
  decide +kernel
def t191550 : CertTree := (.advance 4 6 t211943)
theorem t191550_ok : checkTreeNode 11 72 13 [1,6,12,10,4,9,8,0,2,3] [11] [] t191550 = true := by
  dsimp only [t191550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211943_ok]
  decide +kernel
def t191549 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191549_ok : checkTreeNode 11 72 13 [1,6,0,10,4,9,8,0,2,3] [12,11] [] t191549 = true := by
  decide +kernel
def t191548 : CertTree := (.conflictDup 5 7 7 10)
theorem t191548_ok : checkTreeNode 11 72 13 [1,6,0,11,4,9,8,12,2,3] [10] [] t191548 = true := by
  decide +kernel
def t191547 : CertTree := (.advance 4 6 t211942)
theorem t191547_ok : checkTreeNode 11 72 13 [1,6,12,11,4,9,8,0,2,3] [10] [] t191547 = true := by
  dsimp only [t191547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211942_ok]
  decide +kernel
def t191546 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191546_ok : checkTreeNode 11 72 13 [1,6,0,11,4,9,8,0,2,3] [12,10] [] t191546 = true := by
  decide +kernel
def t191545 : CertTree := (.conflictDup 4 6 7 9)
theorem t191545_ok : checkTreeNode 11 72 13 [1,6,0,9,4,10,8,12,2,3] [11] [] t191545 = true := by
  decide +kernel
def t191544 : CertTree := (.conflictDup 1 3 5 7)
theorem t191544_ok : checkTreeNode 11 72 13 [1,6,12,9,4,10,8,0,2,3] [11] [] t191544 = true := by
  decide +kernel
def t191543 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191543_ok : checkTreeNode 11 72 13 [1,6,0,9,4,10,8,0,2,3] [12,11] [] t191543 = true := by
  decide +kernel
def t191542 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t191542_ok : checkTreeNode 11 72 13 [1,6,0,9,4,11,8,12,2,3] [10] [] t191542 = true := by
  decide +kernel
def t191541 : CertTree := (.conflictDup 0 3 5 7)
theorem t191541_ok : checkTreeNode 11 72 13 [1,6,12,9,4,11,8,0,2,3] [10] [] t191541 = true := by
  decide +kernel
def t191540 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191540_ok : checkTreeNode 11 72 13 [1,6,0,9,4,11,8,0,2,3] [12,10] [] t191540 = true := by
  decide +kernel
def t191539 : CertTree := (.conflictDup 1 3 7 10)
theorem t191539_ok : checkTreeNode 11 72 13 [1,6,11,9,4,0,8,12,2,3] [10] [] t191539 = true := by
  decide +kernel
def t191538 : CertTree := (.conflictDup 2 4 5 7)
theorem t191538_ok : checkTreeNode 11 72 13 [1,6,11,9,4,12,8,0,2,3] [10] [] t191538 = true := by
  decide +kernel
def t191537 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191537_ok : checkTreeNode 11 72 13 [1,6,11,9,4,0,8,0,2,3] [12,10] [] t191537 = true := by
  decide +kernel
def t191536 : CertTree := (.conflictDup 4 6 7 9)
theorem t191536_ok : checkTreeNode 11 72 13 [1,6,9,0,4,10,8,12,2,3] [11] [] t191536 = true := by
  decide +kernel
def t191535 : CertTree := (.conflictDup 0 3 3 5)
theorem t191535_ok : checkTreeNode 11 72 13 [1,6,9,12,4,10,8,0,2,3] [11] [] t191535 = true := by
  decide +kernel
def t191534 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t191534_ok : checkTreeNode 11 72 13 [1,6,9,0,4,10,8,0,2,3] [12,11] [] t191534 = true := by
  decide +kernel
def t191533 : CertTree := (.conflictDup 4 6 7 9)
theorem t191533_ok : checkTreeNode 11 72 13 [1,6,0,11,4,10,8,12,2,3] [9] [] t191533 = true := by
  decide +kernel
def t191532 : CertTree := (.conflictDup 1 3 5 7)
theorem t191532_ok : checkTreeNode 11 72 13 [1,6,12,11,4,10,8,0,2,3] [9] [] t191532 = true := by
  decide +kernel
def t191531 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191531_ok : checkTreeNode 11 72 13 [1,6,0,11,4,10,8,0,2,3] [12,9] [] t191531 = true := by
  decide +kernel
def t191530 : CertTree := (.conflictDup 3 5 7 9)
theorem t191530_ok : checkTreeNode 11 72 13 [1,6,0,10,4,11,8,12,2,3] [9] [] t191530 = true := by
  decide +kernel
def t191529 : CertTree := (.conflictDup 0 3 5 7)
theorem t191529_ok : checkTreeNode 11 72 13 [1,6,12,10,4,11,8,0,2,3] [9] [] t191529 = true := by
  decide +kernel
def t191528 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191528_ok : checkTreeNode 11 72 13 [1,6,0,10,4,11,8,0,2,3] [12,9] [] t191528 = true := by
  decide +kernel
def t191527 : CertTree := (.conflictDup 1 3 7 10)
theorem t191527_ok : checkTreeNode 11 72 13 [1,6,11,10,4,0,8,12,2,3] [9] [] t191527 = true := by
  decide +kernel
def t191526 : CertTree := (.branch false t211940 [(7,t211941)])
theorem t191526_ok : checkTreeNode 11 72 13 [1,6,11,10,4,12,8,0,2,3] [9] [] t191526 = true := by
  dsimp only [t191526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211940_ok,t211941_ok]
  decide +kernel
def t191525 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191525_ok : checkTreeNode 11 72 13 [1,6,11,10,4,0,8,0,2,3] [12,9] [] t191525 = true := by
  decide +kernel
def t191524 : CertTree := (.conflictDup 0 3 7 10)
theorem t191524_ok : checkTreeNode 11 72 13 [1,6,10,0,4,11,8,12,2,3] [9] [] t191524 = true := by
  decide +kernel
def t191523 : CertTree := (.conflictDup 1 3 3 5)
theorem t191523_ok : checkTreeNode 11 72 13 [1,6,10,12,4,11,8,0,2,3] [9] [] t191523 = true := by
  decide +kernel
def t191522 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t191522_ok : checkTreeNode 11 72 13 [1,6,10,0,4,11,8,0,2,3] [12,9] [] t191522 = true := by
  decide +kernel
def t191521 : CertTree := (.conflictDup 0 3 7 10)
theorem t191521_ok : checkTreeNode 11 72 13 [1,6,10,11,4,0,8,12,2,3] [9] [] t191521 = true := by
  decide +kernel
def t191520 : CertTree := (.conflictDup 1 3 4 6)
theorem t191520_ok : checkTreeNode 11 72 13 [1,6,10,11,4,12,8,0,2,3] [9] [] t191520 = true := by
  decide +kernel
def t191519 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191519_ok : checkTreeNode 11 72 13 [1,6,10,11,4,0,8,0,2,3] [12,9] [] t191519 = true := by
  decide +kernel
def t191518 : CertTree := (.branch false t211937 [(2,t211938),(3,t211939)])
theorem t191518_ok : checkTreeNode 11 72 13 [1,6,0,0,4,8,10,9,2,3] [] [] t191518 = true := by
  dsimp only [t191518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211937_ok,t211938_ok,t211939_ok]
  decide +kernel
def t191517 : CertTree := (.branch false t211934 [(3,t211935),(6,t211936)])
theorem t191517_ok : checkTreeNode 11 72 13 [1,6,10,0,4,8,0,9,2,3] [] [] t191517 = true := by
  dsimp only [t191517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211934_ok,t211935_ok,t211936_ok]
  decide +kernel
def t191516 : CertTree := (.branch false t211931 [(2,t211932),(7,t211933)])
theorem t191516_ok : checkTreeNode 11 72 13 [1,6,0,10,4,8,9,0,2,3] [11] [] t191516 = true := by
  dsimp only [t191516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211931_ok,t211932_ok,t211933_ok]
  decide +kernel
def t191515 : CertTree := (.branch false t211928 [(2,t211929),(7,t211930)])
theorem t191515_ok : checkTreeNode 11 72 13 [1,6,0,11,4,8,9,0,2,3] [10] [] t191515 = true := by
  dsimp only [t191515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211928_ok,t211929_ok,t211930_ok]
  decide +kernel
def t191514 : CertTree := (.branch false t211925 [(2,t211926),(5,t211927)])
theorem t191514_ok : checkTreeNode 11 72 13 [1,6,0,8,4,0,10,9,2,3] [] [] t191514 = true := by
  dsimp only [t191514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211925_ok,t211926_ok,t211927_ok]
  decide +kernel
def t191513 : CertTree := (.branch false t211922 [(5,t211923),(6,t211924)])
theorem t191513_ok : checkTreeNode 11 72 13 [1,6,10,8,4,0,0,9,2,3] [] [] t191513 = true := by
  dsimp only [t191513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211922_ok,t211923_ok,t211924_ok]
  decide +kernel
def t191512 : CertTree := (.branch false t211919 [(2,t211920),(7,t211921)])
theorem t191512_ok : checkTreeNode 11 72 13 [1,6,0,8,4,10,9,0,2,3] [11] [] t191512 = true := by
  dsimp only [t191512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211919_ok,t211920_ok,t211921_ok]
  decide +kernel
def t191511 : CertTree := (.branch false t211916 [(2,t211917),(7,t211918)])
theorem t191511_ok : checkTreeNode 11 72 13 [1,6,0,8,4,11,9,0,2,3] [10] [] t191511 = true := by
  dsimp only [t191511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211916_ok,t211917_ok,t211918_ok]
  decide +kernel
def t162154 : CertTree := (.branch false t191558 [(2,t191559),(3,t191560)])
theorem t162154_ok : checkTreeNode 11 72 12 [1,6,0,0,4,11,9,8,2,3] [] [] t162154 = true := by
  dsimp only [t162154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191558_ok,t191559_ok,t191560_ok]
  decide +kernel
def t162153 : CertTree := (.branch false t191555 [(2,t191556),(5,t191557)])
theorem t162153_ok : checkTreeNode 11 72 12 [1,6,0,11,4,0,9,8,2,3] [] [] t162153 = true := by
  dsimp only [t162153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191555_ok,t191556_ok,t191557_ok]
  decide +kernel
def t162152 : CertTree := (.conflictDup 1 3 6 8)
theorem t162152_ok : checkTreeNode 11 72 12 [1,6,11,0,4,0,9,8,2,3] [] [] t162152 = true := by
  decide +kernel
def t162151 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t162151_ok : checkTreeNode 11 72 12 [1,6,0,0,4,0,9,8,2,3] [11] [] t162151 = true := by
  decide +kernel
def t162150 : CertTree := (.branch false t191552 [(3,t191553),(5,t191554)])
theorem t162150_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,11,8,2,3] [] [] t162150 = true := by
  dsimp only [t162150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191552_ok,t191553_ok,t191554_ok]
  decide +kernel
def t162149 : CertTree := (.conflictDup 1 3 4 6)
theorem t162149_ok : checkTreeNode 11 72 12 [1,6,9,0,4,11,0,8,2,3] [] [] t162149 = true := by
  decide +kernel
def t162148 : CertTree := (.conflictDup 1 3 3 5)
theorem t162148_ok : checkTreeNode 11 72 12 [1,6,9,11,4,0,0,8,2,3] [] [] t162148 = true := by
  decide +kernel
def t162147 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t162147_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,0,8,2,3] [11] [] t162147 = true := by
  decide +kernel
def t162146 : CertTree := (.conflictDup 3 5 7 10)
theorem t162146_ok : checkTreeNode 11 72 12 [1,6,0,11,4,9,8,10,2,3] [] [] t162146 = true := by
  decide +kernel
def t162145 : CertTree := (.conflictDup 0 3 6 8)
theorem t162145_ok : checkTreeNode 11 72 12 [1,6,11,0,4,9,8,10,2,3] [] [] t162145 = true := by
  decide +kernel
def t162144 : CertTree := (.dual 10001 [(1429,p 0xb24318818c2),(4285,p 0x1218c6)] [])
theorem t162144_ok : checkTreeNode 11 72 12 [1,6,0,0,4,9,8,10,2,3] [11] [] t162144 = true := by
  decide +kernel
def t162143 : CertTree := (.conflictDup 4 6 7 9)
theorem t162143_ok : checkTreeNode 11 72 12 [1,6,0,10,4,9,8,11,2,3] [] [] t162143 = true := by
  decide +kernel
def t162142 : CertTree := (.conflictDup 1 3 5 7)
theorem t162142_ok : checkTreeNode 11 72 12 [1,6,11,10,4,9,8,0,2,3] [] [] t162142 = true := by
  decide +kernel
def t162141 : CertTree := (.branch false t191549 [(2,t191550),(7,t191551)])
theorem t162141_ok : checkTreeNode 11 72 12 [1,6,0,10,4,9,8,0,2,3] [11] [] t162141 = true := by
  dsimp only [t162141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191549_ok,t191550_ok,t191551_ok]
  decide +kernel
def t162140 : CertTree := (.conflictDup 4 6 7 9)
theorem t162140_ok : checkTreeNode 11 72 12 [1,6,0,0,4,9,8,11,2,3] [10] [] t162140 = true := by
  decide +kernel
def t162139 : CertTree := (.branch false t191546 [(2,t191547),(7,t191548)])
theorem t162139_ok : checkTreeNode 11 72 12 [1,6,0,11,4,9,8,0,2,3] [10] [] t162139 = true := by
  dsimp only [t162139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191546_ok,t191547_ok,t191548_ok]
  decide +kernel
def t162138 : CertTree := (.conflictDup 1 3 5 7)
theorem t162138_ok : checkTreeNode 11 72 12 [1,6,11,0,4,9,8,0,2,3] [10] [] t162138 = true := by
  decide +kernel
def t162137 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t162137_ok : checkTreeNode 11 72 12 [1,6,0,0,4,9,8,0,2,3] [11,10] [] t162137 = true := by
  decide +kernel
def t162136 : CertTree := (.conflictDup 4 6 7 10)
theorem t162136_ok : checkTreeNode 11 72 12 [1,6,0,9,4,11,8,10,2,3] [] [] t162136 = true := by
  decide +kernel
def t162135 : CertTree := (.conflictDup 2 4 6 9)
theorem t162135_ok : checkTreeNode 11 72 12 [1,6,11,9,4,0,8,10,2,3] [] [] t162135 = true := by
  decide +kernel
def t162134 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162134_ok : checkTreeNode 11 72 12 [1,6,0,9,4,0,8,10,2,3] [11] [] t162134 = true := by
  decide +kernel
def t162133 : CertTree := (.conflictDup 3 5 7 9)
theorem t162133_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,8,11,2,3] [] [] t162133 = true := by
  decide +kernel
def t162132 : CertTree := (.conflictDup 0 3 5 7)
theorem t162132_ok : checkTreeNode 11 72 12 [1,6,11,9,4,10,8,0,2,3] [] [] t162132 = true := by
  decide +kernel
def t162131 : CertTree := (.branch false t191543 [(2,t191544),(7,t191545)])
theorem t162131_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,8,0,2,3] [11] [] t162131 = true := by
  dsimp only [t162131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191543_ok,t191544_ok,t191545_ok]
  decide +kernel
def t162130 : CertTree := (.conflictDup 1 3 7 10)
theorem t162130_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,8,11,2,3] [] [] t162130 = true := by
  decide +kernel
def t162129 : CertTree := (.conflictDup 2 4 5 7)
theorem t162129_ok : checkTreeNode 11 72 12 [1,6,10,9,4,11,8,0,2,3] [] [] t162129 = true := by
  decide +kernel
def t162128 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162128_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,8,0,2,3] [11] [] t162128 = true := by
  decide +kernel
def t162127 : CertTree := (.conflictDup 3 5 7 9)
theorem t162127_ok : checkTreeNode 11 72 12 [1,6,0,9,4,0,8,11,2,3] [10] [] t162127 = true := by
  decide +kernel
def t162126 : CertTree := (.branch false t191540 [(2,t191541),(7,t191542)])
theorem t162126_ok : checkTreeNode 11 72 12 [1,6,0,9,4,11,8,0,2,3] [10] [] t162126 = true := by
  dsimp only [t162126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191540_ok,t191541_ok,t191542_ok]
  decide +kernel
def t162125 : CertTree := (.branch false t191537 [(5,t191538),(7,t191539)])
theorem t162125_ok : checkTreeNode 11 72 12 [1,6,11,9,4,0,8,0,2,3] [10] [] t162125 = true := by
  dsimp only [t162125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191537_ok,t191538_ok,t191539_ok]
  decide +kernel
def t162124 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162124_ok : checkTreeNode 11 72 12 [1,6,0,9,4,0,8,0,2,3] [11,10] [] t162124 = true := by
  decide +kernel
def t162123 : CertTree := (.conflictDup 0 3 7 10)
theorem t162123_ok : checkTreeNode 11 72 12 [1,6,9,0,4,10,8,11,2,3] [] [] t162123 = true := by
  decide +kernel
def t162122 : CertTree := (.conflictDup 1 3 3 5)
theorem t162122_ok : checkTreeNode 11 72 12 [1,6,9,11,4,10,8,0,2,3] [] [] t162122 = true := by
  decide +kernel
def t162121 : CertTree := (.branch false t191534 [(3,t191535),(7,t191536)])
theorem t162121_ok : checkTreeNode 11 72 12 [1,6,9,0,4,10,8,0,2,3] [11] [] t162121 = true := by
  dsimp only [t162121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191534_ok,t191535_ok,t191536_ok]
  decide +kernel
def t162120 : CertTree := (.conflictDup 0 3 7 10)
theorem t162120_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,8,11,2,3] [] [] t162120 = true := by
  decide +kernel
def t162119 : CertTree := (.conflictDup 2 4 5 7)
theorem t162119_ok : checkTreeNode 11 72 12 [1,6,9,10,4,11,8,0,2,3] [] [] t162119 = true := by
  decide +kernel
def t162118 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162118_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,8,0,2,3] [11] [] t162118 = true := by
  decide +kernel
def t162117 : CertTree := (.conflictDup 0 3 7 10)
theorem t162117_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,8,11,2,3] [10] [] t162117 = true := by
  decide +kernel
def t162116 : CertTree := (.conflictDup 1 3 4 6)
theorem t162116_ok : checkTreeNode 11 72 12 [1,6,9,0,4,11,8,0,2,3] [10] [] t162116 = true := by
  decide +kernel
def t162115 : CertTree := (.conflictDup 1 3 3 5)
theorem t162115_ok : checkTreeNode 11 72 12 [1,6,9,11,4,0,8,0,2,3] [10] [] t162115 = true := by
  decide +kernel
def t162114 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t162114_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,8,0,2,3] [11,10] [] t162114 = true := by
  decide +kernel
def t162113 : CertTree := (.dual 10001 [(1429,p 0xb24318818c2),(4285,p 0x1218c6)] [])
theorem t162113_ok : checkTreeNode 11 72 12 [1,6,0,0,4,10,8,11,2,3] [9] [] t162113 = true := by
  decide +kernel
def t162112 : CertTree := (.branch false t191531 [(2,t191532),(7,t191533)])
theorem t162112_ok : checkTreeNode 11 72 12 [1,6,0,11,4,10,8,0,2,3] [9] [] t162112 = true := by
  dsimp only [t162112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191531_ok,t191532_ok,t191533_ok]
  decide +kernel
def t162111 : CertTree := (.conflictDup 0 3 5 7)
theorem t162111_ok : checkTreeNode 11 72 12 [1,6,11,0,4,10,8,0,2,3] [9] [] t162111 = true := by
  decide +kernel
def t162110 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t162110_ok : checkTreeNode 11 72 12 [1,6,0,0,4,10,8,0,2,3] [11,9] [] t162110 = true := by
  decide +kernel
def t162109 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162109_ok : checkTreeNode 11 72 12 [1,6,0,10,4,0,8,11,2,3] [9] [] t162109 = true := by
  decide +kernel
def t162108 : CertTree := (.branch false t191528 [(2,t191529),(7,t191530)])
theorem t162108_ok : checkTreeNode 11 72 12 [1,6,0,10,4,11,8,0,2,3] [9] [] t162108 = true := by
  dsimp only [t162108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191528_ok,t191529_ok,t191530_ok]
  decide +kernel
def t162107 : CertTree := (.branch false t191525 [(5,t191526),(7,t191527)])
theorem t162107_ok : checkTreeNode 11 72 12 [1,6,11,10,4,0,8,0,2,3] [9] [] t162107 = true := by
  dsimp only [t162107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191525_ok,t191526_ok,t191527_ok]
  decide +kernel
def t162106 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162106_ok : checkTreeNode 11 72 12 [1,6,0,10,4,0,8,0,2,3] [11,9] [] t162106 = true := by
  decide +kernel
def t162105 : CertTree := (.conflictDup 1 3 7 10)
theorem t162105_ok : checkTreeNode 11 72 12 [1,6,10,0,4,0,8,11,2,3] [9] [] t162105 = true := by
  decide +kernel
def t162104 : CertTree := (.branch false t191522 [(3,t191523),(7,t191524)])
theorem t162104_ok : checkTreeNode 11 72 12 [1,6,10,0,4,11,8,0,2,3] [9] [] t162104 = true := by
  dsimp only [t162104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191522_ok,t191523_ok,t191524_ok]
  decide +kernel
def t162103 : CertTree := (.branch false t191519 [(5,t191520),(7,t191521)])
theorem t162103_ok : checkTreeNode 11 72 12 [1,6,10,11,4,0,8,0,2,3] [9] [] t162103 = true := by
  dsimp only [t162103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191519_ok,t191520_ok,t191521_ok]
  decide +kernel
def t162102 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t162102_ok : checkTreeNode 11 72 12 [1,6,10,0,4,0,8,0,2,3] [11,9] [] t162102 = true := by
  decide +kernel
def t162101 : CertTree := (.advance 4 6 t191518)
theorem t162101_ok : checkTreeNode 11 72 12 [1,6,0,0,4,8,10,9,2,3] [] [] t162101 = true := by
  dsimp only [t162101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191518_ok]
  decide +kernel
def t162100 : CertTree := (.advance 4 6 t191517)
theorem t162100_ok : checkTreeNode 11 72 12 [1,6,10,0,4,8,0,9,2,3] [] [] t162100 = true := by
  dsimp only [t162100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191517_ok]
  decide +kernel
def t162099 : CertTree := (.conflictDup 3 6 6 9)
theorem t162099_ok : checkTreeNode 11 72 12 [1,6,0,10,4,8,9,11,2,3] [] [] t162099 = true := by
  decide +kernel
def t162098 : CertTree := (.conflictDup 1 3 5 7)
theorem t162098_ok : checkTreeNode 11 72 12 [1,6,11,10,4,8,9,0,2,3] [] [] t162098 = true := by
  decide +kernel
def t162097 : CertTree := (.advance 4 6 t191516)
theorem t162097_ok : checkTreeNode 11 72 12 [1,6,0,10,4,8,9,0,2,3] [11] [] t162097 = true := by
  dsimp only [t162097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191516_ok]
  decide +kernel
def t162096 : CertTree := (.dual 10001 [(1429,p 0xb24318818c2),(4285,p 0x1218c6)] [])
theorem t162096_ok : checkTreeNode 11 72 12 [1,6,0,0,4,8,9,11,2,3] [10] [] t162096 = true := by
  decide +kernel
def t162095 : CertTree := (.advance 4 6 t191515)
theorem t162095_ok : checkTreeNode 11 72 12 [1,6,0,11,4,8,9,0,2,3] [10] [] t162095 = true := by
  dsimp only [t162095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191515_ok]
  decide +kernel
def t162094 : CertTree := (.conflictDup 1 3 5 7)
theorem t162094_ok : checkTreeNode 11 72 12 [1,6,11,0,4,8,9,0,2,3] [10] [] t162094 = true := by
  decide +kernel
def t162093 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t162093_ok : checkTreeNode 11 72 12 [1,6,0,0,4,8,9,0,2,3] [11,10] [] t162093 = true := by
  decide +kernel
def t162092 : CertTree := (.conflictDup 3 5 7 9)
theorem t162092_ok : checkTreeNode 11 72 12 [1,6,0,9,4,8,10,11,2,3] [] [] t162092 = true := by
  decide +kernel
def t162091 : CertTree := (.conflictDup 0 3 5 7)
theorem t162091_ok : checkTreeNode 11 72 12 [1,6,11,9,4,8,10,0,2,3] [] [] t162091 = true := by
  decide +kernel
def t162090 : CertTree := (.dual 2 [(1,p 0x942018c6),(1,p 0x18c6)] [])
theorem t162090_ok : checkTreeNode 11 72 12 [1,6,0,9,4,8,10,0,2,3] [11] [] t162090 = true := by
  decide +kernel
def t162089 : CertTree := (.conflictDup 1 3 7 10)
theorem t162089_ok : checkTreeNode 11 72 12 [1,6,10,9,4,8,0,11,2,3] [] [] t162089 = true := by
  decide +kernel
def t162088 : CertTree := (.conflictDup 2 4 5 7)
theorem t162088_ok : checkTreeNode 11 72 12 [1,6,10,9,4,8,11,0,2,3] [] [] t162088 = true := by
  decide +kernel
def t162087 : CertTree := (.dual 9 [(1,p 0xa9e39cc),(2,p 0x2a39ce)] [])
theorem t162087_ok : checkTreeNode 11 72 12 [1,6,10,9,4,8,0,0,2,3] [11] [] t162087 = true := by
  decide +kernel
def t162086 : CertTree := (.conflictDup 0 3 7 10)
theorem t162086_ok : checkTreeNode 11 72 12 [1,6,9,0,4,8,10,11,2,3] [] [] t162086 = true := by
  decide +kernel
def t162085 : CertTree := (.conflictDup 1 3 3 5)
theorem t162085_ok : checkTreeNode 11 72 12 [1,6,9,11,4,8,10,0,2,3] [] [] t162085 = true := by
  decide +kernel
def t162084 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t162084_ok : checkTreeNode 11 72 12 [1,6,9,0,4,8,10,0,2,3] [11] [] t162084 = true := by
  decide +kernel
def t162083 : CertTree := (.conflictDup 0 3 7 10)
theorem t162083_ok : checkTreeNode 11 72 12 [1,6,9,10,4,8,0,11,2,3] [] [] t162083 = true := by
  decide +kernel
def t162082 : CertTree := (.conflictDup 2 4 5 7)
theorem t162082_ok : checkTreeNode 11 72 12 [1,6,9,10,4,8,11,0,2,3] [] [] t162082 = true := by
  decide +kernel
def t162081 : CertTree := (.dual 9 [(1,p 0xa9e39cc),(2,p 0x2a39ce)] [])
theorem t162081_ok : checkTreeNode 11 72 12 [1,6,9,10,4,8,0,0,2,3] [11] [] t162081 = true := by
  decide +kernel
def t162080 : CertTree := (.advance 3 5 t191514)
theorem t162080_ok : checkTreeNode 11 72 12 [1,6,0,8,4,0,10,9,2,3] [] [] t162080 = true := by
  dsimp only [t162080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191514_ok]
  decide +kernel
def t162079 : CertTree := (.advance 3 5 t191513)
theorem t162079_ok : checkTreeNode 11 72 12 [1,6,10,8,4,0,0,9,2,3] [] [] t162079 = true := by
  dsimp only [t162079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191513_ok]
  decide +kernel
def t162078 : CertTree := (.conflictDup 3 6 6 9)
theorem t162078_ok : checkTreeNode 11 72 12 [1,6,0,8,4,10,9,11,2,3] [] [] t162078 = true := by
  decide +kernel
def t162077 : CertTree := (.conflictDup 2 4 5 7)
theorem t162077_ok : checkTreeNode 11 72 12 [1,6,11,8,4,10,9,0,2,3] [] [] t162077 = true := by
  decide +kernel
def t162076 : CertTree := (.advance 3 5 t191512)
theorem t162076_ok : checkTreeNode 11 72 12 [1,6,0,8,4,10,9,0,2,3] [11] [] t162076 = true := by
  dsimp only [t162076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191512_ok]
  decide +kernel
def t162075 : CertTree := (.conflictDup 1 3 7 10)
theorem t162075_ok : checkTreeNode 11 72 12 [1,6,10,8,4,0,9,11,2,3] [] [] t162075 = true := by
  decide +kernel
def t162074 : CertTree := (.conflictDup 1 4 4 7)
theorem t162074_ok : checkTreeNode 11 72 12 [1,6,10,8,4,11,9,0,2,3] [] [] t162074 = true := by
  decide +kernel
def t162073 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t162073_ok : checkTreeNode 11 72 12 [1,6,10,8,4,0,9,0,2,3] [11] [] t162073 = true := by
  decide +kernel
def t162072 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162072_ok : checkTreeNode 11 72 12 [1,6,0,8,4,0,9,11,2,3] [10] [] t162072 = true := by
  decide +kernel
def t162071 : CertTree := (.advance 3 5 t191511)
theorem t162071_ok : checkTreeNode 11 72 12 [1,6,0,8,4,11,9,0,2,3] [10] [] t162071 = true := by
  dsimp only [t162071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191511_ok]
  decide +kernel
def t162070 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t162070_ok : checkTreeNode 11 72 12 [1,6,11,8,4,0,9,0,2,3] [10] [] t162070 = true := by
  decide +kernel
def t162069 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162069_ok : checkTreeNode 11 72 12 [1,6,0,8,4,0,9,0,2,3] [11,10] [] t162069 = true := by
  decide +kernel
def t162068 : CertTree := (.conflictDup 4 6 7 9)
theorem t162068_ok : checkTreeNode 11 72 12 [1,6,0,8,4,9,10,11,2,3] [] [] t162068 = true := by
  decide +kernel
def t162067 : CertTree := (.conflictDup 2 4 5 7)
theorem t162067_ok : checkTreeNode 11 72 12 [1,6,11,8,4,9,10,0,2,3] [] [] t162067 = true := by
  decide +kernel
def t162066 : CertTree := (.dual 2 [(1,p 0x942018c6),(1,p 0x18c6)] [])
theorem t162066_ok : checkTreeNode 11 72 12 [1,6,0,8,4,9,10,0,2,3] [11] [] t162066 = true := by
  decide +kernel
def t162065 : CertTree := (.conflictDup 1 3 7 10)
theorem t162065_ok : checkTreeNode 11 72 12 [1,6,10,8,4,9,0,11,2,3] [] [] t162065 = true := by
  decide +kernel
def t162064 : CertTree := (.conflictDup 1 4 4 7)
theorem t162064_ok : checkTreeNode 11 72 12 [1,6,10,8,4,9,11,0,2,3] [] [] t162064 = true := by
  decide +kernel
def t162063 : CertTree := (.dual 9 [(1,p 0xa9e39cc),(2,p 0x2a39ce)] [])
theorem t162063_ok : checkTreeNode 11 72 12 [1,6,10,8,4,9,0,0,2,3] [11] [] t162063 = true := by
  decide +kernel
def t162062 : CertTree := (.conflictDup 0 3 7 10)
theorem t162062_ok : checkTreeNode 11 72 12 [1,6,9,8,4,0,10,11,2,3] [] [] t162062 = true := by
  decide +kernel
def t162061 : CertTree := (.conflictDup 2 5 5 7)
theorem t162061_ok : checkTreeNode 11 72 12 [1,6,9,8,4,11,10,0,2,3] [] [] t162061 = true := by
  decide +kernel
def t162060 : CertTree := (.dual 3 [(1,p 0x29081e318a)] [])
theorem t162060_ok : checkTreeNode 11 72 12 [1,6,9,8,4,0,10,0,2,3] [11] [] t162060 = true := by
  decide +kernel
def t162059 : CertTree := (.conflictDup 0 3 7 10)
theorem t162059_ok : checkTreeNode 11 72 12 [1,6,9,8,4,10,0,11,2,3] [] [] t162059 = true := by
  decide +kernel
def t162058 : CertTree := (.conflictDup 2 5 5 7)
theorem t162058_ok : checkTreeNode 11 72 12 [1,6,9,8,4,10,11,0,2,3] [] [] t162058 = true := by
  decide +kernel
def t162057 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t162057_ok : checkTreeNode 11 72 12 [1,6,9,8,4,10,0,0,2,3] [11] [] t162057 = true := by
  decide +kernel
def t162056 : CertTree := (.conflictDup 4 6 7 9)
theorem t162056_ok : checkTreeNode 11 72 12 [1,6,8,0,4,9,10,11,2,3] [] [] t162056 = true := by
  decide +kernel
def t162055 : CertTree := (.conflictDup 2 4 5 7)
theorem t162055_ok : checkTreeNode 11 72 12 [1,6,8,11,4,9,10,0,2,3] [] [] t162055 = true := by
  decide +kernel
def t162054 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t162054_ok : checkTreeNode 11 72 12 [1,6,8,0,4,9,10,0,2,3] [11] [] t162054 = true := by
  decide +kernel
def t162053 : CertTree := (.conflictDup 3 5 7 9)
theorem t162053_ok : checkTreeNode 11 72 12 [1,6,8,9,4,0,10,11,2,3] [] [] t162053 = true := by
  decide +kernel
def t162052 : CertTree := (.conflictDup 2 5 5 7)
theorem t162052_ok : checkTreeNode 11 72 12 [1,6,8,9,4,11,10,0,2,3] [] [] t162052 = true := by
  decide +kernel
def t162051 : CertTree := (.dual 3 [(1,p 0x29081e318a)] [])
theorem t162051_ok : checkTreeNode 11 72 12 [1,6,8,9,4,0,10,0,2,3] [11] [] t162051 = true := by
  decide +kernel
def t125799 : CertTree := (.branch false t162151 [(2,t162152),(3,t162153),(5,t162154)])
theorem t125799_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,9,8,2,3] [] [] t125799 = true := by
  dsimp only [t125799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162151_ok,t162152_ok,t162153_ok,t162154_ok]
  decide +kernel
def t125798 : CertTree := (.branch false t162147 [(3,t162148),(5,t162149),(6,t162150)])
theorem t125798_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,0,8,2,3] [] [] t125798 = true := by
  dsimp only [t125798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162147_ok,t162148_ok,t162149_ok,t162150_ok]
  decide +kernel
def t125797 : CertTree := (.conflictDup 4 6 7 10)
theorem t125797_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,8,9,2,3] [] [] t125797 = true := by
  decide +kernel
def t125796 : CertTree := (.conflictDup 3 5 7 10)
theorem t125796_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,8,9,2,3] [] [] t125796 = true := by
  decide +kernel
def t125795 : CertTree := (.conflictDup 0 3 6 8)
theorem t125795_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,8,9,2,3] [] [] t125795 = true := by
  decide +kernel
def t125794 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t125794_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,8,9,2,3] [10] [] t125794 = true := by
  decide +kernel
def t125793 : CertTree := (.branch false t162144 [(2,t162145),(3,t162146)])
theorem t125793_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,8,10,2,3] [] [] t125793 = true := by
  dsimp only [t125793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162144_ok,t162145_ok,t162146_ok]
  decide +kernel
def t125792 : CertTree := (.branch false t162141 [(2,t162142),(7,t162143)])
theorem t125792_ok : checkTreeNode 11 72 11 [1,6,0,10,4,9,8,0,2,3] [] [] t125792 = true := by
  dsimp only [t125792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162141_ok,t162142_ok,t162143_ok]
  decide +kernel
def t125791 : CertTree := (.conflictDup 0 3 5 7)
theorem t125791_ok : checkTreeNode 11 72 11 [1,6,10,0,4,9,8,0,2,3] [] [] t125791 = true := by
  decide +kernel
def t125790 : CertTree := (.branch false t162137 [(2,t162138),(3,t162139),(7,t162140)])
theorem t125790_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,8,0,2,3] [10] [] t125790 = true := by
  dsimp only [t125790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162137_ok,t162138_ok,t162139_ok,t162140_ok]
  decide +kernel
def t125789 : CertTree := (.branch false t162134 [(2,t162135),(5,t162136)])
theorem t125789_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,8,10,2,3] [] [] t125789 = true := by
  dsimp only [t125789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162134_ok,t162135_ok,t162136_ok]
  decide +kernel
def t125788 : CertTree := (.branch false t162131 [(2,t162132),(7,t162133)])
theorem t125788_ok : checkTreeNode 11 72 11 [1,6,0,9,4,10,8,0,2,3] [] [] t125788 = true := by
  dsimp only [t125788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162131_ok,t162132_ok,t162133_ok]
  decide +kernel
def t125787 : CertTree := (.branch false t162128 [(5,t162129),(7,t162130)])
theorem t125787_ok : checkTreeNode 11 72 11 [1,6,10,9,4,0,8,0,2,3] [] [] t125787 = true := by
  dsimp only [t125787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162128_ok,t162129_ok,t162130_ok]
  decide +kernel
def t125786 : CertTree := (.branch false t162124 [(2,t162125),(5,t162126),(7,t162127)])
theorem t125786_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,8,0,2,3] [10] [] t125786 = true := by
  dsimp only [t125786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162124_ok,t162125_ok,t162126_ok,t162127_ok]
  decide +kernel
def t125785 : CertTree := (.conflictDup 1 3 7 10)
theorem t125785_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,8,10,2,3] [] [] t125785 = true := by
  decide +kernel
def t125784 : CertTree := (.branch false t162121 [(3,t162122),(7,t162123)])
theorem t125784_ok : checkTreeNode 11 72 11 [1,6,9,0,4,10,8,0,2,3] [] [] t125784 = true := by
  dsimp only [t125784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162121_ok,t162122_ok,t162123_ok]
  decide +kernel
def t125783 : CertTree := (.branch false t162118 [(5,t162119),(7,t162120)])
theorem t125783_ok : checkTreeNode 11 72 11 [1,6,9,10,4,0,8,0,2,3] [] [] t125783 = true := by
  dsimp only [t125783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162118_ok,t162119_ok,t162120_ok]
  decide +kernel
def t125782 : CertTree := (.branch false t162114 [(3,t162115),(5,t162116),(7,t162117)])
theorem t125782_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,8,0,2,3] [10] [] t125782 = true := by
  dsimp only [t125782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162114_ok,t162115_ok,t162116_ok,t162117_ok]
  decide +kernel
def t125781 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t125781_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,8,10,2,3] [9] [] t125781 = true := by
  decide +kernel
def t125780 : CertTree := (.branch false t162110 [(2,t162111),(3,t162112),(7,t162113)])
theorem t125780_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,8,0,2,3] [9] [] t125780 = true := by
  dsimp only [t125780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162110_ok,t162111_ok,t162112_ok,t162113_ok]
  decide +kernel
def t125779 : CertTree := (.branch false t162106 [(2,t162107),(5,t162108),(7,t162109)])
theorem t125779_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,8,0,2,3] [9] [] t125779 = true := by
  dsimp only [t125779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162106_ok,t162107_ok,t162108_ok,t162109_ok]
  decide +kernel
def t125778 : CertTree := (.branch false t162102 [(3,t162103),(5,t162104),(7,t162105)])
theorem t125778_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,8,0,2,3] [9] [] t125778 = true := by
  dsimp only [t125778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162102_ok,t162103_ok,t162104_ok,t162105_ok]
  decide +kernel
def t125777 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t125777_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,8,0,2,3] [10,9] [] t125777 = true := by
  decide +kernel
def t125776 : CertTree := (.advance 7 9 t162101)
theorem t125776_ok : checkTreeNode 11 72 11 [1,6,0,0,4,8,10,9,2,3] [] [] t125776 = true := by
  dsimp only [t125776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162101_ok]
  decide +kernel
def t125775 : CertTree := (.conflictDup 3 5 7 10)
theorem t125775_ok : checkTreeNode 11 72 11 [1,6,0,10,4,8,0,9,2,3] [] [] t125775 = true := by
  decide +kernel
def t125774 : CertTree := (.advance 7 9 t162100)
theorem t125774_ok : checkTreeNode 11 72 11 [1,6,10,0,4,8,0,9,2,3] [] [] t125774 = true := by
  dsimp only [t125774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162100_ok]
  decide +kernel
def t125773 : CertTree := (.dual 2 [(2,p 0x739c18c6)] [])
theorem t125773_ok : checkTreeNode 11 72 11 [1,6,0,0,4,8,0,9,2,3] [10] [] t125773 = true := by
  decide +kernel
def t125772 : CertTree := (.conflictDup 4 6 7 9)
theorem t125772_ok : checkTreeNode 11 72 11 [1,6,0,0,4,8,9,10,2,3] [] [] t125772 = true := by
  decide +kernel
def t125771 : CertTree := (.branch false t162097 [(2,t162098),(7,t162099)])
theorem t125771_ok : checkTreeNode 11 72 11 [1,6,0,10,4,8,9,0,2,3] [] [] t125771 = true := by
  dsimp only [t125771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162097_ok,t162098_ok,t162099_ok]
  decide +kernel
def t125770 : CertTree := (.conflictDup 0 3 5 7)
theorem t125770_ok : checkTreeNode 11 72 11 [1,6,10,0,4,8,9,0,2,3] [] [] t125770 = true := by
  decide +kernel
def t125769 : CertTree := (.branch false t162093 [(2,t162094),(3,t162095),(7,t162096)])
theorem t125769_ok : checkTreeNode 11 72 11 [1,6,0,0,4,8,9,0,2,3] [10] [] t125769 = true := by
  dsimp only [t125769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162093_ok,t162094_ok,t162095_ok,t162096_ok]
  decide +kernel
def t125768 : CertTree := (.conflictDup 4 6 7 9)
theorem t125768_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,0,10,2,3] [] [] t125768 = true := by
  decide +kernel
def t125767 : CertTree := (.branch false t162090 [(2,t162091),(7,t162092)])
theorem t125767_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,10,0,2,3] [] [] t125767 = true := by
  dsimp only [t125767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162090_ok,t162091_ok,t162092_ok]
  decide +kernel
def t125766 : CertTree := (.branch false t162087 [(6,t162088),(7,t162089)])
theorem t125766_ok : checkTreeNode 11 72 11 [1,6,10,9,4,8,0,0,2,3] [] [] t125766 = true := by
  dsimp only [t125766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162087_ok,t162088_ok,t162089_ok]
  decide +kernel
def t125765 : CertTree := (.dual 2 [(1,p 0x4c739c18c6),(1,p 0x739c18c6)] [])
theorem t125765_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,0,0,2,3] [10] [] t125765 = true := by
  decide +kernel
def t125764 : CertTree := (.conflictDup 1 3 7 10)
theorem t125764_ok : checkTreeNode 11 72 11 [1,6,9,0,4,8,0,10,2,3] [] [] t125764 = true := by
  decide +kernel
def t125763 : CertTree := (.branch false t162084 [(3,t162085),(7,t162086)])
theorem t125763_ok : checkTreeNode 11 72 11 [1,6,9,0,4,8,10,0,2,3] [] [] t125763 = true := by
  dsimp only [t125763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162084_ok,t162085_ok,t162086_ok]
  decide +kernel
def t125762 : CertTree := (.branch false t162081 [(6,t162082),(7,t162083)])
theorem t125762_ok : checkTreeNode 11 72 11 [1,6,9,10,4,8,0,0,2,3] [] [] t125762 = true := by
  dsimp only [t125762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162081_ok,t162082_ok,t162083_ok]
  decide +kernel
def t125761 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t125761_ok : checkTreeNode 11 72 11 [1,6,9,0,4,8,0,0,2,3] [10] [] t125761 = true := by
  decide +kernel
def t125760 : CertTree := (.advance 7 9 t162080)
theorem t125760_ok : checkTreeNode 11 72 11 [1,6,0,8,4,0,10,9,2,3] [] [] t125760 = true := by
  dsimp only [t125760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162080_ok]
  decide +kernel
def t125759 : CertTree := (.conflictDup 4 6 7 10)
theorem t125759_ok : checkTreeNode 11 72 11 [1,6,0,8,4,10,0,9,2,3] [] [] t125759 = true := by
  decide +kernel
def t125758 : CertTree := (.advance 7 9 t162079)
theorem t125758_ok : checkTreeNode 11 72 11 [1,6,10,8,4,0,0,9,2,3] [] [] t125758 = true := by
  dsimp only [t125758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162079_ok]
  decide +kernel
def t125757 : CertTree := (.dual 2 [(2,p 0x739c18c6)] [])
theorem t125757_ok : checkTreeNode 11 72 11 [1,6,0,8,4,0,0,9,2,3] [10] [] t125757 = true := by
  decide +kernel
def t125756 : CertTree := (.conflictDup 3 5 7 9)
theorem t125756_ok : checkTreeNode 11 72 11 [1,6,0,8,4,0,9,10,2,3] [] [] t125756 = true := by
  decide +kernel
def t125755 : CertTree := (.branch false t162076 [(2,t162077),(7,t162078)])
theorem t125755_ok : checkTreeNode 11 72 11 [1,6,0,8,4,10,9,0,2,3] [] [] t125755 = true := by
  dsimp only [t125755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162076_ok,t162077_ok,t162078_ok]
  decide +kernel
def t125754 : CertTree := (.branch false t162073 [(5,t162074),(7,t162075)])
theorem t125754_ok : checkTreeNode 11 72 11 [1,6,10,8,4,0,9,0,2,3] [] [] t125754 = true := by
  dsimp only [t125754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162073_ok,t162074_ok,t162075_ok]
  decide +kernel
def t125753 : CertTree := (.branch false t162069 [(2,t162070),(5,t162071),(7,t162072)])
theorem t125753_ok : checkTreeNode 11 72 11 [1,6,0,8,4,0,9,0,2,3] [10] [] t125753 = true := by
  dsimp only [t125753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162069_ok,t162070_ok,t162071_ok,t162072_ok]
  decide +kernel
def t125752 : CertTree := (.conflictDup 3 5 7 9)
theorem t125752_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,0,10,2,3] [] [] t125752 = true := by
  decide +kernel
def t125751 : CertTree := (.branch false t162066 [(2,t162067),(7,t162068)])
theorem t125751_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,10,0,2,3] [] [] t125751 = true := by
  dsimp only [t125751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162066_ok,t162067_ok,t162068_ok]
  decide +kernel
def t125750 : CertTree := (.branch false t162063 [(6,t162064),(7,t162065)])
theorem t125750_ok : checkTreeNode 11 72 11 [1,6,10,8,4,9,0,0,2,3] [] [] t125750 = true := by
  dsimp only [t125750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162063_ok,t162064_ok,t162065_ok]
  decide +kernel
def t125749 : CertTree := (.dual 2 [(1,p 0x4c739c18c6),(1,p 0x739c18c6)] [])
theorem t125749_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,0,0,2,3] [10] [] t125749 = true := by
  decide +kernel
def t125748 : CertTree := (.conflictDup 1 3 7 10)
theorem t125748_ok : checkTreeNode 11 72 11 [1,6,9,8,4,0,0,10,2,3] [] [] t125748 = true := by
  decide +kernel
def t125747 : CertTree := (.branch false t162060 [(5,t162061),(7,t162062)])
theorem t125747_ok : checkTreeNode 11 72 11 [1,6,9,8,4,0,10,0,2,3] [] [] t125747 = true := by
  dsimp only [t125747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162060_ok,t162061_ok,t162062_ok]
  decide +kernel
def t125746 : CertTree := (.branch false t162057 [(6,t162058),(7,t162059)])
theorem t125746_ok : checkTreeNode 11 72 11 [1,6,9,8,4,10,0,0,2,3] [] [] t125746 = true := by
  dsimp only [t125746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162057_ok,t162058_ok,t162059_ok]
  decide +kernel
def t125745 : CertTree := (.dual 10000 [(294,p 0x2aa9e398a),(1471,p 0x2a89e398a),(588,p 0x2a79e318a),(294,p 0x99e318c),(882,p 0x1e318c)] [])
theorem t125745_ok : checkTreeNode 11 72 11 [1,6,9,8,4,0,0,0,2,3] [10] [] t125745 = true := by
  decide +kernel
def t125744 : CertTree := (.conflictDup 0 3 7 10)
theorem t125744_ok : checkTreeNode 11 72 11 [1,6,8,0,4,0,9,10,2,3] [] [] t125744 = true := by
  decide +kernel
def t125743 : CertTree := (.conflictDup 1 3 4 6)
theorem t125743_ok : checkTreeNode 11 72 11 [1,6,8,0,4,10,9,0,2,3] [] [] t125743 = true := by
  decide +kernel
def t125742 : CertTree := (.conflictDup 1 3 3 5)
theorem t125742_ok : checkTreeNode 11 72 11 [1,6,8,10,4,0,9,0,2,3] [] [] t125742 = true := by
  decide +kernel
def t125741 : CertTree := (.dual 2 [(1,p 0x4a103463142908)] [])
theorem t125741_ok : checkTreeNode 11 72 11 [1,6,8,0,4,0,9,0,2,3] [10] [] t125741 = true := by
  decide +kernel
def t125740 : CertTree := (.conflictDup 0 3 7 10)
theorem t125740_ok : checkTreeNode 11 72 11 [1,6,8,0,4,9,0,10,2,3] [] [] t125740 = true := by
  decide +kernel
def t125739 : CertTree := (.branch false t162054 [(3,t162055),(7,t162056)])
theorem t125739_ok : checkTreeNode 11 72 11 [1,6,8,0,4,9,10,0,2,3] [] [] t125739 = true := by
  dsimp only [t125739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162054_ok,t162055_ok,t162056_ok]
  decide +kernel
def t125738 : CertTree := (.conflictDup 1 3 3 5)
theorem t125738_ok : checkTreeNode 11 72 11 [1,6,8,10,4,9,0,0,2,3] [] [] t125738 = true := by
  decide +kernel
def t125737 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t125737_ok : checkTreeNode 11 72 11 [1,6,8,0,4,9,0,0,2,3] [10] [] t125737 = true := by
  decide +kernel
def t125736 : CertTree := (.conflictDup 0 3 7 10)
theorem t125736_ok : checkTreeNode 11 72 11 [1,6,8,9,4,0,0,10,2,3] [] [] t125736 = true := by
  decide +kernel
def t125735 : CertTree := (.branch false t162051 [(5,t162052),(7,t162053)])
theorem t125735_ok : checkTreeNode 11 72 11 [1,6,8,9,4,0,10,0,2,3] [] [] t125735 = true := by
  dsimp only [t125735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162051_ok,t162052_ok,t162053_ok]
  decide +kernel
def t125734 : CertTree := (.conflictDup 1 3 4 6)
theorem t125734_ok : checkTreeNode 11 72 11 [1,6,8,9,4,10,0,0,2,3] [] [] t125734 = true := by
  decide +kernel
def t125733 : CertTree := (.dual 10001 [(667,p 0x5554483143188),(666,p 0x2a99e398a),(1334,p 0x2279a318a)] [])
theorem t125733_ok : checkTreeNode 11 72 11 [1,6,8,9,4,0,0,0,2,3] [10] [] t125733 = true := by
  decide +kernel
def t86773 : CertTree := (.advance 7 9 t125799)
theorem t86773_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,9,8,2,3] [] [] t86773 = true := by
  dsimp only [t86773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125799_ok]
  decide +kernel
def t86772 : CertTree := (.conflictDup 4 6 7 10)
theorem t86772_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,0,8,2,3] [] [] t86772 = true := by
  decide +kernel
def t86771 : CertTree := (.conflictDup 3 5 7 10)
theorem t86771_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,0,8,2,3] [] [] t86771 = true := by
  decide +kernel
def t86770 : CertTree := (.advance 7 9 t125798)
theorem t86770_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,0,8,2,3] [] [] t86770 = true := by
  dsimp only [t86770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125798_ok]
  decide +kernel
def t86769 : CertTree := (.dual 10001 [(1429,p 0x2678c628b24318818c2),(1428,p 0x1e68c628b1c318818c2),(2857,p 0x3c63182108)] [])
theorem t86769_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,0,8,2,3] [9] [] t86769 = true := by
  decide +kernel
def t86768 : CertTree := (.branch false t125794 [(2,t125795),(3,t125796),(5,t125797)])
theorem t86768_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,8,9,2,3] [] [] t86768 = true := by
  dsimp only [t86768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125794_ok,t125795_ok,t125796_ok,t125797_ok]
  decide +kernel
def t86767 : CertTree := (.branch false t125790 [(2,t125791),(3,t125792),(7,t125793)])
theorem t86767_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,8,0,2,3] [] [] t86767 = true := by
  dsimp only [t86767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125790_ok,t125791_ok,t125792_ok,t125793_ok]
  decide +kernel
def t86766 : CertTree := (.branch false t125786 [(2,t125787),(5,t125788),(7,t125789)])
theorem t86766_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,8,0,2,3] [] [] t86766 = true := by
  dsimp only [t86766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125786_ok,t125787_ok,t125788_ok,t125789_ok]
  decide +kernel
def t86765 : CertTree := (.branch false t125782 [(3,t125783),(5,t125784),(7,t125785)])
theorem t86765_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,8,0,2,3] [] [] t86765 = true := by
  dsimp only [t86765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125782_ok,t125783_ok,t125784_ok,t125785_ok]
  decide +kernel
def t86764 : CertTree := (.branch false t125777 [(2,t125778),(3,t125779),(5,t125780),(7,t125781)])
theorem t86764_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,8,0,2,3] [9] [] t86764 = true := by
  dsimp only [t86764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125777_ok,t125778_ok,t125779_ok,t125780_ok,t125781_ok]
  decide +kernel
def t86763 : CertTree := (.branch false t125773 [(2,t125774),(3,t125775),(6,t125776)])
theorem t86763_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,0,9,2,3] [] [] t86763 = true := by
  dsimp only [t86763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125773_ok,t125774_ok,t125775_ok,t125776_ok]
  decide +kernel
def t86762 : CertTree := (.branch false t125769 [(2,t125770),(3,t125771),(7,t125772)])
theorem t86762_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,9,0,2,3] [] [] t86762 = true := by
  dsimp only [t86762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125769_ok,t125770_ok,t125771_ok,t125772_ok]
  decide +kernel
def t86761 : CertTree := (.branch false t125765 [(2,t125766),(6,t125767),(7,t125768)])
theorem t86761_ok : checkTreeNode 11 72 10 [1,6,0,9,4,8,0,0,2,3] [] [] t86761 = true := by
  dsimp only [t86761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125765_ok,t125766_ok,t125767_ok,t125768_ok]
  decide +kernel
def t86760 : CertTree := (.branch false t125761 [(3,t125762),(6,t125763),(7,t125764)])
theorem t86760_ok : checkTreeNode 11 72 10 [1,6,9,0,4,8,0,0,2,3] [] [] t86760 = true := by
  dsimp only [t86760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125761_ok,t125762_ok,t125763_ok,t125764_ok]
  decide +kernel
def t86759 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t86759_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,0,0,2,3] [9] [] t86759 = true := by
  decide +kernel
def t86758 : CertTree := (.branch false t125757 [(2,t125758),(5,t125759),(6,t125760)])
theorem t86758_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,0,9,2,3] [] [] t86758 = true := by
  dsimp only [t86758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125757_ok,t125758_ok,t125759_ok,t125760_ok]
  decide +kernel
def t86757 : CertTree := (.branch false t125753 [(2,t125754),(5,t125755),(7,t125756)])
theorem t86757_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,9,0,2,3] [] [] t86757 = true := by
  dsimp only [t86757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125753_ok,t125754_ok,t125755_ok,t125756_ok]
  decide +kernel
def t86756 : CertTree := (.branch false t125749 [(2,t125750),(6,t125751),(7,t125752)])
theorem t86756_ok : checkTreeNode 11 72 10 [1,6,0,8,4,9,0,0,2,3] [] [] t86756 = true := by
  dsimp only [t86756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125749_ok,t125750_ok,t125751_ok,t125752_ok]
  decide +kernel
def t86755 : CertTree := (.branch false t125745 [(5,t125746),(6,t125747),(7,t125748)])
theorem t86755_ok : checkTreeNode 11 72 10 [1,6,9,8,4,0,0,0,2,3] [] [] t86755 = true := by
  dsimp only [t86755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125745_ok,t125746_ok,t125747_ok,t125748_ok]
  decide +kernel
def t86754 : CertTree := (.dual 9999 [(714,p 0x5553c731431882c518828c2),(2857,p 0x4cf34631418c6),(715,p 0x3c631818c6)] [])
theorem t86754_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,0,0,2,3] [9] [] t86754 = true := by
  decide +kernel
def t86753 : CertTree := (.conflictDup 1 3 7 10)
theorem t86753_ok : checkTreeNode 11 72 10 [1,6,8,0,4,0,0,9,2,3] [] [] t86753 = true := by
  decide +kernel
def t86752 : CertTree := (.branch false t125741 [(3,t125742),(5,t125743),(7,t125744)])
theorem t86752_ok : checkTreeNode 11 72 10 [1,6,8,0,4,0,9,0,2,3] [] [] t86752 = true := by
  dsimp only [t86752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125741_ok,t125742_ok,t125743_ok,t125744_ok]
  decide +kernel
def t86751 : CertTree := (.branch false t125737 [(3,t125738),(6,t125739),(7,t125740)])
theorem t86751_ok : checkTreeNode 11 72 10 [1,6,8,0,4,9,0,0,2,3] [] [] t86751 = true := by
  dsimp only [t86751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125737_ok,t125738_ok,t125739_ok,t125740_ok]
  decide +kernel
def t86750 : CertTree := (.branch false t125733 [(5,t125734),(6,t125735),(7,t125736)])
theorem t86750_ok : checkTreeNode 11 72 10 [1,6,8,9,4,0,0,0,2,3] [] [] t86750 = true := by
  dsimp only [t86750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125733_ok,t125734_ok,t125735_ok,t125736_ok]
  decide +kernel
def t86749 : CertTree := (.dual 10000 [(1667,p 0x153cf18c5162106),(1666,p 0x54f3463142908),(1667,p 0x3c63182108)] [])
theorem t86749_ok : checkTreeNode 11 72 10 [1,6,8,0,4,0,0,0,2,3] [9] [] t86749 = true := by
  decide +kernel
def t52123 : CertTree := (.branch false t86769 [(2,t86770),(3,t86771),(5,t86772),(6,t86773)])
theorem t52123_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,0,8,2,3] [] [] t52123 = true := by
  dsimp only [t52123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86769_ok,t86770_ok,t86771_ok,t86772_ok,t86773_ok]
  decide +kernel
def t52122 : CertTree := (.branch false t86764 [(2,t86765),(3,t86766),(5,t86767),(7,t86768)])
theorem t52122_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,8,0,2,3] [] [] t52122 = true := by
  dsimp only [t52122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86764_ok,t86765_ok,t86766_ok,t86767_ok,t86768_ok]
  decide +kernel
def t52121 : CertTree := (.branch false t86759 [(2,t86760),(3,t86761),(6,t86762),(7,t86763)])
theorem t52121_ok : checkTreeNode 11 72 9 [1,6,0,0,4,8,0,0,2,3] [] [] t52121 = true := by
  dsimp only [t52121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86759_ok,t86760_ok,t86761_ok,t86762_ok,t86763_ok]
  decide +kernel
def t52120 : CertTree := (.branch false t86754 [(2,t86755),(5,t86756),(6,t86757),(7,t86758)])
theorem t52120_ok : checkTreeNode 11 72 9 [1,6,0,8,4,0,0,0,2,3] [] [] t52120 = true := by
  dsimp only [t52120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86754_ok,t86755_ok,t86756_ok,t86757_ok,t86758_ok]
  decide +kernel
def t52119 : CertTree := (.branch false t86749 [(3,t86750),(5,t86751),(6,t86752),(7,t86753)])
theorem t52119_ok : checkTreeNode 11 72 9 [1,6,8,0,4,0,0,0,2,3] [] [] t52119 = true := by
  dsimp only [t52119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86749_ok,t86750_ok,t86751_ok,t86752_ok,t86753_ok]
  decide +kernel
def t52118 : CertTree := (.dual 5 [(1,p 0xa9e68c628b1c318818c2),(1,p 0x133cd18c51618c6),(1,p 0xf18c61218c6)] [])
theorem t52118_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,0,0,2,3] [8] [] t52118 = true := by
  decide +kernel
def t26741 : CertTree := (.branch false t52118 [(2,t52119),(3,t52120),(5,t52121),(6,t52122),(7,t52123)])
theorem t26741_ok : checkTreeNode 11 72 8 [1,6,0,0,4,0,0,0,2,3] [] [] t26741 = true := by
  dsimp only [t26741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52118_ok,t52119_ok,t52120_ok,t52121_ok,t52122_ok,t52123_ok]
  decide +kernel
def t11030 : CertTree := (.advance 0 2 t26741)
theorem t11030_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,0,0,2,3] [] [] t11030 = true := by
  dsimp only [t11030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26741_ok]
  decide +kernel
end Pure11L72
