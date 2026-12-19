import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224392 : CertTree := (.conflictDup 2 4 7 10)
theorem t224392_ok : checkTreeNode 11 72 15 [6,1,10,9,13,8,4,14,2,3] [] [] t224392 = true := by
  decide +kernel
def t224391 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224391_ok : checkTreeNode 11 72 15 [6,1,10,9,13,8,4,0,2,3] [14] [] t224391 = true := by
  decide +kernel
def t216737 : CertTree := (.conflictDup 2 4 6 9)
theorem t216737_ok : checkTreeNode 11 72 14 [6,1,10,9,0,8,4,13,2,3] [] [] t216737 = true := by
  decide +kernel
def t216736 : CertTree := (.branch false t224391 [(7,t224392)])
theorem t216736_ok : checkTreeNode 11 72 14 [6,1,10,9,13,8,4,0,2,3] [] [] t216736 = true := by
  dsimp only [t216736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224391_ok,t224392_ok]
  decide +kernel
def t216735 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216735_ok : checkTreeNode 11 72 14 [6,1,10,9,0,8,4,0,2,3] [13] [] t216735 = true := by
  decide +kernel
def t216734 : CertTree := (.conflictDup 4 6 6 9)
theorem t216734_ok : checkTreeNode 11 72 14 [6,1,9,0,11,8,4,13,2,3] [] [] t216734 = true := by
  decide +kernel
def t216733 : CertTree := (.conflictDup 1 4 4 7)
theorem t216733_ok : checkTreeNode 11 72 14 [6,1,9,13,11,8,4,0,2,3] [] [] t216733 = true := by
  decide +kernel
def t216732 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216732_ok : checkTreeNode 11 72 14 [6,1,9,0,11,8,4,0,2,3] [13] [] t216732 = true := by
  decide +kernel
def t216731 : CertTree := (.conflictDup 0 4 5 9)
theorem t216731_ok : checkTreeNode 11 72 14 [6,1,9,11,0,8,4,13,2,3] [] [] t216731 = true := by
  decide +kernel
def t216730 : CertTree := (.conflictDup 1 4 4 6)
theorem t216730_ok : checkTreeNode 11 72 14 [6,1,9,11,13,8,4,0,2,3] [] [] t216730 = true := by
  decide +kernel
def t216729 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216729_ok : checkTreeNode 11 72 14 [6,1,9,11,0,8,4,0,2,3] [13] [] t216729 = true := by
  decide +kernel
def t216728 : CertTree := (.conflictDup 5 7 7 9)
theorem t216728_ok : checkTreeNode 11 72 14 [6,1,9,12,8,11,4,13,2,3] [] [] t216728 = true := by
  decide +kernel
def t216727 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216727_ok : checkTreeNode 11 72 14 [6,1,9,12,8,11,4,0,2,3] [13] [] t216727 = true := by
  decide +kernel
def t216726 : CertTree := (.conflictDup 1 4 7 10)
theorem t216726_ok : checkTreeNode 11 72 14 [6,1,9,8,12,11,4,13,2,3] [] [] t216726 = true := by
  decide +kernel
def t216725 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216725_ok : checkTreeNode 11 72 14 [6,1,9,8,12,11,4,0,2,3] [13] [] t216725 = true := by
  decide +kernel
def t216724 : CertTree := (.conflictDup 2 4 7 10)
theorem t216724_ok : checkTreeNode 11 72 14 [6,1,8,10,11,12,4,13,2,3] [] [] t216724 = true := by
  decide +kernel
def t216723 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216723_ok : checkTreeNode 11 72 14 [6,1,8,10,11,12,4,0,2,3] [13] [] t216723 = true := by
  decide +kernel
def t200947 : CertTree := (.conflictDup 4 6 7 10)
theorem t200947_ok : checkTreeNode 11 72 13 [8,1,0,6,10,7,4,12,2,3] [] [] t200947 = true := by
  decide +kernel
def t200946 : CertTree := (.conflictDup 0 3 4 7)
theorem t200946_ok : checkTreeNode 11 72 13 [8,1,12,6,10,7,4,0,2,3] [] [] t200946 = true := by
  decide +kernel
def t200945 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200945_ok : checkTreeNode 11 72 13 [8,1,0,6,10,7,4,0,2,3] [12] [] t200945 = true := by
  decide +kernel
def t200944 : CertTree := (.conflictDup 1 4 7 10)
theorem t200944_ok : checkTreeNode 11 72 13 [7,1,10,6,0,9,4,12,2,3] [] [] t200944 = true := by
  decide +kernel
def t200943 : CertTree := (.conflictDup 0 3 3 5)
theorem t200943_ok : checkTreeNode 11 72 13 [7,1,10,6,12,9,4,0,2,3] [] [] t200943 = true := by
  decide +kernel
def t200942 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200942_ok : checkTreeNode 11 72 13 [7,1,10,6,0,9,4,0,2,3] [12] [] t200942 = true := by
  decide +kernel
def t200941 : CertTree := (.conflictDup 1 4 7 10)
theorem t200941_ok : checkTreeNode 11 72 13 [7,1,10,6,9,0,4,12,2,3] [] [] t200941 = true := by
  decide +kernel
def t200940 : CertTree := (.conflictDup 2 4 5 7)
theorem t200940_ok : checkTreeNode 11 72 13 [7,1,10,6,9,12,4,0,2,3] [] [] t200940 = true := by
  decide +kernel
def t200939 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200939_ok : checkTreeNode 11 72 13 [7,1,10,6,9,0,4,0,2,3] [12] [] t200939 = true := by
  decide +kernel
def t200938 : CertTree := (.branch false t216735 [(4,t216736),(7,t216737)])
theorem t200938_ok : checkTreeNode 11 72 13 [6,1,10,9,0,8,4,0,2,3] [] [] t200938 = true := by
  dsimp only [t200938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216735_ok,t216736_ok,t216737_ok]
  decide +kernel
def t200937 : CertTree := (.branch false t216732 [(3,t216733),(7,t216734)])
theorem t200937_ok : checkTreeNode 11 72 13 [6,1,9,0,11,8,4,0,2,3] [] [] t200937 = true := by
  dsimp only [t200937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216732_ok,t216733_ok,t216734_ok]
  decide +kernel
def t200936 : CertTree := (.branch false t216729 [(4,t216730),(7,t216731)])
theorem t200936_ok : checkTreeNode 11 72 13 [6,1,9,11,0,8,4,0,2,3] [] [] t200936 = true := by
  dsimp only [t200936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216729_ok,t216730_ok,t216731_ok]
  decide +kernel
def t200935 : CertTree := (.conflictDup 0 3 6 8)
theorem t200935_ok : checkTreeNode 11 72 13 [6,1,9,0,8,11,4,12,2,3] [] [] t200935 = true := by
  decide +kernel
def t200934 : CertTree := (.branch false t216727 [(7,t216728)])
theorem t200934_ok : checkTreeNode 11 72 13 [6,1,9,12,8,11,4,0,2,3] [] [] t200934 = true := by
  dsimp only [t200934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216727_ok,t216728_ok]
  decide +kernel
def t200933 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200933_ok : checkTreeNode 11 72 13 [6,1,9,0,8,11,4,0,2,3] [12] [] t200933 = true := by
  decide +kernel
def t200932 : CertTree := (.conflictDup 1 4 6 10)
theorem t200932_ok : checkTreeNode 11 72 13 [6,1,9,11,8,0,4,12,2,3] [] [] t200932 = true := by
  decide +kernel
def t200931 : CertTree := (.conflictDup 0 3 5 7)
theorem t200931_ok : checkTreeNode 11 72 13 [6,1,9,11,8,12,4,0,2,3] [] [] t200931 = true := by
  decide +kernel
def t200930 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200930_ok : checkTreeNode 11 72 13 [6,1,9,11,8,0,4,0,2,3] [12] [] t200930 = true := by
  decide +kernel
def t200929 : CertTree := (.conflictDup 0 3 7 10)
theorem t200929_ok : checkTreeNode 11 72 13 [6,1,10,8,0,9,4,12,2,3] [] [] t200929 = true := by
  decide +kernel
def t200928 : CertTree := (.conflictDup 0 4 4 7)
theorem t200928_ok : checkTreeNode 11 72 13 [6,1,10,8,12,9,4,0,2,3] [] [] t200928 = true := by
  decide +kernel
def t200927 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200927_ok : checkTreeNode 11 72 13 [6,1,10,8,0,9,4,0,2,3] [12] [] t200927 = true := by
  decide +kernel
def t200926 : CertTree := (.conflictDup 2 4 7 10)
theorem t200926_ok : checkTreeNode 11 72 13 [6,1,9,8,0,11,4,12,2,3] [] [] t200926 = true := by
  decide +kernel
def t200925 : CertTree := (.branch false t216725 [(7,t216726)])
theorem t200925_ok : checkTreeNode 11 72 13 [6,1,9,8,12,11,4,0,2,3] [] [] t200925 = true := by
  dsimp only [t200925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216725_ok,t216726_ok]
  decide +kernel
def t200924 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200924_ok : checkTreeNode 11 72 13 [6,1,9,8,0,11,4,0,2,3] [12] [] t200924 = true := by
  decide +kernel
def t200923 : CertTree := (.conflictDup 2 4 7 10)
theorem t200923_ok : checkTreeNode 11 72 13 [6,1,9,8,11,0,4,12,2,3] [] [] t200923 = true := by
  decide +kernel
def t200922 : CertTree := (.conflictDup 0 3 5 7)
theorem t200922_ok : checkTreeNode 11 72 13 [6,1,9,8,11,12,4,0,2,3] [] [] t200922 = true := by
  decide +kernel
def t200921 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200921_ok : checkTreeNode 11 72 13 [6,1,9,8,11,0,4,0,2,3] [12] [] t200921 = true := by
  decide +kernel
def t200920 : CertTree := (.conflictDup 5 7 7 9)
theorem t200920_ok : checkTreeNode 11 72 13 [6,1,8,0,11,10,4,12,2,3] [] [] t200920 = true := by
  decide +kernel
def t200919 : CertTree := (.conflictDup 1 4 4 6)
theorem t200919_ok : checkTreeNode 11 72 13 [6,1,8,12,11,10,4,0,2,3] [] [] t200919 = true := by
  decide +kernel
def t200918 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200918_ok : checkTreeNode 11 72 13 [6,1,8,0,11,10,4,0,2,3] [12] [] t200918 = true := by
  decide +kernel
def t200917 : CertTree := (.conflictDup 5 7 7 9)
theorem t200917_ok : checkTreeNode 11 72 13 [6,1,8,11,0,10,4,12,2,3] [] [] t200917 = true := by
  decide +kernel
def t200916 : CertTree := (.conflictDup 0 4 4 7)
theorem t200916_ok : checkTreeNode 11 72 13 [6,1,8,11,12,10,4,0,2,3] [] [] t200916 = true := by
  decide +kernel
def t200915 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200915_ok : checkTreeNode 11 72 13 [6,1,8,11,0,10,4,0,2,3] [12] [] t200915 = true := by
  decide +kernel
def t200914 : CertTree := (.conflictDup 3 5 6 10)
theorem t200914_ok : checkTreeNode 11 72 13 [6,1,8,11,10,0,4,12,2,3] [] [] t200914 = true := by
  decide +kernel
def t200913 : CertTree := (.conflictDup 0 4 4 7)
theorem t200913_ok : checkTreeNode 11 72 13 [6,1,8,11,10,12,4,0,2,3] [] [] t200913 = true := by
  decide +kernel
def t200912 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200912_ok : checkTreeNode 11 72 13 [6,1,8,11,10,0,4,0,2,3] [12] [] t200912 = true := by
  decide +kernel
def t200911 : CertTree := (.conflictDup 3 5 6 10)
theorem t200911_ok : checkTreeNode 11 72 13 [6,1,8,10,11,0,4,12,2,3] [] [] t200911 = true := by
  decide +kernel
def t200910 : CertTree := (.branch false t216723 [(7,t216724)])
theorem t200910_ok : checkTreeNode 11 72 13 [6,1,8,10,11,12,4,0,2,3] [] [] t200910 = true := by
  dsimp only [t200910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216723_ok,t216724_ok]
  decide +kernel
def t200909 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200909_ok : checkTreeNode 11 72 13 [6,1,8,10,11,0,4,0,2,3] [12] [] t200909 = true := by
  decide +kernel
def t174309 : CertTree := (.branch false t200945 [(2,t200946),(7,t200947)])
theorem t174309_ok : checkTreeNode 11 72 12 [8,1,0,6,10,7,4,0,2,3] [] [] t174309 = true := by
  dsimp only [t174309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200945_ok,t200946_ok,t200947_ok]
  decide +kernel
def t174308 : CertTree := (.conflictDup 3 5 7 9)
theorem t174308_ok : checkTreeNode 11 72 12 [8,1,0,6,7,10,4,11,2,3] [] [] t174308 = true := by
  decide +kernel
def t174307 : CertTree := (.conflictDup 2 4 4 6)
theorem t174307_ok : checkTreeNode 11 72 12 [8,1,11,6,7,10,4,0,2,3] [] [] t174307 = true := by
  decide +kernel
def t174306 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174306_ok : checkTreeNode 11 72 12 [8,1,0,6,7,10,4,0,2,3] [11] [] t174306 = true := by
  decide +kernel
def t174305 : CertTree := (.conflictDup 3 5 7 10)
theorem t174305_ok : checkTreeNode 11 72 12 [7,1,0,6,10,9,4,11,2,3] [] [] t174305 = true := by
  decide +kernel
def t174304 : CertTree := (.conflictDup 0 3 4 6)
theorem t174304_ok : checkTreeNode 11 72 12 [7,1,11,6,10,9,4,0,2,3] [] [] t174304 = true := by
  decide +kernel
def t174303 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174303_ok : checkTreeNode 11 72 12 [7,1,0,6,10,9,4,0,2,3] [11] [] t174303 = true := by
  decide +kernel
def t174302 : CertTree := (.branch false t200942 [(4,t200943),(7,t200944)])
theorem t174302_ok : checkTreeNode 11 72 12 [7,1,10,6,0,9,4,0,2,3] [] [] t174302 = true := by
  dsimp only [t174302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200942_ok,t200943_ok,t200944_ok]
  decide +kernel
def t174301 : CertTree := (.conflictDup 3 5 6 8)
theorem t174301_ok : checkTreeNode 11 72 12 [7,1,0,6,9,10,4,11,2,3] [] [] t174301 = true := by
  decide +kernel
def t174300 : CertTree := (.conflictDup 0 3 4 6)
theorem t174300_ok : checkTreeNode 11 72 12 [7,1,11,6,9,10,4,0,2,3] [] [] t174300 = true := by
  decide +kernel
def t174299 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174299_ok : checkTreeNode 11 72 12 [7,1,0,6,9,10,4,0,2,3] [11] [] t174299 = true := by
  decide +kernel
def t174298 : CertTree := (.branch false t200939 [(5,t200940),(7,t200941)])
theorem t174298_ok : checkTreeNode 11 72 12 [7,1,10,6,9,0,4,0,2,3] [] [] t174298 = true := by
  dsimp only [t174298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200939_ok,t200940_ok,t200941_ok]
  decide +kernel
def t174297 : CertTree := (.conflictDup 1 4 7 10)
theorem t174297_ok : checkTreeNode 11 72 12 [7,1,9,6,0,0,4,11,2,3] [] [] t174297 = true := by
  decide +kernel
def t174296 : CertTree := (.conflictDup 2 4 5 7)
theorem t174296_ok : checkTreeNode 11 72 12 [7,1,9,6,0,11,4,0,2,3] [] [] t174296 = true := by
  decide +kernel
def t174295 : CertTree := (.conflictDup 0 3 3 5)
theorem t174295_ok : checkTreeNode 11 72 12 [7,1,9,6,11,0,4,0,2,3] [] [] t174295 = true := by
  decide +kernel
def t174294 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t174294_ok : checkTreeNode 11 72 12 [7,1,9,6,0,0,4,0,2,3] [11] [] t174294 = true := by
  decide +kernel
def t174293 : CertTree := (.conflictDup 4 6 6 9)
theorem t174293_ok : checkTreeNode 11 72 12 [6,1,0,10,9,8,4,11,2,3] [] [] t174293 = true := by
  decide +kernel
def t174292 : CertTree := (.conflictDup 1 3 5 7)
theorem t174292_ok : checkTreeNode 11 72 12 [6,1,11,10,9,8,4,0,2,3] [] [] t174292 = true := by
  decide +kernel
def t174291 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174291_ok : checkTreeNode 11 72 12 [6,1,0,10,9,8,4,0,2,3] [11] [] t174291 = true := by
  decide +kernel
def t174290 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t174290_ok : checkTreeNode 11 72 12 [6,1,0,9,10,8,4,11,2,3] [] [] t174290 = true := by
  decide +kernel
def t174289 : CertTree := (.conflictDup 1 3 5 7)
theorem t174289_ok : checkTreeNode 11 72 12 [6,1,11,9,10,8,4,0,2,3] [] [] t174289 = true := by
  decide +kernel
def t174288 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174288_ok : checkTreeNode 11 72 12 [6,1,0,9,10,8,4,0,2,3] [11] [] t174288 = true := by
  decide +kernel
def t174287 : CertTree := (.advance 5 7 t200938)
theorem t174287_ok : checkTreeNode 11 72 12 [6,1,10,9,0,8,4,0,2,3] [] [] t174287 = true := by
  dsimp only [t174287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200938_ok]
  decide +kernel
def t174286 : CertTree := (.conflictDup 0 3 7 10)
theorem t174286_ok : checkTreeNode 11 72 12 [6,1,9,0,0,8,4,11,2,3] [] [] t174286 = true := by
  decide +kernel
def t174285 : CertTree := (.advance 5 7 t200937)
theorem t174285_ok : checkTreeNode 11 72 12 [6,1,9,0,11,8,4,0,2,3] [] [] t174285 = true := by
  dsimp only [t174285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200937_ok]
  decide +kernel
def t174284 : CertTree := (.advance 5 7 t200936)
theorem t174284_ok : checkTreeNode 11 72 12 [6,1,9,11,0,8,4,0,2,3] [] [] t174284 = true := by
  dsimp only [t174284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200936_ok]
  decide +kernel
def t174283 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t174283_ok : checkTreeNode 11 72 12 [6,1,9,0,0,8,4,0,2,3] [11] [] t174283 = true := by
  decide +kernel
def t174282 : CertTree := (.conflictDup 5 7 7 9)
theorem t174282_ok : checkTreeNode 11 72 12 [6,1,0,10,8,9,4,11,2,3] [] [] t174282 = true := by
  decide +kernel
def t174281 : CertTree := (.conflictDup 2 4 4 7)
theorem t174281_ok : checkTreeNode 11 72 12 [6,1,11,10,8,9,4,0,2,3] [] [] t174281 = true := by
  decide +kernel
def t174280 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174280_ok : checkTreeNode 11 72 12 [6,1,0,10,8,9,4,0,2,3] [11] [] t174280 = true := by
  decide +kernel
def t174279 : CertTree := (.conflictDup 3 5 6 9)
theorem t174279_ok : checkTreeNode 11 72 12 [6,1,0,9,8,10,4,11,2,3] [] [] t174279 = true := by
  decide +kernel
def t174278 : CertTree := (.conflictDup 0 3 4 6)
theorem t174278_ok : checkTreeNode 11 72 12 [6,1,11,9,8,10,4,0,2,3] [] [] t174278 = true := by
  decide +kernel
def t174277 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174277_ok : checkTreeNode 11 72 12 [6,1,0,9,8,10,4,0,2,3] [11] [] t174277 = true := by
  decide +kernel
def t174276 : CertTree := (.conflictDup 0 3 7 10)
theorem t174276_ok : checkTreeNode 11 72 12 [6,1,9,0,8,0,4,11,2,3] [] [] t174276 = true := by
  decide +kernel
def t174275 : CertTree := (.branch false t200933 [(3,t200934),(7,t200935)])
theorem t174275_ok : checkTreeNode 11 72 12 [6,1,9,0,8,11,4,0,2,3] [] [] t174275 = true := by
  dsimp only [t174275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200933_ok,t200934_ok,t200935_ok]
  decide +kernel
def t174274 : CertTree := (.branch false t200930 [(5,t200931),(7,t200932)])
theorem t174274_ok : checkTreeNode 11 72 12 [6,1,9,11,8,0,4,0,2,3] [] [] t174274 = true := by
  dsimp only [t174274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200930_ok,t200931_ok,t200932_ok]
  decide +kernel
def t174273 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174273_ok : checkTreeNode 11 72 12 [6,1,9,0,8,0,4,0,2,3] [11] [] t174273 = true := by
  decide +kernel
def t174272 : CertTree := (.conflictDup 5 7 7 9)
theorem t174272_ok : checkTreeNode 11 72 12 [6,1,0,8,10,9,4,11,2,3] [] [] t174272 = true := by
  decide +kernel
def t174271 : CertTree := (.conflictDup 2 4 4 6)
theorem t174271_ok : checkTreeNode 11 72 12 [6,1,11,8,10,9,4,0,2,3] [] [] t174271 = true := by
  decide +kernel
def t174270 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174270_ok : checkTreeNode 11 72 12 [6,1,0,8,10,9,4,0,2,3] [11] [] t174270 = true := by
  decide +kernel
def t174269 : CertTree := (.branch false t200927 [(4,t200928),(7,t200929)])
theorem t174269_ok : checkTreeNode 11 72 12 [6,1,10,8,0,9,4,0,2,3] [] [] t174269 = true := by
  dsimp only [t174269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200927_ok,t200928_ok,t200929_ok]
  decide +kernel
def t174268 : CertTree := (.conflictDup 3 5 6 9)
theorem t174268_ok : checkTreeNode 11 72 12 [6,1,0,8,9,10,4,11,2,3] [] [] t174268 = true := by
  decide +kernel
def t174267 : CertTree := (.conflictDup 2 4 4 6)
theorem t174267_ok : checkTreeNode 11 72 12 [6,1,11,8,9,10,4,0,2,3] [] [] t174267 = true := by
  decide +kernel
def t174266 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174266_ok : checkTreeNode 11 72 12 [6,1,0,8,9,10,4,0,2,3] [11] [] t174266 = true := by
  decide +kernel
def t174265 : CertTree := (.conflictDup 0 3 7 10)
theorem t174265_ok : checkTreeNode 11 72 12 [6,1,9,8,0,0,4,11,2,3] [] [] t174265 = true := by
  decide +kernel
def t174264 : CertTree := (.branch false t200924 [(4,t200925),(7,t200926)])
theorem t174264_ok : checkTreeNode 11 72 12 [6,1,9,8,0,11,4,0,2,3] [] [] t174264 = true := by
  dsimp only [t174264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200924_ok,t200925_ok,t200926_ok]
  decide +kernel
def t174263 : CertTree := (.branch false t200921 [(5,t200922),(7,t200923)])
theorem t174263_ok : checkTreeNode 11 72 12 [6,1,9,8,11,0,4,0,2,3] [] [] t174263 = true := by
  dsimp only [t174263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200921_ok,t200922_ok,t200923_ok]
  decide +kernel
def t174262 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t174262_ok : checkTreeNode 11 72 12 [6,1,9,8,0,0,4,0,2,3] [11] [] t174262 = true := by
  decide +kernel
def t174261 : CertTree := (.conflictDup 0 3 6 8)
theorem t174261_ok : checkTreeNode 11 72 12 [6,1,8,0,0,10,4,11,2,3] [] [] t174261 = true := by
  decide +kernel
def t174260 : CertTree := (.branch false t200918 [(3,t200919),(7,t200920)])
theorem t174260_ok : checkTreeNode 11 72 12 [6,1,8,0,11,10,4,0,2,3] [] [] t174260 = true := by
  dsimp only [t174260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200918_ok,t200919_ok,t200920_ok]
  decide +kernel
def t174259 : CertTree := (.branch false t200915 [(4,t200916),(7,t200917)])
theorem t174259_ok : checkTreeNode 11 72 12 [6,1,8,11,0,10,4,0,2,3] [] [] t174259 = true := by
  dsimp only [t174259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200915_ok,t200916_ok,t200917_ok]
  decide +kernel
def t174258 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t174258_ok : checkTreeNode 11 72 12 [6,1,8,0,0,10,4,0,2,3] [11] [] t174258 = true := by
  decide +kernel
def t174257 : CertTree := (.conflictDup 0 3 6 8)
theorem t174257_ok : checkTreeNode 11 72 12 [6,1,8,0,10,0,4,11,2,3] [] [] t174257 = true := by
  decide +kernel
def t174256 : CertTree := (.conflictDup 0 3 5 7)
theorem t174256_ok : checkTreeNode 11 72 12 [6,1,8,0,10,11,4,0,2,3] [] [] t174256 = true := by
  decide +kernel
def t174255 : CertTree := (.branch false t200912 [(5,t200913),(7,t200914)])
theorem t174255_ok : checkTreeNode 11 72 12 [6,1,8,11,10,0,4,0,2,3] [] [] t174255 = true := by
  dsimp only [t174255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200912_ok,t200913_ok,t200914_ok]
  decide +kernel
def t174254 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174254_ok : checkTreeNode 11 72 12 [6,1,8,0,10,0,4,0,2,3] [11] [] t174254 = true := by
  decide +kernel
def t174253 : CertTree := (.conflictDup 0 3 6 8)
theorem t174253_ok : checkTreeNode 11 72 12 [6,1,8,10,0,0,4,11,2,3] [] [] t174253 = true := by
  decide +kernel
def t174252 : CertTree := (.conflictDup 0 3 5 7)
theorem t174252_ok : checkTreeNode 11 72 12 [6,1,8,10,0,11,4,0,2,3] [] [] t174252 = true := by
  decide +kernel
def t174251 : CertTree := (.branch false t200909 [(5,t200910),(7,t200911)])
theorem t174251_ok : checkTreeNode 11 72 12 [6,1,8,10,11,0,4,0,2,3] [] [] t174251 = true := by
  dsimp only [t174251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200909_ok,t200910_ok,t200911_ok]
  decide +kernel
def t174250 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t174250_ok : checkTreeNode 11 72 12 [6,1,8,10,0,0,4,0,2,3] [11] [] t174250 = true := by
  decide +kernel
def t139539 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t139539_ok : checkTreeNode 11 72 11 [8,1,0,6,0,7,4,10,2,3] [] [] t139539 = true := by
  decide +kernel
def t139538 : CertTree := (.advance 5 7 t174309)
theorem t139538_ok : checkTreeNode 11 72 11 [8,1,0,6,10,7,4,0,2,3] [] [] t139538 = true := by
  dsimp only [t139538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174309_ok]
  decide +kernel
def t139537 : CertTree := (.conflictDup 1 3 5 7)
theorem t139537_ok : checkTreeNode 11 72 11 [8,1,10,6,0,7,4,0,2,3] [] [] t139537 = true := by
  decide +kernel
def t139536 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139536_ok : checkTreeNode 11 72 11 [8,1,0,6,0,7,4,0,2,3] [10] [] t139536 = true := by
  decide +kernel
def t139535 : CertTree := (.dual 2 [(1,p 0x1cc60e18c4)] [])
theorem t139535_ok : checkTreeNode 11 72 11 [8,1,0,6,7,0,4,10,2,3] [] [] t139535 = true := by
  decide +kernel
def t139534 : CertTree := (.branch false t174306 [(2,t174307),(7,t174308)])
theorem t139534_ok : checkTreeNode 11 72 11 [8,1,0,6,7,10,4,0,2,3] [] [] t139534 = true := by
  dsimp only [t139534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174306_ok,t174307_ok,t174308_ok]
  decide +kernel
def t139533 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t139533_ok : checkTreeNode 11 72 11 [8,1,10,6,7,0,4,0,2,3] [] [] t139533 = true := by
  decide +kernel
def t139532 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139532_ok : checkTreeNode 11 72 11 [8,1,0,6,7,0,4,0,2,3] [10] [] t139532 = true := by
  decide +kernel
def t139531 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t139531_ok : checkTreeNode 11 72 11 [7,1,0,6,0,9,4,10,2,3] [] [] t139531 = true := by
  decide +kernel
def t139530 : CertTree := (.branch false t174303 [(2,t174304),(7,t174305)])
theorem t139530_ok : checkTreeNode 11 72 11 [7,1,0,6,10,9,4,0,2,3] [] [] t139530 = true := by
  dsimp only [t139530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174303_ok,t174304_ok,t174305_ok]
  decide +kernel
def t139529 : CertTree := (.advance 1 3 t174302)
theorem t139529_ok : checkTreeNode 11 72 11 [7,1,10,6,0,9,4,0,2,3] [] [] t139529 = true := by
  dsimp only [t139529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174302_ok]
  decide +kernel
def t139528 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139528_ok : checkTreeNode 11 72 11 [7,1,0,6,0,9,4,0,2,3] [10] [] t139528 = true := by
  decide +kernel
def t139527 : CertTree := (.conflictDup 3 5 7 10)
theorem t139527_ok : checkTreeNode 11 72 11 [7,1,0,6,9,0,4,10,2,3] [] [] t139527 = true := by
  decide +kernel
def t139526 : CertTree := (.branch false t174299 [(2,t174300),(7,t174301)])
theorem t139526_ok : checkTreeNode 11 72 11 [7,1,0,6,9,10,4,0,2,3] [] [] t139526 = true := by
  dsimp only [t139526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174299_ok,t174300_ok,t174301_ok]
  decide +kernel
def t139525 : CertTree := (.advance 1 3 t174298)
theorem t139525_ok : checkTreeNode 11 72 11 [7,1,10,6,9,0,4,0,2,3] [] [] t139525 = true := by
  dsimp only [t139525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174298_ok]
  decide +kernel
def t139524 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139524_ok : checkTreeNode 11 72 11 [7,1,0,6,9,0,4,0,2,3] [10] [] t139524 = true := by
  decide +kernel
def t139523 : CertTree := (.branch false t174294 [(4,t174295),(5,t174296),(7,t174297)])
theorem t139523_ok : checkTreeNode 11 72 11 [7,1,9,6,0,0,4,0,2,3] [] [] t139523 = true := by
  dsimp only [t139523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174294_ok,t174295_ok,t174296_ok,t174297_ok]
  decide +kernel
def t139522 : CertTree := (.dual 30 [(1,p 0xf18830a410b),(2,p 0xd1483084109),(2,p 0xa4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t139522_ok : checkTreeNode 11 72 11 [0,1,6,0,8,9,4,10,2,3] [] [] t139522 = true := by
  decide +kernel
def t139521 : CertTree := (.conflictDup 1 4 4 6)
theorem t139521_ok : checkTreeNode 11 72 11 [0,1,6,10,8,9,4,0,2,3] [] [] t139521 = true := by
  decide +kernel
def t139520 : CertTree := (.conflictDup 0 3 4 6)
theorem t139520_ok : checkTreeNode 11 72 11 [10,1,6,0,8,9,4,0,2,3] [] [] t139520 = true := by
  decide +kernel
def t139519 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t139519_ok : checkTreeNode 11 72 11 [0,1,6,0,8,9,4,0,2,3] [10] [] t139519 = true := by
  decide +kernel
def t139518 : CertTree := (.conflictDup 5 7 7 9)
theorem t139518_ok : checkTreeNode 11 72 11 [6,1,0,0,9,8,4,10,2,3] [] [] t139518 = true := by
  decide +kernel
def t139517 : CertTree := (.branch false t174291 [(2,t174292),(7,t174293)])
theorem t139517_ok : checkTreeNode 11 72 11 [6,1,0,10,9,8,4,0,2,3] [] [] t139517 = true := by
  dsimp only [t139517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174291_ok,t174292_ok,t174293_ok]
  decide +kernel
def t139516 : CertTree := (.conflictDup 0 3 4 6)
theorem t139516_ok : checkTreeNode 11 72 11 [6,1,10,0,9,8,4,0,2,3] [] [] t139516 = true := by
  decide +kernel
def t139515 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139515_ok : checkTreeNode 11 72 11 [6,1,0,0,9,8,4,0,2,3] [10] [] t139515 = true := by
  decide +kernel
def t139514 : CertTree := (.conflictDup 5 7 7 9)
theorem t139514_ok : checkTreeNode 11 72 11 [6,1,0,9,0,8,4,10,2,3] [] [] t139514 = true := by
  decide +kernel
def t139513 : CertTree := (.branch false t174288 [(2,t174289),(7,t174290)])
theorem t139513_ok : checkTreeNode 11 72 11 [6,1,0,9,10,8,4,0,2,3] [] [] t139513 = true := by
  dsimp only [t139513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174288_ok,t174289_ok,t174290_ok]
  decide +kernel
def t139512 : CertTree := (.advance 1 3 t174287)
theorem t139512_ok : checkTreeNode 11 72 11 [6,1,10,9,0,8,4,0,2,3] [] [] t139512 = true := by
  dsimp only [t139512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174287_ok]
  decide +kernel
def t139511 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139511_ok : checkTreeNode 11 72 11 [6,1,0,9,0,8,4,0,2,3] [10] [] t139511 = true := by
  decide +kernel
def t139510 : CertTree := (.branch false t174283 [(3,t174284),(4,t174285),(7,t174286)])
theorem t139510_ok : checkTreeNode 11 72 11 [6,1,9,0,0,8,4,0,2,3] [] [] t139510 = true := by
  dsimp only [t139510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174283_ok,t174284_ok,t174285_ok,t174286_ok]
  decide +kernel
def t139509 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t139509_ok : checkTreeNode 11 72 11 [6,1,0,0,8,9,4,10,2,3] [] [] t139509 = true := by
  decide +kernel
def t139508 : CertTree := (.branch false t174280 [(2,t174281),(7,t174282)])
theorem t139508_ok : checkTreeNode 11 72 11 [6,1,0,10,8,9,4,0,2,3] [] [] t139508 = true := by
  dsimp only [t139508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174280_ok,t174281_ok,t174282_ok]
  decide +kernel
def t139507 : CertTree := (.conflictDup 0 3 4 6)
theorem t139507_ok : checkTreeNode 11 72 11 [6,1,10,0,8,9,4,0,2,3] [] [] t139507 = true := by
  decide +kernel
def t139506 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139506_ok : checkTreeNode 11 72 11 [6,1,0,0,8,9,4,0,2,3] [10] [] t139506 = true := by
  decide +kernel
def t139505 : CertTree := (.dual 2 [(1,p 0x1cc60e18c4)] [])
theorem t139505_ok : checkTreeNode 11 72 11 [6,1,0,9,8,0,4,10,2,3] [] [] t139505 = true := by
  decide +kernel
def t139504 : CertTree := (.branch false t174277 [(2,t174278),(7,t174279)])
theorem t139504_ok : checkTreeNode 11 72 11 [6,1,0,9,8,10,4,0,2,3] [] [] t139504 = true := by
  dsimp only [t139504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174277_ok,t174278_ok,t174279_ok]
  decide +kernel
def t139503 : CertTree := (.conflictDup 0 3 3 5)
theorem t139503_ok : checkTreeNode 11 72 11 [6,1,10,9,8,0,4,0,2,3] [] [] t139503 = true := by
  decide +kernel
def t139502 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139502_ok : checkTreeNode 11 72 11 [6,1,0,9,8,0,4,0,2,3] [10] [] t139502 = true := by
  decide +kernel
def t139501 : CertTree := (.branch false t174273 [(3,t174274),(5,t174275),(7,t174276)])
theorem t139501_ok : checkTreeNode 11 72 11 [6,1,9,0,8,0,4,0,2,3] [] [] t139501 = true := by
  dsimp only [t139501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174273_ok,t174274_ok,t174275_ok,t174276_ok]
  decide +kernel
def t139500 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t139500_ok : checkTreeNode 11 72 11 [6,1,0,8,0,9,4,10,2,3] [] [] t139500 = true := by
  decide +kernel
def t139499 : CertTree := (.branch false t174270 [(2,t174271),(7,t174272)])
theorem t139499_ok : checkTreeNode 11 72 11 [6,1,0,8,10,9,4,0,2,3] [] [] t139499 = true := by
  dsimp only [t139499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174270_ok,t174271_ok,t174272_ok]
  decide +kernel
def t139498 : CertTree := (.advance 1 3 t174269)
theorem t139498_ok : checkTreeNode 11 72 11 [6,1,10,8,0,9,4,0,2,3] [] [] t139498 = true := by
  dsimp only [t139498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174269_ok]
  decide +kernel
def t139497 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139497_ok : checkTreeNode 11 72 11 [6,1,0,8,0,9,4,0,2,3] [10] [] t139497 = true := by
  decide +kernel
def t139496 : CertTree := (.dual 2 [(1,p 0x1cc60e18c4)] [])
theorem t139496_ok : checkTreeNode 11 72 11 [6,1,0,8,9,0,4,10,2,3] [] [] t139496 = true := by
  decide +kernel
def t139495 : CertTree := (.branch false t174266 [(2,t174267),(7,t174268)])
theorem t139495_ok : checkTreeNode 11 72 11 [6,1,0,8,9,10,4,0,2,3] [] [] t139495 = true := by
  dsimp only [t139495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174266_ok,t174267_ok,t174268_ok]
  decide +kernel
def t139494 : CertTree := (.conflictDup 0 3 3 5)
theorem t139494_ok : checkTreeNode 11 72 11 [6,1,10,8,9,0,4,0,2,3] [] [] t139494 = true := by
  decide +kernel
def t139493 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139493_ok : checkTreeNode 11 72 11 [6,1,0,8,9,0,4,0,2,3] [10] [] t139493 = true := by
  decide +kernel
def t139492 : CertTree := (.branch false t174262 [(4,t174263),(5,t174264),(7,t174265)])
theorem t139492_ok : checkTreeNode 11 72 11 [6,1,9,8,0,0,4,0,2,3] [] [] t139492 = true := by
  dsimp only [t139492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174262_ok,t174263_ok,t174264_ok,t174265_ok]
  decide +kernel
def t139491 : CertTree := (.conflictDup 0 3 7 10)
theorem t139491_ok : checkTreeNode 11 72 11 [6,1,8,0,0,0,4,10,2,3] [] [] t139491 = true := by
  decide +kernel
def t139490 : CertTree := (.branch false t174258 [(3,t174259),(4,t174260),(7,t174261)])
theorem t139490_ok : checkTreeNode 11 72 11 [6,1,8,0,0,10,4,0,2,3] [] [] t139490 = true := by
  dsimp only [t139490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174258_ok,t174259_ok,t174260_ok,t174261_ok]
  decide +kernel
def t139489 : CertTree := (.branch false t174254 [(3,t174255),(5,t174256),(7,t174257)])
theorem t139489_ok : checkTreeNode 11 72 11 [6,1,8,0,10,0,4,0,2,3] [] [] t139489 = true := by
  dsimp only [t139489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174254_ok,t174255_ok,t174256_ok,t174257_ok]
  decide +kernel
def t139488 : CertTree := (.branch false t174250 [(4,t174251),(5,t174252),(7,t174253)])
theorem t139488_ok : checkTreeNode 11 72 11 [6,1,8,10,0,0,4,0,2,3] [] [] t139488 = true := by
  dsimp only [t139488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174250_ok,t174251_ok,t174252_ok,t174253_ok]
  decide +kernel
def t139487 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t139487_ok : checkTreeNode 11 72 11 [6,1,8,0,0,0,4,0,2,3] [10] [] t139487 = true := by
  decide +kernel
def t100423 : CertTree := (.branch false t139536 [(2,t139537),(4,t139538),(7,t139539)])
theorem t100423_ok : checkTreeNode 11 72 10 [8,1,0,6,0,7,4,0,2,3] [] [] t100423 = true := by
  dsimp only [t100423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139536_ok,t139537_ok,t139538_ok,t139539_ok]
  decide +kernel
def t100422 : CertTree := (.branch false t139532 [(2,t139533),(5,t139534),(7,t139535)])
theorem t100422_ok : checkTreeNode 11 72 10 [8,1,0,6,7,0,4,0,2,3] [] [] t100422 = true := by
  dsimp only [t100422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139532_ok,t139533_ok,t139534_ok,t139535_ok]
  decide +kernel
def t100421 : CertTree := (.dual 4 [(1,p 0x3cd14a41220c4),(1,p 0x1a294a)] [])
theorem t100421_ok : checkTreeNode 11 72 10 [7,1,0,6,0,0,4,9,2,3] [] [] t100421 = true := by
  decide +kernel
def t100420 : CertTree := (.branch false t139528 [(2,t139529),(4,t139530),(7,t139531)])
theorem t100420_ok : checkTreeNode 11 72 10 [7,1,0,6,0,9,4,0,2,3] [] [] t100420 = true := by
  dsimp only [t100420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139528_ok,t139529_ok,t139530_ok,t139531_ok]
  decide +kernel
def t100419 : CertTree := (.branch false t139524 [(2,t139525),(5,t139526),(7,t139527)])
theorem t100419_ok : checkTreeNode 11 72 10 [7,1,0,6,9,0,4,0,2,3] [] [] t100419 = true := by
  dsimp only [t100419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139524_ok,t139525_ok,t139526_ok,t139527_ok]
  decide +kernel
def t100418 : CertTree := (.advance 1 3 t139523)
theorem t100418_ok : checkTreeNode 11 72 10 [7,1,9,6,0,0,4,0,2,3] [] [] t100418 = true := by
  dsimp only [t100418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139523_ok]
  decide +kernel
def t100417 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100417_ok : checkTreeNode 11 72 10 [7,1,0,6,0,0,4,0,2,3] [9] [] t100417 = true := by
  decide +kernel
def t100416 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t100416_ok : checkTreeNode 11 72 10 [0,1,6,0,8,0,4,9,2,3] [] [] t100416 = true := by
  decide +kernel
def t100415 : CertTree := (.branch false t139519 [(0,t139520),(3,t139521),(7,t139522)])
theorem t100415_ok : checkTreeNode 11 72 10 [0,1,6,0,8,9,4,0,2,3] [] [] t100415 = true := by
  dsimp only [t100415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139519_ok,t139520_ok,t139521_ok,t139522_ok]
  decide +kernel
def t100414 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e6209),(666,p 0xa9483911cc50e6209),(4667,p 0x3)] [])
theorem t100414_ok : checkTreeNode 11 72 10 [0,1,6,9,8,0,4,0,2,3] [] [] t100414 = true := by
  decide +kernel
def t100413 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a2c520c2904),(3333,p 0x318c)] [])
theorem t100413_ok : checkTreeNode 11 72 10 [9,1,6,0,8,0,4,0,2,3] [] [] t100413 = true := by
  decide +kernel
def t100412 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t100412_ok : checkTreeNode 11 72 10 [0,1,6,0,8,0,4,0,2,3] [9] [] t100412 = true := by
  decide +kernel
def t100411 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x3491c318818c2),(2,p 0x162108)] [])
theorem t100411_ok : checkTreeNode 11 72 10 [6,1,0,0,0,8,4,9,2,3] [] [] t100411 = true := by
  decide +kernel
def t100410 : CertTree := (.branch false t139515 [(2,t139516),(3,t139517),(7,t139518)])
theorem t100410_ok : checkTreeNode 11 72 10 [6,1,0,0,9,8,4,0,2,3] [] [] t100410 = true := by
  dsimp only [t100410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139515_ok,t139516_ok,t139517_ok,t139518_ok]
  decide +kernel
def t100409 : CertTree := (.branch false t139511 [(2,t139512),(4,t139513),(7,t139514)])
theorem t100409_ok : checkTreeNode 11 72 10 [6,1,0,9,0,8,4,0,2,3] [] [] t100409 = true := by
  dsimp only [t100409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139511_ok,t139512_ok,t139513_ok,t139514_ok]
  decide +kernel
def t100408 : CertTree := (.advance 1 3 t139510)
theorem t100408_ok : checkTreeNode 11 72 10 [6,1,9,0,0,8,4,0,2,3] [] [] t100408 = true := by
  dsimp only [t100408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139510_ok]
  decide +kernel
def t100407 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t100407_ok : checkTreeNode 11 72 10 [6,1,0,0,0,8,4,0,2,3] [9] [] t100407 = true := by
  decide +kernel
def t100406 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t100406_ok : checkTreeNode 11 72 10 [6,1,0,0,8,0,4,9,2,3] [] [] t100406 = true := by
  decide +kernel
def t100405 : CertTree := (.branch false t139506 [(2,t139507),(3,t139508),(7,t139509)])
theorem t100405_ok : checkTreeNode 11 72 10 [6,1,0,0,8,9,4,0,2,3] [] [] t100405 = true := by
  dsimp only [t100405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139506_ok,t139507_ok,t139508_ok,t139509_ok]
  decide +kernel
def t100404 : CertTree := (.branch false t139502 [(2,t139503),(5,t139504),(7,t139505)])
theorem t100404_ok : checkTreeNode 11 72 10 [6,1,0,9,8,0,4,0,2,3] [] [] t100404 = true := by
  dsimp only [t100404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139502_ok,t139503_ok,t139504_ok,t139505_ok]
  decide +kernel
def t100403 : CertTree := (.advance 1 3 t139501)
theorem t100403_ok : checkTreeNode 11 72 10 [6,1,9,0,8,0,4,0,2,3] [] [] t100403 = true := by
  dsimp only [t100403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139501_ok]
  decide +kernel
def t100402 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100402_ok : checkTreeNode 11 72 10 [6,1,0,0,8,0,4,0,2,3] [9] [] t100402 = true := by
  decide +kernel
def t100401 : CertTree := (.dual 5 [(1,p 0x89a294824418818c2),(1,p 0x1a294a)] [])
theorem t100401_ok : checkTreeNode 11 72 10 [6,1,0,8,0,0,4,9,2,3] [] [] t100401 = true := by
  decide +kernel
def t100400 : CertTree := (.branch false t139497 [(2,t139498),(4,t139499),(7,t139500)])
theorem t100400_ok : checkTreeNode 11 72 10 [6,1,0,8,0,9,4,0,2,3] [] [] t100400 = true := by
  dsimp only [t100400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139497_ok,t139498_ok,t139499_ok,t139500_ok]
  decide +kernel
def t100399 : CertTree := (.branch false t139493 [(2,t139494),(5,t139495),(7,t139496)])
theorem t100399_ok : checkTreeNode 11 72 10 [6,1,0,8,9,0,4,0,2,3] [] [] t100399 = true := by
  dsimp only [t100399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139493_ok,t139494_ok,t139495_ok,t139496_ok]
  decide +kernel
def t100398 : CertTree := (.advance 1 3 t139492)
theorem t100398_ok : checkTreeNode 11 72 10 [6,1,9,8,0,0,4,0,2,3] [] [] t100398 = true := by
  dsimp only [t100398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139492_ok]
  decide +kernel
def t100397 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100397_ok : checkTreeNode 11 72 10 [6,1,0,8,0,0,4,0,2,3] [9] [] t100397 = true := by
  decide +kernel
def t100396 : CertTree := (.branch false t139487 [(3,t139488),(4,t139489),(5,t139490),(7,t139491)])
theorem t100396_ok : checkTreeNode 11 72 10 [6,1,8,0,0,0,4,0,2,3] [] [] t100396 = true := by
  dsimp only [t100396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139487_ok,t139488_ok,t139489_ok,t139490_ok,t139491_ok]
  decide +kernel
def t62032 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62032_ok : checkTreeNode 11 72 9 [0,1,0,6,0,7,4,8,2,3] [] [] t62032 = true := by
  decide +kernel
def t62031 : CertTree := (.dual 8 [(1,p 0xa94838941858a3109)] [])
theorem t62031_ok : checkTreeNode 11 72 9 [0,1,0,6,8,7,4,0,2,3] [] [] t62031 = true := by
  decide +kernel
def t62030 : CertTree := (.dual 10003 [(455,p 0x2a520e25061e314814a30a5109),(909,p 0x2a520e21061e294814a30a5109),(1363,p 0xa5285),(909,p 0x5)] [])
theorem t62030_ok : checkTreeNode 11 72 9 [0,1,8,6,0,7,4,0,2,3] [] [] t62030 = true := by
  decide +kernel
def t62029 : CertTree := (.advance 0 2 t100423)
theorem t62029_ok : checkTreeNode 11 72 9 [8,1,0,6,0,7,4,0,2,3] [] [] t62029 = true := by
  dsimp only [t62029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100423_ok]
  decide +kernel
def t62028 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62028_ok : checkTreeNode 11 72 9 [0,1,0,6,0,7,4,0,2,3] [8] [] t62028 = true := by
  decide +kernel
def t62027 : CertTree := (.conflictDup 3 5 7 10)
theorem t62027_ok : checkTreeNode 11 72 9 [0,1,0,6,7,0,4,8,2,3] [] [] t62027 = true := by
  decide +kernel
def t62026 : CertTree := (.dual 8 [(1,p 0xa94838941858a3109)] [])
theorem t62026_ok : checkTreeNode 11 72 9 [0,1,0,6,7,8,4,0,2,3] [] [] t62026 = true := by
  decide +kernel
def t62025 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62025_ok : checkTreeNode 11 72 9 [0,1,8,6,7,0,4,0,2,3] [] [] t62025 = true := by
  decide +kernel
def t62024 : CertTree := (.advance 0 2 t100422)
theorem t62024_ok : checkTreeNode 11 72 9 [8,1,0,6,7,0,4,0,2,3] [] [] t62024 = true := by
  dsimp only [t62024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100422_ok]
  decide +kernel
def t62023 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62023_ok : checkTreeNode 11 72 9 [0,1,0,6,7,0,4,0,2,3] [8] [] t62023 = true := by
  decide +kernel
def t62022 : CertTree := (.branch false t100417 [(2,t100418),(4,t100419),(5,t100420),(7,t100421)])
theorem t62022_ok : checkTreeNode 11 72 9 [7,1,0,6,0,0,4,0,2,3] [] [] t62022 = true := by
  dsimp only [t62022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100417_ok,t100418_ok,t100419_ok,t100420_ok,t100421_ok]
  decide +kernel
def t62021 : CertTree := (.dual 30 [(1,p 0x1544f18830a410b),(2,p 0x113cd1483084109),(2,p 0x1e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t62021_ok : checkTreeNode 11 72 9 [0,1,6,0,0,0,4,8,2,3] [] [] t62021 = true := by
  decide +kernel
def t62020 : CertTree := (.dual 10001 [(513,p 0x54a41c520c3cd14830a4109),(769,p 0x54a41c420c3cb1083084107),(2821,p 0x5884205)] [])
theorem t62020_ok : checkTreeNode 11 72 9 [0,1,6,0,0,8,4,0,2,3] [] [] t62020 = true := by
  decide +kernel
def t62019 : CertTree := (.branch false t100412 [(0,t100413),(3,t100414),(5,t100415),(7,t100416)])
theorem t62019_ok : checkTreeNode 11 72 9 [0,1,6,0,8,0,4,0,2,3] [] [] t62019 = true := by
  dsimp only [t62019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100412_ok,t100413_ok,t100414_ok,t100415_ok,t100416_ok]
  decide +kernel
def t62018 : CertTree := (.dual 10003 [(455,p 0x54a41c99e314814a30a5109),(909,p 0x54a41c89e294814a30a5109),(1363,p 0x68a5285),(909,p 0xc6305)] [])
theorem t62018_ok : checkTreeNode 11 72 9 [0,1,6,8,0,0,4,0,2,3] [] [] t62018 = true := by
  decide +kernel
def t62017 : CertTree := (.dual 10002 [(1667,p 0x2a520e3cd2c420c2104),(3333,p 0x6962108),(1667,p 0x1a294a)] [])
theorem t62017_ok : checkTreeNode 11 72 9 [8,1,6,0,0,0,4,0,2,3] [] [] t62017 = true := by
  decide +kernel
def t62016 : CertTree := (.dual 30 [(1,p 0xa94839544f18830a410b),(2,p 0xa9483913cd1483084109),(2,p 0x29081e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t62016_ok : checkTreeNode 11 72 9 [0,1,6,0,0,0,4,0,2,3] [8] [] t62016 = true := by
  decide +kernel
def t62015 : CertTree := (.dual 1 [(1,p 0x1a59218c6)] [])
theorem t62015_ok : checkTreeNode 11 72 9 [6,1,0,0,0,0,4,8,2,3] [] [] t62015 = true := by
  decide +kernel
def t62014 : CertTree := (.branch false t100407 [(2,t100408),(3,t100409),(4,t100410),(7,t100411)])
theorem t62014_ok : checkTreeNode 11 72 9 [6,1,0,0,0,8,4,0,2,3] [] [] t62014 = true := by
  dsimp only [t62014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100407_ok,t100408_ok,t100409_ok,t100410_ok,t100411_ok]
  decide +kernel
def t62013 : CertTree := (.branch false t100402 [(2,t100403),(3,t100404),(5,t100405),(7,t100406)])
theorem t62013_ok : checkTreeNode 11 72 9 [6,1,0,0,8,0,4,0,2,3] [] [] t62013 = true := by
  dsimp only [t62013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100402_ok,t100403_ok,t100404_ok,t100405_ok,t100406_ok]
  decide +kernel
def t62012 : CertTree := (.branch false t100397 [(2,t100398),(4,t100399),(5,t100400),(7,t100401)])
theorem t62012_ok : checkTreeNode 11 72 9 [6,1,0,8,0,0,4,0,2,3] [] [] t62012 = true := by
  dsimp only [t62012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100397_ok,t100398_ok,t100399_ok,t100400_ok,t100401_ok]
  decide +kernel
def t62011 : CertTree := (.advance 1 3 t100396)
theorem t62011_ok : checkTreeNode 11 72 9 [6,1,8,0,0,0,4,0,2,3] [] [] t62011 = true := by
  dsimp only [t62011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100396_ok]
  decide +kernel
def t62010 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t62010_ok : checkTreeNode 11 72 9 [6,1,0,0,0,0,4,0,2,3] [8] [] t62010 = true := by
  decide +kernel
def t31735 : CertTree := (.dual 10000 [(455,p 0x133462904883109),(227,p 0x113462904883109),(454,p 0x113462904883107),(1591,p 0xd3452903863105),(228,p 0x3462943863105),(227,p 0x68a5285)] [])
theorem t31735_ok : checkTreeNode 11 72 8 [0,1,0,6,0,0,4,7,2,3] [] [] t31735 = true := by
  decide +kernel
def t31734 : CertTree := (.branch false t62028 [(0,t62029),(2,t62030),(4,t62031),(7,t62032)])
theorem t31734_ok : checkTreeNode 11 72 8 [0,1,0,6,0,7,4,0,2,3] [] [] t31734 = true := by
  dsimp only [t31734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62028_ok,t62029_ok,t62030_ok,t62031_ok,t62032_ok]
  decide +kernel
def t31733 : CertTree := (.branch false t62023 [(0,t62024),(2,t62025),(5,t62026),(7,t62027)])
theorem t31733_ok : checkTreeNode 11 72 8 [0,1,0,6,7,0,4,0,2,3] [] [] t31733 = true := by
  dsimp only [t31733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62023_ok,t62024_ok,t62025_ok,t62026_ok,t62027_ok]
  decide +kernel
def t31732 : CertTree := (.dual 10001 [(882,p 0x54a41c99e314814a30a5109),(589,p 0x1525071e68a5209),(2058,p 0x68a5285)] [])
theorem t31732_ok : checkTreeNode 11 72 8 [0,1,7,6,0,0,4,0,2,3] [] [] t31732 = true := by
  decide +kernel
def t31731 : CertTree := (.advance 0 2 t62022)
theorem t31731_ok : checkTreeNode 11 72 8 [7,1,0,6,0,0,4,0,2,3] [] [] t31731 = true := by
  dsimp only [t31731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62022_ok]
  decide +kernel
def t31730 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t31730_ok : checkTreeNode 11 72 8 [0,1,0,6,0,0,4,0,2,3] [7] [] t31730 = true := by
  decide +kernel
def t31729 : CertTree := (.branch false t62016 [(0,t62017),(3,t62018),(4,t62019),(5,t62020),(7,t62021)])
theorem t31729_ok : checkTreeNode 11 72 8 [0,1,6,0,0,0,4,0,2,3] [] [] t31729 = true := by
  dsimp only [t31729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62016_ok,t62017_ok,t62018_ok,t62019_ok,t62020_ok,t62021_ok]
  decide +kernel
def t31728 : CertTree := (.branch false t62010 [(2,t62011),(3,t62012),(4,t62013),(5,t62014),(7,t62015)])
theorem t31728_ok : checkTreeNode 11 72 8 [6,1,0,0,0,0,4,0,2,3] [] [] t31728 = true := by
  dsimp only [t31728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62010_ok,t62011_ok,t62012_ok,t62013_ok,t62014_ok,t62015_ok]
  decide +kernel
def t13312 : CertTree := (.branch false t31730 [(0,t31731),(2,t31732),(4,t31733),(5,t31734),(7,t31735)])
theorem t13312_ok : checkTreeNode 11 72 7 [0,1,0,6,0,0,4,0,2,3] [] [] t13312 = true := by
  dsimp only [t13312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31730_ok,t31731_ok,t31732_ok,t31733_ok,t31734_ok,t31735_ok]
  decide +kernel
def t13311 : CertTree := (.advance 1 3 t31729)
theorem t13311_ok : checkTreeNode 11 72 7 [0,1,6,0,0,0,4,0,2,3] [] [] t13311 = true := by
  dsimp only [t13311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31729_ok]
  decide +kernel
def t13310 : CertTree := (.advance 0 2 t31728)
theorem t13310_ok : checkTreeNode 11 72 7 [6,1,0,0,0,0,4,0,2,3] [] [] t13310 = true := by
  dsimp only [t13310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31728_ok]
  decide +kernel
end Pure11L72
