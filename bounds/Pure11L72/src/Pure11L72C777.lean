import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230478 : CertTree := (.conflictDup 2 4 6 10)
theorem t230478_ok : checkTreeNode 11 72 19 [1,9,18,4,8,7,6,11,3,2] [] [] t230478 = true := by
  decide +kernel
def t230477 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230477_ok : checkTreeNode 11 72 19 [1,9,0,4,8,7,6,11,3,2] [18] [] t230477 = true := by
  decide +kernel
def t230129 : CertTree := (.branch false t230477 [(2,t230478)])
theorem t230129_ok : checkTreeNode 11 72 18 [1,9,0,4,8,7,6,11,3,2] [] [] t230129 = true := by
  dsimp only [t230129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230477_ok,t230478_ok]
  decide +kernel
def t229343 : CertTree := (.advance 6 8 t230129)
theorem t229343_ok : checkTreeNode 11 72 17 [1,9,0,4,8,7,6,11,3,2] [] [] t229343 = true := by
  dsimp only [t229343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230129_ok]
  decide +kernel
def t229342 : CertTree := (.conflictDup 4 7 7 10)
theorem t229342_ok : checkTreeNode 11 72 17 [1,9,14,4,8,7,6,16,3,2] [11] [] t229342 = true := by
  decide +kernel
def t229341 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229341_ok : checkTreeNode 11 72 17 [1,9,14,4,8,7,6,0,3,2] [16,11] [] t229341 = true := by
  decide +kernel
def t229340 : CertTree := (.conflictDup 4 7 7 10)
theorem t229340_ok : checkTreeNode 11 72 17 [1,9,13,4,7,8,6,16,3,2] [12] [] t229340 = true := by
  decide +kernel
def t229339 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229339_ok : checkTreeNode 11 72 17 [1,9,13,4,7,8,6,0,3,2] [16,12] [] t229339 = true := by
  decide +kernel
def t227362 : CertTree := (.advance 7 10 t229343)
theorem t227362_ok : checkTreeNode 11 72 16 [1,9,0,4,8,7,6,11,3,2] [] [] t227362 = true := by
  dsimp only [t227362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229343_ok]
  decide +kernel
def t227361 : CertTree := (.branch false t229341 [(7,t229342)])
theorem t227361_ok : checkTreeNode 11 72 16 [1,9,14,4,8,7,6,0,3,2] [11] [] t227361 = true := by
  dsimp only [t227361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229341_ok,t229342_ok]
  decide +kernel
def t227360 : CertTree := (.branch false t229339 [(7,t229340)])
theorem t227360_ok : checkTreeNode 11 72 16 [1,9,13,4,7,8,6,0,3,2] [12] [] t227360 = true := by
  dsimp only [t227360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229339_ok,t229340_ok]
  decide +kernel
def t227359 : CertTree := (.conflictDup 1 3 6 10)
theorem t227359_ok : checkTreeNode 11 72 16 [1,7,15,4,9,12,6,11,3,2] [10] [] t227359 = true := by
  decide +kernel
def t227358 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227358_ok : checkTreeNode 11 72 16 [1,7,0,4,9,12,6,11,3,2] [15,10] [] t227358 = true := by
  decide +kernel
def t223709 : CertTree := (.advance 4 6 t227362)
theorem t223709_ok : checkTreeNode 11 72 15 [1,9,0,4,8,7,6,11,3,2] [] [] t223709 = true := by
  dsimp only [t223709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227362_ok]
  decide +kernel
def t223708 : CertTree := (.conflictDup 3 6 7 10)
theorem t223708_ok : checkTreeNode 11 72 15 [1,9,0,4,8,7,6,14,3,2] [11] [] t223708 = true := by
  decide +kernel
def t223707 : CertTree := (.advance 4 6 t227361)
theorem t223707_ok : checkTreeNode 11 72 15 [1,9,14,4,8,7,6,0,3,2] [11] [] t223707 = true := by
  dsimp only [t223707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227361_ok]
  decide +kernel
def t223706 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223706_ok : checkTreeNode 11 72 15 [1,9,0,4,8,7,6,0,3,2] [14,11] [] t223706 = true := by
  decide +kernel
def t223705 : CertTree := (.conflictDup 1 3 7 9)
theorem t223705_ok : checkTreeNode 11 72 15 [1,9,8,4,0,7,6,14,3,2] [11] [] t223705 = true := by
  decide +kernel
def t223704 : CertTree := (.conflictDup 1 4 4 6)
theorem t223704_ok : checkTreeNode 11 72 15 [1,9,8,4,14,7,6,0,3,2] [11] [] t223704 = true := by
  decide +kernel
def t223703 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t223703_ok : checkTreeNode 11 72 15 [1,9,8,4,0,7,6,0,3,2] [14,11] [] t223703 = true := by
  decide +kernel
def t223702 : CertTree := (.advance 4 6 t227360)
theorem t223702_ok : checkTreeNode 11 72 15 [1,9,13,4,7,8,6,0,3,2] [12] [] t223702 = true := by
  dsimp only [t223702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227360_ok]
  decide +kernel
def t223701 : CertTree := (.conflictDup 0 3 6 10)
theorem t223701_ok : checkTreeNode 11 72 15 [1,8,14,4,7,13,6,12,3,2] [10] [] t223701 = true := by
  decide +kernel
def t223700 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223700_ok : checkTreeNode 11 72 15 [1,8,0,4,7,13,6,12,3,2] [14,10] [] t223700 = true := by
  decide +kernel
def t223699 : CertTree := (.branch false t227358 [(2,t227359)])
theorem t223699_ok : checkTreeNode 11 72 15 [1,7,0,4,9,12,6,11,3,2] [10] [] t223699 = true := by
  dsimp only [t223699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227358_ok,t227359_ok]
  decide +kernel
def t214938 : CertTree := (.conflictDup 2 5 6 9)
theorem t214938_ok : checkTreeNode 11 72 14 [1,0,10,4,8,7,13,6,3,2] [] [] t214938 = true := by
  decide +kernel
def t214937 : CertTree := (.conflictDup 0 2 2 4)
theorem t214937_ok : checkTreeNode 11 72 14 [1,13,10,4,8,7,0,6,3,2] [] [] t214937 = true := by
  decide +kernel
def t214936 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t214936_ok : checkTreeNode 11 72 14 [1,0,10,4,8,7,0,6,3,2] [13] [] t214936 = true := by
  decide +kernel
def t214935 : CertTree := (.conflictDup 3 5 5 7)
theorem t214935_ok : checkTreeNode 11 72 14 [1,0,8,4,13,7,10,6,3,2] [] [] t214935 = true := by
  decide +kernel
def t214934 : CertTree := (.conflictDup 1 3 6 10)
theorem t214934_ok : checkTreeNode 11 72 14 [1,13,8,4,0,7,10,6,3,2] [] [] t214934 = true := by
  decide +kernel
def t214933 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t214933_ok : checkTreeNode 11 72 14 [1,0,8,4,0,7,10,6,3,2] [13] [] t214933 = true := by
  decide +kernel
def t214932 : CertTree := (.conflictDup 2 5 6 9)
theorem t214932_ok : checkTreeNode 11 72 14 [1,0,8,4,10,7,13,6,3,2] [] [] t214932 = true := by
  decide +kernel
def t214931 : CertTree := (.conflictDup 1 3 3 6)
theorem t214931_ok : checkTreeNode 11 72 14 [1,13,8,4,10,7,0,6,3,2] [] [] t214931 = true := by
  decide +kernel
def t214930 : CertTree := (.dual 6 [(1,p 0x1520e6122082)] [])
theorem t214930_ok : checkTreeNode 11 72 14 [1,0,8,4,10,7,0,6,3,2] [13] [] t214930 = true := by
  decide +kernel
def t214929 : CertTree := (.advance 7 9 t223709)
theorem t214929_ok : checkTreeNode 11 72 14 [1,9,0,4,8,7,6,11,3,2] [] [] t214929 = true := by
  dsimp only [t214929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223709_ok]
  decide +kernel
def t214928 : CertTree := (.branch false t223706 [(2,t223707),(7,t223708)])
theorem t214928_ok : checkTreeNode 11 72 14 [1,9,0,4,8,7,6,0,3,2] [11] [] t214928 = true := by
  dsimp only [t214928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223706_ok,t223707_ok,t223708_ok]
  decide +kernel
def t214927 : CertTree := (.branch false t223703 [(4,t223704),(7,t223705)])
theorem t214927_ok : checkTreeNode 11 72 14 [1,9,8,4,0,7,6,0,3,2] [11] [] t214927 = true := by
  dsimp only [t214927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223703_ok,t223704_ok,t223705_ok]
  decide +kernel
def t214926 : CertTree := (.conflictDup 3 6 6 8)
theorem t214926_ok : checkTreeNode 11 72 14 [1,9,0,4,7,8,6,13,3,2] [12] [] t214926 = true := by
  decide +kernel
def t214925 : CertTree := (.advance 5 7 t223702)
theorem t214925_ok : checkTreeNode 11 72 14 [1,9,13,4,7,8,6,0,3,2] [12] [] t214925 = true := by
  dsimp only [t214925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223702_ok]
  decide +kernel
def t214924 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214924_ok : checkTreeNode 11 72 14 [1,9,0,4,7,8,6,0,3,2] [13,12] [] t214924 = true := by
  decide +kernel
def t214923 : CertTree := (.conflictDup 0 3 7 10)
theorem t214923_ok : checkTreeNode 11 72 14 [1,9,8,4,7,0,6,13,3,2] [] [] t214923 = true := by
  decide +kernel
def t214922 : CertTree := (.conflictDup 2 5 5 7)
theorem t214922_ok : checkTreeNode 11 72 14 [1,9,8,4,7,13,6,0,3,2] [] [] t214922 = true := by
  decide +kernel
def t214921 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214921_ok : checkTreeNode 11 72 14 [1,9,8,4,7,0,6,0,3,2] [13] [] t214921 = true := by
  decide +kernel
def t214920 : CertTree := (.conflictDup 5 7 7 9)
theorem t214920_ok : checkTreeNode 11 72 14 [1,8,0,4,7,10,6,13,3,2] [12] [] t214920 = true := by
  decide +kernel
def t214919 : CertTree := (.conflictDup 2 4 4 6)
theorem t214919_ok : checkTreeNode 11 72 14 [1,8,13,4,7,10,6,0,3,2] [12] [] t214919 = true := by
  decide +kernel
def t214918 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214918_ok : checkTreeNode 11 72 14 [1,8,0,4,7,10,6,0,3,2] [13,12] [] t214918 = true := by
  decide +kernel
def t214917 : CertTree := (.branch false t223700 [(2,t223701)])
theorem t214917_ok : checkTreeNode 11 72 14 [1,8,0,4,7,13,6,12,3,2] [10] [] t214917 = true := by
  dsimp only [t214917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223700_ok,t223701_ok]
  decide +kernel
def t214916 : CertTree := (.conflictDup 2 4 7 10)
theorem t214916_ok : checkTreeNode 11 72 14 [1,8,13,4,7,0,6,12,3,2] [10] [] t214916 = true := by
  decide +kernel
def t214915 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214915_ok : checkTreeNode 11 72 14 [1,8,0,4,7,0,6,12,3,2] [13,10] [] t214915 = true := by
  decide +kernel
def t214914 : CertTree := (.conflictDup 5 7 7 10)
theorem t214914_ok : checkTreeNode 11 72 14 [1,8,0,4,7,12,6,13,3,2] [10] [] t214914 = true := by
  decide +kernel
def t214913 : CertTree := (.conflictDup 1 4 4 7)
theorem t214913_ok : checkTreeNode 11 72 14 [1,8,13,4,7,12,6,0,3,2] [10] [] t214913 = true := by
  decide +kernel
def t214912 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214912_ok : checkTreeNode 11 72 14 [1,8,0,4,7,12,6,0,3,2] [13,10] [] t214912 = true := by
  decide +kernel
def t214911 : CertTree := (.conflictDup 1 3 7 9)
theorem t214911_ok : checkTreeNode 11 72 14 [1,9,7,4,0,8,6,13,3,2] [12] [] t214911 = true := by
  decide +kernel
def t214910 : CertTree := (.conflictDup 0 4 4 6)
theorem t214910_ok : checkTreeNode 11 72 14 [1,9,7,4,13,8,6,0,3,2] [12] [] t214910 = true := by
  decide +kernel
def t214909 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214909_ok : checkTreeNode 11 72 14 [1,9,7,4,0,8,6,0,3,2] [13,12] [] t214909 = true := by
  decide +kernel
def t214908 : CertTree := (.conflictDup 1 3 7 9)
theorem t214908_ok : checkTreeNode 11 72 14 [1,9,7,4,8,0,6,13,3,2] [] [] t214908 = true := by
  decide +kernel
def t214907 : CertTree := (.conflictDup 2 5 5 7)
theorem t214907_ok : checkTreeNode 11 72 14 [1,9,7,4,8,13,6,0,3,2] [] [] t214907 = true := by
  decide +kernel
def t214906 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214906_ok : checkTreeNode 11 72 14 [1,9,7,4,8,0,6,0,3,2] [13] [] t214906 = true := by
  decide +kernel
def t214905 : CertTree := (.conflictDup 5 7 7 10)
theorem t214905_ok : checkTreeNode 11 72 14 [1,8,7,4,10,12,6,13,3,2] [] [] t214905 = true := by
  decide +kernel
def t214904 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t214904_ok : checkTreeNode 11 72 14 [1,8,7,4,10,12,6,0,3,2] [13] [] t214904 = true := by
  decide +kernel
def t214903 : CertTree := (.advance 7 9 t223699)
theorem t214903_ok : checkTreeNode 11 72 14 [1,7,0,4,9,12,6,11,3,2] [10] [] t214903 = true := by
  dsimp only [t214903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223699_ok]
  decide +kernel
def t196988 : CertTree := (.branch false t214936 [(1,t214937),(6,t214938)])
theorem t196988_ok : checkTreeNode 11 72 13 [1,0,10,4,8,7,0,6,3,2] [] [] t196988 = true := by
  dsimp only [t196988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214936_ok,t214937_ok,t214938_ok]
  decide +kernel
def t196987 : CertTree := (.branch false t214933 [(1,t214934),(4,t214935)])
theorem t196987_ok : checkTreeNode 11 72 13 [1,0,8,4,0,7,10,6,3,2] [] [] t196987 = true := by
  dsimp only [t196987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214933_ok,t214934_ok,t214935_ok]
  decide +kernel
def t196986 : CertTree := (.branch false t214930 [(1,t214931),(6,t214932)])
theorem t196986_ok : checkTreeNode 11 72 13 [1,0,8,4,10,7,0,6,3,2] [] [] t196986 = true := by
  dsimp only [t196986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214930_ok,t214931_ok,t214932_ok]
  decide +kernel
def t196985 : CertTree := (.advance 5 7 t214929)
theorem t196985_ok : checkTreeNode 11 72 13 [1,9,0,4,8,7,6,11,3,2] [] [] t196985 = true := by
  dsimp only [t196985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214929_ok]
  decide +kernel
def t196984 : CertTree := (.advance 5 7 t214928)
theorem t196984_ok : checkTreeNode 11 72 13 [1,9,0,4,8,7,6,0,3,2] [11] [] t196984 = true := by
  dsimp only [t196984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214928_ok]
  decide +kernel
def t196983 : CertTree := (.advance 5 7 t214927)
theorem t196983_ok : checkTreeNode 11 72 13 [1,9,8,4,0,7,6,0,3,2] [11] [] t196983 = true := by
  dsimp only [t196983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214927_ok]
  decide +kernel
def t196982 : CertTree := (.conflictDup 4 6 7 10)
theorem t196982_ok : checkTreeNode 11 72 13 [1,8,0,4,10,7,6,12,3,2] [11] [] t196982 = true := by
  decide +kernel
def t196981 : CertTree := (.conflictDup 0 3 3 6)
theorem t196981_ok : checkTreeNode 11 72 13 [1,8,12,4,10,7,6,0,3,2] [11] [] t196981 = true := by
  decide +kernel
def t196980 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196980_ok : checkTreeNode 11 72 13 [1,8,0,4,10,7,6,0,3,2] [12,11] [] t196980 = true := by
  decide +kernel
def t196979 : CertTree := (.conflictDup 0 4 6 10)
theorem t196979_ok : checkTreeNode 11 72 13 [1,8,10,4,0,7,6,12,3,2] [11] [] t196979 = true := by
  decide +kernel
def t196978 : CertTree := (.conflictDup 0 3 4 6)
theorem t196978_ok : checkTreeNode 11 72 13 [1,8,10,4,12,7,6,0,3,2] [11] [] t196978 = true := by
  decide +kernel
def t196977 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196977_ok : checkTreeNode 11 72 13 [1,8,10,4,0,7,6,0,3,2] [12,11] [] t196977 = true := by
  decide +kernel
def t196976 : CertTree := (.conflictDup 3 5 7 9)
theorem t196976_ok : checkTreeNode 11 72 13 [1,8,0,4,11,7,6,12,3,2] [10] [] t196976 = true := by
  decide +kernel
def t196975 : CertTree := (.conflictDup 1 4 4 7)
theorem t196975_ok : checkTreeNode 11 72 13 [1,8,12,4,11,7,6,0,3,2] [10] [] t196975 = true := by
  decide +kernel
def t196974 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196974_ok : checkTreeNode 11 72 13 [1,8,0,4,11,7,6,0,3,2] [12,10] [] t196974 = true := by
  decide +kernel
def t196973 : CertTree := (.conflictDup 2 4 7 9)
theorem t196973_ok : checkTreeNode 11 72 13 [1,8,11,4,0,7,6,12,3,2] [10] [] t196973 = true := by
  decide +kernel
def t196972 : CertTree := (.conflictDup 1 3 4 6)
theorem t196972_ok : checkTreeNode 11 72 13 [1,8,11,4,12,7,6,0,3,2] [10] [] t196972 = true := by
  decide +kernel
def t196971 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196971_ok : checkTreeNode 11 72 13 [1,8,11,4,0,7,6,0,3,2] [12,10] [] t196971 = true := by
  decide +kernel
def t196970 : CertTree := (.conflictDup 4 6 7 9)
theorem t196970_ok : checkTreeNode 11 72 13 [1,9,0,4,7,8,6,12,3,2] [] [] t196970 = true := by
  decide +kernel
def t196969 : CertTree := (.conflictDup 1 3 4 7)
theorem t196969_ok : checkTreeNode 11 72 13 [1,9,12,4,7,8,6,0,3,2] [] [] t196969 = true := by
  decide +kernel
def t196968 : CertTree := (.branch false t214924 [(2,t214925),(7,t214926)])
theorem t196968_ok : checkTreeNode 11 72 13 [1,9,0,4,7,8,6,0,3,2] [12] [] t196968 = true := by
  dsimp only [t196968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214924_ok,t214925_ok,t214926_ok]
  decide +kernel
def t196967 : CertTree := (.branch false t214921 [(5,t214922),(7,t214923)])
theorem t196967_ok : checkTreeNode 11 72 13 [1,9,8,4,7,0,6,0,3,2] [] [] t196967 = true := by
  dsimp only [t196967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214921_ok,t214922_ok,t214923_ok]
  decide +kernel
def t196966 : CertTree := (.conflictDup 4 6 6 9)
theorem t196966_ok : checkTreeNode 11 72 13 [1,8,0,4,7,12,6,10,3,2] [] [] t196966 = true := by
  decide +kernel
def t196965 : CertTree := (.conflictDup 0 3 6 10)
theorem t196965_ok : checkTreeNode 11 72 13 [1,8,12,4,7,0,6,10,3,2] [] [] t196965 = true := by
  decide +kernel
def t196964 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t196964_ok : checkTreeNode 11 72 13 [1,8,0,4,7,0,6,10,3,2] [12] [] t196964 = true := by
  decide +kernel
def t196963 : CertTree := (.conflictDup 4 6 7 10)
theorem t196963_ok : checkTreeNode 11 72 13 [1,8,0,4,7,10,6,12,3,2] [] [] t196963 = true := by
  decide +kernel
def t196962 : CertTree := (.conflictDup 2 4 5 7)
theorem t196962_ok : checkTreeNode 11 72 13 [1,8,12,4,7,10,6,0,3,2] [] [] t196962 = true := by
  decide +kernel
def t196961 : CertTree := (.branch false t214918 [(2,t214919),(7,t214920)])
theorem t196961_ok : checkTreeNode 11 72 13 [1,8,0,4,7,10,6,0,3,2] [12] [] t196961 = true := by
  dsimp only [t196961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214918_ok,t214919_ok,t214920_ok]
  decide +kernel
def t196960 : CertTree := (.conflictDup 0 4 6 10)
theorem t196960_ok : checkTreeNode 11 72 13 [1,8,10,4,7,0,6,12,3,2] [] [] t196960 = true := by
  decide +kernel
def t196959 : CertTree := (.conflictDup 1 3 5 7)
theorem t196959_ok : checkTreeNode 11 72 13 [1,8,10,4,7,12,6,0,3,2] [] [] t196959 = true := by
  decide +kernel
def t196958 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t196958_ok : checkTreeNode 11 72 13 [1,8,10,4,7,0,6,0,3,2] [12] [] t196958 = true := by
  decide +kernel
def t196957 : CertTree := (.branch false t214915 [(2,t214916),(5,t214917)])
theorem t196957_ok : checkTreeNode 11 72 13 [1,8,0,4,7,0,6,12,3,2] [10] [] t196957 = true := by
  dsimp only [t196957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214915_ok,t214916_ok,t214917_ok]
  decide +kernel
def t196956 : CertTree := (.branch false t214912 [(2,t214913),(7,t214914)])
theorem t196956_ok : checkTreeNode 11 72 13 [1,8,0,4,7,12,6,0,3,2] [10] [] t196956 = true := by
  dsimp only [t196956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214912_ok,t214913_ok,t214914_ok]
  decide +kernel
def t196955 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t196955_ok : checkTreeNode 11 72 13 [1,8,12,4,7,0,6,0,3,2] [10] [] t196955 = true := by
  decide +kernel
def t196954 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t196954_ok : checkTreeNode 11 72 13 [1,8,0,4,7,0,6,0,3,2] [12,10] [] t196954 = true := by
  decide +kernel
def t196953 : CertTree := (.conflictDup 0 3 7 10)
theorem t196953_ok : checkTreeNode 11 72 13 [1,9,7,4,0,8,6,12,3,2] [] [] t196953 = true := by
  decide +kernel
def t196952 : CertTree := (.conflictDup 1 4 4 6)
theorem t196952_ok : checkTreeNode 11 72 13 [1,9,7,4,12,8,6,0,3,2] [] [] t196952 = true := by
  decide +kernel
def t196951 : CertTree := (.branch false t214909 [(4,t214910),(7,t214911)])
theorem t196951_ok : checkTreeNode 11 72 13 [1,9,7,4,0,8,6,0,3,2] [12] [] t196951 = true := by
  dsimp only [t196951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214909_ok,t214910_ok,t214911_ok]
  decide +kernel
def t196950 : CertTree := (.branch false t214906 [(5,t214907),(7,t214908)])
theorem t196950_ok : checkTreeNode 11 72 13 [1,9,7,4,8,0,6,0,3,2] [] [] t196950 = true := by
  dsimp only [t196950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214906_ok,t214907_ok,t214908_ok]
  decide +kernel
def t196949 : CertTree := (.conflictDup 1 3 7 9)
theorem t196949_ok : checkTreeNode 11 72 13 [1,8,7,4,10,0,6,12,3,2] [] [] t196949 = true := by
  decide +kernel
def t196948 : CertTree := (.branch false t214904 [(7,t214905)])
theorem t196948_ok : checkTreeNode 11 72 13 [1,8,7,4,10,12,6,0,3,2] [] [] t196948 = true := by
  dsimp only [t196948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214904_ok,t214905_ok]
  decide +kernel
def t196947 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t196947_ok : checkTreeNode 11 72 13 [1,8,7,4,10,0,6,0,3,2] [12] [] t196947 = true := by
  decide +kernel
def t196946 : CertTree := (.conflictDup 5 7 7 9)
theorem t196946_ok : checkTreeNode 11 72 13 [1,7,0,4,10,9,6,12,3,2] [11] [] t196946 = true := by
  decide +kernel
def t196945 : CertTree := (.conflictDup 1 3 4 6)
theorem t196945_ok : checkTreeNode 11 72 13 [1,7,12,4,10,9,6,0,3,2] [11] [] t196945 = true := by
  decide +kernel
def t196944 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196944_ok : checkTreeNode 11 72 13 [1,7,0,4,10,9,6,0,3,2] [12,11] [] t196944 = true := by
  decide +kernel
def t196943 : CertTree := (.conflictDup 1 3 7 10)
theorem t196943_ok : checkTreeNode 11 72 13 [1,7,10,4,0,9,6,12,3,2] [11] [] t196943 = true := by
  decide +kernel
def t196942 : CertTree := (.conflictDup 1 4 4 6)
theorem t196942_ok : checkTreeNode 11 72 13 [1,7,10,4,12,9,6,0,3,2] [11] [] t196942 = true := by
  decide +kernel
def t196941 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196941_ok : checkTreeNode 11 72 13 [1,7,10,4,0,9,6,0,3,2] [12,11] [] t196941 = true := by
  decide +kernel
def t196940 : CertTree := (.conflictDup 3 6 6 10)
theorem t196940_ok : checkTreeNode 11 72 13 [1,7,0,4,9,10,6,12,3,2] [11] [] t196940 = true := by
  decide +kernel
def t196939 : CertTree := (.conflictDup 2 4 5 7)
theorem t196939_ok : checkTreeNode 11 72 13 [1,7,12,4,9,10,6,0,3,2] [11] [] t196939 = true := by
  decide +kernel
def t196938 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196938_ok : checkTreeNode 11 72 13 [1,7,0,4,9,10,6,0,3,2] [12,11] [] t196938 = true := by
  decide +kernel
def t196937 : CertTree := (.advance 3 5 t214903)
theorem t196937_ok : checkTreeNode 11 72 13 [1,7,0,4,9,12,6,11,3,2] [10] [] t196937 = true := by
  dsimp only [t196937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214903_ok]
  decide +kernel
def t196936 : CertTree := (.conflictDup 2 4 7 10)
theorem t196936_ok : checkTreeNode 11 72 13 [1,7,12,4,9,0,6,11,3,2] [10] [] t196936 = true := by
  decide +kernel
def t196935 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196935_ok : checkTreeNode 11 72 13 [1,7,0,4,9,0,6,11,3,2] [12,10] [] t196935 = true := by
  decide +kernel
def t196934 : CertTree := (.conflictDup 5 7 7 10)
theorem t196934_ok : checkTreeNode 11 72 13 [1,7,0,4,9,11,6,12,3,2] [10] [] t196934 = true := by
  decide +kernel
def t196933 : CertTree := (.conflictDup 0 3 4 6)
theorem t196933_ok : checkTreeNode 11 72 13 [1,7,12,4,9,11,6,0,3,2] [10] [] t196933 = true := by
  decide +kernel
def t196932 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196932_ok : checkTreeNode 11 72 13 [1,7,0,4,9,11,6,0,3,2] [12,10] [] t196932 = true := by
  decide +kernel
def t196931 : CertTree := (.conflictDup 3 5 7 9)
theorem t196931_ok : checkTreeNode 11 72 13 [1,7,0,4,11,10,6,12,3,2] [9] [] t196931 = true := by
  decide +kernel
def t196930 : CertTree := (.conflictDup 2 4 5 7)
theorem t196930_ok : checkTreeNode 11 72 13 [1,7,12,4,11,10,6,0,3,2] [9] [] t196930 = true := by
  decide +kernel
def t196929 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196929_ok : checkTreeNode 11 72 13 [1,7,0,4,11,10,6,0,3,2] [12,9] [] t196929 = true := by
  decide +kernel
def t196928 : CertTree := (.conflictDup 5 7 7 10)
theorem t196928_ok : checkTreeNode 11 72 13 [1,7,0,4,10,11,6,12,3,2] [9] [] t196928 = true := by
  decide +kernel
def t196927 : CertTree := (.dual 10002 [(1667,p 0x2a520e)] [])
theorem t196927_ok : checkTreeNode 11 72 13 [1,7,12,4,10,11,6,0,3,2] [9] [] t196927 = true := by
  decide +kernel
def t196926 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196926_ok : checkTreeNode 11 72 13 [1,7,0,4,10,11,6,0,3,2] [12,9] [] t196926 = true := by
  decide +kernel
def t168653 : CertTree := (.advance 3 5 t196988)
theorem t168653_ok : checkTreeNode 11 72 12 [1,0,10,4,8,7,0,6,3,2] [] [] t168653 = true := by
  dsimp only [t168653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196988_ok]
  decide +kernel
def t168652 : CertTree := (.advance 2 4 t196987)
theorem t168652_ok : checkTreeNode 11 72 12 [1,0,8,4,0,7,10,6,3,2] [] [] t168652 = true := by
  dsimp only [t168652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196987_ok]
  decide +kernel
def t168651 : CertTree := (.advance 2 4 t196986)
theorem t168651_ok : checkTreeNode 11 72 12 [1,0,8,4,10,7,0,6,3,2] [] [] t168651 = true := by
  dsimp only [t168651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196986_ok]
  decide +kernel
def t168650 : CertTree := (.advance 3 5 t196985)
theorem t168650_ok : checkTreeNode 11 72 12 [1,9,0,4,8,7,6,11,3,2] [] [] t168650 = true := by
  dsimp only [t168650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196985_ok]
  decide +kernel
def t168649 : CertTree := (.conflictDup 0 3 4 7)
theorem t168649_ok : checkTreeNode 11 72 12 [1,9,11,4,8,7,6,0,3,2] [] [] t168649 = true := by
  decide +kernel
def t168648 : CertTree := (.advance 3 5 t196984)
theorem t168648_ok : checkTreeNode 11 72 12 [1,9,0,4,8,7,6,0,3,2] [11] [] t168648 = true := by
  dsimp only [t168648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196984_ok]
  decide +kernel
def t168647 : CertTree := (.conflictDup 0 4 6 10)
theorem t168647_ok : checkTreeNode 11 72 12 [1,9,8,4,0,7,6,11,3,2] [] [] t168647 = true := by
  decide +kernel
def t168646 : CertTree := (.conflictDup 0 3 4 6)
theorem t168646_ok : checkTreeNode 11 72 12 [1,9,8,4,11,7,6,0,3,2] [] [] t168646 = true := by
  decide +kernel
def t168645 : CertTree := (.advance 2 4 t196983)
theorem t168645_ok : checkTreeNode 11 72 12 [1,9,8,4,0,7,6,0,3,2] [11] [] t168645 = true := by
  dsimp only [t168645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196983_ok]
  decide +kernel
def t168644 : CertTree := (.conflictDup 3 5 7 9)
theorem t168644_ok : checkTreeNode 11 72 12 [1,8,0,4,10,7,6,11,3,2] [] [] t168644 = true := by
  decide +kernel
def t168643 : CertTree := (.conflictDup 1 4 4 7)
theorem t168643_ok : checkTreeNode 11 72 12 [1,8,11,4,10,7,6,0,3,2] [] [] t168643 = true := by
  decide +kernel
def t168642 : CertTree := (.branch false t196980 [(2,t196981),(7,t196982)])
theorem t168642_ok : checkTreeNode 11 72 12 [1,8,0,4,10,7,6,0,3,2] [11] [] t168642 = true := by
  dsimp only [t168642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196980_ok,t196981_ok,t196982_ok]
  decide +kernel
def t168641 : CertTree := (.conflictDup 2 4 7 9)
theorem t168641_ok : checkTreeNode 11 72 12 [1,8,10,4,0,7,6,11,3,2] [] [] t168641 = true := by
  decide +kernel
def t168640 : CertTree := (.conflictDup 1 3 4 6)
theorem t168640_ok : checkTreeNode 11 72 12 [1,8,10,4,11,7,6,0,3,2] [] [] t168640 = true := by
  decide +kernel
def t168639 : CertTree := (.branch false t196977 [(4,t196978),(7,t196979)])
theorem t168639_ok : checkTreeNode 11 72 12 [1,8,10,4,0,7,6,0,3,2] [11] [] t168639 = true := by
  dsimp only [t168639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196977_ok,t196978_ok,t196979_ok]
  decide +kernel
def t168638 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t168638_ok : checkTreeNode 11 72 12 [1,8,0,4,0,7,6,11,3,2] [10] [] t168638 = true := by
  decide +kernel
def t168637 : CertTree := (.branch false t196974 [(2,t196975),(7,t196976)])
theorem t168637_ok : checkTreeNode 11 72 12 [1,8,0,4,11,7,6,0,3,2] [10] [] t168637 = true := by
  dsimp only [t168637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196974_ok,t196975_ok,t196976_ok]
  decide +kernel
def t168636 : CertTree := (.branch false t196971 [(4,t196972),(7,t196973)])
theorem t168636_ok : checkTreeNode 11 72 12 [1,8,11,4,0,7,6,0,3,2] [10] [] t168636 = true := by
  dsimp only [t168636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196971_ok,t196972_ok,t196973_ok]
  decide +kernel
def t168635 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168635_ok : checkTreeNode 11 72 12 [1,8,0,4,0,7,6,0,3,2] [11,10] [] t168635 = true := by
  decide +kernel
def t168634 : CertTree := (.branch false t196968 [(2,t196969),(7,t196970)])
theorem t168634_ok : checkTreeNode 11 72 12 [1,9,0,4,7,8,6,0,3,2] [] [] t168634 = true := by
  dsimp only [t168634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196968_ok,t196969_ok,t196970_ok]
  decide +kernel
def t168633 : CertTree := (.advance 2 4 t196967)
theorem t168633_ok : checkTreeNode 11 72 12 [1,9,8,4,7,0,6,0,3,2] [] [] t168633 = true := by
  dsimp only [t168633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196967_ok]
  decide +kernel
def t168632 : CertTree := (.branch false t196964 [(2,t196965),(5,t196966)])
theorem t168632_ok : checkTreeNode 11 72 12 [1,8,0,4,7,0,6,10,3,2] [] [] t168632 = true := by
  dsimp only [t168632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196964_ok,t196965_ok,t196966_ok]
  decide +kernel
def t168631 : CertTree := (.branch false t196961 [(2,t196962),(7,t196963)])
theorem t168631_ok : checkTreeNode 11 72 12 [1,8,0,4,7,10,6,0,3,2] [] [] t168631 = true := by
  dsimp only [t168631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196961_ok,t196962_ok,t196963_ok]
  decide +kernel
def t168630 : CertTree := (.branch false t196958 [(5,t196959),(7,t196960)])
theorem t168630_ok : checkTreeNode 11 72 12 [1,8,10,4,7,0,6,0,3,2] [] [] t168630 = true := by
  dsimp only [t168630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196958_ok,t196959_ok,t196960_ok]
  decide +kernel
def t168629 : CertTree := (.branch false t196954 [(2,t196955),(5,t196956),(7,t196957)])
theorem t168629_ok : checkTreeNode 11 72 12 [1,8,0,4,7,0,6,0,3,2] [10] [] t168629 = true := by
  dsimp only [t168629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196954_ok,t196955_ok,t196956_ok,t196957_ok]
  decide +kernel
def t168628 : CertTree := (.branch false t196951 [(4,t196952),(7,t196953)])
theorem t168628_ok : checkTreeNode 11 72 12 [1,9,7,4,0,8,6,0,3,2] [] [] t168628 = true := by
  dsimp only [t168628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196951_ok,t196952_ok,t196953_ok]
  decide +kernel
def t168627 : CertTree := (.advance 3 5 t196950)
theorem t168627_ok : checkTreeNode 11 72 12 [1,9,7,4,8,0,6,0,3,2] [] [] t168627 = true := by
  dsimp only [t168627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196950_ok]
  decide +kernel
def t168626 : CertTree := (.branch false t196947 [(5,t196948),(7,t196949)])
theorem t168626_ok : checkTreeNode 11 72 12 [1,8,7,4,10,0,6,0,3,2] [] [] t168626 = true := by
  dsimp only [t168626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196947_ok,t196948_ok,t196949_ok]
  decide +kernel
def t168625 : CertTree := (.conflictDup 3 5 6 8)
theorem t168625_ok : checkTreeNode 11 72 12 [1,7,0,4,11,10,6,9,3,2] [] [] t168625 = true := by
  decide +kernel
def t168624 : CertTree := (.conflictDup 1 3 6 9)
theorem t168624_ok : checkTreeNode 11 72 12 [1,7,11,4,0,10,6,9,3,2] [] [] t168624 = true := by
  decide +kernel
def t168623 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t168623_ok : checkTreeNode 11 72 12 [1,7,0,4,0,10,6,9,3,2] [11] [] t168623 = true := by
  decide +kernel
def t168622 : CertTree := (.conflictDup 3 5 7 9)
theorem t168622_ok : checkTreeNode 11 72 12 [1,7,0,4,10,9,6,11,3,2] [] [] t168622 = true := by
  decide +kernel
def t168621 : CertTree := (.conflictDup 2 4 5 7)
theorem t168621_ok : checkTreeNode 11 72 12 [1,7,11,4,10,9,6,0,3,2] [] [] t168621 = true := by
  decide +kernel
def t168620 : CertTree := (.branch false t196944 [(2,t196945),(7,t196946)])
theorem t168620_ok : checkTreeNode 11 72 12 [1,7,0,4,10,9,6,0,3,2] [11] [] t168620 = true := by
  dsimp only [t168620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196944_ok,t196945_ok,t196946_ok]
  decide +kernel
def t168619 : CertTree := (.conflictDup 2 4 7 9)
theorem t168619_ok : checkTreeNode 11 72 12 [1,7,10,4,0,9,6,11,3,2] [] [] t168619 = true := by
  decide +kernel
def t168618 : CertTree := (.conflictDup 3 5 5 7)
theorem t168618_ok : checkTreeNode 11 72 12 [1,7,10,4,11,9,6,0,3,2] [] [] t168618 = true := by
  decide +kernel
def t168617 : CertTree := (.branch false t196941 [(4,t196942),(7,t196943)])
theorem t168617_ok : checkTreeNode 11 72 12 [1,7,10,4,0,9,6,0,3,2] [11] [] t168617 = true := by
  dsimp only [t168617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196941_ok,t196942_ok,t196943_ok]
  decide +kernel
def t168616 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t168616_ok : checkTreeNode 11 72 12 [1,7,0,4,0,9,6,11,3,2] [10] [] t168616 = true := by
  decide +kernel
def t168615 : CertTree := (.conflictDup 3 5 5 7)
theorem t168615_ok : checkTreeNode 11 72 12 [1,7,0,4,11,9,6,0,3,2] [10] [] t168615 = true := by
  decide +kernel
def t168614 : CertTree := (.conflictDup 2 4 5 7)
theorem t168614_ok : checkTreeNode 11 72 12 [1,7,11,4,0,9,6,0,3,2] [10] [] t168614 = true := by
  decide +kernel
def t168613 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168613_ok : checkTreeNode 11 72 12 [1,7,0,4,0,9,6,0,3,2] [11,10] [] t168613 = true := by
  decide +kernel
def t168612 : CertTree := (.conflictDup 5 7 7 10)
theorem t168612_ok : checkTreeNode 11 72 12 [1,7,0,4,9,10,6,11,3,2] [] [] t168612 = true := by
  decide +kernel
def t168611 : CertTree := (.conflictDup 0 3 4 6)
theorem t168611_ok : checkTreeNode 11 72 12 [1,7,11,4,9,10,6,0,3,2] [] [] t168611 = true := by
  decide +kernel
def t168610 : CertTree := (.branch false t196938 [(2,t196939),(7,t196940)])
theorem t168610_ok : checkTreeNode 11 72 12 [1,7,0,4,9,10,6,0,3,2] [11] [] t168610 = true := by
  dsimp only [t168610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196938_ok,t196939_ok,t196940_ok]
  decide +kernel
def t168609 : CertTree := (.conflictDup 2 4 7 9)
theorem t168609_ok : checkTreeNode 11 72 12 [1,7,10,4,9,0,6,11,3,2] [] [] t168609 = true := by
  decide +kernel
def t168608 : CertTree := (.conflictDup 1 3 5 7)
theorem t168608_ok : checkTreeNode 11 72 12 [1,7,10,4,9,11,6,0,3,2] [] [] t168608 = true := by
  decide +kernel
def t168607 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t168607_ok : checkTreeNode 11 72 12 [1,7,10,4,9,0,6,0,3,2] [11] [] t168607 = true := by
  decide +kernel
def t168606 : CertTree := (.branch false t196935 [(2,t196936),(5,t196937)])
theorem t168606_ok : checkTreeNode 11 72 12 [1,7,0,4,9,0,6,11,3,2] [10] [] t168606 = true := by
  dsimp only [t168606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196935_ok,t196936_ok,t196937_ok]
  decide +kernel
def t168605 : CertTree := (.branch false t196932 [(2,t196933),(7,t196934)])
theorem t168605_ok : checkTreeNode 11 72 12 [1,7,0,4,9,11,6,0,3,2] [10] [] t168605 = true := by
  dsimp only [t168605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196932_ok,t196933_ok,t196934_ok]
  decide +kernel
def t168604 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t168604_ok : checkTreeNode 11 72 12 [1,7,11,4,9,0,6,0,3,2] [10] [] t168604 = true := by
  decide +kernel
def t168603 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168603_ok : checkTreeNode 11 72 12 [1,7,0,4,9,0,6,0,3,2] [11,10] [] t168603 = true := by
  decide +kernel
def t168602 : CertTree := (.conflictDup 1 3 7 10)
theorem t168602_ok : checkTreeNode 11 72 12 [1,7,9,4,10,0,6,11,3,2] [] [] t168602 = true := by
  decide +kernel
def t168601 : CertTree := (.conflictDup 0 3 5 7)
theorem t168601_ok : checkTreeNode 11 72 12 [1,7,9,4,10,11,6,0,3,2] [] [] t168601 = true := by
  decide +kernel
def t168600 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t168600_ok : checkTreeNode 11 72 12 [1,7,9,4,10,0,6,0,3,2] [11] [] t168600 = true := by
  decide +kernel
def t168599 : CertTree := (.conflictDup 5 7 7 10)
theorem t168599_ok : checkTreeNode 11 72 12 [1,7,0,4,0,10,6,11,3,2] [9] [] t168599 = true := by
  decide +kernel
def t168598 : CertTree := (.branch false t196929 [(2,t196930),(7,t196931)])
theorem t168598_ok : checkTreeNode 11 72 12 [1,7,0,4,11,10,6,0,3,2] [9] [] t168598 = true := by
  dsimp only [t168598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196929_ok,t196930_ok,t196931_ok]
  decide +kernel
def t168597 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t168597_ok : checkTreeNode 11 72 12 [1,7,11,4,0,10,6,0,3,2] [9] [] t168597 = true := by
  decide +kernel
def t168596 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168596_ok : checkTreeNode 11 72 12 [1,7,0,4,0,10,6,0,3,2] [11,9] [] t168596 = true := by
  decide +kernel
def t168595 : CertTree := (.conflictDup 3 5 7 9)
theorem t168595_ok : checkTreeNode 11 72 12 [1,7,0,4,10,0,6,11,3,2] [9] [] t168595 = true := by
  decide +kernel
def t168594 : CertTree := (.branch false t196926 [(2,t196927),(7,t196928)])
theorem t168594_ok : checkTreeNode 11 72 12 [1,7,0,4,10,11,6,0,3,2] [9] [] t168594 = true := by
  dsimp only [t168594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196926_ok,t196927_ok,t196928_ok]
  decide +kernel
def t168593 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t168593_ok : checkTreeNode 11 72 12 [1,7,11,4,10,0,6,0,3,2] [9] [] t168593 = true := by
  decide +kernel
def t168592 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t168592_ok : checkTreeNode 11 72 12 [1,7,0,4,10,0,6,0,3,2] [11,9] [] t168592 = true := by
  decide +kernel
def t132065 : CertTree := (.conflictDup 4 6 6 9)
theorem t132065_ok : checkTreeNode 11 72 11 [1,0,0,4,10,7,8,6,3,2] [] [] t132065 = true := by
  decide +kernel
def t132064 : CertTree := (.conflictDup 2 4 6 8)
theorem t132064_ok : checkTreeNode 11 72 11 [1,0,10,4,0,7,8,6,3,2] [] [] t132064 = true := by
  decide +kernel
def t132063 : CertTree := (.conflictDup 0 2 7 10)
theorem t132063_ok : checkTreeNode 11 72 11 [1,10,0,4,0,7,8,6,3,2] [] [] t132063 = true := by
  decide +kernel
def t132062 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t132062_ok : checkTreeNode 11 72 11 [1,0,0,4,0,7,8,6,3,2] [10] [] t132062 = true := by
  decide +kernel
def t132061 : CertTree := (.conflictDup 3 6 6 9)
theorem t132061_ok : checkTreeNode 11 72 11 [1,0,0,4,8,7,10,6,3,2] [] [] t132061 = true := by
  decide +kernel
def t132060 : CertTree := (.advance 7 10 t168653)
theorem t132060_ok : checkTreeNode 11 72 11 [1,0,10,4,8,7,0,6,3,2] [] [] t132060 = true := by
  dsimp only [t132060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168653_ok]
  decide +kernel
def t132059 : CertTree := (.conflictDup 0 2 7 10)
theorem t132059_ok : checkTreeNode 11 72 11 [1,10,0,4,8,7,0,6,3,2] [] [] t132059 = true := by
  decide +kernel
def t132058 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t132058_ok : checkTreeNode 11 72 11 [1,0,0,4,8,7,0,6,3,2] [10] [] t132058 = true := by
  decide +kernel
def t132057 : CertTree := (.advance 7 10 t168652)
theorem t132057_ok : checkTreeNode 11 72 11 [1,0,8,4,0,7,10,6,3,2] [] [] t132057 = true := by
  dsimp only [t132057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168652_ok]
  decide +kernel
def t132056 : CertTree := (.advance 7 10 t168651)
theorem t132056_ok : checkTreeNode 11 72 11 [1,0,8,4,10,7,0,6,3,2] [] [] t132056 = true := by
  dsimp only [t132056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168651_ok]
  decide +kernel
def t132055 : CertTree := (.conflictDup 0 2 7 10)
theorem t132055_ok : checkTreeNode 11 72 11 [1,10,8,4,0,7,0,6,3,2] [] [] t132055 = true := by
  decide +kernel
def t132054 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t132054_ok : checkTreeNode 11 72 11 [1,0,8,4,0,7,0,6,3,2] [10] [] t132054 = true := by
  decide +kernel
def t132053 : CertTree := (.branch false t168648 [(2,t168649),(7,t168650)])
theorem t132053_ok : checkTreeNode 11 72 11 [1,9,0,4,8,7,6,0,3,2] [] [] t132053 = true := by
  dsimp only [t132053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168648_ok,t168649_ok,t168650_ok]
  decide +kernel
def t132052 : CertTree := (.branch false t168645 [(4,t168646),(7,t168647)])
theorem t132052_ok : checkTreeNode 11 72 11 [1,9,8,4,0,7,6,0,3,2] [] [] t132052 = true := by
  dsimp only [t132052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168645_ok,t168646_ok,t168647_ok]
  decide +kernel
def t132051 : CertTree := (.conflictDup 5 7 7 9)
theorem t132051_ok : checkTreeNode 11 72 11 [1,8,0,4,0,7,6,10,3,2] [] [] t132051 = true := by
  decide +kernel
def t132050 : CertTree := (.branch false t168642 [(2,t168643),(7,t168644)])
theorem t132050_ok : checkTreeNode 11 72 11 [1,8,0,4,10,7,6,0,3,2] [] [] t132050 = true := by
  dsimp only [t132050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168642_ok,t168643_ok,t168644_ok]
  decide +kernel
def t132049 : CertTree := (.branch false t168639 [(4,t168640),(7,t168641)])
theorem t132049_ok : checkTreeNode 11 72 11 [1,8,10,4,0,7,6,0,3,2] [] [] t132049 = true := by
  dsimp only [t132049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168639_ok,t168640_ok,t168641_ok]
  decide +kernel
def t132048 : CertTree := (.branch false t168635 [(2,t168636),(4,t168637),(7,t168638)])
theorem t132048_ok : checkTreeNode 11 72 11 [1,8,0,4,0,7,6,0,3,2] [10] [] t132048 = true := by
  dsimp only [t132048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168635_ok,t168636_ok,t168637_ok,t168638_ok]
  decide +kernel
def t132047 : CertTree := (.conflictDup 4 6 7 10)
theorem t132047_ok : checkTreeNode 11 72 11 [1,0,9,4,7,8,6,10,3,2] [] [] t132047 = true := by
  decide +kernel
def t132046 : CertTree := (.conflictDup 1 3 3 6)
theorem t132046_ok : checkTreeNode 11 72 11 [1,10,9,4,7,8,6,0,3,2] [] [] t132046 = true := by
  decide +kernel
def t132045 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132045_ok : checkTreeNode 11 72 11 [1,0,9,4,7,8,6,0,3,2] [10] [] t132045 = true := by
  decide +kernel
def t132044 : CertTree := (.advance 3 5 t168634)
theorem t132044_ok : checkTreeNode 11 72 11 [1,9,0,4,7,8,6,0,3,2] [] [] t132044 = true := by
  dsimp only [t132044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168634_ok]
  decide +kernel
def t132043 : CertTree := (.conflictDup 5 7 7 10)
theorem t132043_ok : checkTreeNode 11 72 11 [1,0,8,4,7,9,6,10,3,2] [] [] t132043 = true := by
  decide +kernel
def t132042 : CertTree := (.conflictDup 1 4 4 7)
theorem t132042_ok : checkTreeNode 11 72 11 [1,10,8,4,7,9,6,0,3,2] [] [] t132042 = true := by
  decide +kernel
def t132041 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132041_ok : checkTreeNode 11 72 11 [1,0,8,4,7,9,6,0,3,2] [10] [] t132041 = true := by
  decide +kernel
def t132040 : CertTree := (.advance 3 5 t168633)
theorem t132040_ok : checkTreeNode 11 72 11 [1,9,8,4,7,0,6,0,3,2] [] [] t132040 = true := by
  dsimp only [t132040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168633_ok]
  decide +kernel
def t132039 : CertTree := (.advance 3 5 t168632)
theorem t132039_ok : checkTreeNode 11 72 11 [1,8,0,4,7,0,6,10,3,2] [] [] t132039 = true := by
  dsimp only [t132039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168632_ok]
  decide +kernel
def t132038 : CertTree := (.advance 3 5 t168631)
theorem t132038_ok : checkTreeNode 11 72 11 [1,8,0,4,7,10,6,0,3,2] [] [] t132038 = true := by
  dsimp only [t132038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168631_ok]
  decide +kernel
def t132037 : CertTree := (.advance 3 5 t168630)
theorem t132037_ok : checkTreeNode 11 72 11 [1,8,10,4,7,0,6,0,3,2] [] [] t132037 = true := by
  dsimp only [t132037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168630_ok]
  decide +kernel
def t132036 : CertTree := (.advance 3 5 t168629)
theorem t132036_ok : checkTreeNode 11 72 11 [1,8,0,4,7,0,6,0,3,2] [10] [] t132036 = true := by
  dsimp only [t132036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168629_ok]
  decide +kernel
def t132035 : CertTree := (.conflictDup 3 5 7 9)
theorem t132035_ok : checkTreeNode 11 72 11 [1,0,7,4,9,8,6,10,3,2] [] [] t132035 = true := by
  decide +kernel
def t132034 : CertTree := (.conflictDup 1 3 4 6)
theorem t132034_ok : checkTreeNode 11 72 11 [1,10,7,4,9,8,6,0,3,2] [] [] t132034 = true := by
  decide +kernel
def t132033 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132033_ok : checkTreeNode 11 72 11 [1,0,7,4,9,8,6,0,3,2] [10] [] t132033 = true := by
  decide +kernel
def t132032 : CertTree := (.advance 2 4 t168628)
theorem t132032_ok : checkTreeNode 11 72 11 [1,9,7,4,0,8,6,0,3,2] [] [] t132032 = true := by
  dsimp only [t132032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168628_ok]
  decide +kernel
def t132031 : CertTree := (.conflictDup 5 7 7 10)
theorem t132031_ok : checkTreeNode 11 72 11 [1,0,7,4,8,9,6,10,3,2] [] [] t132031 = true := by
  decide +kernel
def t132030 : CertTree := (.conflictDup 1 3 4 6)
theorem t132030_ok : checkTreeNode 11 72 11 [1,10,7,4,8,9,6,0,3,2] [] [] t132030 = true := by
  decide +kernel
def t132029 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132029_ok : checkTreeNode 11 72 11 [1,0,7,4,8,9,6,0,3,2] [10] [] t132029 = true := by
  decide +kernel
def t132028 : CertTree := (.advance 2 4 t168627)
theorem t132028_ok : checkTreeNode 11 72 11 [1,9,7,4,8,0,6,0,3,2] [] [] t132028 = true := by
  dsimp only [t132028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168627_ok]
  decide +kernel
def t132027 : CertTree := (.conflictDup 1 3 7 10)
theorem t132027_ok : checkTreeNode 11 72 11 [1,8,7,4,0,0,6,10,3,2] [] [] t132027 = true := by
  decide +kernel
def t132026 : CertTree := (.conflictDup 0 3 5 7)
theorem t132026_ok : checkTreeNode 11 72 11 [1,8,7,4,0,10,6,0,3,2] [] [] t132026 = true := by
  decide +kernel
def t132025 : CertTree := (.advance 2 4 t168626)
theorem t132025_ok : checkTreeNode 11 72 11 [1,8,7,4,10,0,6,0,3,2] [] [] t132025 = true := by
  dsimp only [t132025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168626_ok]
  decide +kernel
def t132024 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t132024_ok : checkTreeNode 11 72 11 [1,8,7,4,0,0,6,0,3,2] [10] [] t132024 = true := by
  decide +kernel
def t132023 : CertTree := (.branch false t168623 [(2,t168624),(4,t168625)])
theorem t132023_ok : checkTreeNode 11 72 11 [1,7,0,4,0,10,6,9,3,2] [] [] t132023 = true := by
  dsimp only [t132023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168623_ok,t168624_ok,t168625_ok]
  decide +kernel
def t132022 : CertTree := (.conflictDup 3 5 7 10)
theorem t132022_ok : checkTreeNode 11 72 11 [1,7,0,4,10,0,6,9,3,2] [] [] t132022 = true := by
  decide +kernel
def t132021 : CertTree := (.conflictDup 2 4 7 10)
theorem t132021_ok : checkTreeNode 11 72 11 [1,7,10,4,0,0,6,9,3,2] [] [] t132021 = true := by
  decide +kernel
def t132020 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t132020_ok : checkTreeNode 11 72 11 [1,7,0,4,0,0,6,9,3,2] [10] [] t132020 = true := by
  decide +kernel
def t132019 : CertTree := (.conflictDup 5 7 7 10)
theorem t132019_ok : checkTreeNode 11 72 11 [1,7,0,4,0,9,6,10,3,2] [] [] t132019 = true := by
  decide +kernel
def t132018 : CertTree := (.branch false t168620 [(2,t168621),(7,t168622)])
theorem t132018_ok : checkTreeNode 11 72 11 [1,7,0,4,10,9,6,0,3,2] [] [] t132018 = true := by
  dsimp only [t132018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168620_ok,t168621_ok,t168622_ok]
  decide +kernel
def t132017 : CertTree := (.branch false t168617 [(4,t168618),(7,t168619)])
theorem t132017_ok : checkTreeNode 11 72 11 [1,7,10,4,0,9,6,0,3,2] [] [] t132017 = true := by
  dsimp only [t132017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168617_ok,t168618_ok,t168619_ok]
  decide +kernel
def t132016 : CertTree := (.branch false t168613 [(2,t168614),(4,t168615),(7,t168616)])
theorem t132016_ok : checkTreeNode 11 72 11 [1,7,0,4,0,9,6,0,3,2] [10] [] t132016 = true := by
  dsimp only [t132016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168613_ok,t168614_ok,t168615_ok,t168616_ok]
  decide +kernel
def t132015 : CertTree := (.conflictDup 3 5 7 9)
theorem t132015_ok : checkTreeNode 11 72 11 [1,7,0,4,9,0,6,10,3,2] [] [] t132015 = true := by
  decide +kernel
def t132014 : CertTree := (.branch false t168610 [(2,t168611),(7,t168612)])
theorem t132014_ok : checkTreeNode 11 72 11 [1,7,0,4,9,10,6,0,3,2] [] [] t132014 = true := by
  dsimp only [t132014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168610_ok,t168611_ok,t168612_ok]
  decide +kernel
def t132013 : CertTree := (.branch false t168607 [(5,t168608),(7,t168609)])
theorem t132013_ok : checkTreeNode 11 72 11 [1,7,10,4,9,0,6,0,3,2] [] [] t132013 = true := by
  dsimp only [t132013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168607_ok,t168608_ok,t168609_ok]
  decide +kernel
def t132012 : CertTree := (.branch false t168603 [(2,t168604),(5,t168605),(7,t168606)])
theorem t132012_ok : checkTreeNode 11 72 11 [1,7,0,4,9,0,6,0,3,2] [10] [] t132012 = true := by
  dsimp only [t132012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168603_ok,t168604_ok,t168605_ok,t168606_ok]
  decide +kernel
def t132011 : CertTree := (.conflictDup 2 4 7 9)
theorem t132011_ok : checkTreeNode 11 72 11 [1,7,9,4,0,0,6,10,3,2] [] [] t132011 = true := by
  decide +kernel
def t132010 : CertTree := (.conflictDup 1 3 5 7)
theorem t132010_ok : checkTreeNode 11 72 11 [1,7,9,4,0,10,6,0,3,2] [] [] t132010 = true := by
  decide +kernel
def t132009 : CertTree := (.branch false t168600 [(5,t168601),(7,t168602)])
theorem t132009_ok : checkTreeNode 11 72 11 [1,7,9,4,10,0,6,0,3,2] [] [] t132009 = true := by
  dsimp only [t132009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168600_ok,t168601_ok,t168602_ok]
  decide +kernel
def t132008 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t132008_ok : checkTreeNode 11 72 11 [1,7,9,4,0,0,6,0,3,2] [10] [] t132008 = true := by
  decide +kernel
def t132007 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t132007_ok : checkTreeNode 11 72 11 [1,7,0,4,0,0,6,10,3,2] [9] [] t132007 = true := by
  decide +kernel
def t132006 : CertTree := (.branch false t168596 [(2,t168597),(4,t168598),(7,t168599)])
theorem t132006_ok : checkTreeNode 11 72 11 [1,7,0,4,0,10,6,0,3,2] [9] [] t132006 = true := by
  dsimp only [t132006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168596_ok,t168597_ok,t168598_ok,t168599_ok]
  decide +kernel
def t132005 : CertTree := (.branch false t168592 [(2,t168593),(5,t168594),(7,t168595)])
theorem t132005_ok : checkTreeNode 11 72 11 [1,7,0,4,10,0,6,0,3,2] [9] [] t132005 = true := by
  dsimp only [t132005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168592_ok,t168593_ok,t168594_ok,t168595_ok]
  decide +kernel
def t132004 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t132004_ok : checkTreeNode 11 72 11 [1,7,10,4,0,0,6,0,3,2] [9] [] t132004 = true := by
  decide +kernel
def t132003 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132003_ok : checkTreeNode 11 72 11 [1,7,0,4,0,0,6,0,3,2] [10,9] [] t132003 = true := by
  decide +kernel
def t92391 : CertTree := (.branch false t132062 [(1,t132063),(2,t132064),(4,t132065)])
theorem t92391_ok : checkTreeNode 11 72 10 [1,0,0,4,0,7,8,6,3,2] [] [] t92391 = true := by
  dsimp only [t92391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132062_ok,t132063_ok,t132064_ok,t132065_ok]
  decide +kernel
def t92390 : CertTree := (.branch false t132058 [(1,t132059),(2,t132060),(6,t132061)])
theorem t92390_ok : checkTreeNode 11 72 10 [1,0,0,4,8,7,0,6,3,2] [] [] t92390 = true := by
  dsimp only [t92390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132058_ok,t132059_ok,t132060_ok,t132061_ok]
  decide +kernel
def t92389 : CertTree := (.branch false t132054 [(1,t132055),(4,t132056),(6,t132057)])
theorem t92389_ok : checkTreeNode 11 72 10 [1,0,8,4,0,7,0,6,3,2] [] [] t92389 = true := by
  dsimp only [t92389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132054_ok,t132055_ok,t132056_ok,t132057_ok]
  decide +kernel
def t92388 : CertTree := (.conflictDup 3 5 7 9)
theorem t92388_ok : checkTreeNode 11 72 10 [1,0,0,4,8,7,6,9,3,2] [] [] t92388 = true := by
  decide +kernel
def t92387 : CertTree := (.conflictDup 2 4 5 7)
theorem t92387_ok : checkTreeNode 11 72 10 [1,0,9,4,8,7,6,0,3,2] [] [] t92387 = true := by
  decide +kernel
def t92386 : CertTree := (.advance 0 2 t132053)
theorem t92386_ok : checkTreeNode 11 72 10 [1,9,0,4,8,7,6,0,3,2] [] [] t92386 = true := by
  dsimp only [t92386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132053_ok]
  decide +kernel
def t92385 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t92385_ok : checkTreeNode 11 72 10 [1,0,0,4,8,7,6,0,3,2] [9] [] t92385 = true := by
  decide +kernel
def t92384 : CertTree := (.conflictDup 2 4 7 9)
theorem t92384_ok : checkTreeNode 11 72 10 [1,0,8,4,0,7,6,9,3,2] [] [] t92384 = true := by
  decide +kernel
def t92383 : CertTree := (.conflictDup 3 5 5 7)
theorem t92383_ok : checkTreeNode 11 72 10 [1,0,8,4,9,7,6,0,3,2] [] [] t92383 = true := by
  decide +kernel
def t92382 : CertTree := (.advance 0 2 t132052)
theorem t92382_ok : checkTreeNode 11 72 10 [1,9,8,4,0,7,6,0,3,2] [] [] t92382 = true := by
  dsimp only [t92382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132052_ok]
  decide +kernel
def t92381 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92381_ok : checkTreeNode 11 72 10 [1,0,8,4,0,7,6,0,3,2] [9] [] t92381 = true := by
  decide +kernel
def t92380 : CertTree := (.branch false t132048 [(2,t132049),(4,t132050),(7,t132051)])
theorem t92380_ok : checkTreeNode 11 72 10 [1,8,0,4,0,7,6,0,3,2] [] [] t92380 = true := by
  dsimp only [t92380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132048_ok,t132049_ok,t132050_ok,t132051_ok]
  decide +kernel
def t92379 : CertTree := (.conflictDup 5 7 7 10)
theorem t92379_ok : checkTreeNode 11 72 10 [1,0,0,4,7,8,6,9,3,2] [] [] t92379 = true := by
  decide +kernel
def t92378 : CertTree := (.branch false t132045 [(1,t132046),(7,t132047)])
theorem t92378_ok : checkTreeNode 11 72 10 [1,0,9,4,7,8,6,0,3,2] [] [] t92378 = true := by
  dsimp only [t92378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132045_ok,t132046_ok,t132047_ok]
  decide +kernel
def t92377 : CertTree := (.advance 0 2 t132044)
theorem t92377_ok : checkTreeNode 11 72 10 [1,9,0,4,7,8,6,0,3,2] [] [] t92377 = true := by
  dsimp only [t92377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132044_ok]
  decide +kernel
def t92376 : CertTree := (.dual 10002 [(833,p 0x54a41c5922082),(834,p 0x54a41c58e1882),(833,p 0xa1082)] [])
theorem t92376_ok : checkTreeNode 11 72 10 [1,0,0,4,7,8,6,0,3,2] [9] [] t92376 = true := by
  decide +kernel
def t92375 : CertTree := (.conflictDup 2 4 7 9)
theorem t92375_ok : checkTreeNode 11 72 10 [1,0,8,4,7,0,6,9,3,2] [] [] t92375 = true := by
  decide +kernel
def t92374 : CertTree := (.branch false t132041 [(1,t132042),(7,t132043)])
theorem t92374_ok : checkTreeNode 11 72 10 [1,0,8,4,7,9,6,0,3,2] [] [] t92374 = true := by
  dsimp only [t92374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132041_ok,t132042_ok,t132043_ok]
  decide +kernel
def t92373 : CertTree := (.advance 0 2 t132040)
theorem t92373_ok : checkTreeNode 11 72 10 [1,9,8,4,7,0,6,0,3,2] [] [] t92373 = true := by
  dsimp only [t92373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132040_ok]
  decide +kernel
def t92372 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92372_ok : checkTreeNode 11 72 10 [1,0,8,4,7,0,6,0,3,2] [9] [] t92372 = true := by
  decide +kernel
def t92371 : CertTree := (.branch false t132036 [(2,t132037),(5,t132038),(7,t132039)])
theorem t92371_ok : checkTreeNode 11 72 10 [1,8,0,4,7,0,6,0,3,2] [] [] t92371 = true := by
  dsimp only [t92371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132036_ok,t132037_ok,t132038_ok,t132039_ok]
  decide +kernel
def t92370 : CertTree := (.conflictDup 5 7 7 10)
theorem t92370_ok : checkTreeNode 11 72 10 [1,0,7,4,0,8,6,9,3,2] [] [] t92370 = true := by
  decide +kernel
def t92369 : CertTree := (.branch false t132033 [(1,t132034),(7,t132035)])
theorem t92369_ok : checkTreeNode 11 72 10 [1,0,7,4,9,8,6,0,3,2] [] [] t92369 = true := by
  dsimp only [t92369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132033_ok,t132034_ok,t132035_ok]
  decide +kernel
def t92368 : CertTree := (.advance 0 2 t132032)
theorem t92368_ok : checkTreeNode 11 72 10 [1,9,7,4,0,8,6,0,3,2] [] [] t92368 = true := by
  dsimp only [t92368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132032_ok]
  decide +kernel
def t92367 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92367_ok : checkTreeNode 11 72 10 [1,0,7,4,0,8,6,0,3,2] [9] [] t92367 = true := by
  decide +kernel
def t92366 : CertTree := (.conflictDup 3 5 7 9)
theorem t92366_ok : checkTreeNode 11 72 10 [1,0,7,4,8,0,6,9,3,2] [] [] t92366 = true := by
  decide +kernel
def t92365 : CertTree := (.branch false t132029 [(1,t132030),(7,t132031)])
theorem t92365_ok : checkTreeNode 11 72 10 [1,0,7,4,8,9,6,0,3,2] [] [] t92365 = true := by
  dsimp only [t92365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132029_ok,t132030_ok,t132031_ok]
  decide +kernel
def t92364 : CertTree := (.advance 0 2 t132028)
theorem t92364_ok : checkTreeNode 11 72 10 [1,9,7,4,8,0,6,0,3,2] [] [] t92364 = true := by
  dsimp only [t92364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132028_ok]
  decide +kernel
def t92363 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92363_ok : checkTreeNode 11 72 10 [1,0,7,4,8,0,6,0,3,2] [9] [] t92363 = true := by
  decide +kernel
def t92362 : CertTree := (.branch false t132024 [(4,t132025),(5,t132026),(7,t132027)])
theorem t92362_ok : checkTreeNode 11 72 10 [1,8,7,4,0,0,6,0,3,2] [] [] t92362 = true := by
  dsimp only [t92362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132024_ok,t132025_ok,t132026_ok,t132027_ok]
  decide +kernel
def t92361 : CertTree := (.branch false t132020 [(2,t132021),(4,t132022),(5,t132023)])
theorem t92361_ok : checkTreeNode 11 72 10 [1,7,0,4,0,0,6,9,3,2] [] [] t92361 = true := by
  dsimp only [t92361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132020_ok,t132021_ok,t132022_ok,t132023_ok]
  decide +kernel
def t92360 : CertTree := (.branch false t132016 [(2,t132017),(4,t132018),(7,t132019)])
theorem t92360_ok : checkTreeNode 11 72 10 [1,7,0,4,0,9,6,0,3,2] [] [] t92360 = true := by
  dsimp only [t92360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132016_ok,t132017_ok,t132018_ok,t132019_ok]
  decide +kernel
def t92359 : CertTree := (.branch false t132012 [(2,t132013),(5,t132014),(7,t132015)])
theorem t92359_ok : checkTreeNode 11 72 10 [1,7,0,4,9,0,6,0,3,2] [] [] t92359 = true := by
  dsimp only [t92359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132012_ok,t132013_ok,t132014_ok,t132015_ok]
  decide +kernel
def t92358 : CertTree := (.branch false t132008 [(4,t132009),(5,t132010),(7,t132011)])
theorem t92358_ok : checkTreeNode 11 72 10 [1,7,9,4,0,0,6,0,3,2] [] [] t92358 = true := by
  dsimp only [t92358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132008_ok,t132009_ok,t132010_ok,t132011_ok]
  decide +kernel
def t92357 : CertTree := (.branch false t132003 [(2,t132004),(4,t132005),(5,t132006),(7,t132007)])
theorem t92357_ok : checkTreeNode 11 72 10 [1,7,0,4,0,0,6,0,3,2] [9] [] t92357 = true := by
  dsimp only [t92357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132003_ok,t132004_ok,t132005_ok,t132006_ok,t132007_ok]
  decide +kernel
def t55912 : CertTree := (.advance 7 9 t92391)
theorem t55912_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,8,6,3,2] [] [] t55912 = true := by
  dsimp only [t55912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92391_ok]
  decide +kernel
def t55911 : CertTree := (.advance 7 9 t92390)
theorem t55911_ok : checkTreeNode 11 72 9 [1,0,0,4,8,7,0,6,3,2] [] [] t55911 = true := by
  dsimp only [t55911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92390_ok]
  decide +kernel
def t55910 : CertTree := (.advance 7 9 t92389)
theorem t55910_ok : checkTreeNode 11 72 9 [1,0,8,4,0,7,0,6,3,2] [] [] t55910 = true := by
  dsimp only [t55910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92389_ok]
  decide +kernel
def t55909 : CertTree := (.conflictDup 0 2 7 9)
theorem t55909_ok : checkTreeNode 11 72 9 [1,8,0,4,0,7,0,6,3,2] [] [] t55909 = true := by
  decide +kernel
def t55908 : CertTree := (.dual 8 [(1,p 0x2a49cc3462904922082),(1,p 0x39ce34629048a1082)] [])
theorem t55908_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,0,6,3,2] [8] [] t55908 = true := by
  decide +kernel
def t55907 : CertTree := (.conflictDup 5 7 7 10)
theorem t55907_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,6,8,3,2] [] [] t55907 = true := by
  decide +kernel
def t55906 : CertTree := (.branch false t92385 [(1,t92386),(2,t92387),(7,t92388)])
theorem t55906_ok : checkTreeNode 11 72 9 [1,0,0,4,8,7,6,0,3,2] [] [] t55906 = true := by
  dsimp only [t55906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92385_ok,t92386_ok,t92387_ok,t92388_ok]
  decide +kernel
def t55905 : CertTree := (.branch false t92381 [(1,t92382),(4,t92383),(7,t92384)])
theorem t55905_ok : checkTreeNode 11 72 9 [1,0,8,4,0,7,6,0,3,2] [] [] t55905 = true := by
  dsimp only [t55905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92381_ok,t92382_ok,t92383_ok,t92384_ok]
  decide +kernel
def t55904 : CertTree := (.advance 0 2 t92380)
theorem t55904_ok : checkTreeNode 11 72 9 [1,8,0,4,0,7,6,0,3,2] [] [] t55904 = true := by
  dsimp only [t55904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92380_ok]
  decide +kernel
def t55903 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c72905922082)] [])
theorem t55903_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,6,0,3,2] [8] [] t55903 = true := by
  decide +kernel
def t55902 : CertTree := (.conflictDup 3 5 7 9)
theorem t55902_ok : checkTreeNode 11 72 9 [1,0,0,4,7,0,6,8,3,2] [] [] t55902 = true := by
  decide +kernel
def t55901 : CertTree := (.branch false t92376 [(1,t92377),(2,t92378),(7,t92379)])
theorem t55901_ok : checkTreeNode 11 72 9 [1,0,0,4,7,8,6,0,3,2] [] [] t55901 = true := by
  dsimp only [t55901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92376_ok,t92377_ok,t92378_ok,t92379_ok]
  decide +kernel
def t55900 : CertTree := (.branch false t92372 [(1,t92373),(5,t92374),(7,t92375)])
theorem t55900_ok : checkTreeNode 11 72 9 [1,0,8,4,7,0,6,0,3,2] [] [] t55900 = true := by
  dsimp only [t55900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92372_ok,t92373_ok,t92374_ok,t92375_ok]
  decide +kernel
def t55899 : CertTree := (.advance 0 2 t92371)
theorem t55899_ok : checkTreeNode 11 72 9 [1,8,0,4,7,0,6,0,3,2] [] [] t55899 = true := by
  dsimp only [t55899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92371_ok]
  decide +kernel
def t55898 : CertTree := (.dual 80 [(2,p 0x54a41c88e62873105922082),(8,p 0x54a41c78e62873105922082),(2,p 0x54a41c78e628731058e1882),(3,p 0x4a1018c60a1082),(3,p 0x18c60a1082)] [])
theorem t55898_ok : checkTreeNode 11 72 9 [1,0,0,4,7,0,6,0,3,2] [8] [] t55898 = true := by
  decide +kernel
def t55897 : CertTree := (.conflictDup 2 4 7 9)
theorem t55897_ok : checkTreeNode 11 72 9 [1,0,7,4,0,0,6,8,3,2] [] [] t55897 = true := by
  decide +kernel
def t55896 : CertTree := (.branch false t92367 [(1,t92368),(4,t92369),(7,t92370)])
theorem t55896_ok : checkTreeNode 11 72 9 [1,0,7,4,0,8,6,0,3,2] [] [] t55896 = true := by
  dsimp only [t55896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92367_ok,t92368_ok,t92369_ok,t92370_ok]
  decide +kernel
def t55895 : CertTree := (.branch false t92363 [(1,t92364),(5,t92365),(7,t92366)])
theorem t55895_ok : checkTreeNode 11 72 9 [1,0,7,4,8,0,6,0,3,2] [] [] t55895 = true := by
  dsimp only [t55895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92363_ok,t92364_ok,t92365_ok,t92366_ok]
  decide +kernel
def t55894 : CertTree := (.advance 0 2 t92362)
theorem t55894_ok : checkTreeNode 11 72 9 [1,8,7,4,0,0,6,0,3,2] [] [] t55894 = true := by
  dsimp only [t55894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92362_ok]
  decide +kernel
def t55893 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a3162082),(666,p 0x54a41c89e394814a3122082),(1334,p 0x1084)] [])
theorem t55893_ok : checkTreeNode 11 72 9 [1,0,7,4,0,0,6,0,3,2] [8] [] t55893 = true := by
  decide +kernel
def t55892 : CertTree := (.branch false t92357 [(2,t92358),(4,t92359),(5,t92360),(7,t92361)])
theorem t55892_ok : checkTreeNode 11 72 9 [1,7,0,4,0,0,6,0,3,2] [] [] t55892 = true := by
  dsimp only [t55892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92357_ok,t92358_ok,t92359_ok,t92360_ok,t92361_ok]
  decide +kernel
def t28869 : CertTree := (.dual 8 [(1,p 0x5511cc51a5922082),(1,p 0x3cd18c51238a1082)] [])
theorem t28869_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,0,7,3,2] [6] [] t28869 = true := by
  decide +kernel
def t28868 : CertTree := (.dual 10002 [(1667,p 0xa94838f1cc51a58e1882),(1666,p 0x18c61238a1082)] [])
theorem t28868_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,7,0,3,2] [6] [] t28868 = true := by
  decide +kernel
def t28867 : CertTree := (.dual 10000 [(769,p 0xaa639cc1ce51a58e1882),(385,p 0xaa639cc1ce51a48e1882),(769,p 0xa9e39cc1ce51a48e1882),(385,p 0xa9e39cc1ce51638e1882),(384,p 0x4cf1ce61638a1082)] [])
theorem t28867_ok : checkTreeNode 11 72 8 [1,0,0,0,4,7,0,0,3,2] [6] [] t28867 = true := by
  decide +kernel
def t28866 : CertTree := (.dual 10004 [(455,p 0xaaa78e62873106962882),(909,p 0xaaa78e628631058e1882),(606,p 0x54f34631438a1082),(303,p 0xf34631438a1082),(454,p 0xf18c60a1082)] [])
theorem t28866_ok : checkTreeNode 11 72 8 [1,0,0,7,4,0,0,0,3,2] [6] [] t28866 = true := by
  decide +kernel
def t28865 : CertTree := (.dual 10000 [(161,p 0xaaa78e628d1483122082),(807,p 0xaa678e628d14830e1882),(161,p 0xaa678e628b14830e1882),(806,p 0xaa278e628b14830e1882),(323,p 0x2a79e318a14840e1882),(323,p 0x1e318c10840a1082)] [])
theorem t28865_ok : checkTreeNode 11 72 8 [1,0,7,0,4,0,0,0,3,2] [6] [] t28865 = true := by
  decide +kernel
def t28864 : CertTree := (.dual 4 [(1,p 0xa9e68c628b1c318818c2),(1,p 0x113cd18c51618c6),(2,p 0x39ce)] [])
theorem t28864_ok : checkTreeNode 11 72 8 [1,7,0,0,4,0,0,0,3,2] [6] [] t28864 = true := by
  decide +kernel
def t28863 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t28863_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,0,0,3,2] [7,6] [] t28863 = true := by
  decide +kernel
def t28862 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t28862_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,7,6,3,2] [] [] t28862 = true := by
  decide +kernel
def t28861 : CertTree := (.branch false t55908 [(1,t55909),(2,t55910),(4,t55911),(6,t55912)])
theorem t28861_ok : checkTreeNode 11 72 8 [1,0,0,4,0,7,0,6,3,2] [] [] t28861 = true := by
  dsimp only [t28861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55908_ok,t55909_ok,t55910_ok,t55911_ok,t55912_ok]
  decide +kernel
def t28860 : CertTree := (.conflictDup 3 5 7 10)
theorem t28860_ok : checkTreeNode 11 72 8 [1,0,0,4,7,0,0,6,3,2] [] [] t28860 = true := by
  decide +kernel
def t28859 : CertTree := (.conflictDup 2 4 7 10)
theorem t28859_ok : checkTreeNode 11 72 8 [1,0,7,4,0,0,0,6,3,2] [] [] t28859 = true := by
  decide +kernel
def t28858 : CertTree := (.dual 1 [(1,p 0xf34529418c6)] [])
theorem t28858_ok : checkTreeNode 11 72 8 [1,7,0,4,0,0,0,6,3,2] [] [] t28858 = true := by
  decide +kernel
def t28857 : CertTree := (.dual 10004 [(78,p 0x5554c929069a2882),(310,p 0x5533c62905922082),(620,p 0x5533462905922082),(310,p 0x5513462905922082),(232,p 0x3cd34629048a1082),(698,p 0x34b14a40a1082)] [])
theorem t28857_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,0,6,3,2] [7] [] t28857 = true := by
  decide +kernel
def t28856 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t28856_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,6,7,3,2] [] [] t28856 = true := by
  decide +kernel
def t28855 : CertTree := (.branch false t55903 [(1,t55904),(2,t55905),(4,t55906),(7,t55907)])
theorem t28855_ok : checkTreeNode 11 72 8 [1,0,0,4,0,7,6,0,3,2] [] [] t28855 = true := by
  dsimp only [t28855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55903_ok,t55904_ok,t55905_ok,t55906_ok,t55907_ok]
  decide +kernel
def t28854 : CertTree := (.branch false t55898 [(1,t55899),(2,t55900),(5,t55901),(7,t55902)])
theorem t28854_ok : checkTreeNode 11 72 8 [1,0,0,4,7,0,6,0,3,2] [] [] t28854 = true := by
  dsimp only [t28854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55898_ok,t55899_ok,t55900_ok,t55901_ok,t55902_ok]
  decide +kernel
def t28853 : CertTree := (.branch false t55893 [(1,t55894),(4,t55895),(5,t55896),(7,t55897)])
theorem t28853_ok : checkTreeNode 11 72 8 [1,0,7,4,0,0,6,0,3,2] [] [] t28853 = true := by
  dsimp only [t28853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55893_ok,t55894_ok,t55895_ok,t55896_ok,t55897_ok]
  decide +kernel
def t28852 : CertTree := (.advance 0 2 t55892)
theorem t28852_ok : checkTreeNode 11 72 8 [1,7,0,4,0,0,6,0,3,2] [] [] t28852 = true := by
  dsimp only [t28852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55892_ok]
  decide +kernel
def t28851 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t28851_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,6,0,3,2] [7] [] t28851 = true := by
  decide +kernel
def t12060 : CertTree := (.branch false t28863 [(1,t28864),(2,t28865),(3,t28866),(5,t28867),(6,t28868),(7,t28869)])
theorem t12060_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,0,3,2] [6] [] t12060 = true := by
  dsimp only [t12060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28863_ok,t28864_ok,t28865_ok,t28866_ok,t28867_ok,t28868_ok,t28869_ok]
  decide +kernel
def t12059 : CertTree := (.branch false t28857 [(1,t28858),(2,t28859),(4,t28860),(5,t28861),(6,t28862)])
theorem t12059_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,6,3,2] [] [] t12059 = true := by
  dsimp only [t12059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28857_ok,t28858_ok,t28859_ok,t28860_ok,t28861_ok,t28862_ok]
  decide +kernel
def t12058 : CertTree := (.branch false t28851 [(1,t28852),(2,t28853),(4,t28854),(5,t28855),(7,t28856)])
theorem t12058_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,6,0,3,2] [] [] t12058 = true := by
  dsimp only [t12058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28851_ok,t28852_ok,t28853_ok,t28854_ok,t28855_ok,t28856_ok]
  decide +kernel
end Pure11L72
