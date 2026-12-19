import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203521 : CertTree := (.conflictDup 4 6 7 10)
theorem t203521_ok : checkTreeNode 11 72 13 [5,8,1,0,11,7,3,12,2,4] [] [] t203521 = true := by
  decide +kernel
def t203520 : CertTree := (.conflictDup 1 4 4 7)
theorem t203520_ok : checkTreeNode 11 72 13 [5,8,1,12,11,7,3,0,2,4] [] [] t203520 = true := by
  decide +kernel
def t203519 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203519_ok : checkTreeNode 11 72 13 [5,8,1,0,11,7,3,0,2,4] [12] [] t203519 = true := by
  decide +kernel
def t177521 : CertTree := (.conflictDup 0 2 7 9)
theorem t177521_ok : checkTreeNode 11 72 12 [5,8,1,0,0,7,3,11,2,4] [] [] t177521 = true := by
  decide +kernel
def t177520 : CertTree := (.branch false t203519 [(3,t203520),(7,t203521)])
theorem t177520_ok : checkTreeNode 11 72 12 [5,8,1,0,11,7,3,0,2,4] [] [] t177520 = true := by
  dsimp only [t177520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203519_ok,t203520_ok,t203521_ok]
  decide +kernel
def t177519 : CertTree := (.dual 10000 [(3333,p 0x4c841c294a),(6667,p 0x294a)] [])
theorem t177519_ok : checkTreeNode 11 72 12 [5,8,1,11,0,7,3,0,2,4] [] [] t177519 = true := by
  decide +kernel
def t177518 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177518_ok : checkTreeNode 11 72 12 [5,8,1,0,0,7,3,0,2,4] [11] [] t177518 = true := by
  decide +kernel
def t143313 : CertTree := (.branch false t177518 [(3,t177519),(4,t177520),(7,t177521)])
theorem t143313_ok : checkTreeNode 11 72 11 [5,8,1,0,0,7,3,0,2,4] [] [] t143313 = true := by
  dsimp only [t143313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177518_ok,t177519_ok,t177520_ok,t177521_ok]
  decide +kernel
def t143312 : CertTree := (.conflictDup 0 2 6 8)
theorem t143312_ok : checkTreeNode 11 72 11 [5,8,1,0,7,0,3,10,2,4] [] [] t143312 = true := by
  decide +kernel
def t143311 : CertTree := (.conflictDup 0 2 5 7)
theorem t143311_ok : checkTreeNode 11 72 11 [5,8,1,0,7,10,3,0,2,4] [] [] t143311 = true := by
  decide +kernel
def t143310 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t143310_ok : checkTreeNode 11 72 11 [5,8,1,10,7,0,3,0,2,4] [] [] t143310 = true := by
  decide +kernel
def t143309 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143309_ok : checkTreeNode 11 72 11 [5,8,1,0,7,0,3,0,2,4] [10] [] t143309 = true := by
  decide +kernel
def t143308 : CertTree := (.conflictDup 0 2 7 9)
theorem t143308_ok : checkTreeNode 11 72 11 [5,7,1,0,9,0,3,10,2,4] [] [] t143308 = true := by
  decide +kernel
def t143307 : CertTree := (.conflictDup 0 3 5 7)
theorem t143307_ok : checkTreeNode 11 72 11 [5,7,1,0,9,10,3,0,2,4] [] [] t143307 = true := by
  decide +kernel
def t143306 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t143306_ok : checkTreeNode 11 72 11 [5,7,1,10,9,0,3,0,2,4] [] [] t143306 = true := by
  decide +kernel
def t143305 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143305_ok : checkTreeNode 11 72 11 [5,7,1,0,9,0,3,0,2,4] [10] [] t143305 = true := by
  decide +kernel
def t143304 : CertTree := (.conflictDup 4 7 7 10)
theorem t143304_ok : checkTreeNode 11 72 11 [4,0,1,0,8,6,3,10,2,5] [] [] t143304 = true := by
  decide +kernel
def t143303 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143303_ok : checkTreeNode 11 72 11 [4,0,1,10,8,6,3,0,2,5] [] [] t143303 = true := by
  decide +kernel
def t143302 : CertTree := (.conflictDup 0 2 4 6)
theorem t143302_ok : checkTreeNode 11 72 11 [4,10,1,0,8,6,3,0,2,5] [] [] t143302 = true := by
  decide +kernel
def t143301 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143301_ok : checkTreeNode 11 72 11 [4,0,1,0,8,6,3,0,2,5] [10] [] t143301 = true := by
  decide +kernel
def t143300 : CertTree := (.conflictDup 0 2 7 9)
theorem t143300_ok : checkTreeNode 11 72 11 [4,8,1,0,6,0,3,10,2,5] [] [] t143300 = true := by
  decide +kernel
def t143299 : CertTree := (.conflictDup 0 3 5 7)
theorem t143299_ok : checkTreeNode 11 72 11 [4,8,1,0,6,10,3,0,2,5] [] [] t143299 = true := by
  decide +kernel
def t143298 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t143298_ok : checkTreeNode 11 72 11 [4,8,1,10,6,0,3,0,2,5] [] [] t143298 = true := by
  decide +kernel
def t143297 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143297_ok : checkTreeNode 11 72 11 [4,8,1,0,6,0,3,0,2,5] [10] [] t143297 = true := by
  decide +kernel
def t103949 : CertTree := (.conflictDup 4 6 7 10)
theorem t103949_ok : checkTreeNode 11 72 10 [5,0,1,0,8,7,3,9,2,4] [] [] t103949 = true := by
  decide +kernel
def t103948 : CertTree := (.conflictDup 2 4 5 7)
theorem t103948_ok : checkTreeNode 11 72 10 [5,0,1,9,8,7,3,0,2,4] [] [] t103948 = true := by
  decide +kernel
def t103947 : CertTree := (.conflictDup 1 3 5 7)
theorem t103947_ok : checkTreeNode 11 72 10 [5,9,1,0,8,7,3,0,2,4] [] [] t103947 = true := by
  decide +kernel
def t103946 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103946_ok : checkTreeNode 11 72 10 [5,0,1,0,8,7,3,0,2,4] [9] [] t103946 = true := by
  decide +kernel
def t103945 : CertTree := (.advance 5 7 t143313)
theorem t103945_ok : checkTreeNode 11 72 10 [5,8,1,0,0,7,3,0,2,4] [] [] t103945 = true := by
  dsimp only [t103945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143313_ok]
  decide +kernel
def t103944 : CertTree := (.conflictDup 4 6 7 10)
theorem t103944_ok : checkTreeNode 11 72 10 [5,0,1,0,7,8,3,9,2,4] [] [] t103944 = true := by
  decide +kernel
def t103943 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103943_ok : checkTreeNode 11 72 10 [5,0,1,9,7,8,3,0,2,4] [] [] t103943 = true := by
  decide +kernel
def t103942 : CertTree := (.conflictDup 0 3 4 6)
theorem t103942_ok : checkTreeNode 11 72 10 [5,9,1,0,7,8,3,0,2,4] [] [] t103942 = true := by
  decide +kernel
def t103941 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103941_ok : checkTreeNode 11 72 10 [5,0,1,0,7,8,3,0,2,4] [9] [] t103941 = true := by
  decide +kernel
def t103940 : CertTree := (.branch false t143309 [(3,t143310),(5,t143311),(7,t143312)])
theorem t103940_ok : checkTreeNode 11 72 10 [5,8,1,0,7,0,3,0,2,4] [] [] t103940 = true := by
  dsimp only [t103940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143309_ok,t143310_ok,t143311_ok,t143312_ok]
  decide +kernel
def t103939 : CertTree := (.conflictDup 0 2 6 8)
theorem t103939_ok : checkTreeNode 11 72 10 [5,7,1,0,0,0,3,9,2,4] [] [] t103939 = true := by
  decide +kernel
def t103938 : CertTree := (.conflictDup 0 2 5 7)
theorem t103938_ok : checkTreeNode 11 72 10 [5,7,1,0,0,9,3,0,2,4] [] [] t103938 = true := by
  decide +kernel
def t103937 : CertTree := (.branch false t143305 [(3,t143306),(5,t143307),(7,t143308)])
theorem t103937_ok : checkTreeNode 11 72 10 [5,7,1,0,9,0,3,0,2,4] [] [] t103937 = true := by
  dsimp only [t103937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143305_ok,t143306_ok,t143307_ok,t143308_ok]
  decide +kernel
def t103936 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t103936_ok : checkTreeNode 11 72 10 [5,7,1,9,0,0,3,0,2,4] [] [] t103936 = true := by
  decide +kernel
def t103935 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t103935_ok : checkTreeNode 11 72 10 [5,7,1,0,0,0,3,0,2,4] [9] [] t103935 = true := by
  decide +kernel
def t103934 : CertTree := (.branch false t143301 [(1,t143302),(3,t143303),(7,t143304)])
theorem t103934_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,3,0,2,5] [] [] t103934 = true := by
  dsimp only [t103934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143301_ok,t143302_ok,t143303_ok,t143304_ok]
  decide +kernel
def t103933 : CertTree := (.conflictDup 5 7 7 9)
theorem t103933_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,3,9,2,5] [] [] t103933 = true := by
  decide +kernel
def t103932 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103932_ok : checkTreeNode 11 72 10 [4,0,1,9,6,8,3,0,2,5] [] [] t103932 = true := by
  decide +kernel
def t103931 : CertTree := (.conflictDup 0 3 4 6)
theorem t103931_ok : checkTreeNode 11 72 10 [4,9,1,0,6,8,3,0,2,5] [] [] t103931 = true := by
  decide +kernel
def t103930 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103930_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,3,0,2,5] [9] [] t103930 = true := by
  decide +kernel
def t103929 : CertTree := (.branch false t143297 [(3,t143298),(5,t143299),(7,t143300)])
theorem t103929_ok : checkTreeNode 11 72 10 [4,8,1,0,6,0,3,0,2,5] [] [] t103929 = true := by
  dsimp only [t103929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143297_ok,t143298_ok,t143299_ok,t143300_ok]
  decide +kernel
def t64918 : CertTree := (.conflictDup 5 7 7 9)
theorem t64918_ok : checkTreeNode 11 72 9 [5,0,1,0,0,7,3,8,2,4] [] [] t64918 = true := by
  decide +kernel
def t64917 : CertTree := (.branch false t103946 [(1,t103947),(3,t103948),(7,t103949)])
theorem t64917_ok : checkTreeNode 11 72 9 [5,0,1,0,8,7,3,0,2,4] [] [] t64917 = true := by
  dsimp only [t64917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103946_ok,t103947_ok,t103948_ok,t103949_ok]
  decide +kernel
def t64916 : CertTree := (.dual 50 [(2,p 0x2a520e29061e39481ca31a2082),(4,p 0x2a520e25061e314818a3122082),(5,p 0x1884)] [])
theorem t64916_ok : checkTreeNode 11 72 9 [5,0,1,8,0,7,3,0,2,4] [] [] t64916 = true := by
  decide +kernel
def t64915 : CertTree := (.advance 1 3 t103945)
theorem t64915_ok : checkTreeNode 11 72 9 [5,8,1,0,0,7,3,0,2,4] [] [] t64915 = true := by
  dsimp only [t64915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103945_ok]
  decide +kernel
def t64914 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64914_ok : checkTreeNode 11 72 9 [5,0,1,0,0,7,3,0,2,4] [8] [] t64914 = true := by
  decide +kernel
def t64913 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64913_ok : checkTreeNode 11 72 9 [5,0,1,0,7,0,3,8,2,4] [] [] t64913 = true := by
  decide +kernel
def t64912 : CertTree := (.branch false t103941 [(1,t103942),(3,t103943),(7,t103944)])
theorem t64912_ok : checkTreeNode 11 72 9 [5,0,1,0,7,8,3,0,2,4] [] [] t64912 = true := by
  dsimp only [t64912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103941_ok,t103942_ok,t103943_ok,t103944_ok]
  decide +kernel
def t64911 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64911_ok : checkTreeNode 11 72 9 [5,0,1,8,7,0,3,0,2,4] [] [] t64911 = true := by
  decide +kernel
def t64910 : CertTree := (.advance 1 3 t103940)
theorem t64910_ok : checkTreeNode 11 72 9 [5,8,1,0,7,0,3,0,2,4] [] [] t64910 = true := by
  dsimp only [t64910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103940_ok]
  decide +kernel
def t64909 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64909_ok : checkTreeNode 11 72 9 [5,0,1,0,7,0,3,0,2,4] [8] [] t64909 = true := by
  decide +kernel
def t64908 : CertTree := (.branch false t103935 [(3,t103936),(4,t103937),(5,t103938),(7,t103939)])
theorem t64908_ok : checkTreeNode 11 72 9 [5,7,1,0,0,0,3,0,2,4] [] [] t64908 = true := by
  dsimp only [t64908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103935_ok,t103936_ok,t103937_ok,t103938_ok,t103939_ok]
  decide +kernel
def t64907 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64907_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,3,8,2,5] [] [] t64907 = true := by
  decide +kernel
def t64906 : CertTree := (.advance 5 7 t103934)
theorem t64906_ok : checkTreeNode 11 72 9 [4,0,1,0,8,6,3,0,2,5] [] [] t64906 = true := by
  dsimp only [t64906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103934_ok]
  decide +kernel
def t64905 : CertTree := (.conflictDup 2 4 5 7)
theorem t64905_ok : checkTreeNode 11 72 9 [4,0,1,8,0,6,3,0,2,5] [] [] t64905 = true := by
  decide +kernel
def t64904 : CertTree := (.conflictDup 1 3 5 7)
theorem t64904_ok : checkTreeNode 11 72 9 [4,8,1,0,0,6,3,0,2,5] [] [] t64904 = true := by
  decide +kernel
def t64903 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64903_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,3,0,2,5] [8] [] t64903 = true := by
  decide +kernel
def t64902 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64902_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,3,8,2,5] [] [] t64902 = true := by
  decide +kernel
def t64901 : CertTree := (.branch false t103930 [(1,t103931),(3,t103932),(7,t103933)])
theorem t64901_ok : checkTreeNode 11 72 9 [4,0,1,0,6,8,3,0,2,5] [] [] t64901 = true := by
  dsimp only [t64901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103930_ok,t103931_ok,t103932_ok,t103933_ok]
  decide +kernel
def t64900 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64900_ok : checkTreeNode 11 72 9 [4,0,1,8,6,0,3,0,2,5] [] [] t64900 = true := by
  decide +kernel
def t64899 : CertTree := (.advance 1 3 t103929)
theorem t64899_ok : checkTreeNode 11 72 9 [4,8,1,0,6,0,3,0,2,5] [] [] t64899 = true := by
  dsimp only [t64899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103929_ok]
  decide +kernel
def t64898 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64898_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,3,0,2,5] [8] [] t64898 = true := by
  decide +kernel
def t33962 : CertTree := (.dual 30 [(1,p 0x1544f1883162882),(2,p 0x113cd1483122082),(2,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t33962_ok : checkTreeNode 11 72 8 [5,0,1,0,0,0,3,7,2,4] [] [] t33962 = true := by
  decide +kernel
def t33961 : CertTree := (.branch false t64914 [(1,t64915),(3,t64916),(4,t64917),(7,t64918)])
theorem t33961_ok : checkTreeNode 11 72 8 [5,0,1,0,0,7,3,0,2,4] [] [] t33961 = true := by
  dsimp only [t33961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64914_ok,t64915_ok,t64916_ok,t64917_ok,t64918_ok]
  decide +kernel
def t33960 : CertTree := (.branch false t64909 [(1,t64910),(3,t64911),(5,t64912),(7,t64913)])
theorem t33960_ok : checkTreeNode 11 72 8 [5,0,1,0,7,0,3,0,2,4] [] [] t33960 = true := by
  dsimp only [t33960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64909_ok,t64910_ok,t64911_ok,t64912_ok,t64913_ok]
  decide +kernel
def t33959 : CertTree := (.dual 9997 [(116,p 0x54a41ca9e39481ca3162882),(349,p 0x54a41ca9e39481ca3162082),(116,p 0x54a41c99e39481ca3162082),(814,p 0x54a41c79e294814a3122082),(465,p 0x63181884)] [])
theorem t33959_ok : checkTreeNode 11 72 8 [5,0,1,7,0,0,3,0,2,4] [] [] t33959 = true := by
  decide +kernel
def t33958 : CertTree := (.advance 1 3 t64908)
theorem t33958_ok : checkTreeNode 11 72 8 [5,7,1,0,0,0,3,0,2,4] [] [] t33958 = true := by
  dsimp only [t33958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64908_ok]
  decide +kernel
def t33957 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t33957_ok : checkTreeNode 11 72 8 [5,0,1,0,0,0,3,0,2,4] [7] [] t33957 = true := by
  decide +kernel
def t33956 : CertTree := (.branch false t64903 [(1,t64904),(3,t64905),(4,t64906),(7,t64907)])
theorem t33956_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,3,0,2,5] [] [] t33956 = true := by
  dsimp only [t33956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64903_ok,t64904_ok,t64905_ok,t64906_ok,t64907_ok]
  decide +kernel
def t33955 : CertTree := (.branch false t64898 [(1,t64899),(3,t64900),(5,t64901),(7,t64902)])
theorem t33955_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,3,0,2,5] [] [] t33955 = true := by
  dsimp only [t33955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64898_ok,t64899_ok,t64900_ok,t64901_ok,t64902_ok]
  decide +kernel
def t33954 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33954_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,3,7,2,6] [] [] t33954 = true := by
  decide +kernel
def t33953 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082),(2,p 0x1884)] [])
theorem t33953_ok : checkTreeNode 11 72 8 [4,0,1,0,5,7,3,0,2,6] [] [] t33953 = true := by
  decide +kernel
def t33952 : CertTree := (.conflictDup 2 4 8 10)
theorem t33952_ok : checkTreeNode 11 72 8 [4,0,1,7,5,0,3,0,2,6] [] [] t33952 = true := by
  decide +kernel
def t33951 : CertTree := (.conflictDup 1 3 8 10)
theorem t33951_ok : checkTreeNode 11 72 8 [4,7,1,0,5,0,3,0,2,6] [] [] t33951 = true := by
  decide +kernel
def t33950 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33950_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,3,0,2,6] [7] [] t33950 = true := by
  decide +kernel
def t15051 : CertTree := (.branch false t33957 [(1,t33958),(3,t33959),(4,t33960),(5,t33961),(7,t33962)])
theorem t15051_ok : checkTreeNode 11 72 7 [5,0,1,0,0,0,3,0,2,4] [] [] t15051 = true := by
  dsimp only [t15051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33957_ok,t33958_ok,t33959_ok,t33960_ok,t33961_ok,t33962_ok]
  decide +kernel
def t15050 : CertTree := (.dual 30 [(1,p 0x1544f1883162882),(2,p 0x113cd1483122082),(2,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t15050_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,3,6,2,5] [] [] t15050 = true := by
  decide +kernel
def t15049 : CertTree := (.advance 8 10 t33956)
theorem t15049_ok : checkTreeNode 11 72 7 [4,0,1,0,0,6,3,0,2,5] [] [] t15049 = true := by
  dsimp only [t15049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33956_ok]
  decide +kernel
def t15048 : CertTree := (.advance 8 10 t33955)
theorem t15048_ok : checkTreeNode 11 72 7 [4,0,1,0,6,0,3,0,2,5] [] [] t15048 = true := by
  dsimp only [t15048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33955_ok]
  decide +kernel
def t15047 : CertTree := (.conflictDup 2 4 8 10)
theorem t15047_ok : checkTreeNode 11 72 7 [4,0,1,6,0,0,3,0,2,5] [] [] t15047 = true := by
  decide +kernel
def t15046 : CertTree := (.conflictDup 1 3 8 10)
theorem t15046_ok : checkTreeNode 11 72 7 [4,6,1,0,0,0,3,0,2,5] [] [] t15046 = true := by
  decide +kernel
def t15045 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t15045_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,3,0,2,5] [6] [] t15045 = true := by
  decide +kernel
def t15044 : CertTree := (.conflictDup 5 7 8 10)
theorem t15044_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,3,0,2,6] [] [] t15044 = true := by
  decide +kernel
def t15043 : CertTree := (.conflictDup 5 7 7 9)
theorem t15043_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,3,6,2,0] [] [] t15043 = true := by
  decide +kernel
def t15042 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t15042_ok : checkTreeNode 11 72 7 [4,0,1,0,6,5,3,0,2,0] [] [] t15042 = true := by
  decide +kernel
def t15041 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394818a3162882),(2,p 0x1529492a520e21061e314814a3122082),(2,p 0x15294914840d14a40e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t15041_ok : checkTreeNode 11 72 7 [4,0,1,6,0,5,3,0,2,0] [] [] t15041 = true := by
  decide +kernel
def t15040 : CertTree := (.dual 4 [(1,p 0x54a524992838f2c420c2104),(2,p 0x5294)] [])
theorem t15040_ok : checkTreeNode 11 72 7 [4,6,1,0,0,5,3,0,2,0] [] [] t15040 = true := by
  decide +kernel
def t15039 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t15039_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,3,0,2,0] [6] [] t15039 = true := by
  decide +kernel
def t15038 : CertTree := (.branch false t33950 [(1,t33951),(3,t33952),(5,t33953),(7,t33954)])
theorem t15038_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,3,0,2,6] [] [] t15038 = true := by
  dsimp only [t15038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33950_ok,t33951_ok,t33952_ok,t33953_ok,t33954_ok]
  decide +kernel
def t15037 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f1883162882),(2,p 0x15294914a40a51c88e628d1483122082),(2,p 0x2a529229481e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t15037_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,3,6,2,0] [] [] t15037 = true := by
  decide +kernel
def t15036 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t15036_ok : checkTreeNode 11 72 7 [4,0,1,0,5,6,3,0,2,0] [] [] t15036 = true := by
  decide +kernel
def t15035 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t15035_ok : checkTreeNode 11 72 7 [4,0,1,6,5,0,3,0,2,0] [] [] t15035 = true := by
  decide +kernel
def t15034 : CertTree := (.dual 5 [(1,p 0xa94a49525071e398a2c520c2104),(1,p 0x54a524318c)] [])
theorem t15034_ok : checkTreeNode 11 72 7 [4,6,1,0,5,0,3,0,2,0] [] [] t15034 = true := by
  decide +kernel
def t15033 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t15033_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,3,0,2,0] [6] [] t15033 = true := by
  decide +kernel
def t5131 : CertTree := (.dual 30 [(1,p 0x2a89e31062cb),(2,p 0x2279a2906249),(2,p 0x79a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t5131_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,3,5,2,4] [] [] t5131 = true := by
  decide +kernel
def t5130 : CertTree := (.dual 20 [(1,p 0xa94838a41899e3906349),(1,p 0xa94838a41879a3106249),(3,p 0x1c3),(9,p 0x3)] [])
theorem t5130_ok : checkTreeNode 11 72 6 [0,0,1,0,0,5,3,0,2,4] [] [] t5130 = true := by
  decide +kernel
def t5129 : CertTree := (.dual 9999 [(294,p 0xa94839528c51e390634b),(294,p 0xa94839520c51e31062cb),(588,p 0xa94838f1cc5162906247),(1030,p 0x1c3),(4265,p 0x3)] [])
theorem t5129_ok : checkTreeNode 11 72 6 [0,0,1,0,5,0,3,0,2,4] [] [] t5129 = true := by
  decide +kernel
def t5128 : CertTree := (.conflictDup 2 4 8 10)
theorem t5128_ok : checkTreeNode 11 72 6 [0,0,1,5,0,0,3,0,2,4] [] [] t5128 = true := by
  decide +kernel
def t5127 : CertTree := (.conflictDup 1 3 8 10)
theorem t5127_ok : checkTreeNode 11 72 6 [0,5,1,0,0,0,3,0,2,4] [] [] t5127 = true := by
  decide +kernel
def t5126 : CertTree := (.advance 8 10 t15051)
theorem t5126_ok : checkTreeNode 11 72 6 [5,0,1,0,0,0,3,0,2,4] [] [] t5126 = true := by
  dsimp only [t5126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15051_ok]
  decide +kernel
def t5125 : CertTree := (.dual 30 [(1,p 0x1529072a89e31062cb),(2,p 0x1529072279a2906249),(2,p 0xa42079a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t5125_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,3,0,2,4] [5] [] t5125 = true := by
  decide +kernel
def t5124 : CertTree := (.branch false t15045 [(1,t15046),(3,t15047),(4,t15048),(5,t15049),(7,t15050)])
theorem t5124_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,3,0,2,5] [] [] t5124 = true := by
  dsimp only [t5124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15045_ok,t15046_ok,t15047_ok,t15048_ok,t15049_ok,t15050_ok]
  decide +kernel
def t5123 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f1883162882),(2,p 0x2a5292294814a3913cd1483122082),(2,p 0x54a52452903cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t5123_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,3,5,2,0] [] [] t5123 = true := by
  decide +kernel
def t5122 : CertTree := (.branch false t15039 [(1,t15040),(3,t15041),(4,t15042),(7,t15043),(9,t15044)])
theorem t5122_ok : checkTreeNode 11 72 6 [4,0,1,0,0,5,3,0,2,0] [] [] t5122 = true := by
  dsimp only [t5122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15039_ok,t15040_ok,t15041_ok,t15042_ok,t15043_ok,t15044_ok]
  decide +kernel
def t5121 : CertTree := (.branch false t15033 [(1,t15034),(3,t15035),(5,t15036),(7,t15037),(9,t15038)])
theorem t5121_ok : checkTreeNode 11 72 6 [4,0,1,0,5,0,3,0,2,0] [] [] t5121 = true := by
  dsimp only [t5121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15033_ok,t15034_ok,t15035_ok,t15036_ok,t15037_ok,t15038_ok]
  decide +kernel
def t5120 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t5120_ok : checkTreeNode 11 72 6 [4,0,1,5,0,0,3,0,2,0] [] [] t5120 = true := by
  decide +kernel
def t5119 : CertTree := (.dual 9 [(1,p 0x2a529254941c79e58a41842082102),(1,p 0xa94a49325071e6922106),(1,p 0x54a5246962108),(1,p 0x1529491a294a)] [])
theorem t5119_ok : checkTreeNode 11 72 6 [4,5,1,0,0,0,3,0,2,0] [] [] t5119 = true := by
  decide +kernel
def t5118 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t5118_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,3,0,2,0] [5] [] t5118 = true := by
  decide +kernel
def t1351 : CertTree := (.branch false t5125 [(0,t5126),(1,t5127),(3,t5128),(4,t5129),(5,t5130),(7,t5131)])
theorem t1351_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,3,0,2,4] [] [] t1351 = true := by
  dsimp only [t1351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5125_ok,t5126_ok,t5127_ok,t5128_ok,t5129_ok,t5130_ok,t5131_ok]
  decide +kernel
def t1350 : CertTree := (.dual 30 [(1,p 0x54a524529029472a89e31062cb),(2,p 0x54a524529029472279a2906249),(2,p 0xa94a48a52079a29081c7),(1,p 0x54a5246962108145),(9,p 0x14a503)] [])
theorem t1350_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,3,4,2,0] [] [] t1350 = true := by
  decide +kernel
def t1349 : CertTree := (.dual 10002 [(256,p 0x54a524a94838a41899e390634b),(770,p 0x54a524a94838a41879a3106249),(256,p 0xa94a48842069221061c7),(513,p 0x54a524294a1c7),(3333,p 0x14a503)] [])
theorem t1349_ok : checkTreeNode 11 72 5 [0,0,1,0,0,4,3,0,2,0] [] [] t1349 = true := by
  decide +kernel
def t1348 : CertTree := (.dual 10003 [(417,p 0x54a524a94839524c51e390634b),(277,p 0x54a524a9483911cc5162906247),(417,p 0x54a524a92838f1cc5162906247),(278,p 0x54a524a92838f1cc51629061c7),(833,p 0x2a52921c3),(3056,p 0x14a503)] [])
theorem t1348_ok : checkTreeNode 11 72 5 [0,0,1,0,4,0,3,0,2,0] [] [] t1348 = true := by
  decide +kernel
def t1347 : CertTree := (.dual 30 [(1,p 0x54a524a94839544729031462cb),(2,p 0x54a524a9483913c62902946249),(2,p 0xa94a48a42079a29481c7),(1,p 0x1529491a294a145),(9,p 0x14a503)] [])
theorem t1347_ok : checkTreeNode 11 72 5 [0,0,1,4,0,0,3,0,2,0] [] [] t1347 = true := by
  decide +kernel
def t1346 : CertTree := (.dual 16 [(2,p 0x54a524a9483913cb14830a4107),(1,p 0x54a524890838f3c91083084107),(1,p 0x1529491e5884207),(4,p 0x14a503)] [])
theorem t1346_ok : checkTreeNode 11 72 5 [0,4,1,0,0,0,3,0,2,0] [] [] t1346 = true := by
  decide +kernel
def t1345 : CertTree := (.branch false t5118 [(1,t5119),(3,t5120),(4,t5121),(5,t5122),(7,t5123),(9,t5124)])
theorem t1345_ok : checkTreeNode 11 72 5 [4,0,1,0,0,0,3,0,2,0] [] [] t1345 = true := by
  dsimp only [t1345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5118_ok,t5119_ok,t5120_ok,t5121_ok,t5122_ok,t5123_ok,t5124_ok]
  decide +kernel
def t1344 : CertTree := (.dual 30 [(1,p 0xa94a49529072a89e31062cb),(2,p 0xa94a49529072279a2906249),(2,p 0xa94a48a42079a29081c7),(1,p 0x54a5246962108145),(9,p 0x14a503)] [])
theorem t1344_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,3,0,2,0] [4] [] t1344 = true := by
  decide +kernel
def t259 : CertTree := (.dual 10000 [(263,p 0xaaaaaa99e39481ca3162882),(921,p 0xaaaaaa89a314818a3122082),(132,p 0xaaaaa679a314818a3122082),(263,p 0xaaa9a2796294814a3122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t259_ok : checkTreeNode 11 72 4 [2,0,3,1,0,0,0,0,0,0] [] [] t259 = true := by
  decide +kernel
def t257 : CertTree := (.dual 30 [(1,p 0x155555554472906962882),(2,p 0x155555513c62905922082),(2,p 0x155553cf34529038e1882),(1,p 0x2a52523cd14a50a1082),(9,p 0x5294)] [])
theorem t257_ok : checkTreeNode 11 72 4 [2,0,0,1,0,0,0,0,0,0] [3] [] t257 = true := by
  decide +kernel
def t251 : CertTree := (.dual 9999 [(833,p 0x5555533c629031462c9),(417,p 0x5554d13462903146249),(208,p 0x55544f3452902946249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t251_ok : checkTreeNode 11 72 4 [0,0,1,3,0,0,0,0,0,2] [] [] t251 = true := by
  decide +kernel
def t248 : CertTree := (.dual 30 [(1,p 0xaaaaaa89e31062cb),(2,p 0xaaaaa279a2906249),(2,p 0x2aa9e79a29081c7),(1,p 0x29291e6962108145),(9,p 0x3)] [])
theorem t248_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,0,0,0,2] [3] [] t248 = true := by
  decide +kernel
def t246 : CertTree := (.dual 10002 [(417,p 0xa94a48a520aa669a3106249),(625,p 0xa94a48a520aa269629061c7),(833,p 0xa94a48a52099a69629061c7),(417,p 0xa94a48a52089a69221061c7),(833,p 0xa52868a5283),(1250,p 0x294a0c6303)] [])
theorem t246_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,0,3,2,0] [] [] t246 = true := by
  decide +kernel
def t245 : CertTree := (.branch false t1344 [(0,t1345),(1,t1346),(3,t1347),(4,t1348),(5,t1349),(7,t1350),(9,t1351)])
theorem t245_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,3,0,2,0] [] [] t245 = true := by
  dsimp only [t245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1344_ok,t1345_ok,t1346_ok,t1347_ok,t1348_ok,t1349_ok,t1350_ok,t1351_ok]
  decide +kernel
end Pure11L72
