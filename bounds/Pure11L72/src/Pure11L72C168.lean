import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211647 : CertTree := (.conflictDup 0 3 7 9)
theorem t211647_ok : checkTreeNode 11 72 14 [1,10,4,8,0,6,3,13,2,5] [] [] t211647 = true := by
  decide +kernel
def t211646 : CertTree := (.conflictDup 1 4 4 7)
theorem t211646_ok : checkTreeNode 11 72 14 [1,10,4,8,13,6,3,0,2,5] [] [] t211646 = true := by
  decide +kernel
def t211645 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t211645_ok : checkTreeNode 11 72 14 [1,10,4,8,0,6,3,0,2,5] [13] [] t211645 = true := by
  decide +kernel
def t211644 : CertTree := (.conflictDup 0 4 7 10)
theorem t211644_ok : checkTreeNode 11 72 14 [1,11,4,5,0,7,3,13,2,6] [] [] t211644 = true := by
  decide +kernel
def t211643 : CertTree := (.conflictDup 1 4 4 6)
theorem t211643_ok : checkTreeNode 11 72 14 [1,11,4,5,13,7,3,0,2,6] [] [] t211643 = true := by
  decide +kernel
def t211642 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211642_ok : checkTreeNode 11 72 14 [1,11,4,5,0,7,3,0,2,6] [13] [] t211642 = true := by
  decide +kernel
def t191002 : CertTree := (.branch false t211645 [(4,t211646),(7,t211647)])
theorem t191002_ok : checkTreeNode 11 72 13 [1,10,4,8,0,6,3,0,2,5] [] [] t191002 = true := by
  dsimp only [t191002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211645_ok,t211646_ok,t211647_ok]
  decide +kernel
def t191001 : CertTree := (.branch false t211642 [(4,t211643),(7,t211644)])
theorem t191001_ok : checkTreeNode 11 72 13 [1,11,4,5,0,7,3,0,2,6] [] [] t191001 = true := by
  dsimp only [t191001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211642_ok,t211643_ok,t211644_ok]
  decide +kernel
def t161382 : CertTree := (.conflictDup 3 5 7 10)
theorem t161382_ok : checkTreeNode 11 72 12 [1,0,4,8,10,6,3,11,2,5] [] [] t161382 = true := by
  decide +kernel
def t161381 : CertTree := (.conflictDup 0 3 4 6)
theorem t161381_ok : checkTreeNode 11 72 12 [1,11,4,8,10,6,3,0,2,5] [] [] t161381 = true := by
  decide +kernel
def t161380 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161380_ok : checkTreeNode 11 72 12 [1,0,4,8,10,6,3,0,2,5] [11] [] t161380 = true := by
  decide +kernel
def t161379 : CertTree := (.advance 2 4 t191002)
theorem t161379_ok : checkTreeNode 11 72 12 [1,10,4,8,0,6,3,0,2,5] [] [] t161379 = true := by
  dsimp only [t161379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191002_ok]
  decide +kernel
def t161378 : CertTree := (.conflictDup 0 3 7 9)
theorem t161378_ok : checkTreeNode 11 72 12 [1,8,4,10,6,0,3,11,2,5] [] [] t161378 = true := by
  decide +kernel
def t161377 : CertTree := (.conflictDup 2 4 5 7)
theorem t161377_ok : checkTreeNode 11 72 12 [1,8,4,10,6,11,3,0,2,5] [] [] t161377 = true := by
  decide +kernel
def t161376 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161376_ok : checkTreeNode 11 72 12 [1,8,4,10,6,0,3,0,2,5] [11] [] t161376 = true := by
  decide +kernel
def t161375 : CertTree := (.conflictDup 1 4 7 10)
theorem t161375_ok : checkTreeNode 11 72 12 [1,8,4,6,0,0,3,11,2,5] [] [] t161375 = true := by
  decide +kernel
def t161374 : CertTree := (.dual 5 [(1,p 0x152507162948),(3,p 0x294a)] [])
theorem t161374_ok : checkTreeNode 11 72 12 [1,8,4,6,0,11,3,0,2,5] [] [] t161374 = true := by
  decide +kernel
def t161373 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161373_ok : checkTreeNode 11 72 12 [1,8,4,6,11,0,3,0,2,5] [] [] t161373 = true := by
  decide +kernel
def t161372 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t161372_ok : checkTreeNode 11 72 12 [1,8,4,6,0,0,3,0,2,5] [11] [] t161372 = true := by
  decide +kernel
def t161371 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t161371_ok : checkTreeNode 11 72 12 [1,0,4,5,0,7,3,11,2,6] [] [] t161371 = true := by
  decide +kernel
def t161370 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t161370_ok : checkTreeNode 11 72 12 [1,0,4,5,11,7,3,0,2,6] [] [] t161370 = true := by
  decide +kernel
def t161369 : CertTree := (.advance 0 2 t191001)
theorem t161369_ok : checkTreeNode 11 72 12 [1,11,4,5,0,7,3,0,2,6] [] [] t161369 = true := by
  dsimp only [t161369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191001_ok]
  decide +kernel
def t161368 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t161368_ok : checkTreeNode 11 72 12 [1,0,4,5,0,7,3,0,2,6] [11] [] t161368 = true := by
  decide +kernel
def t125018 : CertTree := (.conflictDup 4 7 7 10)
theorem t125018_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,3,10,2,5] [] [] t125018 = true := by
  decide +kernel
def t125017 : CertTree := (.conflictDup 2 4 4 6)
theorem t125017_ok : checkTreeNode 11 72 11 [1,0,4,10,8,6,3,0,2,5] [] [] t125017 = true := by
  decide +kernel
def t125016 : CertTree := (.conflictDup 1 3 4 6)
theorem t125016_ok : checkTreeNode 11 72 11 [1,10,4,0,8,6,3,0,2,5] [] [] t125016 = true := by
  decide +kernel
def t125015 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t125015_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,3,0,2,5] [10] [] t125015 = true := by
  decide +kernel
def t125014 : CertTree := (.conflictDup 2 4 7 9)
theorem t125014_ok : checkTreeNode 11 72 11 [1,0,4,8,0,6,3,10,2,5] [] [] t125014 = true := by
  decide +kernel
def t125013 : CertTree := (.branch false t161380 [(1,t161381),(7,t161382)])
theorem t125013_ok : checkTreeNode 11 72 11 [1,0,4,8,10,6,3,0,2,5] [] [] t125013 = true := by
  dsimp only [t125013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161380_ok,t161381_ok,t161382_ok]
  decide +kernel
def t125012 : CertTree := (.advance 0 2 t161379)
theorem t125012_ok : checkTreeNode 11 72 11 [1,10,4,8,0,6,3,0,2,5] [] [] t125012 = true := by
  dsimp only [t125012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161379_ok]
  decide +kernel
def t125011 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125011_ok : checkTreeNode 11 72 11 [1,0,4,8,0,6,3,0,2,5] [10] [] t125011 = true := by
  decide +kernel
def t125010 : CertTree := (.conflictDup 4 7 7 10)
theorem t125010_ok : checkTreeNode 11 72 11 [1,0,4,9,6,8,3,10,2,5] [] [] t125010 = true := by
  decide +kernel
def t125009 : CertTree := (.conflictDup 0 2 5 7)
theorem t125009_ok : checkTreeNode 11 72 11 [1,10,4,9,6,8,3,0,2,5] [] [] t125009 = true := by
  decide +kernel
def t125008 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125008_ok : checkTreeNode 11 72 11 [1,0,4,9,6,8,3,0,2,5] [10] [] t125008 = true := by
  decide +kernel
def t125007 : CertTree := (.conflictDup 1 3 7 9)
theorem t125007_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,3,10,2,5] [] [] t125007 = true := by
  decide +kernel
def t125006 : CertTree := (.conflictDup 0 3 5 7)
theorem t125006_ok : checkTreeNode 11 72 11 [1,8,4,0,6,10,3,0,2,5] [] [] t125006 = true := by
  decide +kernel
def t125005 : CertTree := (.branch false t161376 [(5,t161377),(7,t161378)])
theorem t125005_ok : checkTreeNode 11 72 11 [1,8,4,10,6,0,3,0,2,5] [] [] t125005 = true := by
  dsimp only [t125005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161376_ok,t161377_ok,t161378_ok]
  decide +kernel
def t125004 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t125004_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,3,0,2,5] [10] [] t125004 = true := by
  decide +kernel
def t125003 : CertTree := (.branch false t161372 [(4,t161373),(5,t161374),(7,t161375)])
theorem t125003_ok : checkTreeNode 11 72 11 [1,8,4,6,0,0,3,0,2,5] [] [] t125003 = true := by
  dsimp only [t125003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161372_ok,t161373_ok,t161374_ok,t161375_ok]
  decide +kernel
def t125002 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125002_ok : checkTreeNode 11 72 11 [1,0,4,0,6,5,3,10,2,7] [] [] t125002 = true := by
  decide +kernel
def t125001 : CertTree := (.conflictDup 2 4 4 7)
theorem t125001_ok : checkTreeNode 11 72 11 [1,0,4,10,6,5,3,0,2,7] [] [] t125001 = true := by
  decide +kernel
def t125000 : CertTree := (.conflictDup 1 3 4 7)
theorem t125000_ok : checkTreeNode 11 72 11 [1,10,4,0,6,5,3,0,2,7] [] [] t125000 = true := by
  decide +kernel
def t124999 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t124999_ok : checkTreeNode 11 72 11 [1,0,4,0,6,5,3,0,2,7] [10] [] t124999 = true := by
  decide +kernel
def t124998 : CertTree := (.branch false t161368 [(1,t161369),(4,t161370),(7,t161371)])
theorem t124998_ok : checkTreeNode 11 72 11 [1,0,4,5,0,7,3,0,2,6] [] [] t124998 = true := by
  dsimp only [t124998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161368_ok,t161369_ok,t161370_ok,t161371_ok]
  decide +kernel
def t86098 : CertTree := (.branch false t125015 [(1,t125016),(3,t125017),(7,t125018)])
theorem t86098_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,3,0,2,5] [] [] t86098 = true := by
  dsimp only [t86098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125015_ok,t125016_ok,t125017_ok,t125018_ok]
  decide +kernel
def t86097 : CertTree := (.branch false t125011 [(1,t125012),(4,t125013),(7,t125014)])
theorem t86097_ok : checkTreeNode 11 72 10 [1,0,4,8,0,6,3,0,2,5] [] [] t86097 = true := by
  dsimp only [t86097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125011_ok,t125012_ok,t125013_ok,t125014_ok]
  decide +kernel
def t86096 : CertTree := (.conflictDup 5 7 7 9)
theorem t86096_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,3,9,2,5] [] [] t86096 = true := by
  decide +kernel
def t86095 : CertTree := (.branch false t125008 [(1,t125009),(7,t125010)])
theorem t86095_ok : checkTreeNode 11 72 10 [1,0,4,9,6,8,3,0,2,5] [] [] t86095 = true := by
  dsimp only [t86095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125008_ok,t125009_ok,t125010_ok]
  decide +kernel
def t86094 : CertTree := (.conflictDup 0 3 4 6)
theorem t86094_ok : checkTreeNode 11 72 10 [1,9,4,0,6,8,3,0,2,5] [] [] t86094 = true := by
  decide +kernel
def t86093 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t86093_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,3,0,2,5] [9] [] t86093 = true := by
  decide +kernel
def t86092 : CertTree := (.conflictDup 3 5 6 9)
theorem t86092_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,3,9,2,5] [] [] t86092 = true := by
  decide +kernel
def t86091 : CertTree := (.conflictDup 2 4 5 7)
theorem t86091_ok : checkTreeNode 11 72 10 [1,0,4,8,6,9,3,0,2,5] [] [] t86091 = true := by
  decide +kernel
def t86090 : CertTree := (.conflictDup 0 3 3 5)
theorem t86090_ok : checkTreeNode 11 72 10 [1,9,4,8,6,0,3,0,2,5] [] [] t86090 = true := by
  decide +kernel
def t86089 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86089_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,3,0,2,5] [9] [] t86089 = true := by
  decide +kernel
def t86088 : CertTree := (.branch false t125004 [(3,t125005),(5,t125006),(7,t125007)])
theorem t86088_ok : checkTreeNode 11 72 10 [1,8,4,0,6,0,3,0,2,5] [] [] t86088 = true := by
  dsimp only [t86088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125004_ok,t125005_ok,t125006_ok,t125007_ok]
  decide +kernel
def t86087 : CertTree := (.conflictDup 5 7 7 9)
theorem t86087_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,3,9,2,5] [] [] t86087 = true := by
  decide +kernel
def t86086 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t86086_ok : checkTreeNode 11 72 10 [1,0,4,6,9,8,3,0,2,5] [] [] t86086 = true := by
  decide +kernel
def t86085 : CertTree := (.conflictDup 0 2 2 4)
theorem t86085_ok : checkTreeNode 11 72 10 [1,9,4,6,0,8,3,0,2,5] [] [] t86085 = true := by
  decide +kernel
def t86084 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86084_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,3,0,2,5] [9] [] t86084 = true := by
  decide +kernel
def t86083 : CertTree := (.conflictDup 3 5 6 9)
theorem t86083_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,3,9,2,5] [] [] t86083 = true := by
  decide +kernel
def t86082 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t86082_ok : checkTreeNode 11 72 10 [1,0,4,6,8,9,3,0,2,5] [] [] t86082 = true := by
  decide +kernel
def t86081 : CertTree := (.conflictDup 0 3 3 5)
theorem t86081_ok : checkTreeNode 11 72 10 [1,9,4,6,8,0,3,0,2,5] [] [] t86081 = true := by
  decide +kernel
def t86080 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86080_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,3,0,2,5] [9] [] t86080 = true := by
  decide +kernel
def t86079 : CertTree := (.advance 2 4 t125003)
theorem t86079_ok : checkTreeNode 11 72 10 [1,8,4,6,0,0,3,0,2,5] [] [] t86079 = true := by
  dsimp only [t86079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125003_ok]
  decide +kernel
def t86078 : CertTree := (.branch false t124999 [(1,t125000),(3,t125001),(7,t125002)])
theorem t86078_ok : checkTreeNode 11 72 10 [1,0,4,0,6,5,3,0,2,7] [] [] t86078 = true := by
  dsimp only [t86078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124999_ok,t125000_ok,t125001_ok,t125002_ok]
  decide +kernel
def t86077 : CertTree := (.conflictDup 4 6 6 8)
theorem t86077_ok : checkTreeNode 11 72 10 [1,0,4,0,5,7,3,9,2,6] [] [] t86077 = true := by
  decide +kernel
def t86076 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t86076_ok : checkTreeNode 11 72 10 [1,0,4,9,5,7,3,0,2,6] [] [] t86076 = true := by
  decide +kernel
def t86075 : CertTree := (.conflictDup 0 2 5 7)
theorem t86075_ok : checkTreeNode 11 72 10 [1,9,4,0,5,7,3,0,2,6] [] [] t86075 = true := by
  decide +kernel
def t86074 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t86074_ok : checkTreeNode 11 72 10 [1,0,4,0,5,7,3,0,2,6] [9] [] t86074 = true := by
  decide +kernel
def t86073 : CertTree := (.conflictDup 2 4 7 9)
theorem t86073_ok : checkTreeNode 11 72 10 [1,0,4,7,5,0,3,9,2,6] [] [] t86073 = true := by
  decide +kernel
def t86072 : CertTree := (.conflictDup 3 5 5 7)
theorem t86072_ok : checkTreeNode 11 72 10 [1,0,4,7,5,9,3,0,2,6] [] [] t86072 = true := by
  decide +kernel
def t86071 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t86071_ok : checkTreeNode 11 72 10 [1,9,4,7,5,0,3,0,2,6] [] [] t86071 = true := by
  decide +kernel
def t86070 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86070_ok : checkTreeNode 11 72 10 [1,0,4,7,5,0,3,0,2,6] [9] [] t86070 = true := by
  decide +kernel
def t86069 : CertTree := (.advance 5 7 t124998)
theorem t86069_ok : checkTreeNode 11 72 10 [1,0,4,5,0,7,3,0,2,6] [] [] t86069 = true := by
  dsimp only [t86069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124998_ok]
  decide +kernel
def t51683 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t51683_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,3,8,2,5] [] [] t51683 = true := by
  decide +kernel
def t51682 : CertTree := (.advance 5 7 t86098)
theorem t51682_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,3,0,2,5] [] [] t51682 = true := by
  dsimp only [t51682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86098_ok]
  decide +kernel
def t51681 : CertTree := (.advance 5 7 t86097)
theorem t51681_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,3,0,2,5] [] [] t51681 = true := by
  dsimp only [t51681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86097_ok]
  decide +kernel
def t51680 : CertTree := (.conflictDup 0 2 5 7)
theorem t51680_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,3,0,2,5] [] [] t51680 = true := by
  decide +kernel
def t51679 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t51679_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,3,0,2,5] [8] [] t51679 = true := by
  decide +kernel
def t51678 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t51678_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,3,8,2,5] [] [] t51678 = true := by
  decide +kernel
def t51677 : CertTree := (.branch false t86093 [(1,t86094),(3,t86095),(7,t86096)])
theorem t51677_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,3,0,2,5] [] [] t51677 = true := by
  dsimp only [t51677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86093_ok,t86094_ok,t86095_ok,t86096_ok]
  decide +kernel
def t51676 : CertTree := (.branch false t86089 [(1,t86090),(5,t86091),(7,t86092)])
theorem t51676_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,3,0,2,5] [] [] t51676 = true := by
  dsimp only [t51676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86089_ok,t86090_ok,t86091_ok,t86092_ok]
  decide +kernel
def t51675 : CertTree := (.advance 0 2 t86088)
theorem t51675_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,3,0,2,5] [] [] t51675 = true := by
  dsimp only [t51675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86088_ok]
  decide +kernel
def t51674 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51674_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,3,0,2,5] [8] [] t51674 = true := by
  decide +kernel
def t51673 : CertTree := (.conflictDup 2 4 7 9)
theorem t51673_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,3,8,2,5] [] [] t51673 = true := by
  decide +kernel
def t51672 : CertTree := (.branch false t86084 [(1,t86085),(4,t86086),(7,t86087)])
theorem t51672_ok : checkTreeNode 11 72 9 [1,0,4,6,0,8,3,0,2,5] [] [] t51672 = true := by
  dsimp only [t51672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86084_ok,t86085_ok,t86086_ok,t86087_ok]
  decide +kernel
def t51671 : CertTree := (.branch false t86080 [(1,t86081),(5,t86082),(7,t86083)])
theorem t51671_ok : checkTreeNode 11 72 9 [1,0,4,6,8,0,3,0,2,5] [] [] t51671 = true := by
  dsimp only [t51671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86080_ok,t86081_ok,t86082_ok,t86083_ok]
  decide +kernel
def t51670 : CertTree := (.advance 0 2 t86079)
theorem t51670_ok : checkTreeNode 11 72 9 [1,8,4,6,0,0,3,0,2,5] [] [] t51670 = true := by
  dsimp only [t51670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86079_ok]
  decide +kernel
def t51669 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t51669_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,3,0,2,5] [8] [] t51669 = true := by
  decide +kernel
def t51668 : CertTree := (.advance 8 10 t86078)
theorem t51668_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,3,0,2,7] [] [] t51668 = true := by
  dsimp only [t51668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86078_ok]
  decide +kernel
def t51667 : CertTree := (.branch false t86074 [(1,t86075),(3,t86076),(7,t86077)])
theorem t51667_ok : checkTreeNode 11 72 9 [1,0,4,0,5,7,3,0,2,6] [] [] t51667 = true := by
  dsimp only [t51667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86074_ok,t86075_ok,t86076_ok,t86077_ok]
  decide +kernel
def t51666 : CertTree := (.branch false t86070 [(1,t86071),(5,t86072),(7,t86073)])
theorem t51666_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,3,0,2,6] [] [] t51666 = true := by
  dsimp only [t51666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86070_ok,t86071_ok,t86072_ok,t86073_ok]
  decide +kernel
def t51665 : CertTree := (.conflictDup 1 3 8 10)
theorem t51665_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,3,0,2,8] [] [] t51665 = true := by
  decide +kernel
def t51664 : CertTree := (.conflictDup 1 3 7 9)
theorem t51664_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,3,8,2,0] [] [] t51664 = true := by
  decide +kernel
def t51663 : CertTree := (.conflictDup 0 3 5 7)
theorem t51663_ok : checkTreeNode 11 72 9 [1,6,4,0,5,8,3,0,2,0] [] [] t51663 = true := by
  decide +kernel
def t51662 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51662_ok : checkTreeNode 11 72 9 [1,6,4,8,5,0,3,0,2,0] [] [] t51662 = true := by
  decide +kernel
def t51661 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51661_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,3,0,2,0] [8] [] t51661 = true := by
  decide +kernel
def t51660 : CertTree := (.advance 2 4 t86069)
theorem t51660_ok : checkTreeNode 11 72 9 [1,0,4,5,0,7,3,0,2,6] [] [] t51660 = true := by
  dsimp only [t51660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86069_ok]
  decide +kernel
def t51659 : CertTree := (.conflictDup 0 3 8 10)
theorem t51659_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,3,0,2,8] [] [] t51659 = true := by
  decide +kernel
def t51658 : CertTree := (.conflictDup 0 3 7 9)
theorem t51658_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,3,8,2,0] [] [] t51658 = true := by
  decide +kernel
def t51657 : CertTree := (.dual 10004 [(417,p 0xa94a495290712830941478e41862083102),(1666,p 0xa94a4894202108),(2500,p 0xa94a4884202108)] [])
theorem t51657_ok : checkTreeNode 11 72 9 [1,5,4,0,7,8,3,0,2,0] [] [] t51657 = true := by
  decide +kernel
def t51656 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51656_ok : checkTreeNode 11 72 9 [1,5,4,8,7,0,3,0,2,0] [] [] t51656 = true := by
  decide +kernel
def t51655 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51655_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,3,0,2,0] [8] [] t51655 = true := by
  decide +kernel
def t26517 : CertTree := (.branch false t51679 [(1,t51680),(3,t51681),(4,t51682),(7,t51683)])
theorem t26517_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,3,0,2,5] [] [] t26517 = true := by
  dsimp only [t26517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51679_ok,t51680_ok,t51681_ok,t51682_ok,t51683_ok]
  decide +kernel
def t26516 : CertTree := (.branch false t51674 [(1,t51675),(3,t51676),(5,t51677),(7,t51678)])
theorem t26516_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,3,0,2,5] [] [] t26516 = true := by
  dsimp only [t26516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51674_ok,t51675_ok,t51676_ok,t51677_ok,t51678_ok]
  decide +kernel
def t26515 : CertTree := (.branch false t51669 [(1,t51670),(4,t51671),(5,t51672),(7,t51673)])
theorem t26515_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,3,0,2,5] [] [] t26515 = true := by
  dsimp only [t26515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51669_ok,t51670_ok,t51671_ok,t51672_ok,t51673_ok]
  decide +kernel
def t26514 : CertTree := (.advance 5 7 t51668)
theorem t26514_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,3,0,2,7] [] [] t26514 = true := by
  dsimp only [t26514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51668_ok]
  decide +kernel
def t26513 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26513_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,3,7,2,0] [] [] t26513 = true := by
  decide +kernel
def t26512 : CertTree := (.conflictDup 2 4 4 6)
theorem t26512_ok : checkTreeNode 11 72 8 [1,0,4,7,6,5,3,0,2,0] [] [] t26512 = true := by
  decide +kernel
def t26511 : CertTree := (.conflictDup 0 2 5 7)
theorem t26511_ok : checkTreeNode 11 72 8 [1,7,4,0,6,5,3,0,2,0] [] [] t26511 = true := by
  decide +kernel
def t26510 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26510_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,3,0,2,0] [7] [] t26510 = true := by
  decide +kernel
def t26509 : CertTree := (.dual 20 [(2,p 0x990628b14830e1882),(3,p 0x68c628b14830e1882)] [])
theorem t26509_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,3,7,2,6] [] [] t26509 = true := by
  decide +kernel
def t26508 : CertTree := (.advance 8 10 t51667)
theorem t26508_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,3,0,2,6] [] [] t26508 = true := by
  dsimp only [t26508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51667_ok]
  decide +kernel
def t26507 : CertTree := (.advance 8 10 t51666)
theorem t26507_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,3,0,2,6] [] [] t26507 = true := by
  dsimp only [t26507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51666_ok]
  decide +kernel
def t26506 : CertTree := (.conflictDup 0 2 8 10)
theorem t26506_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,3,0,2,6] [] [] t26506 = true := by
  decide +kernel
def t26505 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t26505_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,3,0,2,6] [7] [] t26505 = true := by
  decide +kernel
def t26504 : CertTree := (.conflictDup 5 7 8 10)
theorem t26504_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,3,0,2,7] [] [] t26504 = true := by
  decide +kernel
def t26503 : CertTree := (.conflictDup 5 7 7 9)
theorem t26503_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,3,7,2,0] [] [] t26503 = true := by
  decide +kernel
def t26502 : CertTree := (.conflictDup 2 4 4 6)
theorem t26502_ok : checkTreeNode 11 72 8 [1,0,4,7,5,6,3,0,2,0] [] [] t26502 = true := by
  decide +kernel
def t26501 : CertTree := (.conflictDup 1 3 4 6)
theorem t26501_ok : checkTreeNode 11 72 8 [1,7,4,0,5,6,3,0,2,0] [] [] t26501 = true := by
  decide +kernel
def t26500 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26500_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,3,0,2,0] [7] [] t26500 = true := by
  decide +kernel
def t26499 : CertTree := (.branch false t51661 [(3,t51662),(5,t51663),(7,t51664),(9,t51665)])
theorem t26499_ok : checkTreeNode 11 72 8 [1,6,4,0,5,0,3,0,2,0] [] [] t26499 = true := by
  dsimp only [t26499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51661_ok,t51662_ok,t51663_ok,t51664_ok,t51665_ok]
  decide +kernel
def t26498 : CertTree := (.conflictDup 2 4 7 9)
theorem t26498_ok : checkTreeNode 11 72 8 [1,0,4,5,0,0,3,7,2,6] [] [] t26498 = true := by
  decide +kernel
def t26497 : CertTree := (.advance 8 10 t51660)
theorem t26497_ok : checkTreeNode 11 72 8 [1,0,4,5,0,7,3,0,2,6] [] [] t26497 = true := by
  dsimp only [t26497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51660_ok]
  decide +kernel
def t26496 : CertTree := (.dual 20 [(1,p 0x2a520e4c731439881cc3162882),(2,p 0x1529071e398a18c4122082)] [])
theorem t26496_ok : checkTreeNode 11 72 8 [1,0,4,5,7,0,3,0,2,6] [] [] t26496 = true := by
  decide +kernel
def t26495 : CertTree := (.conflictDup 0 2 8 10)
theorem t26495_ok : checkTreeNode 11 72 8 [1,7,4,5,0,0,3,0,2,6] [] [] t26495 = true := by
  decide +kernel
def t26494 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t26494_ok : checkTreeNode 11 72 8 [1,0,4,5,0,0,3,0,2,6] [7] [] t26494 = true := by
  decide +kernel
def t26493 : CertTree := (.conflictDup 1 3 8 10)
theorem t26493_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,3,0,2,7] [] [] t26493 = true := by
  decide +kernel
def t26492 : CertTree := (.conflictDup 1 3 7 9)
theorem t26492_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,3,7,2,0] [] [] t26492 = true := by
  decide +kernel
def t26491 : CertTree := (.conflictDup 0 3 5 7)
theorem t26491_ok : checkTreeNode 11 72 8 [1,5,4,0,0,7,3,0,2,0] [] [] t26491 = true := by
  decide +kernel
def t26490 : CertTree := (.branch false t51655 [(3,t51656),(5,t51657),(7,t51658),(9,t51659)])
theorem t26490_ok : checkTreeNode 11 72 8 [1,5,4,0,7,0,3,0,2,0] [] [] t26490 = true := by
  dsimp only [t26490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51655_ok,t51656_ok,t51657_ok,t51658_ok,t51659_ok]
  decide +kernel
def t26489 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t26489_ok : checkTreeNode 11 72 8 [1,5,4,7,0,0,3,0,2,0] [] [] t26489 = true := by
  decide +kernel
def t26488 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa278c41852082902),(2,p 0x2a529254a41c89e68a41842082102),(2,p 0xa94a48a42079a2908),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t26488_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,3,0,2,0] [7] [] t26488 = true := by
  decide +kernel
def t10924 : CertTree := (.dual 10000 [(833,p 0x113cb14830e1882),(834,p 0xf34b10830e1882),(833,p 0xf2cb10830a1082),(833,p 0x3cb14840a1082)] [])
theorem t10924_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,3,6,2,5] [] [] t10924 = true := by
  decide +kernel
def t10923 : CertTree := (.advance 8 10 t26517)
theorem t10923_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,3,0,2,5] [] [] t10923 = true := by
  dsimp only [t10923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26517_ok]
  decide +kernel
def t10922 : CertTree := (.advance 8 10 t26516)
theorem t10922_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,3,0,2,5] [] [] t10922 = true := by
  dsimp only [t10922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26516_ok]
  decide +kernel
def t10921 : CertTree := (.advance 8 10 t26515)
theorem t10921_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,3,0,2,5] [] [] t10921 = true := by
  dsimp only [t10921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26515_ok]
  decide +kernel
def t10920 : CertTree := (.conflictDup 0 2 8 10)
theorem t10920_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,3,0,2,5] [] [] t10920 = true := by
  decide +kernel
def t10919 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t10919_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,3,0,2,5] [6] [] t10919 = true := by
  decide +kernel
def t10918 : CertTree := (.conflictDup 5 7 8 10)
theorem t10918_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,3,0,2,6] [] [] t10918 = true := by
  decide +kernel
def t10917 : CertTree := (.conflictDup 5 7 7 9)
theorem t10917_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,3,6,2,0] [] [] t10917 = true := by
  decide +kernel
def t10916 : CertTree := (.branch false t26510 [(1,t26511),(3,t26512),(7,t26513),(9,t26514)])
theorem t10916_ok : checkTreeNode 11 72 7 [1,0,4,0,6,5,3,0,2,0] [] [] t10916 = true := by
  dsimp only [t10916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26510_ok,t26511_ok,t26512_ok,t26513_ok,t26514_ok]
  decide +kernel
def t10915 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10915_ok : checkTreeNode 11 72 7 [1,0,4,6,0,5,3,0,2,0] [] [] t10915 = true := by
  decide +kernel
def t10914 : CertTree := (.dual 5001 [(44,p 0x1529492a520e29062678e41862083102),(570,p 0x1529492a4a0e25061e58841842082102),(263,p 0x2a529225081e2108),(1272,p 0x152949162108)] [])
theorem t10914_ok : checkTreeNode 11 72 7 [1,6,4,0,0,5,3,0,2,0] [] [] t10914 = true := by
  decide +kernel
def t10913 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10913_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,3,0,2,0] [6] [] t10913 = true := by
  decide +kernel
def t10912 : CertTree := (.branch false t26505 [(1,t26506),(3,t26507),(5,t26508),(7,t26509)])
theorem t10912_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,3,0,2,6] [] [] t10912 = true := by
  dsimp only [t10912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26505_ok,t26506_ok,t26507_ok,t26508_ok,t26509_ok]
  decide +kernel
def t10911 : CertTree := (.dual 16 [(1,p 0x15294914a40a51c990628b14830e1882),(3,p 0x15294914a40a51c78c628b14830e1882)] [])
theorem t10911_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,3,6,2,0] [] [] t10911 = true := by
  decide +kernel
def t10910 : CertTree := (.branch false t26500 [(1,t26501),(3,t26502),(7,t26503),(9,t26504)])
theorem t10910_ok : checkTreeNode 11 72 7 [1,0,4,0,5,6,3,0,2,0] [] [] t10910 = true := by
  dsimp only [t10910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26500_ok,t26501_ok,t26502_ok,t26503_ok,t26504_ok]
  decide +kernel
def t10909 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10909_ok : checkTreeNode 11 72 7 [1,0,4,6,5,0,3,0,2,0] [] [] t10909 = true := by
  decide +kernel
def t10908 : CertTree := (.advance 0 2 t26499)
theorem t10908_ok : checkTreeNode 11 72 7 [1,6,4,0,5,0,3,0,2,0] [] [] t10908 = true := by
  dsimp only [t10908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26499_ok]
  decide +kernel
def t10907 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t10907_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,3,0,2,0] [6] [] t10907 = true := by
  decide +kernel
def t10906 : CertTree := (.branch false t26494 [(1,t26495),(4,t26496),(5,t26497),(7,t26498)])
theorem t10906_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,3,0,2,6] [] [] t10906 = true := by
  dsimp only [t10906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26494_ok,t26495_ok,t26496_ok,t26497_ok,t26498_ok]
  decide +kernel
def t10905 : CertTree := (.conflictDup 2 4 6 8)
theorem t10905_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,3,6,2,0] [] [] t10905 = true := by
  decide +kernel
def t10904 : CertTree := (.conflictDup 2 4 5 7)
theorem t10904_ok : checkTreeNode 11 72 7 [1,0,4,5,0,6,3,0,2,0] [] [] t10904 = true := by
  decide +kernel
def t10903 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10903_ok : checkTreeNode 11 72 7 [1,0,4,5,6,0,3,0,2,0] [] [] t10903 = true := by
  decide +kernel
def t10902 : CertTree := (.dual 10 [(1,p 0x54a524992838f3c52902946),(3,p 0xa94a49121071e294a),(2,p 0xa528294a)] [])
theorem t10902_ok : checkTreeNode 11 72 7 [1,6,4,5,0,0,3,0,2,0] [] [] t10902 = true := by
  decide +kernel
def t10901 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t10901_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,3,0,2,0] [6] [] t10901 = true := by
  decide +kernel
def t10900 : CertTree := (.branch false t26488 [(3,t26489),(4,t26490),(5,t26491),(7,t26492),(9,t26493)])
theorem t10900_ok : checkTreeNode 11 72 7 [1,5,4,0,0,0,3,0,2,0] [] [] t10900 = true := by
  dsimp only [t10900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26488_ok,t26489_ok,t26490_ok,t26491_ok,t26492_ok,t26493_ok]
  decide +kernel
def t3490 : CertTree := (.branch false t10919 [(1,t10920),(3,t10921),(4,t10922),(5,t10923),(7,t10924)])
theorem t3490_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,3,0,2,5] [] [] t3490 = true := by
  dsimp only [t3490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10919_ok,t10920_ok,t10921_ok,t10922_ok,t10923_ok,t10924_ok]
  decide +kernel
def t3489 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t3489_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,3,5,2,0] [] [] t3489 = true := by
  decide +kernel
def t3488 : CertTree := (.branch false t10913 [(1,t10914),(3,t10915),(4,t10916),(7,t10917),(9,t10918)])
theorem t3488_ok : checkTreeNode 11 72 6 [1,0,4,0,0,5,3,0,2,0] [] [] t3488 = true := by
  dsimp only [t3488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10913_ok,t10914_ok,t10915_ok,t10916_ok,t10917_ok,t10918_ok]
  decide +kernel
def t3487 : CertTree := (.branch false t10907 [(1,t10908),(3,t10909),(5,t10910),(7,t10911),(9,t10912)])
theorem t3487_ok : checkTreeNode 11 72 6 [1,0,4,0,5,0,3,0,2,0] [] [] t3487 = true := by
  dsimp only [t3487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10907_ok,t10908_ok,t10909_ok,t10910_ok,t10911_ok,t10912_ok]
  decide +kernel
def t3486 : CertTree := (.branch false t10901 [(1,t10902),(4,t10903),(5,t10904),(7,t10905),(9,t10906)])
theorem t3486_ok : checkTreeNode 11 72 6 [1,0,4,5,0,0,3,0,2,0] [] [] t3486 = true := by
  dsimp only [t3486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10901_ok,t10902_ok,t10903_ok,t10904_ok,t10905_ok,t10906_ok]
  decide +kernel
def t3485 : CertTree := (.advance 0 2 t10900)
theorem t3485_ok : checkTreeNode 11 72 6 [1,5,4,0,0,0,3,0,2,0] [] [] t3485 = true := by
  dsimp only [t3485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10900_ok]
  decide +kernel
def t3484 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t3484_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,3,0,2,0] [5] [] t3484 = true := by
  decide +kernel
def t768 : CertTree := (.branch false t3484 [(1,t3485),(3,t3486),(4,t3487),(5,t3488),(7,t3489),(9,t3490)])
theorem t768_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,3,0,2,0] [] [] t768 = true := by
  dsimp only [t768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3484_ok,t3485_ok,t3486_ok,t3487_ok,t3488_ok,t3489_ok,t3490_ok]
  decide +kernel
end Pure11L72
