import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211093 : CertTree := (.conflictDup 1 4 7 11)
theorem t211093_ok : checkTreeNode 12 85 18 [1,13,7,8,10,12,4,17,6,3,2] [] [] t211093 = true := by
  decide +kernel
def t211092 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211092_ok : checkTreeNode 12 85 18 [1,13,7,8,10,12,4,0,6,3,2] [17] [] t211092 = true := by
  decide +kernel
def t210796 : CertTree := (.branch false t211092 [(7,t211093)])
theorem t210796_ok : checkTreeNode 12 85 17 [1,13,7,8,10,12,4,0,6,3,2] [] [] t210796 = true := by
  dsimp only [t210796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211092_ok,t211093_ok]
  decide +kernel
def t209915 : CertTree := (.conflictDup 1 3 7 9)
theorem t209915_ok : checkTreeNode 12 85 16 [1,13,8,10,7,12,4,15,6,3,2] [] [] t209915 = true := by
  decide +kernel
def t209914 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209914_ok : checkTreeNode 12 85 16 [1,13,8,10,7,12,4,0,6,3,2] [15] [] t209914 = true := by
  decide +kernel
def t209913 : CertTree := (.conflictDup 1 3 6 8)
theorem t209913_ok : checkTreeNode 12 85 16 [1,12,7,0,8,10,4,15,6,3,2] [] [] t209913 = true := by
  decide +kernel
def t209912 : CertTree := (.conflictDup 2 4 4 7)
theorem t209912_ok : checkTreeNode 12 85 16 [1,12,7,15,8,10,4,0,6,3,2] [] [] t209912 = true := by
  decide +kernel
def t209911 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t209911_ok : checkTreeNode 12 85 16 [1,12,7,0,8,10,4,0,6,3,2] [15] [] t209911 = true := by
  decide +kernel
def t209910 : CertTree := (.advance 5 7 t210796)
theorem t209910_ok : checkTreeNode 12 85 16 [1,13,7,8,10,12,4,0,6,3,2] [] [] t209910 = true := by
  dsimp only [t209910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210796_ok]
  decide +kernel
def t206980 : CertTree := (.conflictDup 2 5 7 11)
theorem t206980_ok : checkTreeNode 12 85 15 [1,12,10,8,7,0,4,14,6,3,2] [] [] t206980 = true := by
  decide +kernel
def t206979 : CertTree := (.conflictDup 2 4 5 7)
theorem t206979_ok : checkTreeNode 12 85 15 [1,12,10,8,7,14,4,0,6,3,2] [] [] t206979 = true := by
  decide +kernel
def t206978 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206978_ok : checkTreeNode 12 85 15 [1,12,10,8,7,0,4,0,6,3,2] [14] [] t206978 = true := by
  decide +kernel
def t206977 : CertTree := (.branch false t209914 [(7,t209915)])
theorem t206977_ok : checkTreeNode 12 85 15 [1,13,8,10,7,12,4,0,6,3,2] [] [] t206977 = true := by
  dsimp only [t206977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209914_ok,t209915_ok]
  decide +kernel
def t206976 : CertTree := (.conflictDup 2 5 7 11)
theorem t206976_ok : checkTreeNode 12 85 15 [1,12,8,10,7,0,4,14,6,3,2] [] [] t206976 = true := by
  decide +kernel
def t206975 : CertTree := (.conflictDup 2 4 5 7)
theorem t206975_ok : checkTreeNode 12 85 15 [1,12,8,10,7,14,4,0,6,3,2] [] [] t206975 = true := by
  decide +kernel
def t206974 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206974_ok : checkTreeNode 12 85 15 [1,12,8,10,7,0,4,0,6,3,2] [14] [] t206974 = true := by
  decide +kernel
def t206973 : CertTree := (.conflictDup 2 5 7 11)
theorem t206973_ok : checkTreeNode 12 85 15 [1,12,10,7,8,0,4,14,6,3,2] [] [] t206973 = true := by
  decide +kernel
def t206972 : CertTree := (.conflictDup 1 3 4 6)
theorem t206972_ok : checkTreeNode 12 85 15 [1,12,10,7,8,14,4,0,6,3,2] [] [] t206972 = true := by
  decide +kernel
def t206971 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206971_ok : checkTreeNode 12 85 15 [1,12,10,7,8,0,4,0,6,3,2] [14] [] t206971 = true := by
  decide +kernel
def t206970 : CertTree := (.conflictDup 2 5 7 11)
theorem t206970_ok : checkTreeNode 12 85 15 [1,12,8,7,10,0,4,14,6,3,2] [] [] t206970 = true := by
  decide +kernel
def t206969 : CertTree := (.conflictDup 0 4 4 7)
theorem t206969_ok : checkTreeNode 12 85 15 [1,12,8,7,10,14,4,0,6,3,2] [] [] t206969 = true := by
  decide +kernel
def t206968 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206968_ok : checkTreeNode 12 85 15 [1,12,8,7,10,0,4,0,6,3,2] [14] [] t206968 = true := by
  decide +kernel
def t206967 : CertTree := (.conflictDup 3 5 7 10)
theorem t206967_ok : checkTreeNode 12 85 15 [1,0,7,13,10,8,4,14,6,3,2] [] [] t206967 = true := by
  decide +kernel
def t206966 : CertTree := (.conflictDup 0 3 4 7)
theorem t206966_ok : checkTreeNode 12 85 15 [1,14,7,13,10,8,4,0,6,3,2] [] [] t206966 = true := by
  decide +kernel
def t206965 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206965_ok : checkTreeNode 12 85 15 [1,0,7,13,10,8,4,0,6,3,2] [14] [] t206965 = true := by
  decide +kernel
def t206964 : CertTree := (.conflictDup 4 7 7 11)
theorem t206964_ok : checkTreeNode 12 85 15 [1,0,7,10,13,8,4,14,6,3,2] [] [] t206964 = true := by
  decide +kernel
def t206963 : CertTree := (.conflictDup 1 3 4 6)
theorem t206963_ok : checkTreeNode 12 85 15 [1,14,7,10,13,8,4,0,6,3,2] [] [] t206963 = true := by
  decide +kernel
def t206962 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206962_ok : checkTreeNode 12 85 15 [1,0,7,10,13,8,4,0,6,3,2] [14] [] t206962 = true := by
  decide +kernel
def t206961 : CertTree := (.branch false t209911 [(3,t209912),(7,t209913)])
theorem t206961_ok : checkTreeNode 12 85 15 [1,12,7,0,8,10,4,0,6,3,2] [] [] t206961 = true := by
  dsimp only [t206961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209911_ok,t209912_ok,t209913_ok]
  decide +kernel
def t206960 : CertTree := (.conflictDup 2 5 7 11)
theorem t206960_ok : checkTreeNode 12 85 15 [1,12,7,10,8,0,4,14,6,3,2] [] [] t206960 = true := by
  decide +kernel
def t206959 : CertTree := (.conflictDup 3 5 5 7)
theorem t206959_ok : checkTreeNode 12 85 15 [1,12,7,10,8,14,4,0,6,3,2] [] [] t206959 = true := by
  decide +kernel
def t206958 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206958_ok : checkTreeNode 12 85 15 [1,12,7,10,8,0,4,0,6,3,2] [14] [] t206958 = true := by
  decide +kernel
def t206957 : CertTree := (.advance 2 4 t209910)
theorem t206957_ok : checkTreeNode 12 85 15 [1,13,7,8,10,12,4,0,6,3,2] [] [] t206957 = true := by
  dsimp only [t206957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209910_ok]
  decide +kernel
def t206956 : CertTree := (.conflictDup 2 5 7 11)
theorem t206956_ok : checkTreeNode 12 85 15 [1,12,7,8,10,0,4,14,6,3,2] [] [] t206956 = true := by
  decide +kernel
def t206955 : CertTree := (.conflictDup 3 5 5 7)
theorem t206955_ok : checkTreeNode 12 85 15 [1,12,7,8,10,14,4,0,6,3,2] [] [] t206955 = true := by
  decide +kernel
def t206954 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206954_ok : checkTreeNode 12 85 15 [1,12,7,8,10,0,4,0,6,3,2] [14] [] t206954 = true := by
  decide +kernel
def t198340 : CertTree := (.conflictDup 4 6 7 9)
theorem t198340_ok : checkTreeNode 12 85 14 [1,0,10,8,7,12,4,13,6,3,2] [] [] t198340 = true := by
  decide +kernel
def t198339 : CertTree := (.conflictDup 1 3 4 7)
theorem t198339_ok : checkTreeNode 12 85 14 [1,13,10,8,7,12,4,0,6,3,2] [] [] t198339 = true := by
  decide +kernel
def t198338 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198338_ok : checkTreeNode 12 85 14 [1,0,10,8,7,12,4,0,6,3,2] [13] [] t198338 = true := by
  decide +kernel
def t198337 : CertTree := (.branch false t206978 [(5,t206979),(7,t206980)])
theorem t198337_ok : checkTreeNode 12 85 14 [1,12,10,8,7,0,4,0,6,3,2] [] [] t198337 = true := by
  dsimp only [t198337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206978_ok,t206979_ok,t206980_ok]
  decide +kernel
def t198336 : CertTree := (.conflictDup 3 5 7 9)
theorem t198336_ok : checkTreeNode 12 85 14 [1,0,8,12,7,10,4,13,6,3,2] [] [] t198336 = true := by
  decide +kernel
def t198335 : CertTree := (.conflictDup 0 2 5 7)
theorem t198335_ok : checkTreeNode 12 85 14 [1,13,8,12,7,10,4,0,6,3,2] [] [] t198335 = true := by
  decide +kernel
def t198334 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198334_ok : checkTreeNode 12 85 14 [1,0,8,12,7,10,4,0,6,3,2] [13] [] t198334 = true := by
  decide +kernel
def t198333 : CertTree := (.conflictDup 4 6 7 9)
theorem t198333_ok : checkTreeNode 12 85 14 [1,0,8,10,7,12,4,13,6,3,2] [] [] t198333 = true := by
  decide +kernel
def t198332 : CertTree := (.advance 0 2 t206977)
theorem t198332_ok : checkTreeNode 12 85 14 [1,13,8,10,7,12,4,0,6,3,2] [] [] t198332 = true := by
  dsimp only [t198332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206977_ok]
  decide +kernel
def t198331 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198331_ok : checkTreeNode 12 85 14 [1,0,8,10,7,12,4,0,6,3,2] [13] [] t198331 = true := by
  decide +kernel
def t198330 : CertTree := (.branch false t206974 [(5,t206975),(7,t206976)])
theorem t198330_ok : checkTreeNode 12 85 14 [1,12,8,10,7,0,4,0,6,3,2] [] [] t198330 = true := by
  dsimp only [t198330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206974_ok,t206975_ok,t206976_ok]
  decide +kernel
def t198329 : CertTree := (.conflictDup 4 7 7 10)
theorem t198329_ok : checkTreeNode 12 85 14 [1,0,12,7,8,10,4,13,6,3,2] [] [] t198329 = true := by
  decide +kernel
def t198328 : CertTree := (.conflictDup 0 2 5 7)
theorem t198328_ok : checkTreeNode 12 85 14 [1,13,12,7,8,10,4,0,6,3,2] [] [] t198328 = true := by
  decide +kernel
def t198327 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198327_ok : checkTreeNode 12 85 14 [1,0,12,7,8,10,4,0,6,3,2] [13] [] t198327 = true := by
  decide +kernel
def t198326 : CertTree := (.conflictDup 4 7 7 11)
theorem t198326_ok : checkTreeNode 12 85 14 [1,0,10,7,8,12,4,13,6,3,2] [] [] t198326 = true := by
  decide +kernel
def t198325 : CertTree := (.conflictDup 0 3 4 7)
theorem t198325_ok : checkTreeNode 12 85 14 [1,13,10,7,8,12,4,0,6,3,2] [] [] t198325 = true := by
  decide +kernel
def t198324 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198324_ok : checkTreeNode 12 85 14 [1,0,10,7,8,12,4,0,6,3,2] [13] [] t198324 = true := by
  decide +kernel
def t198323 : CertTree := (.branch false t206971 [(5,t206972),(7,t206973)])
theorem t198323_ok : checkTreeNode 12 85 14 [1,12,10,7,8,0,4,0,6,3,2] [] [] t198323 = true := by
  dsimp only [t198323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206971_ok,t206972_ok,t206973_ok]
  decide +kernel
def t198322 : CertTree := (.conflictDup 4 6 7 10)
theorem t198322_ok : checkTreeNode 12 85 14 [1,0,8,7,12,10,4,13,6,3,2] [] [] t198322 = true := by
  decide +kernel
def t198321 : CertTree := (.conflictDup 0 2 5 7)
theorem t198321_ok : checkTreeNode 12 85 14 [1,13,8,7,12,10,4,0,6,3,2] [] [] t198321 = true := by
  decide +kernel
def t198320 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198320_ok : checkTreeNode 12 85 14 [1,0,8,7,12,10,4,0,6,3,2] [13] [] t198320 = true := by
  decide +kernel
def t198319 : CertTree := (.conflictDup 4 6 7 10)
theorem t198319_ok : checkTreeNode 12 85 14 [1,0,8,7,10,12,4,13,6,3,2] [] [] t198319 = true := by
  decide +kernel
def t198318 : CertTree := (.conflictDup 0 3 4 6)
theorem t198318_ok : checkTreeNode 12 85 14 [1,13,8,7,10,12,4,0,6,3,2] [] [] t198318 = true := by
  decide +kernel
def t198317 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198317_ok : checkTreeNode 12 85 14 [1,0,8,7,10,12,4,0,6,3,2] [13] [] t198317 = true := by
  decide +kernel
def t198316 : CertTree := (.branch false t206968 [(5,t206969),(7,t206970)])
theorem t198316_ok : checkTreeNode 12 85 14 [1,12,8,7,10,0,4,0,6,3,2] [] [] t198316 = true := by
  dsimp only [t198316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206968_ok,t206969_ok,t206970_ok]
  decide +kernel
def t198315 : CertTree := (.conflictDup 4 7 7 10)
theorem t198315_ok : checkTreeNode 12 85 14 [1,0,7,0,10,8,4,13,6,3,2] [] [] t198315 = true := by
  decide +kernel
def t198314 : CertTree := (.branch false t206965 [(1,t206966),(7,t206967)])
theorem t198314_ok : checkTreeNode 12 85 14 [1,0,7,13,10,8,4,0,6,3,2] [] [] t198314 = true := by
  dsimp only [t198314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206965_ok,t206966_ok,t206967_ok]
  decide +kernel
def t198313 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t198313_ok : checkTreeNode 12 85 14 [1,13,7,0,10,8,4,0,6,3,2] [] [] t198313 = true := by
  decide +kernel
def t198312 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t198312_ok : checkTreeNode 12 85 14 [1,0,7,0,10,8,4,0,6,3,2] [13] [] t198312 = true := by
  decide +kernel
def t198311 : CertTree := (.conflictDup 2 4 6 8)
theorem t198311_ok : checkTreeNode 12 85 14 [1,0,7,10,0,8,4,13,6,3,2] [] [] t198311 = true := by
  decide +kernel
def t198310 : CertTree := (.branch false t206962 [(1,t206963),(7,t206964)])
theorem t198310_ok : checkTreeNode 12 85 14 [1,0,7,10,13,8,4,0,6,3,2] [] [] t198310 = true := by
  dsimp only [t198310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206962_ok,t206963_ok,t206964_ok]
  decide +kernel
def t198309 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t198309_ok : checkTreeNode 12 85 14 [1,13,7,10,0,8,4,0,6,3,2] [] [] t198309 = true := by
  decide +kernel
def t198308 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t198308_ok : checkTreeNode 12 85 14 [1,0,7,10,0,8,4,0,6,3,2] [13] [] t198308 = true := by
  decide +kernel
def t198307 : CertTree := (.conflictDup 4 7 7 10)
theorem t198307_ok : checkTreeNode 12 85 14 [1,0,7,12,8,10,4,13,6,3,2] [] [] t198307 = true := by
  decide +kernel
def t198306 : CertTree := (.conflictDup 0 2 5 7)
theorem t198306_ok : checkTreeNode 12 85 14 [1,13,7,12,8,10,4,0,6,3,2] [] [] t198306 = true := by
  decide +kernel
def t198305 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198305_ok : checkTreeNode 12 85 14 [1,0,7,12,8,10,4,0,6,3,2] [13] [] t198305 = true := by
  decide +kernel
def t198304 : CertTree := (.advance 5 7 t206961)
theorem t198304_ok : checkTreeNode 12 85 14 [1,12,7,0,8,10,4,0,6,3,2] [] [] t198304 = true := by
  dsimp only [t198304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206961_ok]
  decide +kernel
def t198303 : CertTree := (.conflictDup 4 7 7 11)
theorem t198303_ok : checkTreeNode 12 85 14 [1,0,7,10,8,12,4,13,6,3,2] [] [] t198303 = true := by
  decide +kernel
def t198302 : CertTree := (.conflictDup 1 3 4 6)
theorem t198302_ok : checkTreeNode 12 85 14 [1,13,7,10,8,12,4,0,6,3,2] [] [] t198302 = true := by
  decide +kernel
def t198301 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198301_ok : checkTreeNode 12 85 14 [1,0,7,10,8,12,4,0,6,3,2] [13] [] t198301 = true := by
  decide +kernel
def t198300 : CertTree := (.branch false t206958 [(5,t206959),(7,t206960)])
theorem t198300_ok : checkTreeNode 12 85 14 [1,12,7,10,8,0,4,0,6,3,2] [] [] t198300 = true := by
  dsimp only [t198300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206958_ok,t206959_ok,t206960_ok]
  decide +kernel
def t198299 : CertTree := (.conflictDup 4 6 7 10)
theorem t198299_ok : checkTreeNode 12 85 14 [1,0,7,8,12,10,4,13,6,3,2] [] [] t198299 = true := by
  decide +kernel
def t198298 : CertTree := (.conflictDup 0 2 5 7)
theorem t198298_ok : checkTreeNode 12 85 14 [1,13,7,8,12,10,4,0,6,3,2] [] [] t198298 = true := by
  decide +kernel
def t198297 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198297_ok : checkTreeNode 12 85 14 [1,0,7,8,12,10,4,0,6,3,2] [13] [] t198297 = true := by
  decide +kernel
def t198296 : CertTree := (.conflictDup 4 6 7 10)
theorem t198296_ok : checkTreeNode 12 85 14 [1,0,7,8,10,12,4,13,6,3,2] [] [] t198296 = true := by
  decide +kernel
def t198295 : CertTree := (.advance 0 2 t206957)
theorem t198295_ok : checkTreeNode 12 85 14 [1,13,7,8,10,12,4,0,6,3,2] [] [] t198295 = true := by
  dsimp only [t198295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206957_ok]
  decide +kernel
def t198294 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198294_ok : checkTreeNode 12 85 14 [1,0,7,8,10,12,4,0,6,3,2] [13] [] t198294 = true := by
  decide +kernel
def t198293 : CertTree := (.branch false t206954 [(5,t206955),(7,t206956)])
theorem t198293_ok : checkTreeNode 12 85 14 [1,12,7,8,10,0,4,0,6,3,2] [] [] t198293 = true := by
  dsimp only [t198293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206954_ok,t206955_ok,t206956_ok]
  decide +kernel
def t179072 : CertTree := (.conflictDup 2 4 7 9)
theorem t179072_ok : checkTreeNode 12 85 13 [1,0,10,8,7,0,4,12,6,3,2] [] [] t179072 = true := by
  decide +kernel
def t179071 : CertTree := (.branch false t198338 [(1,t198339),(7,t198340)])
theorem t179071_ok : checkTreeNode 12 85 13 [1,0,10,8,7,12,4,0,6,3,2] [] [] t179071 = true := by
  dsimp only [t179071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198338_ok,t198339_ok,t198340_ok]
  decide +kernel
def t179070 : CertTree := (.advance 0 2 t198337)
theorem t179070_ok : checkTreeNode 12 85 13 [1,12,10,8,7,0,4,0,6,3,2] [] [] t179070 = true := by
  dsimp only [t179070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198337_ok]
  decide +kernel
def t179069 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t179069_ok : checkTreeNode 12 85 13 [1,0,10,8,7,0,4,0,6,3,2] [12] [] t179069 = true := by
  decide +kernel
def t179068 : CertTree := (.conflictDup 4 7 7 10)
theorem t179068_ok : checkTreeNode 12 85 13 [1,0,8,0,7,10,4,12,6,3,2] [] [] t179068 = true := by
  decide +kernel
def t179067 : CertTree := (.branch false t198334 [(1,t198335),(7,t198336)])
theorem t179067_ok : checkTreeNode 12 85 13 [1,0,8,12,7,10,4,0,6,3,2] [] [] t179067 = true := by
  dsimp only [t179067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198334_ok,t198335_ok,t198336_ok]
  decide +kernel
def t179066 : CertTree := (.conflictDup 0 3 4 7)
theorem t179066_ok : checkTreeNode 12 85 13 [1,12,8,0,7,10,4,0,6,3,2] [] [] t179066 = true := by
  decide +kernel
def t179065 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t179065_ok : checkTreeNode 12 85 13 [1,0,8,0,7,10,4,0,6,3,2] [12] [] t179065 = true := by
  decide +kernel
def t179064 : CertTree := (.conflictDup 2 4 7 9)
theorem t179064_ok : checkTreeNode 12 85 13 [1,0,8,10,7,0,4,12,6,3,2] [] [] t179064 = true := by
  decide +kernel
def t179063 : CertTree := (.branch false t198331 [(1,t198332),(7,t198333)])
theorem t179063_ok : checkTreeNode 12 85 13 [1,0,8,10,7,12,4,0,6,3,2] [] [] t179063 = true := by
  dsimp only [t179063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198331_ok,t198332_ok,t198333_ok]
  decide +kernel
def t179062 : CertTree := (.advance 0 2 t198330)
theorem t179062_ok : checkTreeNode 12 85 13 [1,12,8,10,7,0,4,0,6,3,2] [] [] t179062 = true := by
  dsimp only [t179062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198330_ok]
  decide +kernel
def t179061 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t179061_ok : checkTreeNode 12 85 13 [1,0,8,10,7,0,4,0,6,3,2] [12] [] t179061 = true := by
  decide +kernel
def t179060 : CertTree := (.conflictDup 4 6 7 9)
theorem t179060_ok : checkTreeNode 12 85 13 [1,0,0,7,8,10,4,12,6,3,2] [] [] t179060 = true := by
  decide +kernel
def t179059 : CertTree := (.branch false t198327 [(1,t198328),(7,t198329)])
theorem t179059_ok : checkTreeNode 12 85 13 [1,0,12,7,8,10,4,0,6,3,2] [] [] t179059 = true := by
  dsimp only [t179059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198327_ok,t198328_ok,t198329_ok]
  decide +kernel
def t179058 : CertTree := (.dual 2 [(1,p 0x44841c18c6),(1,p 0x18c6)] [])
theorem t179058_ok : checkTreeNode 12 85 13 [1,12,0,7,8,10,4,0,6,3,2] [] [] t179058 = true := by
  decide +kernel
def t179057 : CertTree := (.dual 48 [(2,p 0x172d071283084146962882),(1,p 0xb9283884185922082),(2,p 0xb9083884184922082),(3,p 0x44841c38e1882),(1,p 0x21080a1082)] [])
theorem t179057_ok : checkTreeNode 12 85 13 [1,0,0,7,8,10,4,0,6,3,2] [12] [] t179057 = true := by
  decide +kernel
def t179056 : CertTree := (.conflictDup 2 5 6 10)
theorem t179056_ok : checkTreeNode 12 85 13 [1,0,10,7,8,0,4,12,6,3,2] [] [] t179056 = true := by
  decide +kernel
def t179055 : CertTree := (.branch false t198324 [(1,t198325),(7,t198326)])
theorem t179055_ok : checkTreeNode 12 85 13 [1,0,10,7,8,12,4,0,6,3,2] [] [] t179055 = true := by
  dsimp only [t179055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198324_ok,t198325_ok,t198326_ok]
  decide +kernel
def t179054 : CertTree := (.advance 0 2 t198323)
theorem t179054_ok : checkTreeNode 12 85 13 [1,12,10,7,8,0,4,0,6,3,2] [] [] t179054 = true := by
  dsimp only [t179054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198323_ok]
  decide +kernel
def t179053 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t179053_ok : checkTreeNode 12 85 13 [1,0,10,7,8,0,4,0,6,3,2] [12] [] t179053 = true := by
  decide +kernel
def t179052 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t179052_ok : checkTreeNode 12 85 13 [1,0,8,7,0,10,4,12,6,3,2] [] [] t179052 = true := by
  decide +kernel
def t179051 : CertTree := (.branch false t198320 [(1,t198321),(7,t198322)])
theorem t179051_ok : checkTreeNode 12 85 13 [1,0,8,7,12,10,4,0,6,3,2] [] [] t179051 = true := by
  dsimp only [t179051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198320_ok,t198321_ok,t198322_ok]
  decide +kernel
def t179050 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t179050_ok : checkTreeNode 12 85 13 [1,12,8,7,0,10,4,0,6,3,2] [] [] t179050 = true := by
  decide +kernel
def t179049 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t179049_ok : checkTreeNode 12 85 13 [1,0,8,7,0,10,4,0,6,3,2] [12] [] t179049 = true := by
  decide +kernel
def t179048 : CertTree := (.conflictDup 2 5 6 10)
theorem t179048_ok : checkTreeNode 12 85 13 [1,0,8,7,10,0,4,12,6,3,2] [] [] t179048 = true := by
  decide +kernel
def t179047 : CertTree := (.branch false t198317 [(1,t198318),(7,t198319)])
theorem t179047_ok : checkTreeNode 12 85 13 [1,0,8,7,10,12,4,0,6,3,2] [] [] t179047 = true := by
  dsimp only [t179047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198317_ok,t198318_ok,t198319_ok]
  decide +kernel
def t179046 : CertTree := (.advance 0 2 t198316)
theorem t179046_ok : checkTreeNode 12 85 13 [1,12,8,7,10,0,4,0,6,3,2] [] [] t179046 = true := by
  dsimp only [t179046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198316_ok]
  decide +kernel
def t179045 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t179045_ok : checkTreeNode 12 85 13 [1,0,8,7,10,0,4,0,6,3,2] [12] [] t179045 = true := by
  decide +kernel
def t179044 : CertTree := (.branch false t198312 [(1,t198313),(3,t198314),(7,t198315)])
theorem t179044_ok : checkTreeNode 12 85 13 [1,0,7,0,10,8,4,0,6,3,2] [] [] t179044 = true := by
  dsimp only [t179044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198312_ok,t198313_ok,t198314_ok,t198315_ok]
  decide +kernel
def t179043 : CertTree := (.branch false t198308 [(1,t198309),(4,t198310),(7,t198311)])
theorem t179043_ok : checkTreeNode 12 85 13 [1,0,7,10,0,8,4,0,6,3,2] [] [] t179043 = true := by
  dsimp only [t179043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198308_ok,t198309_ok,t198310_ok,t198311_ok]
  decide +kernel
def t179042 : CertTree := (.conflictDup 4 6 7 9)
theorem t179042_ok : checkTreeNode 12 85 13 [1,0,7,0,8,10,4,12,6,3,2] [] [] t179042 = true := by
  decide +kernel
def t179041 : CertTree := (.branch false t198305 [(1,t198306),(7,t198307)])
theorem t179041_ok : checkTreeNode 12 85 13 [1,0,7,12,8,10,4,0,6,3,2] [] [] t179041 = true := by
  dsimp only [t179041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198305_ok,t198306_ok,t198307_ok]
  decide +kernel
def t179040 : CertTree := (.advance 0 2 t198304)
theorem t179040_ok : checkTreeNode 12 85 13 [1,12,7,0,8,10,4,0,6,3,2] [] [] t179040 = true := by
  dsimp only [t179040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198304_ok]
  decide +kernel
def t179039 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t179039_ok : checkTreeNode 12 85 13 [1,0,7,0,8,10,4,0,6,3,2] [12] [] t179039 = true := by
  decide +kernel
def t179038 : CertTree := (.conflictDup 3 5 7 9)
theorem t179038_ok : checkTreeNode 12 85 13 [1,0,7,10,8,0,4,12,6,3,2] [] [] t179038 = true := by
  decide +kernel
def t179037 : CertTree := (.branch false t198301 [(1,t198302),(7,t198303)])
theorem t179037_ok : checkTreeNode 12 85 13 [1,0,7,10,8,12,4,0,6,3,2] [] [] t179037 = true := by
  dsimp only [t179037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198301_ok,t198302_ok,t198303_ok]
  decide +kernel
def t179036 : CertTree := (.advance 0 2 t198300)
theorem t179036_ok : checkTreeNode 12 85 13 [1,12,7,10,8,0,4,0,6,3,2] [] [] t179036 = true := by
  dsimp only [t179036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198300_ok]
  decide +kernel
def t179035 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t179035_ok : checkTreeNode 12 85 13 [1,0,7,10,8,0,4,0,6,3,2] [12] [] t179035 = true := by
  decide +kernel
def t179034 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t179034_ok : checkTreeNode 12 85 13 [1,0,7,8,0,10,4,12,6,3,2] [] [] t179034 = true := by
  decide +kernel
def t179033 : CertTree := (.branch false t198297 [(1,t198298),(7,t198299)])
theorem t179033_ok : checkTreeNode 12 85 13 [1,0,7,8,12,10,4,0,6,3,2] [] [] t179033 = true := by
  dsimp only [t179033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198297_ok,t198298_ok,t198299_ok]
  decide +kernel
def t179032 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t179032_ok : checkTreeNode 12 85 13 [1,12,7,8,0,10,4,0,6,3,2] [] [] t179032 = true := by
  decide +kernel
def t179031 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t179031_ok : checkTreeNode 12 85 13 [1,0,7,8,0,10,4,0,6,3,2] [12] [] t179031 = true := by
  decide +kernel
def t179030 : CertTree := (.conflictDup 3 5 7 9)
theorem t179030_ok : checkTreeNode 12 85 13 [1,0,7,8,10,0,4,12,6,3,2] [] [] t179030 = true := by
  decide +kernel
def t179029 : CertTree := (.branch false t198294 [(1,t198295),(7,t198296)])
theorem t179029_ok : checkTreeNode 12 85 13 [1,0,7,8,10,12,4,0,6,3,2] [] [] t179029 = true := by
  dsimp only [t179029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198294_ok,t198295_ok,t198296_ok]
  decide +kernel
def t179028 : CertTree := (.advance 0 2 t198293)
theorem t179028_ok : checkTreeNode 12 85 13 [1,12,7,8,10,0,4,0,6,3,2] [] [] t179028 = true := by
  dsimp only [t179028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198293_ok]
  decide +kernel
def t179027 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t179027_ok : checkTreeNode 12 85 13 [1,0,7,8,10,0,4,0,6,3,2] [12] [] t179027 = true := by
  decide +kernel
def t146465 : CertTree := (.branch false t179069 [(1,t179070),(5,t179071),(7,t179072)])
theorem t146465_ok : checkTreeNode 12 85 12 [1,0,10,8,7,0,4,0,6,3,2] [] [] t146465 = true := by
  dsimp only [t146465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179069_ok,t179070_ok,t179071_ok,t179072_ok]
  decide +kernel
def t146464 : CertTree := (.branch false t179065 [(1,t179066),(3,t179067),(7,t179068)])
theorem t146464_ok : checkTreeNode 12 85 12 [1,0,8,0,7,10,4,0,6,3,2] [] [] t146464 = true := by
  dsimp only [t146464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179065_ok,t179066_ok,t179067_ok,t179068_ok]
  decide +kernel
def t146463 : CertTree := (.branch false t179061 [(1,t179062),(5,t179063),(7,t179064)])
theorem t146463_ok : checkTreeNode 12 85 12 [1,0,8,10,7,0,4,0,6,3,2] [] [] t146463 = true := by
  dsimp only [t146463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179061_ok,t179062_ok,t179063_ok,t179064_ok]
  decide +kernel
def t146462 : CertTree := (.branch false t179057 [(1,t179058),(2,t179059),(7,t179060)])
theorem t146462_ok : checkTreeNode 12 85 12 [1,0,0,7,8,10,4,0,6,3,2] [] [] t146462 = true := by
  dsimp only [t146462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179057_ok,t179058_ok,t179059_ok,t179060_ok]
  decide +kernel
def t146461 : CertTree := (.branch false t179053 [(1,t179054),(5,t179055),(7,t179056)])
theorem t146461_ok : checkTreeNode 12 85 12 [1,0,10,7,8,0,4,0,6,3,2] [] [] t146461 = true := by
  dsimp only [t146461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179053_ok,t179054_ok,t179055_ok,t179056_ok]
  decide +kernel
def t146460 : CertTree := (.branch false t179049 [(1,t179050),(4,t179051),(7,t179052)])
theorem t146460_ok : checkTreeNode 12 85 12 [1,0,8,7,0,10,4,0,6,3,2] [] [] t146460 = true := by
  dsimp only [t146460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179049_ok,t179050_ok,t179051_ok,t179052_ok]
  decide +kernel
def t146459 : CertTree := (.branch false t179045 [(1,t179046),(5,t179047),(7,t179048)])
theorem t146459_ok : checkTreeNode 12 85 12 [1,0,8,7,10,0,4,0,6,3,2] [] [] t146459 = true := by
  dsimp only [t146459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179045_ok,t179046_ok,t179047_ok,t179048_ok]
  decide +kernel
def t146458 : CertTree := (.advance 5 7 t179044)
theorem t146458_ok : checkTreeNode 12 85 12 [1,0,7,0,10,8,4,0,6,3,2] [] [] t146458 = true := by
  dsimp only [t146458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179044_ok]
  decide +kernel
def t146457 : CertTree := (.advance 5 7 t179043)
theorem t146457_ok : checkTreeNode 12 85 12 [1,0,7,10,0,8,4,0,6,3,2] [] [] t146457 = true := by
  dsimp only [t146457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179043_ok]
  decide +kernel
def t146456 : CertTree := (.branch false t179039 [(1,t179040),(3,t179041),(7,t179042)])
theorem t146456_ok : checkTreeNode 12 85 12 [1,0,7,0,8,10,4,0,6,3,2] [] [] t146456 = true := by
  dsimp only [t146456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179039_ok,t179040_ok,t179041_ok,t179042_ok]
  decide +kernel
def t146455 : CertTree := (.branch false t179035 [(1,t179036),(5,t179037),(7,t179038)])
theorem t146455_ok : checkTreeNode 12 85 12 [1,0,7,10,8,0,4,0,6,3,2] [] [] t146455 = true := by
  dsimp only [t146455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179035_ok,t179036_ok,t179037_ok,t179038_ok]
  decide +kernel
def t146454 : CertTree := (.branch false t179031 [(1,t179032),(4,t179033),(7,t179034)])
theorem t146454_ok : checkTreeNode 12 85 12 [1,0,7,8,0,10,4,0,6,3,2] [] [] t146454 = true := by
  dsimp only [t146454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179031_ok,t179032_ok,t179033_ok,t179034_ok]
  decide +kernel
def t146453 : CertTree := (.branch false t179027 [(1,t179028),(5,t179029),(7,t179030)])
theorem t146453_ok : checkTreeNode 12 85 12 [1,0,7,8,10,0,4,0,6,3,2] [] [] t146453 = true := by
  dsimp only [t146453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179027_ok,t179028_ok,t179029_ok,t179030_ok]
  decide +kernel
def t107246 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t107246_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,10,9,8,7,5] [] [] t107246 = true := by
  decide +kernel
def t107245 : CertTree := (.conflictDup 3 6 8 11)
theorem t107245_ok : checkTreeNode 12 85 11 [2,1,0,4,10,6,0,9,8,7,5] [] [] t107245 = true := by
  decide +kernel
def t107244 : CertTree := (.conflictDup 1 4 8 10)
theorem t107244_ok : checkTreeNode 12 85 11 [2,1,10,4,0,6,0,9,8,7,5] [] [] t107244 = true := by
  decide +kernel
def t107243 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107243_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,0,9,8,7,5] [10] [] t107243 = true := by
  decide +kernel
def t107242 : CertTree := (.conflictDup 5 7 8 10)
theorem t107242_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,10,8,9,7,5] [] [] t107242 = true := by
  decide +kernel
def t107241 : CertTree := (.conflictDup 4 6 8 10)
theorem t107241_ok : checkTreeNode 12 85 11 [2,1,0,4,10,6,0,8,9,7,5] [] [] t107241 = true := by
  decide +kernel
def t107240 : CertTree := (.conflictDup 0 4 7 9)
theorem t107240_ok : checkTreeNode 12 85 11 [2,1,10,4,0,6,0,8,9,7,5] [] [] t107240 = true := by
  decide +kernel
def t107239 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107239_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,0,8,9,7,5] [10] [] t107239 = true := by
  decide +kernel
def t107238 : CertTree := (.conflictDup 6 8 8 10)
theorem t107238_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,9,8,10,7,5] [] [] t107238 = true := by
  decide +kernel
def t107237 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107237_ok : checkTreeNode 12 85 11 [2,1,0,4,10,6,9,8,0,7,5] [] [] t107237 = true := by
  decide +kernel
def t107236 : CertTree := (.conflictDup 0 4 6 8)
theorem t107236_ok : checkTreeNode 12 85 11 [2,1,10,4,0,6,9,8,0,7,5] [] [] t107236 = true := by
  decide +kernel
def t107235 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107235_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,9,8,0,7,5] [10] [] t107235 = true := by
  decide +kernel
def t107234 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t107234_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,8,10,9,7,5] [] [] t107234 = true := by
  decide +kernel
def t107233 : CertTree := (.conflictDup 4 6 8 10)
theorem t107233_ok : checkTreeNode 12 85 11 [2,1,0,4,10,6,8,0,9,7,5] [] [] t107233 = true := by
  decide +kernel
def t107232 : CertTree := (.conflictDup 2 4 5 7)
theorem t107232_ok : checkTreeNode 12 85 11 [2,1,10,4,0,6,8,0,9,7,5] [] [] t107232 = true := by
  decide +kernel
def t107231 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107231_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,8,0,9,7,5] [10] [] t107231 = true := by
  decide +kernel
def t107230 : CertTree := (.conflictDup 6 8 8 10)
theorem t107230_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,8,9,10,7,5] [] [] t107230 = true := by
  decide +kernel
def t107229 : CertTree := (.conflictDup 3 5 5 7)
theorem t107229_ok : checkTreeNode 12 85 11 [2,1,0,4,10,6,8,9,0,7,5] [] [] t107229 = true := by
  decide +kernel
def t107228 : CertTree := (.conflictDup 0 4 6 8)
theorem t107228_ok : checkTreeNode 12 85 11 [2,1,10,4,0,6,8,9,0,7,5] [] [] t107228 = true := by
  decide +kernel
def t107227 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107227_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,8,9,0,7,5] [10] [] t107227 = true := by
  decide +kernel
def t107226 : CertTree := (.conflictDup 5 7 7 9)
theorem t107226_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,10,9,7,8,5] [] [] t107226 = true := by
  decide +kernel
def t107225 : CertTree := (.conflictDup 3 6 8 11)
theorem t107225_ok : checkTreeNode 12 85 11 [2,1,0,4,10,6,0,9,7,8,5] [] [] t107225 = true := by
  decide +kernel
def t107224 : CertTree := (.conflictDup 0 3 9 11)
theorem t107224_ok : checkTreeNode 12 85 11 [2,1,10,4,0,6,0,9,7,8,5] [] [] t107224 = true := by
  decide +kernel
def t107223 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107223_ok : checkTreeNode 12 85 11 [2,1,0,4,0,6,0,9,7,8,5] [10] [] t107223 = true := by
  decide +kernel
def t106708 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t106708_ok : checkTreeNode 12 85 11 [1,0,0,8,7,0,4,10,6,3,2] [] [] t106708 = true := by
  decide +kernel
def t106707 : CertTree := (.dual 9998 [(833,p 0xb9683884185922082),(2500,p 0x842038a1082),(1667,p 0x18c6)] [])
theorem t106707_ok : checkTreeNode 12 85 11 [1,0,0,8,7,10,4,0,6,3,2] [] [] t106707 = true := by
  decide +kernel
def t106706 : CertTree := (.advance 8 11 t146465)
theorem t106706_ok : checkTreeNode 12 85 11 [1,0,10,8,7,0,4,0,6,3,2] [] [] t106706 = true := by
  dsimp only [t106706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146465_ok]
  decide +kernel
def t106705 : CertTree := (.conflictDup 0 2 8 11)
theorem t106705_ok : checkTreeNode 12 85 11 [1,10,0,8,7,0,4,0,6,3,2] [] [] t106705 = true := by
  decide +kernel
def t106704 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t106704_ok : checkTreeNode 12 85 11 [1,0,0,8,7,0,4,0,6,3,2] [10] [] t106704 = true := by
  decide +kernel
def t106703 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t106703_ok : checkTreeNode 12 85 11 [1,0,8,0,7,0,4,10,6,3,2] [] [] t106703 = true := by
  decide +kernel
def t106702 : CertTree := (.advance 8 11 t146464)
theorem t106702_ok : checkTreeNode 12 85 11 [1,0,8,0,7,10,4,0,6,3,2] [] [] t106702 = true := by
  dsimp only [t106702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146464_ok]
  decide +kernel
def t106701 : CertTree := (.advance 8 11 t146463)
theorem t106701_ok : checkTreeNode 12 85 11 [1,0,8,10,7,0,4,0,6,3,2] [] [] t106701 = true := by
  dsimp only [t106701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146463_ok]
  decide +kernel
def t106700 : CertTree := (.conflictDup 0 2 8 11)
theorem t106700_ok : checkTreeNode 12 85 11 [1,10,8,0,7,0,4,0,6,3,2] [] [] t106700 = true := by
  decide +kernel
def t106699 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t106699_ok : checkTreeNode 12 85 11 [1,0,8,0,7,0,4,0,6,3,2] [10] [] t106699 = true := by
  decide +kernel
def t106698 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t106698_ok : checkTreeNode 12 85 11 [1,0,0,7,8,0,4,10,6,3,2] [] [] t106698 = true := by
  decide +kernel
def t106697 : CertTree := (.advance 8 11 t146462)
theorem t106697_ok : checkTreeNode 12 85 11 [1,0,0,7,8,10,4,0,6,3,2] [] [] t106697 = true := by
  dsimp only [t106697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146462_ok]
  decide +kernel
def t106696 : CertTree := (.advance 8 11 t146461)
theorem t106696_ok : checkTreeNode 12 85 11 [1,0,10,7,8,0,4,0,6,3,2] [] [] t106696 = true := by
  dsimp only [t106696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146461_ok]
  decide +kernel
def t106695 : CertTree := (.conflictDup 0 2 8 11)
theorem t106695_ok : checkTreeNode 12 85 11 [1,10,0,7,8,0,4,0,6,3,2] [] [] t106695 = true := by
  decide +kernel
def t106694 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t106694_ok : checkTreeNode 12 85 11 [1,0,0,7,8,0,4,0,6,3,2] [10] [] t106694 = true := by
  decide +kernel
def t106693 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t106693_ok : checkTreeNode 12 85 11 [1,0,8,7,0,0,4,10,6,3,2] [] [] t106693 = true := by
  decide +kernel
def t106692 : CertTree := (.advance 8 11 t146460)
theorem t106692_ok : checkTreeNode 12 85 11 [1,0,8,7,0,10,4,0,6,3,2] [] [] t106692 = true := by
  dsimp only [t106692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146460_ok]
  decide +kernel
def t106691 : CertTree := (.advance 8 11 t146459)
theorem t106691_ok : checkTreeNode 12 85 11 [1,0,8,7,10,0,4,0,6,3,2] [] [] t106691 = true := by
  dsimp only [t106691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146459_ok]
  decide +kernel
def t106690 : CertTree := (.conflictDup 0 2 8 11)
theorem t106690_ok : checkTreeNode 12 85 11 [1,10,8,7,0,0,4,0,6,3,2] [] [] t106690 = true := by
  decide +kernel
def t106689 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t106689_ok : checkTreeNode 12 85 11 [1,0,8,7,0,0,4,0,6,3,2] [10] [] t106689 = true := by
  decide +kernel
def t106688 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t106688_ok : checkTreeNode 12 85 11 [1,0,7,0,0,8,4,10,6,3,2] [] [] t106688 = true := by
  decide +kernel
def t106687 : CertTree := (.advance 8 11 t146458)
theorem t106687_ok : checkTreeNode 12 85 11 [1,0,7,0,10,8,4,0,6,3,2] [] [] t106687 = true := by
  dsimp only [t106687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146458_ok]
  decide +kernel
def t106686 : CertTree := (.advance 8 11 t146457)
theorem t106686_ok : checkTreeNode 12 85 11 [1,0,7,10,0,8,4,0,6,3,2] [] [] t106686 = true := by
  dsimp only [t106686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146457_ok]
  decide +kernel
def t106685 : CertTree := (.conflictDup 0 2 8 11)
theorem t106685_ok : checkTreeNode 12 85 11 [1,10,7,0,0,8,4,0,6,3,2] [] [] t106685 = true := by
  decide +kernel
def t106684 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t106684_ok : checkTreeNode 12 85 11 [1,0,7,0,0,8,4,0,6,3,2] [10] [] t106684 = true := by
  decide +kernel
def t106683 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t106683_ok : checkTreeNode 12 85 11 [1,0,7,0,8,0,4,10,6,3,2] [] [] t106683 = true := by
  decide +kernel
def t106682 : CertTree := (.advance 8 11 t146456)
theorem t106682_ok : checkTreeNode 12 85 11 [1,0,7,0,8,10,4,0,6,3,2] [] [] t106682 = true := by
  dsimp only [t106682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146456_ok]
  decide +kernel
def t106681 : CertTree := (.advance 8 11 t146455)
theorem t106681_ok : checkTreeNode 12 85 11 [1,0,7,10,8,0,4,0,6,3,2] [] [] t106681 = true := by
  dsimp only [t106681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146455_ok]
  decide +kernel
def t106680 : CertTree := (.conflictDup 0 2 8 11)
theorem t106680_ok : checkTreeNode 12 85 11 [1,10,7,0,8,0,4,0,6,3,2] [] [] t106680 = true := by
  decide +kernel
def t106679 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t106679_ok : checkTreeNode 12 85 11 [1,0,7,0,8,0,4,0,6,3,2] [10] [] t106679 = true := by
  decide +kernel
def t106678 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t106678_ok : checkTreeNode 12 85 11 [1,0,7,8,0,0,4,10,6,3,2] [] [] t106678 = true := by
  decide +kernel
def t106677 : CertTree := (.advance 8 11 t146454)
theorem t106677_ok : checkTreeNode 12 85 11 [1,0,7,8,0,10,4,0,6,3,2] [] [] t106677 = true := by
  dsimp only [t106677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146454_ok]
  decide +kernel
def t106676 : CertTree := (.advance 8 11 t146453)
theorem t106676_ok : checkTreeNode 12 85 11 [1,0,7,8,10,0,4,0,6,3,2] [] [] t106676 = true := by
  dsimp only [t106676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146453_ok]
  decide +kernel
def t106675 : CertTree := (.conflictDup 0 2 8 11)
theorem t106675_ok : checkTreeNode 12 85 11 [1,10,7,8,0,0,4,0,6,3,2] [] [] t106675 = true := by
  decide +kernel
def t106674 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t106674_ok : checkTreeNode 12 85 11 [1,0,7,8,0,0,4,0,6,3,2] [10] [] t106674 = true := by
  decide +kernel
def t69150 : CertTree := (.branch false t107243 [(2,t107244),(4,t107245),(6,t107246)])
theorem t69150_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,0,9,8,7,5] [] [] t69150 = true := by
  dsimp only [t69150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107243_ok,t107244_ok,t107245_ok,t107246_ok]
  decide +kernel
def t69149 : CertTree := (.conflictDup 5 7 8 10)
theorem t69149_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,9,0,8,7,5] [] [] t69149 = true := by
  decide +kernel
def t69148 : CertTree := (.conflictDup 4 6 8 10)
theorem t69148_ok : checkTreeNode 12 85 10 [2,1,0,4,9,6,0,0,8,7,5] [] [] t69148 = true := by
  decide +kernel
def t69147 : CertTree := (.conflictDup 0 3 9 11)
theorem t69147_ok : checkTreeNode 12 85 10 [2,1,9,4,0,6,0,0,8,7,5] [] [] t69147 = true := by
  decide +kernel
def t69146 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69146_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,0,0,8,7,5] [9] [] t69146 = true := by
  decide +kernel
def t69145 : CertTree := (.branch false t107239 [(2,t107240),(4,t107241),(6,t107242)])
theorem t69145_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,0,8,9,7,5] [] [] t69145 = true := by
  dsimp only [t69145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107239_ok,t107240_ok,t107241_ok,t107242_ok]
  decide +kernel
def t69144 : CertTree := (.branch false t107235 [(2,t107236),(4,t107237),(8,t107238)])
theorem t69144_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,9,8,0,7,5] [] [] t69144 = true := by
  dsimp only [t69144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107235_ok,t107236_ok,t107237_ok,t107238_ok]
  decide +kernel
def t69143 : CertTree := (.dual 20 [(1,p 0x5cb4a0b94730839441c834618830c2),(1,p 0x5cb4a0990730739439c82c518820c2)] [])
theorem t69143_ok : checkTreeNode 12 85 10 [2,1,0,4,9,6,0,8,0,7,5] [] [] t69143 = true := by
  decide +kernel
def t69142 : CertTree := (.conflictDup 0 3 9 11)
theorem t69142_ok : checkTreeNode 12 85 10 [2,1,9,4,0,6,0,8,0,7,5] [] [] t69142 = true := by
  decide +kernel
def t69141 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69141_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,0,8,0,7,5] [9] [] t69141 = true := by
  decide +kernel
def t69140 : CertTree := (.branch false t107231 [(2,t107232),(4,t107233),(7,t107234)])
theorem t69140_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,8,0,9,7,5] [] [] t69140 = true := by
  dsimp only [t69140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107231_ok,t107232_ok,t107233_ok,t107234_ok]
  decide +kernel
def t69139 : CertTree := (.branch false t107227 [(2,t107228),(4,t107229),(8,t107230)])
theorem t69139_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,8,9,0,7,5] [] [] t69139 = true := by
  dsimp only [t69139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107227_ok,t107228_ok,t107229_ok,t107230_ok]
  decide +kernel
def t69138 : CertTree := (.dual 20 [(1,p 0x5d72d07148308414420834618830c2),(1,p 0x175c941c420c2c518820c2)] [])
theorem t69138_ok : checkTreeNode 12 85 10 [2,1,0,4,9,6,8,0,0,7,5] [] [] t69138 = true := by
  decide +kernel
def t69137 : CertTree := (.conflictDup 0 3 9 11)
theorem t69137_ok : checkTreeNode 12 85 10 [2,1,9,4,0,6,8,0,0,7,5] [] [] t69137 = true := by
  decide +kernel
def t69136 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69136_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,8,0,0,7,5] [9] [] t69136 = true := by
  decide +kernel
def t69135 : CertTree := (.branch false t107223 [(2,t107224),(4,t107225),(6,t107226)])
theorem t69135_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,0,9,7,8,5] [] [] t69135 = true := by
  dsimp only [t69135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107223_ok,t107224_ok,t107225_ok,t107226_ok]
  decide +kernel
def t69134 : CertTree := (.conflictDup 5 7 8 10)
theorem t69134_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,9,0,7,8,5] [] [] t69134 = true := by
  decide +kernel
def t69133 : CertTree := (.conflictDup 3 5 9 11)
theorem t69133_ok : checkTreeNode 12 85 10 [2,1,0,4,9,6,0,0,7,8,5] [] [] t69133 = true := by
  decide +kernel
def t69132 : CertTree := (.conflictDup 2 4 9 11)
theorem t69132_ok : checkTreeNode 12 85 10 [2,1,9,4,0,6,0,0,7,8,5] [] [] t69132 = true := by
  decide +kernel
def t69131 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69131_ok : checkTreeNode 12 85 10 [2,1,0,4,0,6,0,0,7,8,5] [9] [] t69131 = true := by
  decide +kernel
def t68726 : CertTree := (.branch false t106704 [(1,t106705),(2,t106706),(5,t106707),(7,t106708)])
theorem t68726_ok : checkTreeNode 12 85 10 [1,0,0,8,7,0,4,0,6,3,2] [] [] t68726 = true := by
  dsimp only [t68726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106704_ok,t106705_ok,t106706_ok,t106707_ok,t106708_ok]
  decide +kernel
def t68725 : CertTree := (.branch false t106699 [(1,t106700),(3,t106701),(5,t106702),(7,t106703)])
theorem t68725_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,4,0,6,3,2] [] [] t68725 = true := by
  dsimp only [t68725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106699_ok,t106700_ok,t106701_ok,t106702_ok,t106703_ok]
  decide +kernel
def t68724 : CertTree := (.branch false t106694 [(1,t106695),(2,t106696),(5,t106697),(7,t106698)])
theorem t68724_ok : checkTreeNode 12 85 10 [1,0,0,7,8,0,4,0,6,3,2] [] [] t68724 = true := by
  dsimp only [t68724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106694_ok,t106695_ok,t106696_ok,t106697_ok,t106698_ok]
  decide +kernel
def t68723 : CertTree := (.branch false t106689 [(1,t106690),(4,t106691),(5,t106692),(7,t106693)])
theorem t68723_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,4,0,6,3,2] [] [] t68723 = true := by
  dsimp only [t68723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106689_ok,t106690_ok,t106691_ok,t106692_ok,t106693_ok]
  decide +kernel
def t68722 : CertTree := (.branch false t106684 [(1,t106685),(3,t106686),(4,t106687),(7,t106688)])
theorem t68722_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,4,0,6,3,2] [] [] t68722 = true := by
  dsimp only [t68722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106684_ok,t106685_ok,t106686_ok,t106687_ok,t106688_ok]
  decide +kernel
def t68721 : CertTree := (.branch false t106679 [(1,t106680),(3,t106681),(5,t106682),(7,t106683)])
theorem t68721_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,4,0,6,3,2] [] [] t68721 = true := by
  dsimp only [t68721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106679_ok,t106680_ok,t106681_ok,t106682_ok,t106683_ok]
  decide +kernel
def t68720 : CertTree := (.branch false t106674 [(1,t106675),(4,t106676),(5,t106677),(7,t106678)])
theorem t68720_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,4,0,6,3,2] [] [] t68720 = true := by
  dsimp only [t68720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106674_ok,t106675_ok,t106676_ok,t106677_ok,t106678_ok]
  decide +kernel
def t37011 : CertTree := (.branch false t69146 [(2,t69147),(4,t69148),(6,t69149),(7,t69150)])
theorem t37011_ok : checkTreeNode 12 85 9 [2,1,0,4,0,6,0,0,8,7,5] [] [] t37011 = true := by
  dsimp only [t37011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69146_ok,t69147_ok,t69148_ok,t69149_ok,t69150_ok]
  decide +kernel
def t37010 : CertTree := (.branch false t69141 [(2,t69142),(4,t69143),(6,t69144),(8,t69145)])
theorem t37010_ok : checkTreeNode 12 85 9 [2,1,0,4,0,6,0,8,0,7,5] [] [] t37010 = true := by
  dsimp only [t37010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69141_ok,t69142_ok,t69143_ok,t69144_ok,t69145_ok]
  decide +kernel
def t37009 : CertTree := (.branch false t69136 [(2,t69137),(4,t69138),(7,t69139),(8,t69140)])
theorem t37009_ok : checkTreeNode 12 85 9 [2,1,0,4,0,6,8,0,0,7,5] [] [] t37009 = true := by
  dsimp only [t37009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69136_ok,t69137_ok,t69138_ok,t69139_ok,t69140_ok]
  decide +kernel
def t37008 : CertTree := (.conflictDup 3 5 9 11)
theorem t37008_ok : checkTreeNode 12 85 9 [2,1,0,4,8,6,0,0,0,7,5] [] [] t37008 = true := by
  decide +kernel
def t37007 : CertTree := (.conflictDup 2 4 9 11)
theorem t37007_ok : checkTreeNode 12 85 9 [2,1,8,4,0,6,0,0,0,7,5] [] [] t37007 = true := by
  decide +kernel
def t37006 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37006_ok : checkTreeNode 12 85 9 [2,1,0,4,0,6,0,0,0,7,5] [8] [] t37006 = true := by
  decide +kernel
def t37005 : CertTree := (.branch false t69131 [(2,t69132),(4,t69133),(6,t69134),(7,t69135)])
theorem t37005_ok : checkTreeNode 12 85 9 [2,1,0,4,0,6,0,0,7,8,5] [] [] t37005 = true := by
  dsimp only [t37005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69131_ok,t69132_ok,t69133_ok,t69134_ok,t69135_ok]
  decide +kernel
def t37004 : CertTree := (.dual 33 [(1,p 0x172d4916a41728e626414834618830c2),(3,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t37004_ok : checkTreeNode 12 85 9 [2,1,0,4,0,6,0,8,7,0,5] [] [] t37004 = true := by
  decide +kernel
def t37003 : CertTree := (.dual 9 [(1,p 0x172d492e520e25061e39482c518828c2)] [])
theorem t37003_ok : checkTreeNode 12 85 9 [2,1,0,4,0,6,8,0,7,0,5] [] [] t37003 = true := by
  decide +kernel
def t37002 : CertTree := (.dual 9997 [(833,p 0x172d492ea92730839441c834618830c2),(834,p 0x2d4a2239ce)] [])
theorem t37002_ok : checkTreeNode 12 85 9 [2,1,0,4,8,6,0,0,7,0,5] [] [] t37002 = true := by
  decide +kernel
def t37001 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t37001_ok : checkTreeNode 12 85 9 [2,1,8,4,0,6,0,0,7,0,5] [] [] t37001 = true := by
  decide +kernel
def t37000 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t37000_ok : checkTreeNode 12 85 9 [2,1,0,4,0,6,0,0,7,0,5] [8] [] t37000 = true := by
  decide +kernel
def t36849 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36849_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,4,8,6,3,2] [] [] t36849 = true := by
  decide +kernel
def t36848 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2d051e7962882),(2,p 0x21081638a1082),(2,p 0x21081238a1082),(2,p 0x1238a1082)] [])
theorem t36848_ok : checkTreeNode 12 85 9 [1,0,0,0,7,8,4,0,6,3,2] [] [] t36848 = true := by
  decide +kernel
def t36847 : CertTree := (.advance 8 10 t68726)
theorem t36847_ok : checkTreeNode 12 85 9 [1,0,0,8,7,0,4,0,6,3,2] [] [] t36847 = true := by
  dsimp only [t36847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68726_ok]
  decide +kernel
def t36846 : CertTree := (.advance 8 10 t68725)
theorem t36846_ok : checkTreeNode 12 85 9 [1,0,8,0,7,0,4,0,6,3,2] [] [] t36846 = true := by
  dsimp only [t36846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68725_ok]
  decide +kernel
def t36845 : CertTree := (.conflictDup 0 2 8 10)
theorem t36845_ok : checkTreeNode 12 85 9 [1,8,0,0,7,0,4,0,6,3,2] [] [] t36845 = true := by
  decide +kernel
def t36844 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36844_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,4,0,6,3,2] [8] [] t36844 = true := by
  decide +kernel
def t36843 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36843_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,4,8,6,3,2] [] [] t36843 = true := by
  decide +kernel
def t36842 : CertTree := (.dual 10000 [(909,p 0x5cb41c520c3c72906922082),(2273,p 0x529438a1082),(454,p 0x529418c6)] [])
theorem t36842_ok : checkTreeNode 12 85 9 [1,0,0,7,0,8,4,0,6,3,2] [] [] t36842 = true := by
  decide +kernel
def t36841 : CertTree := (.advance 8 10 t68724)
theorem t36841_ok : checkTreeNode 12 85 9 [1,0,0,7,8,0,4,0,6,3,2] [] [] t36841 = true := by
  dsimp only [t36841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68724_ok]
  decide +kernel
def t36840 : CertTree := (.advance 8 10 t68723)
theorem t36840_ok : checkTreeNode 12 85 9 [1,0,8,7,0,0,4,0,6,3,2] [] [] t36840 = true := by
  dsimp only [t36840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68723_ok]
  decide +kernel
def t36839 : CertTree := (.conflictDup 0 2 8 10)
theorem t36839_ok : checkTreeNode 12 85 9 [1,8,0,7,0,0,4,0,6,3,2] [] [] t36839 = true := by
  decide +kernel
def t36838 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36838_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,4,0,6,3,2] [8] [] t36838 = true := by
  decide +kernel
def t36837 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36837_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,4,8,6,3,2] [] [] t36837 = true := by
  decide +kernel
def t36836 : CertTree := (.advance 8 10 t68722)
theorem t36836_ok : checkTreeNode 12 85 9 [1,0,7,0,0,8,4,0,6,3,2] [] [] t36836 = true := by
  dsimp only [t36836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68722_ok]
  decide +kernel
def t36835 : CertTree := (.advance 8 10 t68721)
theorem t36835_ok : checkTreeNode 12 85 9 [1,0,7,0,8,0,4,0,6,3,2] [] [] t36835 = true := by
  dsimp only [t36835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68721_ok]
  decide +kernel
def t36834 : CertTree := (.advance 8 10 t68720)
theorem t36834_ok : checkTreeNode 12 85 9 [1,0,7,8,0,0,4,0,6,3,2] [] [] t36834 = true := by
  dsimp only [t36834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68720_ok]
  decide +kernel
def t36833 : CertTree := (.conflictDup 0 2 8 10)
theorem t36833_ok : checkTreeNode 12 85 9 [1,8,7,0,0,0,4,0,6,3,2] [] [] t36833 = true := by
  decide +kernel
def t36832 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t36832_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,4,0,6,3,2] [8] [] t36832 = true := by
  decide +kernel
def t18629 : CertTree := (.branch false t37006 [(2,t37007),(4,t37008),(6,t37009),(7,t37010),(8,t37011)])
theorem t18629_ok : checkTreeNode 12 85 8 [2,1,0,4,0,6,0,0,0,7,5] [] [] t18629 = true := by
  dsimp only [t18629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37006_ok,t37007_ok,t37008_ok,t37009_ok,t37010_ok,t37011_ok]
  decide +kernel
def t18628 : CertTree := (.branch false t37000 [(2,t37001),(4,t37002),(6,t37003),(7,t37004),(9,t37005)])
theorem t18628_ok : checkTreeNode 12 85 8 [2,1,0,4,0,6,0,0,7,0,5] [] [] t18628 = true := by
  dsimp only [t18628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37000_ok,t37001_ok,t37002_ok,t37003_ok,t37004_ok,t37005_ok]
  decide +kernel
def t18627 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t18627_ok : checkTreeNode 12 85 8 [2,1,0,4,0,6,0,7,0,0,5] [] [] t18627 = true := by
  decide +kernel
def t18626 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t18626_ok : checkTreeNode 12 85 8 [2,1,0,4,0,6,7,0,0,0,5] [] [] t18626 = true := by
  decide +kernel
def t18625 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t18625_ok : checkTreeNode 12 85 8 [2,1,0,4,7,6,0,0,0,0,5] [] [] t18625 = true := by
  decide +kernel
def t18624 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t18624_ok : checkTreeNode 12 85 8 [2,1,7,4,0,6,0,0,0,0,5] [] [] t18624 = true := by
  decide +kernel
def t18623 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t18623_ok : checkTreeNode 12 85 8 [2,1,0,4,0,6,0,0,0,0,5] [7] [] t18623 = true := by
  decide +kernel
def t18579 : CertTree := (.conflictDup 6 8 8 11)
theorem t18579_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,4,7,6,3,2] [] [] t18579 = true := by
  decide +kernel
def t18578 : CertTree := (.conflictDup 5 7 8 11)
theorem t18578_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,4,0,6,3,2] [] [] t18578 = true := by
  decide +kernel
def t18577 : CertTree := (.branch false t36844 [(1,t36845),(2,t36846),(3,t36847),(5,t36848),(7,t36849)])
theorem t18577_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,4,0,6,3,2] [] [] t18577 = true := by
  dsimp only [t18577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36844_ok,t36845_ok,t36846_ok,t36847_ok,t36848_ok,t36849_ok]
  decide +kernel
def t18576 : CertTree := (.branch false t36838 [(1,t36839),(2,t36840),(4,t36841),(5,t36842),(7,t36843)])
theorem t18576_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,4,0,6,3,2] [] [] t18576 = true := by
  dsimp only [t18576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36838_ok,t36839_ok,t36840_ok,t36841_ok,t36842_ok,t36843_ok]
  decide +kernel
def t18575 : CertTree := (.branch false t36832 [(1,t36833),(3,t36834),(4,t36835),(5,t36836),(7,t36837)])
theorem t18575_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,4,0,6,3,2] [] [] t18575 = true := by
  dsimp only [t18575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36832_ok,t36833_ok,t36834_ok,t36835_ok,t36836_ok,t36837_ok]
  decide +kernel
def t18574 : CertTree := (.dual 10002 [(526,p 0xb9683933cd24418820c2),(527,p 0xb9483913cb24318818c2),(526,p 0x21081e59218c6),(1053,p 0x1e59218c6),(526,p 0x1a59218c6),(2631,p 0x59218c6),(527,p 0x162108)] [])
theorem t18574_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,4,0,6,3,2] [] [] t18574 = true := by
  decide +kernel
def t18573 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t18573_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,4,0,6,3,2] [7] [] t18573 = true := by
  decide +kernel
def t8671 : CertTree := (.branch false t18623 [(2,t18624),(4,t18625),(6,t18626),(7,t18627),(8,t18628),(9,t18629)])
theorem t8671_ok : checkTreeNode 12 85 7 [2,1,0,4,0,6,0,0,0,0,5] [] [] t8671 = true := by
  dsimp only [t8671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18623_ok,t18624_ok,t18625_ok,t18626_ok,t18627_ok,t18628_ok,t18629_ok]
  decide +kernel
def t8670 : CertTree := (.dual 40 [(1,p 0x5d75d74c8314418834618830c2),(1,p 0x5d75d74c8314398834518828c2),(2,p 0x5d75d344731439882c518828c2),(3,p 0xbaa89e318c)] [])
theorem t8670_ok : checkTreeNode 12 85 7 [2,1,0,4,6,0,0,0,0,0,5] [] [] t8670 = true := by
  decide +kernel
def t8669 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t8669_ok : checkTreeNode 12 85 7 [2,1,6,4,0,0,0,0,0,0,5] [] [] t8669 = true := by
  decide +kernel
def t8668 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t8668_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,0,0,0,0,5] [6] [] t8668 = true := by
  decide +kernel
def t8651 : CertTree := (.dual 10001 [(234,p 0xbae79e6922082),(351,p 0xa9e79a5922082),(351,p 0x99e79a58e1882),(204,p 0x99e79a48e1882),(410,p 0x79e69648e1882),(146,p 0x79e69648a1082),(29,p 0x79e69638a1082),(1140,p 0x79a59238a1082)] [])
theorem t8651_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,0,4,6,3,2] [] [] t8651 = true := by
  decide +kernel
def t8644 : CertTree := (.dual 48 [(2,p 0x5cb4a0ba689e6962882),(1,p 0x5cb4a09a279a5922082),(2,p 0x5cb4a08a279a4922082),(3,p 0xb4a489e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t8644_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,0,4,0,3,2] [6] [] t8644 = true := by
  decide +kernel
def t8643 : CertTree := (.branch false t18573 [(1,t18574),(2,t18575),(3,t18576),(4,t18577),(5,t18578),(7,t18579)])
theorem t8643_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,0,6,3,2] [] [] t8643 = true := by
  dsimp only [t8643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18573_ok,t18574_ok,t18575_ok,t18576_ok,t18577_ok,t18578_ok,t18579_ok]
  decide +kernel
end Pure12L85
