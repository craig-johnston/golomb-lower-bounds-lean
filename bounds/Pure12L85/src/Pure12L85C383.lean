import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211077 : CertTree := (.conflictDup 3 6 7 11)
theorem t211077_ok : checkTreeNode 12 85 18 [1,13,11,9,6,12,4,17,3,5,2] [] [] t211077 = true := by
  decide +kernel
def t211076 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211076_ok : checkTreeNode 12 85 18 [1,13,11,9,6,12,4,0,3,5,2] [17] [] t211076 = true := by
  decide +kernel
def t210742 : CertTree := (.branch false t211076 [(7,t211077)])
theorem t210742_ok : checkTreeNode 12 85 17 [1,13,11,9,6,12,4,0,3,5,2] [] [] t210742 = true := by
  dsimp only [t210742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211076_ok,t211077_ok]
  decide +kernel
def t209786 : CertTree := (.advance 5 7 t210742)
theorem t209786_ok : checkTreeNode 12 85 16 [1,13,11,9,6,12,4,0,3,5,2] [] [] t209786 = true := by
  dsimp only [t209786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210742_ok]
  decide +kernel
def t206395 : CertTree := (.advance 3 5 t209786)
theorem t206395_ok : checkTreeNode 12 85 15 [1,13,11,9,6,12,4,0,3,5,2] [] [] t206395 = true := by
  dsimp only [t206395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209786_ok]
  decide +kernel
def t206394 : CertTree := (.conflictDup 0 3 7 11)
theorem t206394_ok : checkTreeNode 12 85 15 [1,12,11,9,6,0,4,14,3,5,2] [] [] t206394 = true := by
  decide +kernel
def t206393 : CertTree := (.conflictDup 0 3 4 7)
theorem t206393_ok : checkTreeNode 12 85 15 [1,12,11,9,6,14,4,0,3,5,2] [] [] t206393 = true := by
  decide +kernel
def t206392 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206392_ok : checkTreeNode 12 85 15 [1,12,11,9,6,0,4,0,3,5,2] [14] [] t206392 = true := by
  decide +kernel
def t206391 : CertTree := (.conflictDup 5 7 7 9)
theorem t206391_ok : checkTreeNode 12 85 15 [1,11,0,9,6,13,4,14,3,5,2] [] [] t206391 = true := by
  decide +kernel
def t206390 : CertTree := (.conflictDup 2 4 4 7)
theorem t206390_ok : checkTreeNode 12 85 15 [1,11,14,9,6,13,4,0,3,5,2] [] [] t206390 = true := by
  decide +kernel
def t206389 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206389_ok : checkTreeNode 12 85 15 [1,11,0,9,6,13,4,0,3,5,2] [14] [] t206389 = true := by
  decide +kernel
def t206388 : CertTree := (.conflictDup 1 3 7 11)
theorem t206388_ok : checkTreeNode 12 85 15 [1,11,13,9,6,0,4,14,3,5,2] [] [] t206388 = true := by
  decide +kernel
def t206387 : CertTree := (.conflictDup 1 3 4 7)
theorem t206387_ok : checkTreeNode 12 85 15 [1,11,13,9,6,14,4,0,3,5,2] [] [] t206387 = true := by
  decide +kernel
def t206386 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206386_ok : checkTreeNode 12 85 15 [1,11,13,9,6,0,4,0,3,5,2] [14] [] t206386 = true := by
  decide +kernel
def t206385 : CertTree := (.conflictDup 0 3 7 10)
theorem t206385_ok : checkTreeNode 12 85 15 [1,12,9,11,6,0,4,14,3,5,2] [] [] t206385 = true := by
  decide +kernel
def t206384 : CertTree := (.conflictDup 2 4 4 6)
theorem t206384_ok : checkTreeNode 12 85 15 [1,12,9,11,6,14,4,0,3,5,2] [] [] t206384 = true := by
  decide +kernel
def t206383 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206383_ok : checkTreeNode 12 85 15 [1,12,9,11,6,0,4,0,3,5,2] [14] [] t206383 = true := by
  decide +kernel
def t206382 : CertTree := (.conflictDup 4 7 7 11)
theorem t206382_ok : checkTreeNode 12 85 15 [1,12,6,0,9,11,4,14,3,5,2] [] [] t206382 = true := by
  decide +kernel
def t206381 : CertTree := (.conflictDup 2 4 4 6)
theorem t206381_ok : checkTreeNode 12 85 15 [1,12,6,14,9,11,4,0,3,5,2] [] [] t206381 = true := by
  decide +kernel
def t206380 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t206380_ok : checkTreeNode 12 85 15 [1,12,6,0,9,11,4,0,3,5,2] [14] [] t206380 = true := by
  decide +kernel
def t196963 : CertTree := (.conflictDup 5 7 7 9)
theorem t196963_ok : checkTreeNode 12 85 14 [1,0,11,9,6,12,4,13,3,5,2] [] [] t196963 = true := by
  decide +kernel
def t196962 : CertTree := (.advance 0 2 t206395)
theorem t196962_ok : checkTreeNode 12 85 14 [1,13,11,9,6,12,4,0,3,5,2] [] [] t196962 = true := by
  dsimp only [t196962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206395_ok]
  decide +kernel
def t196961 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196961_ok : checkTreeNode 12 85 14 [1,0,11,9,6,12,4,0,3,5,2] [13] [] t196961 = true := by
  decide +kernel
def t196960 : CertTree := (.branch false t206392 [(5,t206393),(7,t206394)])
theorem t196960_ok : checkTreeNode 12 85 14 [1,12,11,9,6,0,4,0,3,5,2] [] [] t196960 = true := by
  dsimp only [t196960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206392_ok,t206393_ok,t206394_ok]
  decide +kernel
def t196959 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t196959_ok : checkTreeNode 12 85 14 [1,11,0,9,6,0,4,13,3,5,2] [] [] t196959 = true := by
  decide +kernel
def t196958 : CertTree := (.branch false t206389 [(2,t206390),(7,t206391)])
theorem t196958_ok : checkTreeNode 12 85 14 [1,11,0,9,6,13,4,0,3,5,2] [] [] t196958 = true := by
  dsimp only [t196958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206389_ok,t206390_ok,t206391_ok]
  decide +kernel
def t196957 : CertTree := (.branch false t206386 [(5,t206387),(7,t206388)])
theorem t196957_ok : checkTreeNode 12 85 14 [1,11,13,9,6,0,4,0,3,5,2] [] [] t196957 = true := by
  dsimp only [t196957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206386_ok,t206387_ok,t206388_ok]
  decide +kernel
def t196956 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196956_ok : checkTreeNode 12 85 14 [1,11,0,9,6,0,4,0,3,5,2] [13] [] t196956 = true := by
  decide +kernel
def t196955 : CertTree := (.conflictDup 5 7 7 9)
theorem t196955_ok : checkTreeNode 12 85 14 [1,0,9,11,6,12,4,13,3,5,2] [] [] t196955 = true := by
  decide +kernel
def t196954 : CertTree := (.conflictDup 1 3 4 7)
theorem t196954_ok : checkTreeNode 12 85 14 [1,13,9,11,6,12,4,0,3,5,2] [] [] t196954 = true := by
  decide +kernel
def t196953 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196953_ok : checkTreeNode 12 85 14 [1,0,9,11,6,12,4,0,3,5,2] [13] [] t196953 = true := by
  decide +kernel
def t196952 : CertTree := (.branch false t206383 [(5,t206384),(7,t206385)])
theorem t196952_ok : checkTreeNode 12 85 14 [1,12,9,11,6,0,4,0,3,5,2] [] [] t196952 = true := by
  dsimp only [t196952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206383_ok,t206384_ok,t206385_ok]
  decide +kernel
def t196951 : CertTree := (.conflictDup 3 5 7 10)
theorem t196951_ok : checkTreeNode 12 85 14 [1,0,6,12,9,11,4,13,3,5,2] [] [] t196951 = true := by
  decide +kernel
def t196950 : CertTree := (.conflictDup 0 3 4 6)
theorem t196950_ok : checkTreeNode 12 85 14 [1,13,6,12,9,11,4,0,3,5,2] [] [] t196950 = true := by
  decide +kernel
def t196949 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196949_ok : checkTreeNode 12 85 14 [1,0,6,12,9,11,4,0,3,5,2] [13] [] t196949 = true := by
  decide +kernel
def t196948 : CertTree := (.branch false t206380 [(3,t206381),(7,t206382)])
theorem t196948_ok : checkTreeNode 12 85 14 [1,12,6,0,9,11,4,0,3,5,2] [] [] t196948 = true := by
  dsimp only [t196948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206380_ok,t206381_ok,t206382_ok]
  decide +kernel
def t196947 : CertTree := (.conflictDup 4 6 7 10)
theorem t196947_ok : checkTreeNode 12 85 14 [1,0,6,11,9,12,4,13,3,5,2] [] [] t196947 = true := by
  decide +kernel
def t196946 : CertTree := (.conflictDup 0 3 3 5)
theorem t196946_ok : checkTreeNode 12 85 14 [1,13,6,11,9,12,4,0,3,5,2] [] [] t196946 = true := by
  decide +kernel
def t196945 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196945_ok : checkTreeNode 12 85 14 [1,0,6,11,9,12,4,0,3,5,2] [13] [] t196945 = true := by
  decide +kernel
def t196944 : CertTree := (.conflictDup 4 6 7 11)
theorem t196944_ok : checkTreeNode 12 85 14 [1,0,6,9,11,12,4,13,3,5,2] [] [] t196944 = true := by
  decide +kernel
def t196943 : CertTree := (.conflictDup 0 3 3 5)
theorem t196943_ok : checkTreeNode 12 85 14 [1,13,6,9,11,12,4,0,3,5,2] [] [] t196943 = true := by
  decide +kernel
def t196942 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196942_ok : checkTreeNode 12 85 14 [1,0,6,9,11,12,4,0,3,5,2] [13] [] t196942 = true := by
  decide +kernel
def t179586 : CertTree := (.conflictDup 3 6 6 8)
theorem t179586_ok : checkTreeNode 12 85 13 [2,1,0,4,10,7,9,12,8,5,6] [] [] t179586 = true := by
  decide +kernel
def t179585 : CertTree := (.conflictDup 0 4 8 11)
theorem t179585_ok : checkTreeNode 12 85 13 [2,1,12,4,10,7,9,0,8,5,6] [] [] t179585 = true := by
  decide +kernel
def t179584 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179584_ok : checkTreeNode 12 85 13 [2,1,0,4,10,7,9,0,8,5,6] [12] [] t179584 = true := by
  decide +kernel
def t177007 : CertTree := (.conflictDup 2 4 7 10)
theorem t177007_ok : checkTreeNode 12 85 13 [1,0,11,9,6,0,4,12,3,5,2] [] [] t177007 = true := by
  decide +kernel
def t177006 : CertTree := (.branch false t196961 [(1,t196962),(7,t196963)])
theorem t177006_ok : checkTreeNode 12 85 13 [1,0,11,9,6,12,4,0,3,5,2] [] [] t177006 = true := by
  dsimp only [t177006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196961_ok,t196962_ok,t196963_ok]
  decide +kernel
def t177005 : CertTree := (.advance 0 2 t196960)
theorem t177005_ok : checkTreeNode 12 85 13 [1,12,11,9,6,0,4,0,3,5,2] [] [] t177005 = true := by
  dsimp only [t177005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196960_ok]
  decide +kernel
def t177004 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t177004_ok : checkTreeNode 12 85 13 [1,0,11,9,6,0,4,0,3,5,2] [12] [] t177004 = true := by
  decide +kernel
def t177003 : CertTree := (.branch false t196956 [(2,t196957),(5,t196958),(7,t196959)])
theorem t177003_ok : checkTreeNode 12 85 13 [1,11,0,9,6,0,4,0,3,5,2] [] [] t177003 = true := by
  dsimp only [t177003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196956_ok,t196957_ok,t196958_ok,t196959_ok]
  decide +kernel
def t177002 : CertTree := (.conflictDup 5 7 7 9)
theorem t177002_ok : checkTreeNode 12 85 13 [1,0,9,0,6,11,4,12,3,5,2] [] [] t177002 = true := by
  decide +kernel
def t177001 : CertTree := (.conflictDup 2 4 4 7)
theorem t177001_ok : checkTreeNode 12 85 13 [1,0,9,12,6,11,4,0,3,5,2] [] [] t177001 = true := by
  decide +kernel
def t177000 : CertTree := (.conflictDup 1 3 4 7)
theorem t177000_ok : checkTreeNode 12 85 13 [1,12,9,0,6,11,4,0,3,5,2] [] [] t177000 = true := by
  decide +kernel
def t176999 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176999_ok : checkTreeNode 12 85 13 [1,0,9,0,6,11,4,0,3,5,2] [12] [] t176999 = true := by
  decide +kernel
def t176998 : CertTree := (.conflictDup 2 4 7 10)
theorem t176998_ok : checkTreeNode 12 85 13 [1,0,9,11,6,0,4,12,3,5,2] [] [] t176998 = true := by
  decide +kernel
def t176997 : CertTree := (.branch false t196953 [(1,t196954),(7,t196955)])
theorem t176997_ok : checkTreeNode 12 85 13 [1,0,9,11,6,12,4,0,3,5,2] [] [] t176997 = true := by
  dsimp only [t176997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196953_ok,t196954_ok,t196955_ok]
  decide +kernel
def t176996 : CertTree := (.advance 0 2 t196952)
theorem t176996_ok : checkTreeNode 12 85 13 [1,12,9,11,6,0,4,0,3,5,2] [] [] t176996 = true := by
  dsimp only [t176996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196952_ok]
  decide +kernel
def t176995 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176995_ok : checkTreeNode 12 85 13 [1,0,9,11,6,0,4,0,3,5,2] [12] [] t176995 = true := by
  decide +kernel
def t176994 : CertTree := (.conflictDup 4 6 7 10)
theorem t176994_ok : checkTreeNode 12 85 13 [1,0,6,0,9,11,4,12,3,5,2] [] [] t176994 = true := by
  decide +kernel
def t176993 : CertTree := (.branch false t196949 [(1,t196950),(7,t196951)])
theorem t176993_ok : checkTreeNode 12 85 13 [1,0,6,12,9,11,4,0,3,5,2] [] [] t176993 = true := by
  dsimp only [t176993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196949_ok,t196950_ok,t196951_ok]
  decide +kernel
def t176992 : CertTree := (.advance 0 2 t196948)
theorem t176992_ok : checkTreeNode 12 85 13 [1,12,6,0,9,11,4,0,3,5,2] [] [] t176992 = true := by
  dsimp only [t176992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196948_ok]
  decide +kernel
def t176991 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176991_ok : checkTreeNode 12 85 13 [1,0,6,0,9,11,4,0,3,5,2] [12] [] t176991 = true := by
  decide +kernel
def t176990 : CertTree := (.conflictDup 3 5 7 10)
theorem t176990_ok : checkTreeNode 12 85 13 [1,0,6,11,9,0,4,12,3,5,2] [] [] t176990 = true := by
  decide +kernel
def t176989 : CertTree := (.branch false t196945 [(1,t196946),(7,t196947)])
theorem t176989_ok : checkTreeNode 12 85 13 [1,0,6,11,9,12,4,0,3,5,2] [] [] t176989 = true := by
  dsimp only [t176989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196945_ok,t196946_ok,t196947_ok]
  decide +kernel
def t176988 : CertTree := (.dual 8 [(1,p 0x172d071e398a),(4,p 0x318c)] [])
theorem t176988_ok : checkTreeNode 12 85 13 [1,12,6,11,9,0,4,0,3,5,2] [] [] t176988 = true := by
  decide +kernel
def t176987 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176987_ok : checkTreeNode 12 85 13 [1,0,6,11,9,0,4,0,3,5,2] [12] [] t176987 = true := by
  decide +kernel
def t176986 : CertTree := (.conflictDup 3 5 7 10)
theorem t176986_ok : checkTreeNode 12 85 13 [1,0,6,9,11,0,4,12,3,5,2] [] [] t176986 = true := by
  decide +kernel
def t176985 : CertTree := (.branch false t196942 [(1,t196943),(7,t196944)])
theorem t176985_ok : checkTreeNode 12 85 13 [1,0,6,9,11,12,4,0,3,5,2] [] [] t176985 = true := by
  dsimp only [t176985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196942_ok,t196943_ok,t196944_ok]
  decide +kernel
def t176984 : CertTree := (.dual 8 [(1,p 0x172d071e398a),(4,p 0x318c)] [])
theorem t176984_ok : checkTreeNode 12 85 13 [1,12,6,9,11,0,4,0,3,5,2] [] [] t176984 = true := by
  decide +kernel
def t176983 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176983_ok : checkTreeNode 12 85 13 [1,0,6,9,11,0,4,0,3,5,2] [12] [] t176983 = true := by
  decide +kernel
def t147172 : CertTree := (.branch false t179584 [(2,t179585),(7,t179586)])
theorem t147172_ok : checkTreeNode 12 85 12 [2,1,0,4,10,7,9,0,8,5,6] [] [] t147172 = true := by
  dsimp only [t147172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179584_ok,t179585_ok,t179586_ok]
  decide +kernel
def t143853 : CertTree := (.conflictDup 3 5 6 8)
theorem t143853_ok : checkTreeNode 12 85 12 [1,0,0,9,6,0,4,11,3,5,2] [] [] t143853 = true := by
  decide +kernel
def t143852 : CertTree := (.conflictDup 3 5 5 7)
theorem t143852_ok : checkTreeNode 12 85 12 [1,0,0,9,6,11,4,0,3,5,2] [] [] t143852 = true := by
  decide +kernel
def t143851 : CertTree := (.branch false t177004 [(1,t177005),(5,t177006),(7,t177007)])
theorem t143851_ok : checkTreeNode 12 85 12 [1,0,11,9,6,0,4,0,3,5,2] [] [] t143851 = true := by
  dsimp only [t143851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177004_ok,t177005_ok,t177006_ok,t177007_ok]
  decide +kernel
def t143850 : CertTree := (.advance 0 2 t177003)
theorem t143850_ok : checkTreeNode 12 85 12 [1,11,0,9,6,0,4,0,3,5,2] [] [] t143850 = true := by
  dsimp only [t143850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177003_ok]
  decide +kernel
def t143849 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t143849_ok : checkTreeNode 12 85 12 [1,0,0,9,6,0,4,0,3,5,2] [11] [] t143849 = true := by
  decide +kernel
def t143848 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t143848_ok : checkTreeNode 12 85 12 [1,0,9,0,6,0,4,11,3,5,2] [] [] t143848 = true := by
  decide +kernel
def t143847 : CertTree := (.branch false t176999 [(1,t177000),(3,t177001),(7,t177002)])
theorem t143847_ok : checkTreeNode 12 85 12 [1,0,9,0,6,11,4,0,3,5,2] [] [] t143847 = true := by
  dsimp only [t143847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176999_ok,t177000_ok,t177001_ok,t177002_ok]
  decide +kernel
def t143846 : CertTree := (.branch false t176995 [(1,t176996),(5,t176997),(7,t176998)])
theorem t143846_ok : checkTreeNode 12 85 12 [1,0,9,11,6,0,4,0,3,5,2] [] [] t143846 = true := by
  dsimp only [t143846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176995_ok,t176996_ok,t176997_ok,t176998_ok]
  decide +kernel
def t143845 : CertTree := (.dual 10002 [(1667,p 0xb92838f1cc5162906),(3333,p 0x63182108)] [])
theorem t143845_ok : checkTreeNode 12 85 12 [1,11,9,0,6,0,4,0,3,5,2] [] [] t143845 = true := by
  decide +kernel
def t143844 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t143844_ok : checkTreeNode 12 85 12 [1,0,9,0,6,0,4,0,3,5,2] [11] [] t143844 = true := by
  decide +kernel
def t143843 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t143843_ok : checkTreeNode 12 85 12 [1,0,6,0,9,0,4,11,3,5,2] [] [] t143843 = true := by
  decide +kernel
def t143842 : CertTree := (.branch false t176991 [(1,t176992),(3,t176993),(7,t176994)])
theorem t143842_ok : checkTreeNode 12 85 12 [1,0,6,0,9,11,4,0,3,5,2] [] [] t143842 = true := by
  dsimp only [t143842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176991_ok,t176992_ok,t176993_ok,t176994_ok]
  decide +kernel
def t143841 : CertTree := (.branch false t176987 [(1,t176988),(5,t176989),(7,t176990)])
theorem t143841_ok : checkTreeNode 12 85 12 [1,0,6,11,9,0,4,0,3,5,2] [] [] t143841 = true := by
  dsimp only [t143841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176987_ok,t176988_ok,t176989_ok,t176990_ok]
  decide +kernel
def t143840 : CertTree := (.dual 10002 [(1667,p 0xb92838f1cc5162906),(3333,p 0x63182108)] [])
theorem t143840_ok : checkTreeNode 12 85 12 [1,11,6,0,9,0,4,0,3,5,2] [] [] t143840 = true := by
  decide +kernel
def t143839 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t143839_ok : checkTreeNode 12 85 12 [1,0,6,0,9,0,4,0,3,5,2] [11] [] t143839 = true := by
  decide +kernel
def t143838 : CertTree := (.conflictDup 2 4 6 8)
theorem t143838_ok : checkTreeNode 12 85 12 [1,0,6,9,0,0,4,11,3,5,2] [] [] t143838 = true := by
  decide +kernel
def t143837 : CertTree := (.conflictDup 2 4 5 7)
theorem t143837_ok : checkTreeNode 12 85 12 [1,0,6,9,0,11,4,0,3,5,2] [] [] t143837 = true := by
  decide +kernel
def t143836 : CertTree := (.branch false t176983 [(1,t176984),(5,t176985),(7,t176986)])
theorem t143836_ok : checkTreeNode 12 85 12 [1,0,6,9,11,0,4,0,3,5,2] [] [] t143836 = true := by
  dsimp only [t143836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176983_ok,t176984_ok,t176985_ok,t176986_ok]
  decide +kernel
def t143835 : CertTree := (.dual 10000 [(3333,p 0x4c841c7962948),(3334,p 0x1a294a)] [])
theorem t143835_ok : checkTreeNode 12 85 12 [1,11,6,9,0,0,4,0,3,5,2] [] [] t143835 = true := by
  decide +kernel
def t143834 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t143834_ok : checkTreeNode 12 85 12 [1,0,6,9,0,0,4,0,3,5,2] [11] [] t143834 = true := by
  decide +kernel
def t107222 : CertTree := (.conflictDup 5 7 7 9)
theorem t107222_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,9,10,7,5,6] [] [] t107222 = true := by
  decide +kernel
def t107221 : CertTree := (.conflictDup 4 6 8 11)
theorem t107221_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,9,0,7,5,6] [] [] t107221 = true := by
  decide +kernel
def t107220 : CertTree := (.conflictDup 1 3 9 11)
theorem t107220_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,9,0,7,5,6] [] [] t107220 = true := by
  decide +kernel
def t107219 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107219_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,9,0,7,5,6] [10] [] t107219 = true := by
  decide +kernel
def t107218 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107218_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,7,10,9,5,6] [] [] t107218 = true := by
  decide +kernel
def t107217 : CertTree := (.conflictDup 3 5 8 10)
theorem t107217_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,7,0,9,5,6] [] [] t107217 = true := by
  decide +kernel
def t107216 : CertTree := (.conflictDup 1 3 9 11)
theorem t107216_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,7,0,9,5,6] [] [] t107216 = true := by
  decide +kernel
def t107215 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107215_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,7,0,9,5,6] [10] [] t107215 = true := by
  decide +kernel
def t107214 : CertTree := (.conflictDup 6 8 8 11)
theorem t107214_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,9,10,8,5,6] [] [] t107214 = true := by
  decide +kernel
def t107213 : CertTree := (.advance 9 11 t147172)
theorem t107213_ok : checkTreeNode 12 85 11 [2,1,0,4,10,7,9,0,8,5,6] [] [] t107213 = true := by
  dsimp only [t107213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147172_ok]
  decide +kernel
def t107212 : CertTree := (.conflictDup 1 3 9 11)
theorem t107212_ok : checkTreeNode 12 85 11 [2,1,10,4,0,7,9,0,8,5,6] [] [] t107212 = true := by
  decide +kernel
def t107211 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107211_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,9,0,8,5,6] [10] [] t107211 = true := by
  decide +kernel
def t107210 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107210_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,8,10,9,5,6] [] [] t107210 = true := by
  decide +kernel
def t107209 : CertTree := (.conflictDup 3 5 8 10)
theorem t107209_ok : checkTreeNode 12 85 11 [2,1,0,4,10,7,8,0,9,5,6] [] [] t107209 = true := by
  decide +kernel
def t107208 : CertTree := (.conflictDup 1 3 9 11)
theorem t107208_ok : checkTreeNode 12 85 11 [2,1,10,4,0,7,8,0,9,5,6] [] [] t107208 = true := by
  decide +kernel
def t107207 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107207_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,8,0,9,5,6] [10] [] t107207 = true := by
  decide +kernel
def t104853 : CertTree := (.branch false t143849 [(1,t143850),(2,t143851),(5,t143852),(7,t143853)])
theorem t104853_ok : checkTreeNode 12 85 11 [1,0,0,9,6,0,4,0,3,5,2] [] [] t104853 = true := by
  dsimp only [t104853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143849_ok,t143850_ok,t143851_ok,t143852_ok,t143853_ok]
  decide +kernel
def t104852 : CertTree := (.branch false t143844 [(1,t143845),(3,t143846),(5,t143847),(7,t143848)])
theorem t104852_ok : checkTreeNode 12 85 11 [1,0,9,0,6,0,4,0,3,5,2] [] [] t104852 = true := by
  dsimp only [t104852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143844_ok,t143845_ok,t143846_ok,t143847_ok,t143848_ok]
  decide +kernel
def t104851 : CertTree := (.branch false t143839 [(1,t143840),(3,t143841),(5,t143842),(7,t143843)])
theorem t104851_ok : checkTreeNode 12 85 11 [1,0,6,0,9,0,4,0,3,5,2] [] [] t104851 = true := by
  dsimp only [t104851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143839_ok,t143840_ok,t143841_ok,t143842_ok,t143843_ok]
  decide +kernel
def t104850 : CertTree := (.branch false t143834 [(1,t143835),(4,t143836),(5,t143837),(7,t143838)])
theorem t104850_ok : checkTreeNode 12 85 11 [1,0,6,9,0,0,4,0,3,5,2] [] [] t104850 = true := by
  dsimp only [t104850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143834_ok,t143835_ok,t143836_ok,t143837_ok,t143838_ok]
  decide +kernel
def t69130 : CertTree := (.dual 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] [])
theorem t69130_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,9,7,5,6] [] [] t69130 = true := by
  decide +kernel
def t69129 : CertTree := (.branch false t107219 [(2,t107220),(4,t107221),(7,t107222)])
theorem t69129_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,9,0,7,5,6] [] [] t69129 = true := by
  dsimp only [t69129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107219_ok,t107220_ok,t107221_ok,t107222_ok]
  decide +kernel
def t69128 : CertTree := (.dual 9 [(1,p 0x2ea90730739439c82c518828c2),(1,p 0x2239ce)] [])
theorem t69128_ok : checkTreeNode 12 85 10 [2,1,0,4,9,8,0,0,7,5,6] [] [] t69128 = true := by
  decide +kernel
def t69127 : CertTree := (.conflictDup 0 3 8 10)
theorem t69127_ok : checkTreeNode 12 85 10 [2,1,9,4,0,8,0,0,7,5,6] [] [] t69127 = true := by
  decide +kernel
def t69126 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69126_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,0,7,5,6] [9] [] t69126 = true := by
  decide +kernel
def t69125 : CertTree := (.branch false t107215 [(2,t107216),(4,t107217),(7,t107218)])
theorem t69125_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,7,0,9,5,6] [] [] t69125 = true := by
  dsimp only [t69125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107215_ok,t107216_ok,t107217_ok,t107218_ok]
  decide +kernel
def t69124 : CertTree := (.dual 10000 [(667,p 0x5cb4a0524e25262239482c518828c2),(666,p 0x2e525025271e314824418820c2)] [])
theorem t69124_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,7,9,0,5,6] [] [] t69124 = true := by
  decide +kernel
def t69123 : CertTree := (.dual 20 [(1,p 0x5d72d07148308414420834618830c2),(1,p 0x175c941c420c2c518820c2)] [])
theorem t69123_ok : checkTreeNode 12 85 10 [2,1,0,4,9,8,7,0,0,5,6] [] [] t69123 = true := by
  decide +kernel
def t69122 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t69122_ok : checkTreeNode 12 85 10 [2,1,9,4,0,8,7,0,0,5,6] [] [] t69122 = true := by
  decide +kernel
def t69121 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69121_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,7,0,0,5,6] [9] [] t69121 = true := by
  decide +kernel
def t69120 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69120_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,9,8,5,6] [] [] t69120 = true := by
  decide +kernel
def t69119 : CertTree := (.branch false t107211 [(2,t107212),(4,t107213),(7,t107214)])
theorem t69119_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,9,0,8,5,6] [] [] t69119 = true := by
  dsimp only [t69119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107211_ok,t107212_ok,t107213_ok,t107214_ok]
  decide +kernel
def t69118 : CertTree := (.conflictDup 3 5 8 10)
theorem t69118_ok : checkTreeNode 12 85 10 [2,1,0,4,9,7,0,0,8,5,6] [] [] t69118 = true := by
  decide +kernel
def t69117 : CertTree := (.conflictDup 2 4 8 10)
theorem t69117_ok : checkTreeNode 12 85 10 [2,1,9,4,0,7,0,0,8,5,6] [] [] t69117 = true := by
  decide +kernel
def t69116 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69116_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,0,8,5,6] [9] [] t69116 = true := by
  decide +kernel
def t69115 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69115_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,8,9,5,6] [] [] t69115 = true := by
  decide +kernel
def t69114 : CertTree := (.dual 10003 [(417,p 0x5cb4a05a4e292622414834618830c2),(625,p 0x2e5a5025271e314824418820c2),(208,p 0x1729281e314824418820c2)] [])
theorem t69114_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,9,8,0,5,6] [] [] t69114 = true := by
  decide +kernel
def t69113 : CertTree := (.dual 20 [(1,p 0x5cb4a0b94730839441c834618830c2),(1,p 0x5cb4a0990730739439c82c518820c2)] [])
theorem t69113_ok : checkTreeNode 12 85 10 [2,1,0,4,9,7,0,8,0,5,6] [] [] t69113 = true := by
  decide +kernel
def t69112 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t69112_ok : checkTreeNode 12 85 10 [2,1,9,4,0,7,0,8,0,5,6] [] [] t69112 = true := by
  decide +kernel
def t69111 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69111_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,8,0,5,6] [9] [] t69111 = true := by
  decide +kernel
def t69110 : CertTree := (.branch false t107207 [(2,t107208),(4,t107209),(7,t107210)])
theorem t69110_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,8,0,9,5,6] [] [] t69110 = true := by
  dsimp only [t69110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107207_ok,t107208_ok,t107209_ok,t107210_ok]
  decide +kernel
def t69109 : CertTree := (.dual 10000 [(667,p 0x5cb4a0524e25262239482c518828c2),(666,p 0x2e525025271e314824418820c2)] [])
theorem t69109_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,8,9,0,5,6] [] [] t69109 = true := by
  decide +kernel
def t69108 : CertTree := (.dual 20 [(1,p 0x5d72d07148308414420834618830c2),(1,p 0x175c941c420c2c518820c2)] [])
theorem t69108_ok : checkTreeNode 12 85 10 [2,1,0,4,9,7,8,0,0,5,6] [] [] t69108 = true := by
  decide +kernel
def t69107 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t69107_ok : checkTreeNode 12 85 10 [2,1,9,4,0,7,8,0,0,5,6] [] [] t69107 = true := by
  decide +kernel
def t69106 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69106_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,8,0,0,5,6] [9] [] t69106 = true := by
  decide +kernel
def t67037 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t67037_ok : checkTreeNode 12 85 10 [1,0,0,0,6,0,4,9,3,5,2] [] [] t67037 = true := by
  decide +kernel
def t67036 : CertTree := (.dual 10006 [(556,p 0x5cb41c5a0c25051e7962882),(555,p 0x21081638a1082),(1667,p 0x21081238a1082),(555,p 0x1238a1082)] [])
theorem t67036_ok : checkTreeNode 12 85 10 [1,0,0,0,6,9,4,0,3,5,2] [] [] t67036 = true := by
  decide +kernel
def t67035 : CertTree := (.advance 8 11 t104853)
theorem t67035_ok : checkTreeNode 12 85 10 [1,0,0,9,6,0,4,0,3,5,2] [] [] t67035 = true := by
  dsimp only [t67035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104853_ok]
  decide +kernel
def t67034 : CertTree := (.advance 8 11 t104852)
theorem t67034_ok : checkTreeNode 12 85 10 [1,0,9,0,6,0,4,0,3,5,2] [] [] t67034 = true := by
  dsimp only [t67034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104852_ok]
  decide +kernel
def t67033 : CertTree := (.conflictDup 0 2 8 11)
theorem t67033_ok : checkTreeNode 12 85 10 [1,9,0,0,6,0,4,0,3,5,2] [] [] t67033 = true := by
  decide +kernel
def t67032 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67032_ok : checkTreeNode 12 85 10 [1,0,0,0,6,0,4,0,3,5,2] [9] [] t67032 = true := by
  decide +kernel
def t67031 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t67031_ok : checkTreeNode 12 85 10 [1,0,6,0,0,0,4,9,3,5,2] [] [] t67031 = true := by
  decide +kernel
def t67030 : CertTree := (.dual 10 [(1,p 0x5cb41c4a0c3cd1483122082),(2,p 0xb10840a1082),(1,p 0x162108),(1,p 0x294a)] [])
theorem t67030_ok : checkTreeNode 12 85 10 [1,0,6,0,0,9,4,0,3,5,2] [] [] t67030 = true := by
  decide +kernel
def t67029 : CertTree := (.advance 8 11 t104851)
theorem t67029_ok : checkTreeNode 12 85 10 [1,0,6,0,9,0,4,0,3,5,2] [] [] t67029 = true := by
  dsimp only [t67029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104851_ok]
  decide +kernel
def t67028 : CertTree := (.advance 8 11 t104850)
theorem t67028_ok : checkTreeNode 12 85 10 [1,0,6,9,0,0,4,0,3,5,2] [] [] t67028 = true := by
  dsimp only [t67028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104850_ok]
  decide +kernel
def t67027 : CertTree := (.conflictDup 0 2 8 11)
theorem t67027_ok : checkTreeNode 12 85 10 [1,9,6,0,0,0,4,0,3,5,2] [] [] t67027 = true := by
  decide +kernel
def t67026 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t67026_ok : checkTreeNode 12 85 10 [1,0,6,0,0,0,4,0,3,5,2] [9] [] t67026 = true := by
  decide +kernel
def t36999 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t36999_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,8,7,5,6] [] [] t36999 = true := by
  decide +kernel
def t36998 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t36998_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,8,0,7,5,6] [] [] t36998 = true := by
  decide +kernel
def t36997 : CertTree := (.branch false t69126 [(2,t69127),(4,t69128),(6,t69129),(7,t69130)])
theorem t36997_ok : checkTreeNode 12 85 9 [2,1,0,4,0,8,0,0,7,5,6] [] [] t36997 = true := by
  dsimp only [t36997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69126_ok,t69127_ok,t69128_ok,t69129_ok,t69130_ok]
  decide +kernel
def t36996 : CertTree := (.conflictDup 3 5 8 10)
theorem t36996_ok : checkTreeNode 12 85 9 [2,1,0,4,8,0,0,0,7,5,6] [] [] t36996 = true := by
  decide +kernel
def t36995 : CertTree := (.conflictDup 0 3 9 11)
theorem t36995_ok : checkTreeNode 12 85 9 [2,1,8,4,0,0,0,0,7,5,6] [] [] t36995 = true := by
  decide +kernel
def t36994 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t36994_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,0,7,5,6] [8] [] t36994 = true := by
  decide +kernel
def t36993 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t36993_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,7,0,8,5,6] [] [] t36993 = true := by
  decide +kernel
def t36992 : CertTree := (.dual 8 [(1,p 0xb96940a49c89e39482c518820c2),(1,p 0x318c)] [])
theorem t36992_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,7,8,0,5,6] [] [] t36992 = true := by
  decide +kernel
def t36991 : CertTree := (.branch false t69121 [(2,t69122),(4,t69123),(7,t69124),(8,t69125)])
theorem t36991_ok : checkTreeNode 12 85 9 [2,1,0,4,0,8,7,0,0,5,6] [] [] t36991 = true := by
  dsimp only [t36991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69121_ok,t69122_ok,t69123_ok,t69124_ok,t69125_ok]
  decide +kernel
def t36990 : CertTree := (.dual 8 [(1,p 0xbae520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t36990_ok : checkTreeNode 12 85 9 [2,1,0,4,8,0,7,0,0,5,6] [] [] t36990 = true := by
  decide +kernel
def t36989 : CertTree := (.conflictDup 0 3 9 11)
theorem t36989_ok : checkTreeNode 12 85 9 [2,1,8,4,0,0,7,0,0,5,6] [] [] t36989 = true := by
  decide +kernel
def t36988 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t36988_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,7,0,0,5,6] [8] [] t36988 = true := by
  decide +kernel
def t36987 : CertTree := (.branch false t69116 [(2,t69117),(4,t69118),(6,t69119),(7,t69120)])
theorem t36987_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,0,8,5,6] [] [] t36987 = true := by
  dsimp only [t36987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69116_ok,t69117_ok,t69118_ok,t69119_ok,t69120_ok]
  decide +kernel
def t36986 : CertTree := (.branch false t69111 [(2,t69112),(4,t69113),(6,t69114),(8,t69115)])
theorem t36986_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,8,0,5,6] [] [] t36986 = true := by
  dsimp only [t36986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69111_ok,t69112_ok,t69113_ok,t69114_ok,t69115_ok]
  decide +kernel
def t36985 : CertTree := (.branch false t69106 [(2,t69107),(4,t69108),(7,t69109),(8,t69110)])
theorem t36985_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,8,0,0,5,6] [] [] t36985 = true := by
  dsimp only [t36985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69106_ok,t69107_ok,t69108_ok,t69109_ok,t69110_ok]
  decide +kernel
def t36984 : CertTree := (.dual 9 [(1,p 0xbae990730739439c82c518828c2),(2,p 0x9a239ce)] [])
theorem t36984_ok : checkTreeNode 12 85 9 [2,1,0,4,8,7,0,0,0,5,6] [] [] t36984 = true := by
  decide +kernel
def t36983 : CertTree := (.conflictDup 0 3 9 11)
theorem t36983_ok : checkTreeNode 12 85 9 [2,1,8,4,0,7,0,0,0,5,6] [] [] t36983 = true := by
  decide +kernel
def t36982 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t36982_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,0,0,5,6] [8] [] t36982 = true := by
  decide +kernel
def t36096 : CertTree := (.branch false t67032 [(1,t67033),(2,t67034),(3,t67035),(5,t67036),(7,t67037)])
theorem t36096_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,0,3,5,2] [] [] t36096 = true := by
  dsimp only [t36096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67032_ok,t67033_ok,t67034_ok,t67035_ok,t67036_ok,t67037_ok]
  decide +kernel
def t36095 : CertTree := (.branch false t67026 [(1,t67027),(3,t67028),(4,t67029),(5,t67030),(7,t67031)])
theorem t36095_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,0,3,5,2] [] [] t36095 = true := by
  dsimp only [t36095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67026_ok,t67027_ok,t67028_ok,t67029_ok,t67030_ok,t67031_ok]
  decide +kernel
def t18622 : CertTree := (.branch false t36994 [(2,t36995),(4,t36996),(5,t36997),(6,t36998),(7,t36999)])
theorem t18622_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,0,7,5,6] [] [] t18622 = true := by
  dsimp only [t18622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36994_ok,t36995_ok,t36996_ok,t36997_ok,t36998_ok,t36999_ok]
  decide +kernel
def t18621 : CertTree := (.dual 16 [(1,p 0x172d282a9a239482c518828c2),(1,p 0x172d282689e31482c418820c2)] [])
theorem t18621_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,7,0,5,6] [] [] t18621 = true := by
  decide +kernel
def t18620 : CertTree := (.branch false t36988 [(2,t36989),(4,t36990),(5,t36991),(7,t36992),(8,t36993)])
theorem t18620_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,7,0,0,5,6] [] [] t18620 = true := by
  dsimp only [t18620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36988_ok,t36989_ok,t36990_ok,t36991_ok,t36992_ok,t36993_ok]
  decide +kernel
def t18619 : CertTree := (.branch false t36982 [(2,t36983),(4,t36984),(6,t36985),(7,t36986),(8,t36987)])
theorem t18619_ok : checkTreeNode 12 85 8 [2,1,0,4,0,7,0,0,0,5,6] [] [] t18619 = true := by
  dsimp only [t18619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36982_ok,t36983_ok,t36984_ok,t36985_ok,t36986_ok,t36987_ok]
  decide +kernel
def t18618 : CertTree := (.conflictDup 3 5 9 11)
theorem t18618_ok : checkTreeNode 12 85 8 [2,1,0,4,7,0,0,0,0,5,6] [] [] t18618 = true := by
  decide +kernel
def t18617 : CertTree := (.conflictDup 2 4 9 11)
theorem t18617_ok : checkTreeNode 12 85 8 [2,1,7,4,0,0,0,0,0,5,6] [] [] t18617 = true := by
  decide +kernel
def t18616 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t18616_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,0,0,5,6] [7] [] t18616 = true := by
  decide +kernel
def t18365 : CertTree := (.advance 8 10 t36096)
theorem t18365_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,4,0,3,5,2] [] [] t18365 = true := by
  dsimp only [t18365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36096_ok]
  decide +kernel
def t18364 : CertTree := (.advance 8 10 t36095)
theorem t18364_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,4,0,3,5,2] [] [] t18364 = true := by
  dsimp only [t18364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36095_ok]
  decide +kernel
def t8667 : CertTree := (.branch false t18616 [(2,t18617),(4,t18618),(5,t18619),(6,t18620),(7,t18621),(8,t18622)])
theorem t8667_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,0,0,0,5,6] [] [] t8667 = true := by
  dsimp only [t8667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18616_ok,t18617_ok,t18618_ok,t18619_ok,t18620_ok,t18621_ok,t18622_ok]
  decide +kernel
def t8666 : CertTree := (.dual 8 [(1,p 0xb96b50b5a4baa89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t8666_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,0,0,6,5,0] [] [] t8666 = true := by
  decide +kernel
def t8665 : CertTree := (.dual 50 [(1,p 0xb96b5172d282eaa2414834618830c2),(1,p 0xb96b5172d282eaa2414834518828c2),(4,p 0xb96b5172d282689e31482c418820c2)] [])
theorem t8665_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,0,6,0,5,0] [] [] t8665 = true := by
  decide +kernel
def t8664 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t8664_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,6,0,0,5,0] [] [] t8664 = true := by
  decide +kernel
def t8663 : CertTree := (.dual 8 [(1,p 0xb96b5175d520e61e39482c518820c2),(4,p 0x5ad6)] [])
theorem t8663_ok : checkTreeNode 12 85 7 [2,1,0,4,0,6,0,0,0,5,0] [] [] t8663 = true := by
  decide +kernel
def t8662 : CertTree := (.dual 9998 [(345,p 0xb96b5175d7448314398834518828c2),(345,p 0xb96b5175d5448314398834518828c2),(344,p 0xb96b5175d544731439882c518828c2),(690,p 0x5cb5a8aa279a318a)] [])
theorem t8662_ok : checkTreeNode 12 85 7 [2,1,0,4,6,0,0,0,0,5,0] [] [] t8662 = true := by
  decide +kernel
def t8661 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t8661_ok : checkTreeNode 12 85 7 [2,1,6,4,0,0,0,0,0,5,0] [] [] t8661 = true := by
  decide +kernel
def t8660 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t8660_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,0,0,0,5,0] [6] [] t8660 = true := by
  decide +kernel
def t8603 : CertTree := (.conflictDup 6 8 8 11)
theorem t8603_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,6,3,5,2] [] [] t8603 = true := by
  decide +kernel
def t8602 : CertTree := (.conflictDup 5 7 8 11)
theorem t8602_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,4,0,3,5,2] [] [] t8602 = true := by
  decide +kernel
def t8601 : CertTree := (.advance 9 11 t18365)
theorem t8601_ok : checkTreeNode 12 85 7 [1,0,0,0,6,0,4,0,3,5,2] [] [] t8601 = true := by
  dsimp only [t8601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18365_ok]
  decide +kernel
def t8600 : CertTree := (.dual 10 [(1,p 0xb9683913c72905922082),(1,p 0x10840f2c529048a1082),(1,p 0x34529438a1082)] [])
theorem t8600_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,4,0,3,5,2] [] [] t8600 = true := by
  decide +kernel
def t8599 : CertTree := (.advance 9 11 t18364)
theorem t8599_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,4,0,3,5,2] [] [] t8599 = true := by
  dsimp only [t8599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18364_ok]
  decide +kernel
def t8598 : CertTree := (.conflictDup 0 2 9 11)
theorem t8598_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,4,0,3,5,2] [] [] t8598 = true := by
  decide +kernel
def t8597 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t8597_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,0,3,5,2] [6] [] t8597 = true := by
  decide +kernel
def t3259 : CertTree := (.dual 10000 [(833,p 0x175d72d282a890628d2c518828c2),(417,p 0x175d72d282a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3259_ok : checkTreeNode 12 85 6 [2,1,0,0,4,0,0,5,0,0,0] [] [] t3259 = true := by
  decide +kernel
def t3258 : CertTree := (.dual 25 [(1,p 0x175d75cb41c990628f2c518828c2),(1,p 0x175d75ca41c890628f2c518828c2),(1,p 0x175d74c841c78e628b24318818c2),(1,p 0x175d744841c78e628b1c318818c2),(2,p 0x2e5294)] [])
theorem t3258_ok : checkTreeNode 12 85 6 [2,1,0,0,4,0,5,0,0,0,0] [] [] t3258 = true := by
  decide +kernel
def t3257 : CertTree := (.dual 10003 [(667,p 0x175d75d728e612728f34618830c2),(666,p 0xbaeaa678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t3257_ok : checkTreeNode 12 85 6 [2,1,0,0,4,5,0,0,0,0,0] [] [] t3257 = true := by
  decide +kernel
def t3256 : CertTree := (.dual 8 [(1,p 0x175d75d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t3256_ok : checkTreeNode 12 85 6 [2,1,0,5,4,0,0,0,0,0,0] [] [] t3256 = true := by
  decide +kernel
def t3255 : CertTree := (.dual 10004 [(435,p 0x175d75d74c831478c41852082902),(435,p 0x175d75d544731458a41852082902),(1739,p 0x175d344f3463142108)] [])
theorem t3255_ok : checkTreeNode 12 85 6 [2,1,5,0,4,0,0,0,0,0,0] [] [] t3255 = true := by
  decide +kernel
def t3254 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f34518828c2),(1,p 0x2ebaeba688e628d2c418820c2),(2,p 0x2ebaeba288e628d24418820c2),(3,p 0x2ebae8a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t3254_ok : checkTreeNode 12 85 6 [2,1,0,0,4,0,0,0,0,0,0] [5] [] t3254 = true := by
  decide +kernel
def t3252 : CertTree := (.branch false t8660 [(2,t8661),(4,t8662),(5,t8663),(6,t8664),(7,t8665),(8,t8666),(10,t8667)])
theorem t3252_ok : checkTreeNode 12 85 6 [2,1,0,4,0,0,0,0,0,5,0] [] [] t3252 = true := by
  dsimp only [t3252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8660_ok,t8661_ok,t8662_ok,t8663_ok,t8664_ok,t8665_ok,t8666_ok,t8667_ok]
  decide +kernel
def t3251 : CertTree := (.dual 8 [(1,p 0x175cb524baa89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t3251_ok : checkTreeNode 12 85 6 [2,1,0,4,0,0,0,0,5,0,0] [] [] t3251 = true := by
  decide +kernel
def t3250 : CertTree := (.dual 10000 [(833,p 0x175d72d282a8a231482c518828c2),(417,p 0x175d72d282a8a2314824418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3250_ok : checkTreeNode 12 85 6 [2,1,0,4,0,0,0,5,0,0,0] [] [] t3250 = true := by
  decide +kernel
def t3249 : CertTree := (.dual 8 [(1,p 0x175d75ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t3249_ok : checkTreeNode 12 85 6 [2,1,0,4,0,0,5,0,0,0,0] [] [] t3249 = true := by
  decide +kernel
def t3248 : CertTree := (.dual 10003 [(417,p 0x175d75d72ce622414834618830c2),(833,p 0x175d755120e61e314824418820c2),(833,p 0xbaa4a52),(834,p 0x2e5294)] [])
theorem t3248_ok : checkTreeNode 12 85 6 [2,1,0,4,0,5,0,0,0,0,0] [] [] t3248 = true := by
  decide +kernel
def t3247 : CertTree := (.dual 8 [(1,p 0x175d75d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t3247_ok : checkTreeNode 12 85 6 [2,1,0,4,5,0,0,0,0,0,0] [] [] t3247 = true := by
  decide +kernel
def t3246 : CertTree := (.dual 48 [(2,p 0x175d75d74d11ca40c51852882942),(1,p 0x5d75d74d13c62902946),(2,p 0x2ebaeba289e3148),(3,p 0x2ebae8a279a2948),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t3246_ok : checkTreeNode 12 85 6 [2,1,5,4,0,0,0,0,0,0,0] [] [] t3246 = true := by
  decide +kernel
def t3245 : CertTree := (.dual 48 [(2,p 0x2ebaebae9a2394834518828c2),(1,p 0x2ebaeba689e31482c418820c2),(2,p 0x2ebaeba289e314824418820c2),(3,p 0x2ebae8a279a29481c318818c2),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t3245_ok : checkTreeNode 12 85 6 [2,1,0,4,0,0,0,0,0,0,0] [5] [] t3245 = true := by
  decide +kernel
def t3221 : CertTree := (.branch false t8597 [(1,t8598),(2,t8599),(3,t8600),(4,t8601),(5,t8602),(7,t8603)])
theorem t3221_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,0,3,5,2] [] [] t3221 = true := by
  dsimp only [t3221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8597_ok,t8598_ok,t8599_ok,t8600_ok,t8601_ok,t8602_ok,t8603_ok]
  decide +kernel
end Pure12L85
