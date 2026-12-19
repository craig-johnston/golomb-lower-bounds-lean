import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226089 : CertTree := (.conflictDup 3 5 7 9)
theorem t226089_ok : checkTreeNode 11 72 16 [1,7,11,15,2,3,9,13,4,6] [] [] t226089 = true := by
  decide +kernel
def t226088 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226088_ok : checkTreeNode 11 72 16 [1,7,11,0,2,3,9,13,4,6] [15] [] t226088 = true := by
  decide +kernel
def t220883 : CertTree := (.conflictDup 5 7 7 10)
theorem t220883_ok : checkTreeNode 11 72 15 [1,8,12,13,2,3,14,7,4,6] [] [] t220883 = true := by
  decide +kernel
def t220882 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t220882_ok : checkTreeNode 11 72 15 [1,8,12,13,2,3,0,7,4,6] [14] [] t220882 = true := by
  decide +kernel
def t220881 : CertTree := (.branch false t226088 [(3,t226089)])
theorem t220881_ok : checkTreeNode 11 72 15 [1,7,11,0,2,3,9,13,4,6] [] [] t220881 = true := by
  dsimp only [t220881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226088_ok,t226089_ok]
  decide +kernel
def t220880 : CertTree := (.conflictDup 5 7 7 10)
theorem t220880_ok : checkTreeNode 11 72 15 [1,8,12,13,2,3,14,6,4,7] [] [] t220880 = true := by
  decide +kernel
def t220879 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t220879_ok : checkTreeNode 11 72 15 [1,8,12,13,2,3,0,6,4,7] [14] [] t220879 = true := by
  decide +kernel
def t208968 : CertTree := (.conflictDup 1 3 6 8)
theorem t208968_ok : checkTreeNode 11 72 14 [1,8,12,0,2,3,13,7,4,6] [] [] t208968 = true := by
  decide +kernel
def t208967 : CertTree := (.branch false t220882 [(6,t220883)])
theorem t208967_ok : checkTreeNode 11 72 14 [1,8,12,13,2,3,0,7,4,6] [] [] t208967 = true := by
  dsimp only [t208967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220882_ok,t220883_ok]
  decide +kernel
def t208966 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t208966_ok : checkTreeNode 11 72 14 [1,8,12,0,2,3,0,7,4,6] [13] [] t208966 = true := by
  decide +kernel
def t208965 : CertTree := (.advance 4 7 t220881)
theorem t208965_ok : checkTreeNode 11 72 14 [1,7,11,0,2,3,9,13,4,6] [] [] t208965 = true := by
  dsimp only [t208965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220881_ok]
  decide +kernel
def t208964 : CertTree := (.conflictDup 1 3 3 6)
theorem t208964_ok : checkTreeNode 11 72 14 [1,7,11,13,2,3,9,0,4,6] [] [] t208964 = true := by
  decide +kernel
def t208963 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t208963_ok : checkTreeNode 11 72 14 [1,7,11,0,2,3,9,0,4,6] [13] [] t208963 = true := by
  decide +kernel
def t208962 : CertTree := (.dual 10002 [(1667,p 0x1a3106)] [])
theorem t208962_ok : checkTreeNode 11 72 14 [1,8,12,0,2,3,13,6,4,7] [] [] t208962 = true := by
  decide +kernel
def t208961 : CertTree := (.branch false t220879 [(6,t220880)])
theorem t208961_ok : checkTreeNode 11 72 14 [1,8,12,13,2,3,0,6,4,7] [] [] t208961 = true := by
  dsimp only [t208961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220879_ok,t220880_ok]
  decide +kernel
def t208960 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t208960_ok : checkTreeNode 11 72 14 [1,8,12,0,2,3,0,6,4,7] [13] [] t208960 = true := by
  decide +kernel
def t208959 : CertTree := (.conflictDup 0 3 5 7)
theorem t208959_ok : checkTreeNode 11 72 14 [1,9,6,0,2,3,13,8,4,7] [] [] t208959 = true := by
  decide +kernel
def t208958 : CertTree := (.conflictDup 2 4 7 10)
theorem t208958_ok : checkTreeNode 11 72 14 [1,9,6,13,2,3,0,8,4,7] [] [] t208958 = true := by
  decide +kernel
def t208957 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t208957_ok : checkTreeNode 11 72 14 [1,9,6,0,2,3,0,8,4,7] [13] [] t208957 = true := by
  decide +kernel
def t186253 : CertTree := (.conflictDup 4 7 7 10)
theorem t186253_ok : checkTreeNode 11 72 13 [1,8,0,0,2,3,12,7,4,6] [] [] t186253 = true := by
  decide +kernel
def t186252 : CertTree := (.conflictDup 3 6 7 10)
theorem t186252_ok : checkTreeNode 11 72 13 [1,8,0,12,2,3,0,7,4,6] [] [] t186252 = true := by
  decide +kernel
def t186251 : CertTree := (.branch false t208966 [(3,t208967),(6,t208968)])
theorem t186251_ok : checkTreeNode 11 72 13 [1,8,12,0,2,3,0,7,4,6] [] [] t186251 = true := by
  dsimp only [t186251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208966_ok,t208967_ok,t208968_ok]
  decide +kernel
def t186250 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t186250_ok : checkTreeNode 11 72 13 [1,8,0,0,2,3,0,7,4,6] [12] [] t186250 = true := by
  decide +kernel
def t186249 : CertTree := (.conflictDup 3 5 5 7)
theorem t186249_ok : checkTreeNode 11 72 13 [1,7,0,12,2,3,11,9,4,6] [] [] t186249 = true := by
  decide +kernel
def t186248 : CertTree := (.conflictDup 1 3 7 10)
theorem t186248_ok : checkTreeNode 11 72 13 [1,7,12,0,2,3,11,9,4,6] [] [] t186248 = true := by
  decide +kernel
def t186247 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186247_ok : checkTreeNode 11 72 13 [1,7,0,0,2,3,11,9,4,6] [12] [] t186247 = true := by
  decide +kernel
def t186246 : CertTree := (.branch false t208963 [(3,t208964),(7,t208965)])
theorem t186246_ok : checkTreeNode 11 72 13 [1,7,11,0,2,3,9,0,4,6] [] [] t186246 = true := by
  dsimp only [t186246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208963_ok,t208964_ok,t208965_ok]
  decide +kernel
def t186245 : CertTree := (.conflictDup 5 7 7 9)
theorem t186245_ok : checkTreeNode 11 72 13 [1,7,9,0,2,3,12,11,4,6] [] [] t186245 = true := by
  decide +kernel
def t186244 : CertTree := (.conflictDup 2 4 7 10)
theorem t186244_ok : checkTreeNode 11 72 13 [1,7,9,12,2,3,0,11,4,6] [] [] t186244 = true := by
  decide +kernel
def t186243 : CertTree := (.dual 11 [(1,p 0xa94730839478c41852082902)] [])
theorem t186243_ok : checkTreeNode 11 72 13 [1,7,9,0,2,3,0,11,4,6] [12] [] t186243 = true := by
  decide +kernel
def t186242 : CertTree := (.conflictDup 4 7 7 10)
theorem t186242_ok : checkTreeNode 11 72 13 [1,8,0,0,2,3,12,6,4,7] [] [] t186242 = true := by
  decide +kernel
def t186241 : CertTree := (.conflictDup 3 6 7 10)
theorem t186241_ok : checkTreeNode 11 72 13 [1,8,0,12,2,3,0,6,4,7] [] [] t186241 = true := by
  decide +kernel
def t186240 : CertTree := (.branch false t208960 [(3,t208961),(6,t208962)])
theorem t186240_ok : checkTreeNode 11 72 13 [1,8,12,0,2,3,0,6,4,7] [] [] t186240 = true := by
  dsimp only [t186240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208960_ok,t208961_ok,t208962_ok]
  decide +kernel
def t186239 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186239_ok : checkTreeNode 11 72 13 [1,8,0,0,2,3,0,6,4,7] [12] [] t186239 = true := by
  decide +kernel
def t186238 : CertTree := (.branch false t208957 [(3,t208958),(6,t208959)])
theorem t186238_ok : checkTreeNode 11 72 13 [1,9,6,0,2,3,0,8,4,7] [] [] t186238 = true := by
  dsimp only [t186238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208957_ok,t208958_ok,t208959_ok]
  decide +kernel
def t186237 : CertTree := (.conflictDup 4 7 7 10)
theorem t186237_ok : checkTreeNode 11 72 13 [1,8,10,0,2,3,12,4,7,6] [] [] t186237 = true := by
  decide +kernel
def t186236 : CertTree := (.conflictDup 3 6 7 10)
theorem t186236_ok : checkTreeNode 11 72 13 [1,8,10,12,2,3,0,4,7,6] [] [] t186236 = true := by
  decide +kernel
def t186235 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t186235_ok : checkTreeNode 11 72 13 [1,8,10,0,2,3,0,4,7,6] [12] [] t186235 = true := by
  decide +kernel
def t154894 : CertTree := (.branch false t186250 [(2,t186251),(3,t186252),(6,t186253)])
theorem t154894_ok : checkTreeNode 11 72 12 [1,8,0,0,2,3,0,7,4,6] [] [] t154894 = true := by
  dsimp only [t154894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186250_ok,t186251_ok,t186252_ok,t186253_ok]
  decide +kernel
def t154893 : CertTree := (.conflictDup 1 3 7 9)
theorem t154893_ok : checkTreeNode 11 72 12 [1,8,7,0,2,3,0,11,4,6] [] [] t154893 = true := by
  decide +kernel
def t154892 : CertTree := (.conflictDup 0 3 4 7)
theorem t154892_ok : checkTreeNode 11 72 12 [1,8,7,0,2,3,11,0,4,6] [] [] t154892 = true := by
  decide +kernel
def t154891 : CertTree := (.conflictDup 0 3 3 6)
theorem t154891_ok : checkTreeNode 11 72 12 [1,8,7,11,2,3,0,0,4,6] [] [] t154891 = true := by
  decide +kernel
def t154890 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t154890_ok : checkTreeNode 11 72 12 [1,8,7,0,2,3,0,0,4,6] [11] [] t154890 = true := by
  decide +kernel
def t154889 : CertTree := (.branch false t186247 [(2,t186248),(3,t186249)])
theorem t154889_ok : checkTreeNode 11 72 12 [1,7,0,0,2,3,11,9,4,6] [] [] t154889 = true := by
  dsimp only [t154889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186247_ok,t186248_ok,t186249_ok]
  decide +kernel
def t154888 : CertTree := (.conflictDup 3 5 7 9)
theorem t154888_ok : checkTreeNode 11 72 12 [1,7,0,11,2,3,0,9,4,6] [] [] t154888 = true := by
  decide +kernel
def t154887 : CertTree := (.conflictDup 0 3 7 10)
theorem t154887_ok : checkTreeNode 11 72 12 [1,7,11,0,2,3,0,9,4,6] [] [] t154887 = true := by
  decide +kernel
def t154886 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t154886_ok : checkTreeNode 11 72 12 [1,7,0,0,2,3,0,9,4,6] [11] [] t154886 = true := by
  decide +kernel
def t154885 : CertTree := (.dual 2 [(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t154885_ok : checkTreeNode 11 72 12 [1,7,0,0,2,3,9,11,4,6] [] [] t154885 = true := by
  decide +kernel
def t154884 : CertTree := (.dual 9997 [(714,p 0x15290714830a4144a083c618830c2),(715,p 0x18c6)] [])
theorem t154884_ok : checkTreeNode 11 72 12 [1,7,0,11,2,3,9,0,4,6] [] [] t154884 = true := by
  decide +kernel
def t154883 : CertTree := (.advance 5 7 t186246)
theorem t154883_ok : checkTreeNode 11 72 12 [1,7,11,0,2,3,9,0,4,6] [] [] t154883 = true := by
  dsimp only [t154883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186246_ok]
  decide +kernel
def t154882 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t154882_ok : checkTreeNode 11 72 12 [1,7,0,0,2,3,9,0,4,6] [11] [] t154882 = true := by
  decide +kernel
def t154881 : CertTree := (.branch false t186243 [(3,t186244),(6,t186245)])
theorem t154881_ok : checkTreeNode 11 72 12 [1,7,9,0,2,3,0,11,4,6] [] [] t154881 = true := by
  dsimp only [t154881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186243_ok,t186244_ok,t186245_ok]
  decide +kernel
def t154880 : CertTree := (.conflictDup 1 3 4 7)
theorem t154880_ok : checkTreeNode 11 72 12 [1,7,9,0,2,3,11,0,4,6] [] [] t154880 = true := by
  decide +kernel
def t154879 : CertTree := (.conflictDup 1 3 3 6)
theorem t154879_ok : checkTreeNode 11 72 12 [1,7,9,11,2,3,0,0,4,6] [] [] t154879 = true := by
  decide +kernel
def t154878 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t154878_ok : checkTreeNode 11 72 12 [1,7,9,0,2,3,0,0,4,6] [11] [] t154878 = true := by
  decide +kernel
def t154877 : CertTree := (.branch false t186239 [(2,t186240),(3,t186241),(6,t186242)])
theorem t154877_ok : checkTreeNode 11 72 12 [1,8,0,0,2,3,0,6,4,7] [] [] t154877 = true := by
  dsimp only [t154877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186239_ok,t186240_ok,t186241_ok,t186242_ok]
  decide +kernel
def t154876 : CertTree := (.advance 7 9 t186238)
theorem t154876_ok : checkTreeNode 11 72 12 [1,9,6,0,2,3,0,8,4,7] [] [] t154876 = true := by
  dsimp only [t154876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186238_ok]
  decide +kernel
def t154875 : CertTree := (.conflictDup 1 3 4 7)
theorem t154875_ok : checkTreeNode 11 72 12 [1,6,10,0,2,3,11,9,4,8] [] [] t154875 = true := by
  decide +kernel
def t154874 : CertTree := (.conflictDup 2 4 7 10)
theorem t154874_ok : checkTreeNode 11 72 12 [1,6,10,11,2,3,0,9,4,8] [] [] t154874 = true := by
  decide +kernel
def t154873 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154873_ok : checkTreeNode 11 72 12 [1,6,10,0,2,3,0,9,4,8] [11] [] t154873 = true := by
  decide +kernel
def t154872 : CertTree := (.conflictDup 5 7 7 9)
theorem t154872_ok : checkTreeNode 11 72 12 [1,6,9,0,2,3,11,10,4,8] [] [] t154872 = true := by
  decide +kernel
def t154871 : CertTree := (.conflictDup 2 5 7 10)
theorem t154871_ok : checkTreeNode 11 72 12 [1,6,9,11,2,3,0,10,4,8] [] [] t154871 = true := by
  decide +kernel
def t154870 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154870_ok : checkTreeNode 11 72 12 [1,6,9,0,2,3,0,10,4,8] [11] [] t154870 = true := by
  decide +kernel
def t154869 : CertTree := (.branch false t186235 [(3,t186236),(6,t186237)])
theorem t154869_ok : checkTreeNode 11 72 12 [1,8,10,0,2,3,0,4,7,6] [] [] t154869 = true := by
  dsimp only [t154869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186235_ok,t186236_ok,t186237_ok]
  decide +kernel
def t154868 : CertTree := (.conflictDup 5 7 8 10)
theorem t154868_ok : checkTreeNode 11 72 12 [1,9,7,0,2,3,11,4,8,6] [] [] t154868 = true := by
  decide +kernel
def t154867 : CertTree := (.conflictDup 2 4 7 10)
theorem t154867_ok : checkTreeNode 11 72 12 [1,9,7,11,2,3,0,4,8,6] [] [] t154867 = true := by
  decide +kernel
def t154866 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154866_ok : checkTreeNode 11 72 12 [1,9,7,0,2,3,0,4,8,6] [11] [] t154866 = true := by
  decide +kernel
def t117260 : CertTree := (.advance 7 9 t154894)
theorem t117260_ok : checkTreeNode 11 72 11 [1,8,0,0,2,3,0,7,4,6] [] [] t117260 = true := by
  dsimp only [t117260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154894_ok]
  decide +kernel
def t117259 : CertTree := (.branch false t154890 [(3,t154891),(6,t154892),(7,t154893)])
theorem t117259_ok : checkTreeNode 11 72 11 [1,8,7,0,2,3,0,0,4,6] [] [] t117259 = true := by
  dsimp only [t117259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154890_ok,t154891_ok,t154892_ok,t154893_ok]
  decide +kernel
def t117258 : CertTree := (.branch false t154886 [(2,t154887),(3,t154888),(6,t154889)])
theorem t117258_ok : checkTreeNode 11 72 11 [1,7,0,0,2,3,0,9,4,6] [] [] t117258 = true := by
  dsimp only [t117258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154886_ok,t154887_ok,t154888_ok,t154889_ok]
  decide +kernel
def t117257 : CertTree := (.branch false t154882 [(2,t154883),(3,t154884),(7,t154885)])
theorem t117257_ok : checkTreeNode 11 72 11 [1,7,0,0,2,3,9,0,4,6] [] [] t117257 = true := by
  dsimp only [t117257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154882_ok,t154883_ok,t154884_ok,t154885_ok]
  decide +kernel
def t117256 : CertTree := (.branch false t154878 [(3,t154879),(6,t154880),(7,t154881)])
theorem t117256_ok : checkTreeNode 11 72 11 [1,7,9,0,2,3,0,0,4,6] [] [] t117256 = true := by
  dsimp only [t117256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154878_ok,t154879_ok,t154880_ok,t154881_ok]
  decide +kernel
def t117255 : CertTree := (.advance 8 10 t154877)
theorem t117255_ok : checkTreeNode 11 72 11 [1,8,0,0,2,3,0,6,4,7] [] [] t117255 = true := by
  dsimp only [t117255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154877_ok]
  decide +kernel
def t117254 : CertTree := (.advance 8 10 t154876)
theorem t117254_ok : checkTreeNode 11 72 11 [1,9,6,0,2,3,0,8,4,7] [] [] t117254 = true := by
  dsimp only [t117254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154876_ok]
  decide +kernel
def t117253 : CertTree := (.conflictDup 1 3 7 9)
theorem t117253_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,0,10,4,7] [] [] t117253 = true := by
  decide +kernel
def t117252 : CertTree := (.conflictDup 0 3 4 7)
theorem t117252_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,10,0,4,7] [] [] t117252 = true := by
  decide +kernel
def t117251 : CertTree := (.conflictDup 0 3 3 6)
theorem t117251_ok : checkTreeNode 11 72 11 [1,8,6,10,2,3,0,0,4,7] [] [] t117251 = true := by
  decide +kernel
def t117250 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t117250_ok : checkTreeNode 11 72 11 [1,8,6,0,2,3,0,0,4,7] [10] [] t117250 = true := by
  decide +kernel
def t117249 : CertTree := (.conflictDup 5 7 7 9)
theorem t117249_ok : checkTreeNode 11 72 11 [1,6,0,0,2,3,10,9,4,8] [] [] t117249 = true := by
  decide +kernel
def t117248 : CertTree := (.conflictDup 3 5 8 10)
theorem t117248_ok : checkTreeNode 11 72 11 [1,6,0,10,2,3,0,9,4,8] [] [] t117248 = true := by
  decide +kernel
def t117247 : CertTree := (.branch false t154873 [(3,t154874),(6,t154875)])
theorem t117247_ok : checkTreeNode 11 72 11 [1,6,10,0,2,3,0,9,4,8] [] [] t117247 = true := by
  dsimp only [t117247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154873_ok,t154874_ok,t154875_ok]
  decide +kernel
def t117246 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117246_ok : checkTreeNode 11 72 11 [1,6,0,0,2,3,0,9,4,8] [10] [] t117246 = true := by
  decide +kernel
def t117245 : CertTree := (.branch false t154870 [(3,t154871),(6,t154872)])
theorem t117245_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,0,10,4,8] [] [] t117245 = true := by
  dsimp only [t117245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154870_ok,t154871_ok,t154872_ok]
  decide +kernel
def t117244 : CertTree := (.conflictDup 1 3 4 7)
theorem t117244_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,10,0,4,8] [] [] t117244 = true := by
  decide +kernel
def t117243 : CertTree := (.conflictDup 3 5 8 10)
theorem t117243_ok : checkTreeNode 11 72 11 [1,6,9,10,2,3,0,0,4,8] [] [] t117243 = true := by
  decide +kernel
def t117242 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t117242_ok : checkTreeNode 11 72 11 [1,6,9,0,2,3,0,0,4,8] [10] [] t117242 = true := by
  decide +kernel
def t117241 : CertTree := (.conflictDup 5 7 8 10)
theorem t117241_ok : checkTreeNode 11 72 11 [1,8,0,0,2,3,10,4,7,6] [] [] t117241 = true := by
  decide +kernel
def t117240 : CertTree := (.dual 10005 [(667,p 0xa94730a39441c83c618830c2),(1333,p 0x18c6)] [])
theorem t117240_ok : checkTreeNode 11 72 11 [1,8,0,10,2,3,0,4,7,6] [] [] t117240 = true := by
  decide +kernel
def t117239 : CertTree := (.advance 7 9 t154869)
theorem t117239_ok : checkTreeNode 11 72 11 [1,8,10,0,2,3,0,4,7,6] [] [] t117239 = true := by
  dsimp only [t117239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154869_ok]
  decide +kernel
def t117238 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117238_ok : checkTreeNode 11 72 11 [1,8,0,0,2,3,0,4,7,6] [10] [] t117238 = true := by
  decide +kernel
def t117237 : CertTree := (.branch false t154866 [(3,t154867),(6,t154868)])
theorem t117237_ok : checkTreeNode 11 72 11 [1,9,7,0,2,3,0,4,8,6] [] [] t117237 = true := by
  dsimp only [t117237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154866_ok,t154867_ok,t154868_ok]
  decide +kernel
def t78772 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t78772_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,9,7,4,6] [] [] t78772 = true := by
  decide +kernel
def t78771 : CertTree := (.conflictDup 2 4 7 10)
theorem t78771_ok : checkTreeNode 11 72 10 [1,0,8,9,2,3,0,7,4,6] [] [] t78771 = true := by
  decide +kernel
def t78770 : CertTree := (.conflictDup 0 2 8 10)
theorem t78770_ok : checkTreeNode 11 72 10 [1,9,8,0,2,3,0,7,4,6] [] [] t78770 = true := by
  decide +kernel
def t78769 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78769_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,0,7,4,6] [9] [] t78769 = true := by
  decide +kernel
def t78768 : CertTree := (.advance 8 10 t117260)
theorem t78768_ok : checkTreeNode 11 72 10 [1,8,0,0,2,3,0,7,4,6] [] [] t78768 = true := by
  dsimp only [t78768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117260_ok]
  decide +kernel
def t78767 : CertTree := (.conflictDup 5 7 7 9)
theorem t78767_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,9,8,4,6] [] [] t78767 = true := by
  decide +kernel
def t78766 : CertTree := (.conflictDup 2 5 7 10)
theorem t78766_ok : checkTreeNode 11 72 10 [1,0,7,9,2,3,0,8,4,6] [] [] t78766 = true := by
  decide +kernel
def t78765 : CertTree := (.conflictDup 0 2 8 10)
theorem t78765_ok : checkTreeNode 11 72 10 [1,9,7,0,2,3,0,8,4,6] [] [] t78765 = true := by
  decide +kernel
def t78764 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78764_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,0,8,4,6] [9] [] t78764 = true := by
  decide +kernel
def t78763 : CertTree := (.advance 8 10 t117259)
theorem t78763_ok : checkTreeNode 11 72 10 [1,8,7,0,2,3,0,0,4,6] [] [] t78763 = true := by
  dsimp only [t78763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117259_ok]
  decide +kernel
def t78762 : CertTree := (.advance 8 10 t117258)
theorem t78762_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,0,9,4,6] [] [] t78762 = true := by
  dsimp only [t78762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117258_ok]
  decide +kernel
def t78761 : CertTree := (.advance 8 10 t117257)
theorem t78761_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,9,0,4,6] [] [] t78761 = true := by
  dsimp only [t78761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117257_ok]
  decide +kernel
def t78760 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t78760_ok : checkTreeNode 11 72 10 [1,7,0,9,2,3,0,0,4,6] [] [] t78760 = true := by
  decide +kernel
def t78759 : CertTree := (.advance 8 10 t117256)
theorem t78759_ok : checkTreeNode 11 72 10 [1,7,9,0,2,3,0,0,4,6] [] [] t78759 = true := by
  dsimp only [t78759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117256_ok]
  decide +kernel
def t78758 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78758_ok : checkTreeNode 11 72 10 [1,7,0,0,2,3,0,0,4,6] [9] [] t78758 = true := by
  decide +kernel
def t78757 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t78757_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,9,6,4,7] [] [] t78757 = true := by
  decide +kernel
def t78756 : CertTree := (.conflictDup 3 5 8 10)
theorem t78756_ok : checkTreeNode 11 72 10 [1,0,8,9,2,3,0,6,4,7] [] [] t78756 = true := by
  decide +kernel
def t78755 : CertTree := (.conflictDup 1 3 7 10)
theorem t78755_ok : checkTreeNode 11 72 10 [1,9,8,0,2,3,0,6,4,7] [] [] t78755 = true := by
  decide +kernel
def t78754 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78754_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,0,6,4,7] [9] [] t78754 = true := by
  decide +kernel
def t78753 : CertTree := (.advance 7 9 t117255)
theorem t78753_ok : checkTreeNode 11 72 10 [1,8,0,0,2,3,0,6,4,7] [] [] t78753 = true := by
  dsimp only [t78753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117255_ok]
  decide +kernel
def t78752 : CertTree := (.conflictDup 5 7 7 9)
theorem t78752_ok : checkTreeNode 11 72 10 [1,0,6,0,2,3,9,8,4,7] [] [] t78752 = true := by
  decide +kernel
def t78751 : CertTree := (.conflictDup 3 5 8 10)
theorem t78751_ok : checkTreeNode 11 72 10 [1,0,6,9,2,3,0,8,4,7] [] [] t78751 = true := by
  decide +kernel
def t78750 : CertTree := (.advance 0 2 t117254)
theorem t78750_ok : checkTreeNode 11 72 10 [1,9,6,0,2,3,0,8,4,7] [] [] t78750 = true := by
  dsimp only [t78750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117254_ok]
  decide +kernel
def t78749 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78749_ok : checkTreeNode 11 72 10 [1,0,6,0,2,3,0,8,4,7] [9] [] t78749 = true := by
  decide +kernel
def t78748 : CertTree := (.branch false t117250 [(3,t117251),(6,t117252),(7,t117253)])
theorem t78748_ok : checkTreeNode 11 72 10 [1,8,6,0,2,3,0,0,4,7] [] [] t78748 = true := by
  dsimp only [t78748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117250_ok,t117251_ok,t117252_ok,t117253_ok]
  decide +kernel
def t78747 : CertTree := (.branch false t117246 [(2,t117247),(3,t117248),(6,t117249)])
theorem t78747_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,0,9,4,8] [] [] t78747 = true := by
  dsimp only [t78747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117246_ok,t117247_ok,t117248_ok,t117249_ok]
  decide +kernel
def t78746 : CertTree := (.conflictDup 5 7 8 10)
theorem t78746_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,9,0,4,8] [] [] t78746 = true := by
  decide +kernel
def t78745 : CertTree := (.dual 9999 [(667,p 0x2aa94730939441c834618830c2),(166,p 0x2a990730839439c834618830c2)] [])
theorem t78745_ok : checkTreeNode 11 72 10 [1,6,0,9,2,3,0,0,4,8] [] [] t78745 = true := by
  decide +kernel
def t78744 : CertTree := (.branch false t117242 [(3,t117243),(6,t117244),(7,t117245)])
theorem t78744_ok : checkTreeNode 11 72 10 [1,6,9,0,2,3,0,0,4,8] [] [] t78744 = true := by
  dsimp only [t78744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117242_ok,t117243_ok,t117244_ok,t117245_ok]
  decide +kernel
def t78743 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78743_ok : checkTreeNode 11 72 10 [1,6,0,0,2,3,0,0,4,8] [9] [] t78743 = true := by
  decide +kernel
def t78742 : CertTree := (.conflictDup 6 8 8 10)
theorem t78742_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,9,4,7,6] [] [] t78742 = true := by
  decide +kernel
def t78741 : CertTree := (.conflictDup 2 4 7 10)
theorem t78741_ok : checkTreeNode 11 72 10 [1,0,8,9,2,3,0,4,7,6] [] [] t78741 = true := by
  decide +kernel
def t78740 : CertTree := (.conflictDup 1 3 7 10)
theorem t78740_ok : checkTreeNode 11 72 10 [1,9,8,0,2,3,0,4,7,6] [] [] t78740 = true := by
  decide +kernel
def t78739 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78739_ok : checkTreeNode 11 72 10 [1,0,8,0,2,3,0,4,7,6] [9] [] t78739 = true := by
  decide +kernel
def t78738 : CertTree := (.branch false t117238 [(2,t117239),(3,t117240),(6,t117241)])
theorem t78738_ok : checkTreeNode 11 72 10 [1,8,0,0,2,3,0,4,7,6] [] [] t78738 = true := by
  dsimp only [t78738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117238_ok,t117239_ok,t117240_ok,t117241_ok]
  decide +kernel
def t78737 : CertTree := (.conflictDup 4 7 8 10)
theorem t78737_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,9,4,8,6] [] [] t78737 = true := by
  decide +kernel
def t78736 : CertTree := (.conflictDup 3 6 8 10)
theorem t78736_ok : checkTreeNode 11 72 10 [1,0,7,9,2,3,0,4,8,6] [] [] t78736 = true := by
  decide +kernel
def t78735 : CertTree := (.advance 0 2 t117237)
theorem t78735_ok : checkTreeNode 11 72 10 [1,9,7,0,2,3,0,4,8,6] [] [] t78735 = true := by
  dsimp only [t78735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117237_ok]
  decide +kernel
def t78734 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78734_ok : checkTreeNode 11 72 10 [1,0,7,0,2,3,0,4,8,6] [9] [] t78734 = true := by
  decide +kernel
def t45345 : CertTree := (.conflictDup 5 7 7 9)
theorem t45345_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,8,7,4,6] [] [] t45345 = true := by
  decide +kernel
def t45344 : CertTree := (.conflictDup 3 5 8 10)
theorem t45344_ok : checkTreeNode 11 72 9 [1,0,0,8,2,3,0,7,4,6] [] [] t45344 = true := by
  decide +kernel
def t45343 : CertTree := (.branch false t78769 [(1,t78770),(3,t78771),(6,t78772)])
theorem t45343_ok : checkTreeNode 11 72 9 [1,0,8,0,2,3,0,7,4,6] [] [] t45343 = true := by
  dsimp only [t45343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78769_ok,t78770_ok,t78771_ok,t78772_ok]
  decide +kernel
def t45342 : CertTree := (.advance 0 2 t78768)
theorem t45342_ok : checkTreeNode 11 72 9 [1,8,0,0,2,3,0,7,4,6] [] [] t45342 = true := by
  dsimp only [t45342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78768_ok]
  decide +kernel
def t45341 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t45341_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,0,7,4,6] [8] [] t45341 = true := by
  decide +kernel
def t45340 : CertTree := (.branch false t78764 [(1,t78765),(3,t78766),(6,t78767)])
theorem t45340_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,0,8,4,6] [] [] t45340 = true := by
  dsimp only [t45340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78764_ok,t78765_ok,t78766_ok,t78767_ok]
  decide +kernel
def t45339 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828f1c831a3082),(1429,p 0x21080a1082)] [])
theorem t45339_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,8,0,4,6] [] [] t45339 = true := by
  decide +kernel
def t45338 : CertTree := (.conflictDup 3 5 8 10)
theorem t45338_ok : checkTreeNode 11 72 9 [1,0,7,8,2,3,0,0,4,6] [] [] t45338 = true := by
  decide +kernel
def t45337 : CertTree := (.advance 0 2 t78763)
theorem t45337_ok : checkTreeNode 11 72 9 [1,8,7,0,2,3,0,0,4,6] [] [] t45337 = true := by
  dsimp only [t45337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78763_ok]
  decide +kernel
def t45336 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45336_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,0,0,4,6] [8] [] t45336 = true := by
  decide +kernel
def t45335 : CertTree := (.branch false t78758 [(2,t78759),(3,t78760),(6,t78761),(7,t78762)])
theorem t45335_ok : checkTreeNode 11 72 9 [1,7,0,0,2,3,0,0,4,6] [] [] t45335 = true := by
  dsimp only [t45335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78758_ok,t78759_ok,t78760_ok,t78761_ok,t78762_ok]
  decide +kernel
def t45334 : CertTree := (.conflictDup 5 7 8 10)
theorem t45334_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,8,6,4,7] [] [] t45334 = true := by
  decide +kernel
def t45333 : CertTree := (.conflictDup 3 5 7 9)
theorem t45333_ok : checkTreeNode 11 72 9 [1,0,0,8,2,3,0,6,4,7] [] [] t45333 = true := by
  decide +kernel
def t45332 : CertTree := (.branch false t78754 [(1,t78755),(3,t78756),(6,t78757)])
theorem t45332_ok : checkTreeNode 11 72 9 [1,0,8,0,2,3,0,6,4,7] [] [] t45332 = true := by
  dsimp only [t45332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78754_ok,t78755_ok,t78756_ok,t78757_ok]
  decide +kernel
def t45331 : CertTree := (.advance 0 2 t78753)
theorem t45331_ok : checkTreeNode 11 72 9 [1,8,0,0,2,3,0,6,4,7] [] [] t45331 = true := by
  dsimp only [t45331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78753_ok]
  decide +kernel
def t45330 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t45330_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,0,6,4,7] [8] [] t45330 = true := by
  decide +kernel
def t45329 : CertTree := (.branch false t78749 [(1,t78750),(3,t78751),(6,t78752)])
theorem t45329_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,0,8,4,7] [] [] t45329 = true := by
  dsimp only [t45329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78749_ok,t78750_ok,t78751_ok,t78752_ok]
  decide +kernel
def t45328 : CertTree := (.conflictDup 5 7 8 10)
theorem t45328_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,8,0,4,7] [] [] t45328 = true := by
  decide +kernel
def t45327 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t45327_ok : checkTreeNode 11 72 9 [1,0,6,8,2,3,0,0,4,7] [] [] t45327 = true := by
  decide +kernel
def t45326 : CertTree := (.advance 0 2 t78748)
theorem t45326_ok : checkTreeNode 11 72 9 [1,8,6,0,2,3,0,0,4,7] [] [] t45326 = true := by
  dsimp only [t45326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78748_ok]
  decide +kernel
def t45325 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45325_ok : checkTreeNode 11 72 9 [1,0,6,0,2,3,0,0,4,7] [8] [] t45325 = true := by
  decide +kernel
def t45324 : CertTree := (.branch false t78743 [(2,t78744),(3,t78745),(6,t78746),(7,t78747)])
theorem t45324_ok : checkTreeNode 11 72 9 [1,6,0,0,2,3,0,0,4,8] [] [] t45324 = true := by
  dsimp only [t45324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78743_ok,t78744_ok,t78745_ok,t78746_ok,t78747_ok]
  decide +kernel
def t45323 : CertTree := (.dual 13 [(1,p 0x15294914a41528e614728f34618830c2)] [])
theorem t45323_ok : checkTreeNode 11 72 9 [1,6,0,0,2,3,0,8,4,0] [] [] t45323 = true := by
  decide +kernel
def t45322 : CertTree := (.dual 10003 [(667,p 0x1529492a520e290612828f34618830c2),(666,p 0x54a524990838b1c318818c2)] [])
theorem t45322_ok : checkTreeNode 11 72 9 [1,6,0,0,2,3,8,0,4,0] [] [] t45322 = true := by
  decide +kernel
def t45321 : CertTree := (.dual 12 [(1,p 0x1529492aa92730939441c834618830c2)] [])
theorem t45321_ok : checkTreeNode 11 72 9 [1,6,0,8,2,3,0,0,4,0] [] [] t45321 = true := by
  decide +kernel
def t45320 : CertTree := (.dual 9998 [(769,p 0x1529492aa92730939478c41862083102),(1539,p 0x294a2239ce)] [])
theorem t45320_ok : checkTreeNode 11 72 9 [1,6,8,0,2,3,0,0,4,0] [] [] t45320 = true := by
  decide +kernel
def t45319 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t45319_ok : checkTreeNode 11 72 9 [1,6,0,0,2,3,0,0,4,0] [8] [] t45319 = true := by
  decide +kernel
def t45318 : CertTree := (.conflictDup 4 7 8 10)
theorem t45318_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,8,4,7,6] [] [] t45318 = true := by
  decide +kernel
def t45317 : CertTree := (.conflictDup 3 6 8 10)
theorem t45317_ok : checkTreeNode 11 72 9 [1,0,0,8,2,3,0,4,7,6] [] [] t45317 = true := by
  decide +kernel
def t45316 : CertTree := (.branch false t78739 [(1,t78740),(3,t78741),(6,t78742)])
theorem t45316_ok : checkTreeNode 11 72 9 [1,0,8,0,2,3,0,4,7,6] [] [] t45316 = true := by
  dsimp only [t45316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78739_ok,t78740_ok,t78741_ok,t78742_ok]
  decide +kernel
def t45315 : CertTree := (.advance 0 2 t78738)
theorem t45315_ok : checkTreeNode 11 72 9 [1,8,0,0,2,3,0,4,7,6] [] [] t45315 = true := by
  dsimp only [t45315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78738_ok]
  decide +kernel
def t45314 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t45314_ok : checkTreeNode 11 72 9 [1,0,0,0,2,3,0,4,7,6] [8] [] t45314 = true := by
  decide +kernel
def t45313 : CertTree := (.branch false t78734 [(1,t78735),(3,t78736),(6,t78737)])
theorem t45313_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,0,4,8,6] [] [] t45313 = true := by
  dsimp only [t45313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78734_ok,t78735_ok,t78736_ok,t78737_ok]
  decide +kernel
def t45312 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t45312_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,8,4,0,6] [] [] t45312 = true := by
  decide +kernel
def t45311 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t45311_ok : checkTreeNode 11 72 9 [1,0,7,8,2,3,0,4,0,6] [] [] t45311 = true := by
  decide +kernel
def t45310 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t45310_ok : checkTreeNode 11 72 9 [1,8,7,0,2,3,0,4,0,6] [] [] t45310 = true := by
  decide +kernel
def t45309 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45309_ok : checkTreeNode 11 72 9 [1,0,7,0,2,3,0,4,0,6] [8] [] t45309 = true := by
  decide +kernel
def t22356 : CertTree := (.branch false t45341 [(1,t45342),(2,t45343),(3,t45344),(6,t45345)])
theorem t22356_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,7,4,6] [] [] t22356 = true := by
  dsimp only [t22356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45341_ok,t45342_ok,t45343_ok,t45344_ok,t45345_ok]
  decide +kernel
def t22355 : CertTree := (.conflictDup 5 7 8 10)
theorem t22355_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,7,0,4,6] [] [] t22355 = true := by
  decide +kernel
def t22354 : CertTree := (.dual 10005 [(417,p 0x55528e614728a39079a3082),(833,p 0x4c739c48a1082),(833,p 0x44739c48a1082),(1250,p 0x44739c38a1082)] [])
theorem t22354_ok : checkTreeNode 11 72 8 [1,0,0,7,2,3,0,0,4,6] [] [] t22354 = true := by
  decide +kernel
def t22353 : CertTree := (.branch false t45336 [(1,t45337),(3,t45338),(6,t45339),(7,t45340)])
theorem t22353_ok : checkTreeNode 11 72 8 [1,0,7,0,2,3,0,0,4,6] [] [] t22353 = true := by
  dsimp only [t22353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45336_ok,t45337_ok,t45338_ok,t45339_ok,t45340_ok]
  decide +kernel
def t22352 : CertTree := (.advance 0 2 t45335)
theorem t22352_ok : checkTreeNode 11 72 8 [1,7,0,0,2,3,0,0,4,6] [] [] t22352 = true := by
  dsimp only [t22352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45335_ok]
  decide +kernel
def t22351 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t22351_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,0,4,6] [7] [] t22351 = true := by
  decide +kernel
def t22350 : CertTree := (.branch false t45330 [(1,t45331),(2,t45332),(3,t45333),(6,t45334)])
theorem t22350_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,6,4,7] [] [] t22350 = true := by
  dsimp only [t22350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45330_ok,t45331_ok,t45332_ok,t45333_ok,t45334_ok]
  decide +kernel
def t22349 : CertTree := (.conflictDup 5 7 7 9)
theorem t22349_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,7,6,4,0] [] [] t22349 = true := by
  decide +kernel
def t22348 : CertTree := (.dual 10005 [(556,p 0x15294914a41528e614728739069a3082),(555,p 0xa94a48a52078e730739438e1882),(556,p 0x54a52452903c739838e1882),(3333,p 0x5294)] [])
theorem t22348_ok : checkTreeNode 11 72 8 [1,0,0,7,2,3,0,6,4,0] [] [] t22348 = true := by
  decide +kernel
def t22347 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t22347_ok : checkTreeNode 11 72 8 [1,0,7,0,2,3,0,6,4,0] [] [] t22347 = true := by
  decide +kernel
def t22346 : CertTree := (.dual 9999 [(769,p 0x15294914a41528e614728f34618830c2),(769,p 0xa52818c6),(4616,p 0x5294)] [])
theorem t22346_ok : checkTreeNode 11 72 8 [1,7,0,0,2,3,0,6,4,0] [] [] t22346 = true := by
  decide +kernel
def t22345 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t22345_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,6,4,0] [7] [] t22345 = true := by
  decide +kernel
def t22344 : CertTree := (.branch false t45325 [(1,t45326),(3,t45327),(6,t45328),(7,t45329)])
theorem t22344_ok : checkTreeNode 11 72 8 [1,0,6,0,2,3,0,0,4,7] [] [] t22344 = true := by
  dsimp only [t22344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45325_ok,t45326_ok,t45327_ok,t45328_ok,t45329_ok]
  decide +kernel
def t22343 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t22343_ok : checkTreeNode 11 72 8 [1,0,6,0,2,3,0,7,4,0] [] [] t22343 = true := by
  decide +kernel
def t22342 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t22342_ok : checkTreeNode 11 72 8 [1,0,6,0,2,3,7,0,4,0] [] [] t22342 = true := by
  decide +kernel
def t22341 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t22341_ok : checkTreeNode 11 72 8 [1,0,6,7,2,3,0,0,4,0] [] [] t22341 = true := by
  decide +kernel
def t22340 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t22340_ok : checkTreeNode 11 72 8 [1,7,6,0,2,3,0,0,4,0] [] [] t22340 = true := by
  decide +kernel
def t22339 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t22339_ok : checkTreeNode 11 72 8 [1,0,6,0,2,3,0,0,4,0] [7] [] t22339 = true := by
  decide +kernel
def t22338 : CertTree := (.branch false t45319 [(2,t45320),(3,t45321),(6,t45322),(7,t45323),(9,t45324)])
theorem t22338_ok : checkTreeNode 11 72 8 [1,6,0,0,2,3,0,0,4,0] [] [] t22338 = true := by
  dsimp only [t22338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45319_ok,t45320_ok,t45321_ok,t45322_ok,t45323_ok,t45324_ok]
  decide +kernel
def t22337 : CertTree := (.branch false t45314 [(1,t45315),(2,t45316),(3,t45317),(6,t45318)])
theorem t22337_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,4,7,6] [] [] t22337 = true := by
  dsimp only [t22337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45314_ok,t45315_ok,t45316_ok,t45317_ok,t45318_ok]
  decide +kernel
def t22336 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t22336_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,7,4,0,6] [] [] t22336 = true := by
  decide +kernel
def t22335 : CertTree := (.dual 9998 [(219,p 0xa94941528e614728a39079a3082),(474,p 0xa94941520e610728839069a3082),(1460,p 0xa92940739c38a1082),(73,p 0x52521ce70a1082)] [])
theorem t22335_ok : checkTreeNode 11 72 8 [1,0,0,7,2,3,0,4,0,6] [] [] t22335 = true := by
  decide +kernel
def t22334 : CertTree := (.branch false t45309 [(1,t45310),(3,t45311),(6,t45312),(8,t45313)])
theorem t22334_ok : checkTreeNode 11 72 8 [1,0,7,0,2,3,0,4,0,6] [] [] t22334 = true := by
  dsimp only [t22334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45309_ok,t45310_ok,t45311_ok,t45312_ok,t45313_ok]
  decide +kernel
def t22333 : CertTree := (.dual 9997 [(714,p 0xa94941528e614729134618830c2),(1429,p 0x94a418c6),(1428,p 0x4a52)] [])
theorem t22333_ok : checkTreeNode 11 72 8 [1,7,0,0,2,3,0,4,0,6] [] [] t22333 = true := by
  decide +kernel
def t22332 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22332_ok : checkTreeNode 11 72 8 [1,0,0,0,2,3,0,4,0,6] [7] [] t22332 = true := by
  decide +kernel
def t8523 : CertTree := (.branch false t22351 [(1,t22352),(2,t22353),(3,t22354),(6,t22355),(7,t22356)])
theorem t8523_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,0,4,6] [] [] t8523 = true := by
  dsimp only [t8523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22351_ok,t22352_ok,t22353_ok,t22354_ok,t22355_ok,t22356_ok]
  decide +kernel
def t8522 : CertTree := (.branch false t22345 [(1,t22346),(2,t22347),(3,t22348),(6,t22349),(9,t22350)])
theorem t8522_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,6,4,0] [] [] t8522 = true := by
  dsimp only [t8522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22345_ok,t22346_ok,t22347_ok,t22348_ok,t22349_ok,t22350_ok]
  decide +kernel
def t8521 : CertTree := (.dual 10003 [(448,p 0x2a529254a41c520c29051e79e3882),(385,p 0x2a529254a41c520c29051e58e1882),(525,p 0x1529491238e1082),(154,p 0x54a52438e1082),(525,p 0x1529490a1082),(2593,p 0x5294)] [])
theorem t8521_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,6,0,4,0] [] [] t8521 = true := by
  decide +kernel
def t8520 : CertTree := (.dual 9996 [(789,p 0x2a529255524e612728839069a3082),(527,p 0x2a52924c739c38a1082),(526,p 0x1529490a1082)] [])
theorem t8520_ok : checkTreeNode 11 72 7 [1,0,0,6,2,3,0,0,4,0] [] [] t8520 = true := by
  decide +kernel
def t8519 : CertTree := (.branch false t22339 [(1,t22340),(3,t22341),(6,t22342),(7,t22343),(9,t22344)])
theorem t8519_ok : checkTreeNode 11 72 7 [1,0,6,0,2,3,0,0,4,0] [] [] t8519 = true := by
  dsimp only [t8519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22339_ok,t22340_ok,t22341_ok,t22342_ok,t22343_ok,t22344_ok]
  decide +kernel
def t8518 : CertTree := (.advance 0 2 t22338)
theorem t8518_ok : checkTreeNode 11 72 7 [1,6,0,0,2,3,0,0,4,0] [] [] t8518 = true := by
  dsimp only [t8518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22338_ok]
  decide +kernel
def t8517 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t8517_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,0,4,0] [6] [] t8517 = true := by
  decide +kernel
def t8516 : CertTree := (.branch false t22332 [(1,t22333),(2,t22334),(3,t22335),(6,t22336),(8,t22337)])
theorem t8516_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,4,0,6] [] [] t8516 = true := by
  dsimp only [t8516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22332_ok,t22333_ok,t22334_ok,t22335_ok,t22336_ok,t22337_ok]
  decide +kernel
def t8515 : CertTree := (.dual 9998 [(714,p 0x2a529229482a51cc28e52269a3082),(1429,p 0xa52838a1082)] [])
theorem t8515_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,4,6,0] [] [] t8515 = true := by
  decide +kernel
def t8514 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e29261e6962882),(2,p 0xaaa525029271a5922082),(2,p 0x55529281638e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t8514_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,6,4,0,0] [] [] t8514 = true := by
  decide +kernel
def t8513 : CertTree := (.dual 9998 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x5494a438a1082)] [])
theorem t8513_ok : checkTreeNode 11 72 7 [1,0,0,6,2,3,0,4,0,0] [] [] t8513 = true := by
  decide +kernel
def t8512 : CertTree := (.dual 9998 [(714,p 0x2aa94941528e614729118831a3082),(1429,p 0x1525290a1082)] [])
theorem t8512_ok : checkTreeNode 11 72 7 [1,0,6,0,2,3,0,4,0,0] [] [] t8512 = true := by
  decide +kernel
def t8511 : CertTree := (.dual 9997 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x5494a418c6)] [])
theorem t8511_ok : checkTreeNode 11 72 7 [1,6,0,0,2,3,0,4,0,0] [] [] t8511 = true := by
  decide +kernel
def t8510 : CertTree := (.dual 30 [(1,p 0x55529282a51cc20e51e6962882),(2,p 0x55529282a41cc1ce51a5922082),(2,p 0x2aa94940f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t8510_ok : checkTreeNode 11 72 7 [1,0,0,0,2,3,0,4,0,0] [6] [] t8510 = true := by
  decide +kernel
def t2517 : CertTree := (.branch false t8517 [(1,t8518),(2,t8519),(3,t8520),(6,t8521),(7,t8522),(9,t8523)])
theorem t2517_ok : checkTreeNode 11 72 6 [1,0,0,0,2,3,0,0,4,0] [] [] t2517 = true := by
  dsimp only [t2517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8517_ok,t8518_ok,t8519_ok,t8520_ok,t8521_ok,t8522_ok,t8523_ok]
  decide +kernel
def t2516 : CertTree := (.branch false t8510 [(1,t8511),(2,t8512),(3,t8513),(6,t8514),(8,t8515),(9,t8516)])
theorem t2516_ok : checkTreeNode 11 72 6 [1,0,0,0,2,3,0,4,0,0] [] [] t2516 = true := by
  dsimp only [t2516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8510_ok,t8511_ok,t8512_ok,t8513_ok,t8514_ok,t8515_ok,t8516_ok]
  decide +kernel
def t528 : CertTree := (.advance 4 6 t2517)
theorem t528_ok : checkTreeNode 11 72 5 [1,0,0,0,2,3,0,0,4,0] [] [] t528 = true := by
  dsimp only [t528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2517_ok]
  decide +kernel
def t527 : CertTree := (.advance 4 6 t2516)
theorem t527_ok : checkTreeNode 11 72 5 [1,0,0,0,2,3,0,4,0,0] [] [] t527 = true := by
  dsimp only [t527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2516_ok]
  decide +kernel
end Pure11L72
