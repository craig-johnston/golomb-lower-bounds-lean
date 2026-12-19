import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229943 : CertTree := (.conflictDup 2 5 7 10)
theorem t229943_ok : checkTreeNode 11 72 18 [1,8,6,5,13,10,2,17,4,3] [16] [] t229943 = true := by
  decide +kernel
def t229942 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229942_ok : checkTreeNode 11 72 18 [1,8,6,5,13,10,2,0,4,3] [17,16] [] t229942 = true := by
  decide +kernel
def t228824 : CertTree := (.conflictDup 4 6 7 10)
theorem t228824_ok : checkTreeNode 11 72 17 [1,8,6,5,13,10,2,16,4,3] [] [] t228824 = true := by
  decide +kernel
def t228823 : CertTree := (.branch false t229942 [(7,t229943)])
theorem t228823_ok : checkTreeNode 11 72 17 [1,8,6,5,13,10,2,0,4,3] [16] [] t228823 = true := by
  dsimp only [t228823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229942_ok,t229943_ok]
  decide +kernel
def t226399 : CertTree := (.conflictDup 0 3 7 10)
theorem t226399_ok : checkTreeNode 11 72 16 [1,9,12,14,5,6,2,15,4,3] [] [] t226399 = true := by
  decide +kernel
def t226398 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226398_ok : checkTreeNode 11 72 16 [1,9,12,14,5,6,2,0,4,3] [15] [] t226398 = true := by
  decide +kernel
def t226397 : CertTree := (.conflictDup 5 7 7 10)
theorem t226397_ok : checkTreeNode 11 72 16 [1,8,13,5,6,15,2,10,4,3] [] [] t226397 = true := by
  decide +kernel
def t226396 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t226396_ok : checkTreeNode 11 72 16 [1,8,13,5,6,0,2,10,4,3] [15] [] t226396 = true := by
  decide +kernel
def t226395 : CertTree := (.branch false t228823 [(7,t228824)])
theorem t226395_ok : checkTreeNode 11 72 16 [1,8,6,5,13,10,2,0,4,3] [] [] t226395 = true := by
  dsimp only [t226395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228823_ok,t228824_ok]
  decide +kernel
def t221570 : CertTree := (.conflictDup 3 6 6 10)
theorem t221570_ok : checkTreeNode 11 72 15 [1,9,0,12,5,6,2,14,4,3] [] [] t221570 = true := by
  decide +kernel
def t221569 : CertTree := (.conflictDup 1 3 3 6)
theorem t221569_ok : checkTreeNode 11 72 15 [1,9,14,12,5,6,2,0,4,3] [] [] t221569 = true := by
  decide +kernel
def t221568 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221568_ok : checkTreeNode 11 72 15 [1,9,0,12,5,6,2,0,4,3] [14] [] t221568 = true := by
  decide +kernel
def t221567 : CertTree := (.conflictDup 1 3 7 10)
theorem t221567_ok : checkTreeNode 11 72 15 [1,9,12,0,5,6,2,14,4,3] [] [] t221567 = true := by
  decide +kernel
def t221566 : CertTree := (.branch false t226398 [(7,t226399)])
theorem t221566_ok : checkTreeNode 11 72 15 [1,9,12,14,5,6,2,0,4,3] [] [] t221566 = true := by
  dsimp only [t221566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226398_ok,t226399_ok]
  decide +kernel
def t221565 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221565_ok : checkTreeNode 11 72 15 [1,9,12,0,5,6,2,0,4,3] [14] [] t221565 = true := by
  decide +kernel
def t221564 : CertTree := (.branch false t226396 [(5,t226397)])
theorem t221564_ok : checkTreeNode 11 72 15 [1,8,13,5,6,0,2,10,4,3] [] [] t221564 = true := by
  dsimp only [t221564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226396_ok,t226397_ok]
  decide +kernel
def t221563 : CertTree := (.conflictDup 1 3 6 10)
theorem t221563_ok : checkTreeNode 11 72 15 [1,8,14,5,6,10,2,13,4,3] [] [] t221563 = true := by
  decide +kernel
def t221562 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221562_ok : checkTreeNode 11 72 15 [1,8,0,5,6,10,2,13,4,3] [14] [] t221562 = true := by
  decide +kernel
def t221561 : CertTree := (.advance 0 3 t226395)
theorem t221561_ok : checkTreeNode 11 72 15 [1,8,6,5,13,10,2,0,4,3] [] [] t221561 = true := by
  dsimp only [t221561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226395_ok]
  decide +kernel
def t210514 : CertTree := (.branch false t221568 [(2,t221569),(7,t221570)])
theorem t210514_ok : checkTreeNode 11 72 14 [1,9,0,12,5,6,2,0,4,3] [] [] t210514 = true := by
  dsimp only [t210514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221568_ok,t221569_ok,t221570_ok]
  decide +kernel
def t210513 : CertTree := (.branch false t221565 [(3,t221566),(7,t221567)])
theorem t210513_ok : checkTreeNode 11 72 14 [1,9,12,0,5,6,2,0,4,3] [] [] t210513 = true := by
  dsimp only [t210513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221565_ok,t221566_ok,t221567_ok]
  decide +kernel
def t210512 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t210512_ok : checkTreeNode 11 72 14 [1,8,0,6,5,13,2,10,4,3] [] [] t210512 = true := by
  decide +kernel
def t210511 : CertTree := (.conflictDup 2 4 6 10)
theorem t210511_ok : checkTreeNode 11 72 14 [1,8,13,6,5,0,2,10,4,3] [] [] t210511 = true := by
  decide +kernel
def t210510 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t210510_ok : checkTreeNode 11 72 14 [1,8,0,6,5,0,2,10,4,3] [13] [] t210510 = true := by
  decide +kernel
def t210509 : CertTree := (.conflictDup 4 7 7 9)
theorem t210509_ok : checkTreeNode 11 72 14 [1,8,0,6,5,10,2,13,4,3] [] [] t210509 = true := by
  decide +kernel
def t210508 : CertTree := (.conflictDup 1 3 3 6)
theorem t210508_ok : checkTreeNode 11 72 14 [1,8,13,6,5,10,2,0,4,3] [] [] t210508 = true := by
  decide +kernel
def t210507 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t210507_ok : checkTreeNode 11 72 14 [1,8,0,6,5,10,2,0,4,3] [13] [] t210507 = true := by
  decide +kernel
def t210506 : CertTree := (.conflictDup 4 6 6 10)
theorem t210506_ok : checkTreeNode 11 72 14 [1,8,0,5,6,13,2,10,4,3] [] [] t210506 = true := by
  decide +kernel
def t210505 : CertTree := (.advance 7 9 t221564)
theorem t210505_ok : checkTreeNode 11 72 14 [1,8,13,5,6,0,2,10,4,3] [] [] t210505 = true := by
  dsimp only [t210505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221564_ok]
  decide +kernel
def t210504 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t210504_ok : checkTreeNode 11 72 14 [1,8,0,5,6,0,2,10,4,3] [13] [] t210504 = true := by
  decide +kernel
def t210503 : CertTree := (.branch false t221562 [(2,t221563)])
theorem t210503_ok : checkTreeNode 11 72 14 [1,8,0,5,6,10,2,13,4,3] [] [] t210503 = true := by
  dsimp only [t210503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221562_ok,t221563_ok]
  decide +kernel
def t210502 : CertTree := (.conflictDup 2 4 4 7)
theorem t210502_ok : checkTreeNode 11 72 14 [1,8,13,5,6,10,2,0,4,3] [] [] t210502 = true := by
  decide +kernel
def t210501 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t210501_ok : checkTreeNode 11 72 14 [1,8,0,5,6,10,2,0,4,3] [13] [] t210501 = true := by
  decide +kernel
def t210500 : CertTree := (.conflictDup 0 4 7 10)
theorem t210500_ok : checkTreeNode 11 72 14 [1,8,6,5,0,10,2,13,4,3] [] [] t210500 = true := by
  decide +kernel
def t210499 : CertTree := (.advance 1 3 t221561)
theorem t210499_ok : checkTreeNode 11 72 14 [1,8,6,5,13,10,2,0,4,3] [] [] t210499 = true := by
  dsimp only [t210499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221561_ok]
  decide +kernel
def t210498 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t210498_ok : checkTreeNode 11 72 14 [1,8,6,5,0,10,2,0,4,3] [13] [] t210498 = true := by
  decide +kernel
def t188976 : CertTree := (.dual 10000 [(1667,p 0x122106),(6666,p 0x2108)] [])
theorem t188976_ok : checkTreeNode 11 72 13 [1,3,5,0,7,10,11,2,12,6] [] [] t188976 = true := by
  decide +kernel
def t188975 : CertTree := (.conflictDup 0 4 5 7)
theorem t188975_ok : checkTreeNode 11 72 13 [1,3,5,12,7,10,11,2,0,6] [] [] t188975 = true := by
  decide +kernel
def t188974 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t188974_ok : checkTreeNode 11 72 13 [1,3,5,0,7,10,11,2,0,6] [12] [] t188974 = true := by
  decide +kernel
def t188973 : CertTree := (.dual 10000 [(1667,p 0x122106),(6666,p 0x2108)] [])
theorem t188973_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,12,2,11,7] [] [] t188973 = true := by
  decide +kernel
def t188972 : CertTree := (.conflictDup 3 5 8 10)
theorem t188972_ok : checkTreeNode 11 72 13 [1,3,5,12,6,10,0,2,11,7] [] [] t188972 = true := by
  decide +kernel
def t188971 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t188971_ok : checkTreeNode 11 72 13 [1,3,5,0,6,10,0,2,11,7] [12] [] t188971 = true := by
  decide +kernel
def t188970 : CertTree := (.conflictDup 2 4 7 10)
theorem t188970_ok : checkTreeNode 11 72 13 [1,0,10,9,5,6,2,12,4,3] [] [] t188970 = true := by
  decide +kernel
def t188969 : CertTree := (.conflictDup 0 2 4 7)
theorem t188969_ok : checkTreeNode 11 72 13 [1,12,10,9,5,6,2,0,4,3] [] [] t188969 = true := by
  decide +kernel
def t188968 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188968_ok : checkTreeNode 11 72 13 [1,0,10,9,5,6,2,0,4,3] [12] [] t188968 = true := by
  decide +kernel
def t188967 : CertTree := (.conflictDup 2 4 7 10)
theorem t188967_ok : checkTreeNode 11 72 13 [1,0,9,10,5,6,2,12,4,3] [] [] t188967 = true := by
  decide +kernel
def t188966 : CertTree := (.conflictDup 0 2 4 7)
theorem t188966_ok : checkTreeNode 11 72 13 [1,12,9,10,5,6,2,0,4,3] [] [] t188966 = true := by
  decide +kernel
def t188965 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188965_ok : checkTreeNode 11 72 13 [1,0,9,10,5,6,2,0,4,3] [12] [] t188965 = true := by
  decide +kernel
def t188964 : CertTree := (.dual 9998 [(833,p 0xf2c318818c2),(5000,p 0x2108)] [])
theorem t188964_ok : checkTreeNode 11 72 13 [1,9,0,0,5,6,2,12,4,3] [] [] t188964 = true := by
  decide +kernel
def t188963 : CertTree := (.advance 4 7 t210514)
theorem t188963_ok : checkTreeNode 11 72 13 [1,9,0,12,5,6,2,0,4,3] [] [] t188963 = true := by
  dsimp only [t188963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210514_ok]
  decide +kernel
def t188962 : CertTree := (.advance 4 7 t210513)
theorem t188962_ok : checkTreeNode 11 72 13 [1,9,12,0,5,6,2,0,4,3] [] [] t188962 = true := by
  dsimp only [t188962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210513_ok]
  decide +kernel
def t188961 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f2c318818c2),(5000,p 0x2108)] [])
theorem t188961_ok : checkTreeNode 11 72 13 [1,9,0,0,5,6,2,0,4,3] [12] [] t188961 = true := by
  decide +kernel
def t188960 : CertTree := (.conflictDup 2 5 7 10)
theorem t188960_ok : checkTreeNode 11 72 13 [1,9,8,6,5,0,2,12,4,3] [] [] t188960 = true := by
  decide +kernel
def t188959 : CertTree := (.conflictDup 2 4 5 7)
theorem t188959_ok : checkTreeNode 11 72 13 [1,9,8,6,5,12,2,0,4,3] [] [] t188959 = true := by
  decide +kernel
def t188958 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t188958_ok : checkTreeNode 11 72 13 [1,9,8,6,5,0,2,0,4,3] [12] [] t188958 = true := by
  decide +kernel
def t188957 : CertTree := (.branch false t210510 [(2,t210511),(5,t210512)])
theorem t188957_ok : checkTreeNode 11 72 13 [1,8,0,6,5,0,2,10,4,3] [] [] t188957 = true := by
  dsimp only [t188957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210510_ok,t210511_ok,t210512_ok]
  decide +kernel
def t188956 : CertTree := (.branch false t210507 [(2,t210508),(7,t210509)])
theorem t188956_ok : checkTreeNode 11 72 13 [1,8,0,6,5,10,2,0,4,3] [] [] t188956 = true := by
  dsimp only [t188956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210507_ok,t210508_ok,t210509_ok]
  decide +kernel
def t188955 : CertTree := (.conflictDup 0 3 7 10)
theorem t188955_ok : checkTreeNode 11 72 13 [1,8,10,6,5,0,2,12,4,3] [] [] t188955 = true := by
  decide +kernel
def t188954 : CertTree := (.conflictDup 0 3 4 7)
theorem t188954_ok : checkTreeNode 11 72 13 [1,8,10,6,5,12,2,0,4,3] [] [] t188954 = true := by
  decide +kernel
def t188953 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t188953_ok : checkTreeNode 11 72 13 [1,8,10,6,5,0,2,0,4,3] [12] [] t188953 = true := by
  decide +kernel
def t188952 : CertTree := (.conflictDup 3 5 6 8)
theorem t188952_ok : checkTreeNode 11 72 13 [1,10,0,5,9,6,2,12,4,3] [] [] t188952 = true := by
  decide +kernel
def t188951 : CertTree := (.conflictDup 2 4 4 7)
theorem t188951_ok : checkTreeNode 11 72 13 [1,10,12,5,9,6,2,0,4,3] [] [] t188951 = true := by
  decide +kernel
def t188950 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t188950_ok : checkTreeNode 11 72 13 [1,10,0,5,9,6,2,0,4,3] [12] [] t188950 = true := by
  decide +kernel
def t188949 : CertTree := (.conflictDup 1 3 7 10)
theorem t188949_ok : checkTreeNode 11 72 13 [1,10,9,5,0,6,2,12,4,3] [] [] t188949 = true := by
  decide +kernel
def t188948 : CertTree := (.conflictDup 0 3 4 7)
theorem t188948_ok : checkTreeNode 11 72 13 [1,10,9,5,12,6,2,0,4,3] [] [] t188948 = true := by
  decide +kernel
def t188947 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t188947_ok : checkTreeNode 11 72 13 [1,10,9,5,0,6,2,0,4,3] [12] [] t188947 = true := by
  decide +kernel
def t188946 : CertTree := (.conflictDup 4 7 7 10)
theorem t188946_ok : checkTreeNode 11 72 13 [1,9,0,5,11,6,2,12,4,3] [] [] t188946 = true := by
  decide +kernel
def t188945 : CertTree := (.conflictDup 2 4 4 6)
theorem t188945_ok : checkTreeNode 11 72 13 [1,9,12,5,11,6,2,0,4,3] [] [] t188945 = true := by
  decide +kernel
def t188944 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t188944_ok : checkTreeNode 11 72 13 [1,9,0,5,11,6,2,0,4,3] [12] [] t188944 = true := by
  decide +kernel
def t188943 : CertTree := (.conflictDup 2 4 7 9)
theorem t188943_ok : checkTreeNode 11 72 13 [1,9,11,5,0,6,2,12,4,3] [] [] t188943 = true := by
  decide +kernel
def t188942 : CertTree := (.conflictDup 1 3 4 7)
theorem t188942_ok : checkTreeNode 11 72 13 [1,9,11,5,12,6,2,0,4,3] [] [] t188942 = true := by
  decide +kernel
def t188941 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t188941_ok : checkTreeNode 11 72 13 [1,9,11,5,0,6,2,0,4,3] [12] [] t188941 = true := by
  decide +kernel
def t188940 : CertTree := (.conflictDup 2 5 7 10)
theorem t188940_ok : checkTreeNode 11 72 13 [1,9,8,5,6,0,2,12,4,3] [] [] t188940 = true := by
  decide +kernel
def t188939 : CertTree := (.conflictDup 0 3 4 6)
theorem t188939_ok : checkTreeNode 11 72 13 [1,9,8,5,6,12,2,0,4,3] [] [] t188939 = true := by
  decide +kernel
def t188938 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t188938_ok : checkTreeNode 11 72 13 [1,9,8,5,6,0,2,0,4,3] [12] [] t188938 = true := by
  decide +kernel
def t188937 : CertTree := (.branch false t210504 [(2,t210505),(5,t210506)])
theorem t188937_ok : checkTreeNode 11 72 13 [1,8,0,5,6,0,2,10,4,3] [] [] t188937 = true := by
  dsimp only [t188937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210504_ok,t210505_ok,t210506_ok]
  decide +kernel
def t188936 : CertTree := (.branch false t210501 [(2,t210502),(7,t210503)])
theorem t188936_ok : checkTreeNode 11 72 13 [1,8,0,5,6,10,2,0,4,3] [] [] t188936 = true := by
  dsimp only [t188936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210501_ok,t210502_ok,t210503_ok]
  decide +kernel
def t188935 : CertTree := (.conflictDup 0 3 7 10)
theorem t188935_ok : checkTreeNode 11 72 13 [1,8,10,5,6,0,2,12,4,3] [] [] t188935 = true := by
  decide +kernel
def t188934 : CertTree := (.conflictDup 1 3 4 6)
theorem t188934_ok : checkTreeNode 11 72 13 [1,8,10,5,6,12,2,0,4,3] [] [] t188934 = true := by
  decide +kernel
def t188933 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t188933_ok : checkTreeNode 11 72 13 [1,8,10,5,6,0,2,0,4,3] [12] [] t188933 = true := by
  decide +kernel
def t188932 : CertTree := (.conflictDup 4 7 7 10)
theorem t188932_ok : checkTreeNode 11 72 13 [1,0,6,5,9,8,2,12,4,3] [] [] t188932 = true := by
  decide +kernel
def t188931 : CertTree := (.conflictDup 0 3 4 7)
theorem t188931_ok : checkTreeNode 11 72 13 [1,12,6,5,9,8,2,0,4,3] [] [] t188931 = true := by
  decide +kernel
def t188930 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188930_ok : checkTreeNode 11 72 13 [1,0,6,5,9,8,2,0,4,3] [12] [] t188930 = true := by
  decide +kernel
def t188929 : CertTree := (.conflictDup 2 5 7 10)
theorem t188929_ok : checkTreeNode 11 72 13 [1,9,6,5,8,0,2,12,4,3] [] [] t188929 = true := by
  decide +kernel
def t188928 : CertTree := (.conflictDup 1 4 4 6)
theorem t188928_ok : checkTreeNode 11 72 13 [1,9,6,5,8,12,2,0,4,3] [] [] t188928 = true := by
  decide +kernel
def t188927 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188927_ok : checkTreeNode 11 72 13 [1,9,6,5,8,0,2,0,4,3] [12] [] t188927 = true := by
  decide +kernel
def t188926 : CertTree := (.branch false t210498 [(4,t210499),(7,t210500)])
theorem t188926_ok : checkTreeNode 11 72 13 [1,8,6,5,0,10,2,0,4,3] [] [] t188926 = true := by
  dsimp only [t188926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210498_ok,t210499_ok,t210500_ok]
  decide +kernel
def t158652 : CertTree := (.conflictDup 4 6 8 10)
theorem t158652_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,0,2,11,6] [] [] t158652 = true := by
  decide +kernel
def t158651 : CertTree := (.branch false t188974 [(3,t188975),(8,t188976)])
theorem t158651_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,11,2,0,6] [] [] t158651 = true := by
  dsimp only [t158651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188974_ok,t188975_ok,t188976_ok]
  decide +kernel
def t158650 : CertTree := (.dual 5 [(1,p 0x1529282641cc)] [])
theorem t158650_ok : checkTreeNode 11 72 12 [1,3,5,11,7,10,0,2,0,6] [] [] t158650 = true := by
  decide +kernel
def t158649 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158649_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,0,2,0,6] [11] [] t158649 = true := by
  decide +kernel
def t158648 : CertTree := (.branch false t188971 [(3,t188972),(6,t188973)])
theorem t158648_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,0,2,11,7] [] [] t158648 = true := by
  dsimp only [t158648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188971_ok,t188972_ok,t188973_ok]
  decide +kernel
def t158647 : CertTree := (.dual 9999 [(769,p 0xa94940949c68a41852082902),(3077,p 0x4c94a02108)] [])
theorem t158647_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,11,2,0,7] [] [] t158647 = true := by
  decide +kernel
def t158646 : CertTree := (.conflictDup 2 4 4 6)
theorem t158646_ok : checkTreeNode 11 72 12 [1,3,5,11,6,10,0,2,0,7] [] [] t158646 = true := by
  decide +kernel
def t158645 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158645_ok : checkTreeNode 11 72 12 [1,3,5,0,6,10,0,2,0,7] [11] [] t158645 = true := by
  decide +kernel
def t158644 : CertTree := (.branch false t188968 [(1,t188969),(7,t188970)])
theorem t158644_ok : checkTreeNode 11 72 12 [1,0,10,9,5,6,2,0,4,3] [] [] t158644 = true := by
  dsimp only [t158644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188968_ok,t188969_ok,t188970_ok]
  decide +kernel
def t158643 : CertTree := (.branch false t188965 [(1,t188966),(7,t188967)])
theorem t158643_ok : checkTreeNode 11 72 12 [1,0,9,10,5,6,2,0,4,3] [] [] t158643 = true := by
  dsimp only [t158643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188965_ok,t188966_ok,t188967_ok]
  decide +kernel
def t158642 : CertTree := (.branch false t188961 [(2,t188962),(3,t188963),(7,t188964)])
theorem t158642_ok : checkTreeNode 11 72 12 [1,9,0,0,5,6,2,0,4,3] [] [] t158642 = true := by
  dsimp only [t158642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188961_ok,t188962_ok,t188963_ok,t188964_ok]
  decide +kernel
def t158641 : CertTree := (.branch false t188958 [(5,t188959),(7,t188960)])
theorem t158641_ok : checkTreeNode 11 72 12 [1,9,8,6,5,0,2,0,4,3] [] [] t158641 = true := by
  dsimp only [t158641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188958_ok,t188959_ok,t188960_ok]
  decide +kernel
def t158640 : CertTree := (.advance 6 8 t188957)
theorem t158640_ok : checkTreeNode 11 72 12 [1,8,0,6,5,0,2,10,4,3] [] [] t158640 = true := by
  dsimp only [t158640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188957_ok]
  decide +kernel
def t158639 : CertTree := (.advance 5 7 t188956)
theorem t158639_ok : checkTreeNode 11 72 12 [1,8,0,6,5,10,2,0,4,3] [] [] t158639 = true := by
  dsimp only [t158639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188956_ok]
  decide +kernel
def t158638 : CertTree := (.branch false t188953 [(5,t188954),(7,t188955)])
theorem t158638_ok : checkTreeNode 11 72 12 [1,8,10,6,5,0,2,0,4,3] [] [] t158638 = true := by
  dsimp only [t158638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188953_ok,t188954_ok,t188955_ok]
  decide +kernel
def t158637 : CertTree := (.conflictDup 1 3 7 9)
theorem t158637_ok : checkTreeNode 11 72 12 [1,9,6,8,5,0,2,11,4,3] [] [] t158637 = true := by
  decide +kernel
def t158636 : CertTree := (.conflictDup 3 5 5 7)
theorem t158636_ok : checkTreeNode 11 72 12 [1,9,6,8,5,11,2,0,4,3] [] [] t158636 = true := by
  decide +kernel
def t158635 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158635_ok : checkTreeNode 11 72 12 [1,9,6,8,5,0,2,0,4,3] [11] [] t158635 = true := by
  decide +kernel
def t158634 : CertTree := (.branch false t188950 [(2,t188951),(7,t188952)])
theorem t158634_ok : checkTreeNode 11 72 12 [1,10,0,5,9,6,2,0,4,3] [] [] t158634 = true := by
  dsimp only [t158634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188950_ok,t188951_ok,t188952_ok]
  decide +kernel
def t158633 : CertTree := (.conflictDup 4 7 7 10)
theorem t158633_ok : checkTreeNode 11 72 12 [1,0,9,5,10,6,2,11,4,3] [] [] t158633 = true := by
  decide +kernel
def t158632 : CertTree := (.conflictDup 0 3 3 6)
theorem t158632_ok : checkTreeNode 11 72 12 [1,11,9,5,10,6,2,0,4,3] [] [] t158632 = true := by
  decide +kernel
def t158631 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158631_ok : checkTreeNode 11 72 12 [1,0,9,5,10,6,2,0,4,3] [11] [] t158631 = true := by
  decide +kernel
def t158630 : CertTree := (.branch false t188947 [(4,t188948),(7,t188949)])
theorem t158630_ok : checkTreeNode 11 72 12 [1,10,9,5,0,6,2,0,4,3] [] [] t158630 = true := by
  dsimp only [t158630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188947_ok,t188948_ok,t188949_ok]
  decide +kernel
def t158629 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t158629_ok : checkTreeNode 11 72 12 [1,9,0,5,0,6,2,11,4,3] [] [] t158629 = true := by
  decide +kernel
def t158628 : CertTree := (.branch false t188944 [(2,t188945),(7,t188946)])
theorem t158628_ok : checkTreeNode 11 72 12 [1,9,0,5,11,6,2,0,4,3] [] [] t158628 = true := by
  dsimp only [t158628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188944_ok,t188945_ok,t188946_ok]
  decide +kernel
def t158627 : CertTree := (.branch false t188941 [(4,t188942),(7,t188943)])
theorem t158627_ok : checkTreeNode 11 72 12 [1,9,11,5,0,6,2,0,4,3] [] [] t158627 = true := by
  dsimp only [t158627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188941_ok,t188942_ok,t188943_ok]
  decide +kernel
def t158626 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t158626_ok : checkTreeNode 11 72 12 [1,9,0,5,0,6,2,0,4,3] [11] [] t158626 = true := by
  decide +kernel
def t158625 : CertTree := (.branch false t188938 [(5,t188939),(7,t188940)])
theorem t158625_ok : checkTreeNode 11 72 12 [1,9,8,5,6,0,2,0,4,3] [] [] t158625 = true := by
  dsimp only [t158625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188938_ok,t188939_ok,t188940_ok]
  decide +kernel
def t158624 : CertTree := (.advance 6 8 t188937)
theorem t158624_ok : checkTreeNode 11 72 12 [1,8,0,5,6,0,2,10,4,3] [] [] t158624 = true := by
  dsimp only [t158624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188937_ok]
  decide +kernel
def t158623 : CertTree := (.advance 5 7 t188936)
theorem t158623_ok : checkTreeNode 11 72 12 [1,8,0,5,6,10,2,0,4,3] [] [] t158623 = true := by
  dsimp only [t158623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188936_ok]
  decide +kernel
def t158622 : CertTree := (.branch false t188933 [(5,t188934),(7,t188935)])
theorem t158622_ok : checkTreeNode 11 72 12 [1,8,10,5,6,0,2,0,4,3] [] [] t158622 = true := by
  dsimp only [t158622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188933_ok,t188934_ok,t188935_ok]
  decide +kernel
def t158621 : CertTree := (.branch false t188930 [(1,t188931),(7,t188932)])
theorem t158621_ok : checkTreeNode 11 72 12 [1,0,6,5,9,8,2,0,4,3] [] [] t158621 = true := by
  dsimp only [t158621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188930_ok,t188931_ok,t188932_ok]
  decide +kernel
def t158620 : CertTree := (.branch false t188927 [(5,t188928),(7,t188929)])
theorem t158620_ok : checkTreeNode 11 72 12 [1,9,6,5,8,0,2,0,4,3] [] [] t158620 = true := by
  dsimp only [t158620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188927_ok,t188928_ok,t188929_ok]
  decide +kernel
def t158619 : CertTree := (.advance 5 7 t188926)
theorem t158619_ok : checkTreeNode 11 72 12 [1,8,6,5,0,10,2,0,4,3] [] [] t158619 = true := by
  dsimp only [t158619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188926_ok]
  decide +kernel
def t121735 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t121735_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,0,2,10,6] [] [] t121735 = true := by
  decide +kernel
def t121734 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x99294063182108)] [])
theorem t121734_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,10,2,0,6] [] [] t121734 = true := by
  decide +kernel
def t121733 : CertTree := (.branch false t158649 [(3,t158650),(6,t158651),(8,t158652)])
theorem t121733_ok : checkTreeNode 11 72 11 [1,3,5,0,7,10,0,2,0,6] [] [] t121733 = true := by
  dsimp only [t121733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158649_ok,t158650_ok,t158651_ok,t158652_ok]
  decide +kernel
def t121732 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t121732_ok : checkTreeNode 11 72 11 [1,3,5,10,7,0,0,2,0,6] [] [] t121732 = true := by
  decide +kernel
def t121731 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t121731_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,0,2,0,6] [10] [] t121731 = true := by
  decide +kernel
def t121730 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t121730_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,0,2,10,7] [] [] t121730 = true := by
  decide +kernel
def t121729 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x99294063182108)] [])
theorem t121729_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,10,2,0,7] [] [] t121729 = true := by
  decide +kernel
def t121728 : CertTree := (.branch false t158645 [(3,t158646),(6,t158647),(8,t158648)])
theorem t121728_ok : checkTreeNode 11 72 11 [1,3,5,0,6,10,0,2,0,7] [] [] t121728 = true := by
  dsimp only [t121728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158645_ok,t158646_ok,t158647_ok,t158648_ok]
  decide +kernel
def t121727 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t121727_ok : checkTreeNode 11 72 11 [1,3,5,10,6,0,0,2,0,7] [] [] t121727 = true := by
  decide +kernel
def t121726 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t121726_ok : checkTreeNode 11 72 11 [1,3,5,0,6,0,0,2,0,7] [10] [] t121726 = true := by
  decide +kernel
def t121725 : CertTree := (.conflictDup 3 5 7 9)
theorem t121725_ok : checkTreeNode 11 72 11 [1,0,0,9,5,6,2,10,4,3] [] [] t121725 = true := by
  decide +kernel
def t121724 : CertTree := (.advance 4 6 t158644)
theorem t121724_ok : checkTreeNode 11 72 11 [1,0,10,9,5,6,2,0,4,3] [] [] t121724 = true := by
  dsimp only [t121724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158644_ok]
  decide +kernel
def t121723 : CertTree := (.conflictDup 0 2 4 6)
theorem t121723_ok : checkTreeNode 11 72 11 [1,10,0,9,5,6,2,0,4,3] [] [] t121723 = true := by
  decide +kernel
def t121722 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t121722_ok : checkTreeNode 11 72 11 [1,0,0,9,5,6,2,0,4,3] [10] [] t121722 = true := by
  decide +kernel
def t121721 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t121721_ok : checkTreeNode 11 72 11 [1,0,9,0,5,6,2,10,4,3] [] [] t121721 = true := by
  decide +kernel
def t121720 : CertTree := (.advance 4 6 t158643)
theorem t121720_ok : checkTreeNode 11 72 11 [1,0,9,10,5,6,2,0,4,3] [] [] t121720 = true := by
  dsimp only [t121720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158643_ok]
  decide +kernel
def t121719 : CertTree := (.conflictDup 0 2 4 6)
theorem t121719_ok : checkTreeNode 11 72 11 [1,10,9,0,5,6,2,0,4,3] [] [] t121719 = true := by
  decide +kernel
def t121718 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t121718_ok : checkTreeNode 11 72 11 [1,0,9,0,5,6,2,0,4,3] [10] [] t121718 = true := by
  decide +kernel
def t121717 : CertTree := (.advance 4 6 t158642)
theorem t121717_ok : checkTreeNode 11 72 11 [1,9,0,0,5,6,2,0,4,3] [] [] t121717 = true := by
  dsimp only [t121717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158642_ok]
  decide +kernel
def t121716 : CertTree := (.advance 3 5 t158641)
theorem t121716_ok : checkTreeNode 11 72 11 [1,9,8,6,5,0,2,0,4,3] [] [] t121716 = true := by
  dsimp only [t121716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158641_ok]
  decide +kernel
def t121715 : CertTree := (.advance 3 5 t158640)
theorem t121715_ok : checkTreeNode 11 72 11 [1,8,0,6,5,0,2,10,4,3] [] [] t121715 = true := by
  dsimp only [t121715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158640_ok]
  decide +kernel
def t121714 : CertTree := (.advance 3 5 t158639)
theorem t121714_ok : checkTreeNode 11 72 11 [1,8,0,6,5,10,2,0,4,3] [] [] t121714 = true := by
  dsimp only [t121714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158639_ok]
  decide +kernel
def t121713 : CertTree := (.advance 3 5 t158638)
theorem t121713_ok : checkTreeNode 11 72 11 [1,8,10,6,5,0,2,0,4,3] [] [] t121713 = true := by
  dsimp only [t121713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158638_ok]
  decide +kernel
def t121712 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t121712_ok : checkTreeNode 11 72 11 [1,8,0,6,5,0,2,0,4,3] [10] [] t121712 = true := by
  decide +kernel
def t121711 : CertTree := (.branch false t158635 [(5,t158636),(7,t158637)])
theorem t121711_ok : checkTreeNode 11 72 11 [1,9,6,8,5,0,2,0,4,3] [] [] t121711 = true := by
  dsimp only [t121711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158635_ok,t158636_ok,t158637_ok]
  decide +kernel
def t121710 : CertTree := (.conflictDup 1 3 7 9)
theorem t121710_ok : checkTreeNode 11 72 11 [1,8,6,0,5,0,2,10,4,3] [] [] t121710 = true := by
  decide +kernel
def t121709 : CertTree := (.conflictDup 0 3 4 6)
theorem t121709_ok : checkTreeNode 11 72 11 [1,8,6,0,5,10,2,0,4,3] [] [] t121709 = true := by
  decide +kernel
def t121708 : CertTree := (.conflictDup 0 3 3 5)
theorem t121708_ok : checkTreeNode 11 72 11 [1,8,6,10,5,0,2,0,4,3] [] [] t121708 = true := by
  decide +kernel
def t121707 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t121707_ok : checkTreeNode 11 72 11 [1,8,6,0,5,0,2,0,4,3] [10] [] t121707 = true := by
  decide +kernel
def t121706 : CertTree := (.conflictDup 4 7 7 10)
theorem t121706_ok : checkTreeNode 11 72 11 [1,0,0,5,9,6,2,10,4,3] [] [] t121706 = true := by
  decide +kernel
def t121705 : CertTree := (.conflictDup 2 4 4 6)
theorem t121705_ok : checkTreeNode 11 72 11 [1,0,10,5,9,6,2,0,4,3] [] [] t121705 = true := by
  decide +kernel
def t121704 : CertTree := (.advance 0 2 t158634)
theorem t121704_ok : checkTreeNode 11 72 11 [1,10,0,5,9,6,2,0,4,3] [] [] t121704 = true := by
  dsimp only [t121704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158634_ok]
  decide +kernel
def t121703 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t121703_ok : checkTreeNode 11 72 11 [1,0,0,5,9,6,2,0,4,3] [10] [] t121703 = true := by
  decide +kernel
def t121702 : CertTree := (.conflictDup 2 4 7 9)
theorem t121702_ok : checkTreeNode 11 72 11 [1,0,9,5,0,6,2,10,4,3] [] [] t121702 = true := by
  decide +kernel
def t121701 : CertTree := (.branch false t158631 [(1,t158632),(7,t158633)])
theorem t121701_ok : checkTreeNode 11 72 11 [1,0,9,5,10,6,2,0,4,3] [] [] t121701 = true := by
  dsimp only [t121701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158631_ok,t158632_ok,t158633_ok]
  decide +kernel
def t121700 : CertTree := (.advance 0 2 t158630)
theorem t121700_ok : checkTreeNode 11 72 11 [1,10,9,5,0,6,2,0,4,3] [] [] t121700 = true := by
  dsimp only [t121700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158630_ok]
  decide +kernel
def t121699 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t121699_ok : checkTreeNode 11 72 11 [1,0,9,5,0,6,2,0,4,3] [10] [] t121699 = true := by
  decide +kernel
def t121698 : CertTree := (.branch false t158626 [(2,t158627),(4,t158628),(7,t158629)])
theorem t121698_ok : checkTreeNode 11 72 11 [1,9,0,5,0,6,2,0,4,3] [] [] t121698 = true := by
  dsimp only [t121698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158626_ok,t158627_ok,t158628_ok,t158629_ok]
  decide +kernel
def t121697 : CertTree := (.advance 3 5 t158625)
theorem t121697_ok : checkTreeNode 11 72 11 [1,9,8,5,6,0,2,0,4,3] [] [] t121697 = true := by
  dsimp only [t121697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158625_ok]
  decide +kernel
def t121696 : CertTree := (.advance 3 5 t158624)
theorem t121696_ok : checkTreeNode 11 72 11 [1,8,0,5,6,0,2,10,4,3] [] [] t121696 = true := by
  dsimp only [t121696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158624_ok]
  decide +kernel
def t121695 : CertTree := (.advance 3 5 t158623)
theorem t121695_ok : checkTreeNode 11 72 11 [1,8,0,5,6,10,2,0,4,3] [] [] t121695 = true := by
  dsimp only [t121695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158623_ok]
  decide +kernel
def t121694 : CertTree := (.advance 3 5 t158622)
theorem t121694_ok : checkTreeNode 11 72 11 [1,8,10,5,6,0,2,0,4,3] [] [] t121694 = true := by
  dsimp only [t121694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158622_ok]
  decide +kernel
def t121693 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t121693_ok : checkTreeNode 11 72 11 [1,8,0,5,6,0,2,0,4,3] [10] [] t121693 = true := by
  decide +kernel
def t121692 : CertTree := (.advance 2 4 t158621)
theorem t121692_ok : checkTreeNode 11 72 11 [1,0,6,5,9,8,2,0,4,3] [] [] t121692 = true := by
  dsimp only [t121692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158621_ok]
  decide +kernel
def t121691 : CertTree := (.advance 2 4 t158620)
theorem t121691_ok : checkTreeNode 11 72 11 [1,9,6,5,8,0,2,0,4,3] [] [] t121691 = true := by
  dsimp only [t121691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158620_ok]
  decide +kernel
def t121690 : CertTree := (.conflictDup 1 3 7 9)
theorem t121690_ok : checkTreeNode 11 72 11 [1,8,6,5,0,0,2,10,4,3] [] [] t121690 = true := by
  decide +kernel
def t121689 : CertTree := (.advance 2 4 t158619)
theorem t121689_ok : checkTreeNode 11 72 11 [1,8,6,5,0,10,2,0,4,3] [] [] t121689 = true := by
  dsimp only [t121689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158619_ok]
  decide +kernel
def t121688 : CertTree := (.conflictDup 0 3 3 5)
theorem t121688_ok : checkTreeNode 11 72 11 [1,8,6,5,10,0,2,0,4,3] [] [] t121688 = true := by
  decide +kernel
def t121687 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t121687_ok : checkTreeNode 11 72 11 [1,8,6,5,0,0,2,0,4,3] [10] [] t121687 = true := by
  decide +kernel
def t83054 : CertTree := (.branch false t121731 [(3,t121732),(5,t121733),(6,t121734),(8,t121735)])
theorem t83054_ok : checkTreeNode 11 72 10 [1,3,5,0,7,0,0,2,0,6] [] [] t83054 = true := by
  dsimp only [t83054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121731_ok,t121732_ok,t121733_ok,t121734_ok,t121735_ok]
  decide +kernel
def t83053 : CertTree := (.branch false t121726 [(3,t121727),(5,t121728),(6,t121729),(8,t121730)])
theorem t83053_ok : checkTreeNode 11 72 10 [1,3,5,0,6,0,0,2,0,7] [] [] t83053 = true := by
  dsimp only [t83053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121726_ok,t121727_ok,t121728_ok,t121729_ok,t121730_ok]
  decide +kernel
def t83052 : CertTree := (.conflictDup 4 7 7 9)
theorem t83052_ok : checkTreeNode 11 72 10 [1,0,0,0,5,6,2,9,4,3] [] [] t83052 = true := by
  decide +kernel
def t83051 : CertTree := (.branch false t121722 [(1,t121723),(2,t121724),(7,t121725)])
theorem t83051_ok : checkTreeNode 11 72 10 [1,0,0,9,5,6,2,0,4,3] [] [] t83051 = true := by
  dsimp only [t83051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121722_ok,t121723_ok,t121724_ok,t121725_ok]
  decide +kernel
def t83050 : CertTree := (.branch false t121718 [(1,t121719),(3,t121720),(7,t121721)])
theorem t83050_ok : checkTreeNode 11 72 10 [1,0,9,0,5,6,2,0,4,3] [] [] t83050 = true := by
  dsimp only [t83050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121718_ok,t121719_ok,t121720_ok,t121721_ok]
  decide +kernel
def t83049 : CertTree := (.advance 0 2 t121717)
theorem t83049_ok : checkTreeNode 11 72 10 [1,9,0,0,5,6,2,0,4,3] [] [] t83049 = true := by
  dsimp only [t83049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121717_ok]
  decide +kernel
def t83048 : CertTree := (.dual 8 [(1,p 0x2a520e21061a5922082),(1,p 0x21081238a1082)] [])
theorem t83048_ok : checkTreeNode 11 72 10 [1,0,0,0,5,6,2,0,4,3] [9] [] t83048 = true := by
  decide +kernel
def t83047 : CertTree := (.conflictDup 4 6 7 9)
theorem t83047_ok : checkTreeNode 11 72 10 [1,0,0,6,5,8,2,9,4,3] [] [] t83047 = true := by
  decide +kernel
def t83046 : CertTree := (.conflictDup 2 4 4 7)
theorem t83046_ok : checkTreeNode 11 72 10 [1,0,9,6,5,8,2,0,4,3] [] [] t83046 = true := by
  decide +kernel
def t83045 : CertTree := (.conflictDup 0 2 5 7)
theorem t83045_ok : checkTreeNode 11 72 10 [1,9,0,6,5,8,2,0,4,3] [] [] t83045 = true := by
  decide +kernel
def t83044 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t83044_ok : checkTreeNode 11 72 10 [1,0,0,6,5,8,2,0,4,3] [9] [] t83044 = true := by
  decide +kernel
def t83043 : CertTree := (.conflictDup 3 5 6 8)
theorem t83043_ok : checkTreeNode 11 72 10 [1,0,8,6,5,0,2,9,4,3] [] [] t83043 = true := by
  decide +kernel
def t83042 : CertTree := (.conflictDup 3 5 5 7)
theorem t83042_ok : checkTreeNode 11 72 10 [1,0,8,6,5,9,2,0,4,3] [] [] t83042 = true := by
  decide +kernel
def t83041 : CertTree := (.advance 0 2 t121716)
theorem t83041_ok : checkTreeNode 11 72 10 [1,9,8,6,5,0,2,0,4,3] [] [] t83041 = true := by
  dsimp only [t83041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121716_ok]
  decide +kernel
def t83040 : CertTree := (.dual 10002 [(714,p 0x2a520e4c731439881cc3162882),(715,p 0x1529071e318a18c4122082)] [])
theorem t83040_ok : checkTreeNode 11 72 10 [1,0,8,6,5,0,2,0,4,3] [9] [] t83040 = true := by
  decide +kernel
def t83039 : CertTree := (.branch false t121712 [(2,t121713),(5,t121714),(7,t121715)])
theorem t83039_ok : checkTreeNode 11 72 10 [1,8,0,6,5,0,2,0,4,3] [] [] t83039 = true := by
  dsimp only [t83039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121712_ok,t121713_ok,t121714_ok,t121715_ok]
  decide +kernel
def t83038 : CertTree := (.conflictDup 4 6 7 9)
theorem t83038_ok : checkTreeNode 11 72 10 [1,0,6,0,5,8,2,9,4,3] [] [] t83038 = true := by
  decide +kernel
def t83037 : CertTree := (.conflictDup 2 4 4 7)
theorem t83037_ok : checkTreeNode 11 72 10 [1,0,6,9,5,8,2,0,4,3] [] [] t83037 = true := by
  decide +kernel
def t83036 : CertTree := (.conflictDup 0 2 5 7)
theorem t83036_ok : checkTreeNode 11 72 10 [1,9,6,0,5,8,2,0,4,3] [] [] t83036 = true := by
  decide +kernel
def t83035 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t83035_ok : checkTreeNode 11 72 10 [1,0,6,0,5,8,2,0,4,3] [9] [] t83035 = true := by
  decide +kernel
def t83034 : CertTree := (.conflictDup 3 5 7 9)
theorem t83034_ok : checkTreeNode 11 72 10 [1,0,6,8,5,0,2,9,4,3] [] [] t83034 = true := by
  decide +kernel
def t83033 : CertTree := (.conflictDup 2 4 4 6)
theorem t83033_ok : checkTreeNode 11 72 10 [1,0,6,8,5,9,2,0,4,3] [] [] t83033 = true := by
  decide +kernel
def t83032 : CertTree := (.advance 0 2 t121711)
theorem t83032_ok : checkTreeNode 11 72 10 [1,9,6,8,5,0,2,0,4,3] [] [] t83032 = true := by
  dsimp only [t83032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121711_ok]
  decide +kernel
def t83031 : CertTree := (.dual 10002 [(714,p 0x2a520e4c731439881cc3162882),(715,p 0x1529071e318a18c4122082)] [])
theorem t83031_ok : checkTreeNode 11 72 10 [1,0,6,8,5,0,2,0,4,3] [9] [] t83031 = true := by
  decide +kernel
def t83030 : CertTree := (.branch false t121707 [(3,t121708),(5,t121709),(7,t121710)])
theorem t83030_ok : checkTreeNode 11 72 10 [1,8,6,0,5,0,2,0,4,3] [] [] t83030 = true := by
  dsimp only [t83030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121707_ok,t121708_ok,t121709_ok,t121710_ok]
  decide +kernel
def t83029 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c629048e1882)] [])
theorem t83029_ok : checkTreeNode 11 72 10 [1,0,0,5,0,6,2,9,4,3] [] [] t83029 = true := by
  decide +kernel
def t83028 : CertTree := (.branch false t121703 [(1,t121704),(2,t121705),(7,t121706)])
theorem t83028_ok : checkTreeNode 11 72 10 [1,0,0,5,9,6,2,0,4,3] [] [] t83028 = true := by
  dsimp only [t83028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121703_ok,t121704_ok,t121705_ok,t121706_ok]
  decide +kernel
def t83027 : CertTree := (.branch false t121699 [(1,t121700),(4,t121701),(7,t121702)])
theorem t83027_ok : checkTreeNode 11 72 10 [1,0,9,5,0,6,2,0,4,3] [] [] t83027 = true := by
  dsimp only [t83027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121699_ok,t121700_ok,t121701_ok,t121702_ok]
  decide +kernel
def t83026 : CertTree := (.advance 0 2 t121698)
theorem t83026_ok : checkTreeNode 11 72 10 [1,9,0,5,0,6,2,0,4,3] [] [] t83026 = true := by
  dsimp only [t83026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121698_ok]
  decide +kernel
def t83025 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t83025_ok : checkTreeNode 11 72 10 [1,0,0,5,0,6,2,0,4,3] [9] [] t83025 = true := by
  decide +kernel
def t83024 : CertTree := (.conflictDup 4 7 7 10)
theorem t83024_ok : checkTreeNode 11 72 10 [1,0,0,5,6,8,2,9,4,3] [] [] t83024 = true := by
  decide +kernel
def t83023 : CertTree := (.conflictDup 2 4 4 6)
theorem t83023_ok : checkTreeNode 11 72 10 [1,0,9,5,6,8,2,0,4,3] [] [] t83023 = true := by
  decide +kernel
def t83022 : CertTree := (.conflictDup 0 2 5 7)
theorem t83022_ok : checkTreeNode 11 72 10 [1,9,0,5,6,8,2,0,4,3] [] [] t83022 = true := by
  decide +kernel
def t83021 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t83021_ok : checkTreeNode 11 72 10 [1,0,0,5,6,8,2,0,4,3] [9] [] t83021 = true := by
  decide +kernel
def t83020 : CertTree := (.conflictDup 2 4 7 9)
theorem t83020_ok : checkTreeNode 11 72 10 [1,0,8,5,6,0,2,9,4,3] [] [] t83020 = true := by
  decide +kernel
def t83019 : CertTree := (.conflictDup 3 5 5 7)
theorem t83019_ok : checkTreeNode 11 72 10 [1,0,8,5,6,9,2,0,4,3] [] [] t83019 = true := by
  decide +kernel
def t83018 : CertTree := (.advance 0 2 t121697)
theorem t83018_ok : checkTreeNode 11 72 10 [1,9,8,5,6,0,2,0,4,3] [] [] t83018 = true := by
  dsimp only [t83018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121697_ok]
  decide +kernel
def t83017 : CertTree := (.dual 10002 [(714,p 0x2a520e4c731439881cc3162882),(715,p 0x1529071e318a18c4122082)] [])
theorem t83017_ok : checkTreeNode 11 72 10 [1,0,8,5,6,0,2,0,4,3] [9] [] t83017 = true := by
  decide +kernel
def t83016 : CertTree := (.branch false t121693 [(2,t121694),(5,t121695),(7,t121696)])
theorem t83016_ok : checkTreeNode 11 72 10 [1,8,0,5,6,0,2,0,4,3] [] [] t83016 = true := by
  dsimp only [t83016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121693_ok,t121694_ok,t121695_ok,t121696_ok]
  decide +kernel
def t83015 : CertTree := (.conflictDup 2 4 6 8)
theorem t83015_ok : checkTreeNode 11 72 10 [1,0,6,5,0,8,2,9,4,3] [] [] t83015 = true := by
  decide +kernel
def t83014 : CertTree := (.advance 5 7 t121692)
theorem t83014_ok : checkTreeNode 11 72 10 [1,0,6,5,9,8,2,0,4,3] [] [] t83014 = true := by
  dsimp only [t83014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121692_ok]
  decide +kernel
def t83013 : CertTree := (.conflictDup 0 2 5 7)
theorem t83013_ok : checkTreeNode 11 72 10 [1,9,6,5,0,8,2,0,4,3] [] [] t83013 = true := by
  decide +kernel
def t83012 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t83012_ok : checkTreeNode 11 72 10 [1,0,6,5,0,8,2,0,4,3] [9] [] t83012 = true := by
  decide +kernel
def t83011 : CertTree := (.conflictDup 3 5 7 9)
theorem t83011_ok : checkTreeNode 11 72 10 [1,0,6,5,8,0,2,9,4,3] [] [] t83011 = true := by
  decide +kernel
def t83010 : CertTree := (.conflictDup 2 4 5 7)
theorem t83010_ok : checkTreeNode 11 72 10 [1,0,6,5,8,9,2,0,4,3] [] [] t83010 = true := by
  decide +kernel
def t83009 : CertTree := (.advance 0 2 t121691)
theorem t83009_ok : checkTreeNode 11 72 10 [1,9,6,5,8,0,2,0,4,3] [] [] t83009 = true := by
  dsimp only [t83009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121691_ok]
  decide +kernel
def t83008 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t83008_ok : checkTreeNode 11 72 10 [1,0,6,5,8,0,2,0,4,3] [9] [] t83008 = true := by
  decide +kernel
def t83007 : CertTree := (.branch false t121687 [(4,t121688),(5,t121689),(7,t121690)])
theorem t83007_ok : checkTreeNode 11 72 10 [1,8,6,5,0,0,2,0,4,3] [] [] t83007 = true := by
  dsimp only [t83007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121687_ok,t121688_ok,t121689_ok,t121690_ok]
  decide +kernel
def t49039 : CertTree := (.advance 0 3 t83054)
theorem t49039_ok : checkTreeNode 11 72 9 [1,3,5,0,7,0,0,2,0,6] [] [] t49039 = true := by
  dsimp only [t49039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83054_ok]
  decide +kernel
def t49038 : CertTree := (.advance 0 3 t83053)
theorem t49038_ok : checkTreeNode 11 72 9 [1,3,5,0,6,0,0,2,0,7] [] [] t49038 = true := by
  dsimp only [t49038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83053_ok]
  decide +kernel
def t49037 : CertTree := (.branch false t83048 [(1,t83049),(2,t83050),(3,t83051),(7,t83052)])
theorem t49037_ok : checkTreeNode 11 72 9 [1,0,0,0,5,6,2,0,4,3] [] [] t49037 = true := by
  dsimp only [t49037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83048_ok,t83049_ok,t83050_ok,t83051_ok,t83052_ok]
  decide +kernel
def t49036 : CertTree := (.dual 10001 [(1667,p 0x3c731448a1082),(3333,p 0x631848a1082)] [])
theorem t49036_ok : checkTreeNode 11 72 9 [1,0,0,6,5,0,2,8,4,3] [] [] t49036 = true := by
  decide +kernel
def t49035 : CertTree := (.branch false t83044 [(1,t83045),(2,t83046),(7,t83047)])
theorem t49035_ok : checkTreeNode 11 72 9 [1,0,0,6,5,8,2,0,4,3] [] [] t49035 = true := by
  dsimp only [t49035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83044_ok,t83045_ok,t83046_ok,t83047_ok]
  decide +kernel
def t49034 : CertTree := (.branch false t83040 [(1,t83041),(5,t83042),(7,t83043)])
theorem t49034_ok : checkTreeNode 11 72 9 [1,0,8,6,5,0,2,0,4,3] [] [] t49034 = true := by
  dsimp only [t49034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83040_ok,t83041_ok,t83042_ok,t83043_ok]
  decide +kernel
def t49033 : CertTree := (.advance 0 2 t83039)
theorem t49033_ok : checkTreeNode 11 72 9 [1,8,0,6,5,0,2,0,4,3] [] [] t49033 = true := by
  dsimp only [t49033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83039_ok]
  decide +kernel
def t49032 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t49032_ok : checkTreeNode 11 72 9 [1,0,0,6,5,0,2,0,4,3] [8] [] t49032 = true := by
  decide +kernel
def t49031 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t49031_ok : checkTreeNode 11 72 9 [1,0,6,0,5,0,2,8,4,3] [] [] t49031 = true := by
  decide +kernel
def t49030 : CertTree := (.branch false t83035 [(1,t83036),(3,t83037),(7,t83038)])
theorem t49030_ok : checkTreeNode 11 72 9 [1,0,6,0,5,8,2,0,4,3] [] [] t49030 = true := by
  dsimp only [t49030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83035_ok,t83036_ok,t83037_ok,t83038_ok]
  decide +kernel
def t49029 : CertTree := (.branch false t83031 [(1,t83032),(5,t83033),(7,t83034)])
theorem t49029_ok : checkTreeNode 11 72 9 [1,0,6,8,5,0,2,0,4,3] [] [] t49029 = true := by
  dsimp only [t49029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83031_ok,t83032_ok,t83033_ok,t83034_ok]
  decide +kernel
def t49028 : CertTree := (.advance 0 2 t83030)
theorem t49028_ok : checkTreeNode 11 72 9 [1,8,6,0,5,0,2,0,4,3] [] [] t49028 = true := by
  dsimp only [t49028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83030_ok]
  decide +kernel
def t49027 : CertTree := (.dual 10001 [(714,p 0x54a41c88e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0x44841c78e628b10830e1882)] [])
theorem t49027_ok : checkTreeNode 11 72 9 [1,0,6,0,5,0,2,0,4,3] [8] [] t49027 = true := by
  decide +kernel
def t49026 : CertTree := (.branch false t83025 [(1,t83026),(2,t83027),(4,t83028),(7,t83029)])
theorem t49026_ok : checkTreeNode 11 72 9 [1,0,0,5,0,6,2,0,4,3] [] [] t49026 = true := by
  dsimp only [t49026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83025_ok,t83026_ok,t83027_ok,t83028_ok,t83029_ok]
  decide +kernel
def t49025 : CertTree := (.dual 10000 [(3333,p 0x3c631448a1082),(1667,p 0x48a1082)] [])
theorem t49025_ok : checkTreeNode 11 72 9 [1,0,0,5,6,0,2,8,4,3] [] [] t49025 = true := by
  decide +kernel
def t49024 : CertTree := (.branch false t83021 [(1,t83022),(2,t83023),(7,t83024)])
theorem t49024_ok : checkTreeNode 11 72 9 [1,0,0,5,6,8,2,0,4,3] [] [] t49024 = true := by
  dsimp only [t49024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83021_ok,t83022_ok,t83023_ok,t83024_ok]
  decide +kernel
def t49023 : CertTree := (.branch false t83017 [(1,t83018),(5,t83019),(7,t83020)])
theorem t49023_ok : checkTreeNode 11 72 9 [1,0,8,5,6,0,2,0,4,3] [] [] t49023 = true := by
  dsimp only [t49023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83017_ok,t83018_ok,t83019_ok,t83020_ok]
  decide +kernel
def t49022 : CertTree := (.advance 0 2 t83016)
theorem t49022_ok : checkTreeNode 11 72 9 [1,8,0,5,6,0,2,0,4,3] [] [] t49022 = true := by
  dsimp only [t49022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83016_ok]
  decide +kernel
def t49021 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t49021_ok : checkTreeNode 11 72 9 [1,0,0,5,6,0,2,0,4,3] [8] [] t49021 = true := by
  decide +kernel
def t49020 : CertTree := (.dual 2 [(1,p 0x3cb14a40a1082)] [])
theorem t49020_ok : checkTreeNode 11 72 9 [1,0,6,5,0,0,2,8,4,3] [] [] t49020 = true := by
  decide +kernel
def t49019 : CertTree := (.branch false t83012 [(1,t83013),(4,t83014),(7,t83015)])
theorem t49019_ok : checkTreeNode 11 72 9 [1,0,6,5,0,8,2,0,4,3] [] [] t49019 = true := by
  dsimp only [t49019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83012_ok,t83013_ok,t83014_ok,t83015_ok]
  decide +kernel
def t49018 : CertTree := (.branch false t83008 [(1,t83009),(5,t83010),(7,t83011)])
theorem t49018_ok : checkTreeNode 11 72 9 [1,0,6,5,8,0,2,0,4,3] [] [] t49018 = true := by
  dsimp only [t49018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83008_ok,t83009_ok,t83010_ok,t83011_ok]
  decide +kernel
def t49017 : CertTree := (.advance 0 2 t83007)
theorem t49017_ok : checkTreeNode 11 72 9 [1,8,6,5,0,0,2,0,4,3] [] [] t49017 = true := by
  dsimp only [t49017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83007_ok]
  decide +kernel
def t49016 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t49016_ok : checkTreeNode 11 72 9 [1,0,6,5,0,0,2,0,4,3] [8] [] t49016 = true := by
  decide +kernel
def t24854 : CertTree := (.conflictDup 0 3 7 9)
theorem t24854_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,0,2,7,6] [] [] t24854 = true := by
  decide +kernel
def t24853 : CertTree := (.conflictDup 0 3 6 8)
theorem t24853_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,7,2,0,6] [] [] t24853 = true := by
  decide +kernel
def t24852 : CertTree := (.dual 10001 [(1667,p 0xa94941120e61a58841842082102),(1666,p 0x264a5020e7162108),(3334,p 0x294a)] [])
theorem t24852_ok : checkTreeNode 11 72 8 [1,3,5,0,0,7,0,2,0,6] [] [] t24852 = true := by
  decide +kernel
def t24851 : CertTree := (.advance 1 3 t49039)
theorem t24851_ok : checkTreeNode 11 72 8 [1,3,5,0,7,0,0,2,0,6] [] [] t24851 = true := by
  dsimp only [t24851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49039_ok]
  decide +kernel
def t24850 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t24850_ok : checkTreeNode 11 72 8 [1,3,5,7,0,0,0,2,0,6] [] [] t24850 = true := by
  decide +kernel
def t24849 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t24849_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,0,2,0,6] [7] [] t24849 = true := by
  decide +kernel
def t24848 : CertTree := (.advance 1 3 t49038)
theorem t24848_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,0,2,0,7] [] [] t24848 = true := by
  dsimp only [t24848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49038_ok]
  decide +kernel
def t24847 : CertTree := (.conflictDup 0 3 7 9)
theorem t24847_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,0,2,7,0] [] [] t24847 = true := by
  decide +kernel
def t24846 : CertTree := (.conflictDup 0 3 6 8)
theorem t24846_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,7,2,0,0] [] [] t24846 = true := by
  decide +kernel
def t24845 : CertTree := (.dual 10001 [(862,p 0x1554a4a0992730839468c41852082902),(1035,p 0xaa64a504473982108),(344,p 0x154c94a02108),(1035,p 0xaa64a50),(5000,p 0x5294)] [])
theorem t24845_ok : checkTreeNode 11 72 8 [1,3,5,0,6,7,0,2,0,0] [] [] t24845 = true := by
  decide +kernel
def t24844 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t24844_ok : checkTreeNode 11 72 8 [1,3,5,7,6,0,0,2,0,0] [] [] t24844 = true := by
  decide +kernel
def t24843 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t24843_ok : checkTreeNode 11 72 8 [1,3,5,0,6,0,0,2,0,0] [7] [] t24843 = true := by
  decide +kernel
def t24842 : CertTree := (.advance 5 7 t49037)
theorem t24842_ok : checkTreeNode 11 72 8 [1,0,0,0,5,6,2,0,4,3] [] [] t24842 = true := by
  dsimp only [t24842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49037_ok]
  decide +kernel
def t24841 : CertTree := (.branch false t49032 [(1,t49033),(2,t49034),(5,t49035),(7,t49036)])
theorem t24841_ok : checkTreeNode 11 72 8 [1,0,0,6,5,0,2,0,4,3] [] [] t24841 = true := by
  dsimp only [t24841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49032_ok,t49033_ok,t49034_ok,t49035_ok,t49036_ok]
  decide +kernel
def t24840 : CertTree := (.branch false t49027 [(1,t49028),(3,t49029),(5,t49030),(7,t49031)])
theorem t24840_ok : checkTreeNode 11 72 8 [1,0,6,0,5,0,2,0,4,3] [] [] t24840 = true := by
  dsimp only [t24840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49027_ok,t49028_ok,t49029_ok,t49030_ok,t49031_ok]
  decide +kernel
def t24839 : CertTree := (.advance 5 7 t49026)
theorem t24839_ok : checkTreeNode 11 72 8 [1,0,0,5,0,6,2,0,4,3] [] [] t24839 = true := by
  dsimp only [t24839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49026_ok]
  decide +kernel
def t24838 : CertTree := (.branch false t49021 [(1,t49022),(2,t49023),(5,t49024),(7,t49025)])
theorem t24838_ok : checkTreeNode 11 72 8 [1,0,0,5,6,0,2,0,4,3] [] [] t24838 = true := by
  dsimp only [t24838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49021_ok,t49022_ok,t49023_ok,t49024_ok,t49025_ok]
  decide +kernel
def t24837 : CertTree := (.branch false t49016 [(1,t49017),(4,t49018),(5,t49019),(7,t49020)])
theorem t24837_ok : checkTreeNode 11 72 8 [1,0,6,5,0,0,2,0,4,3] [] [] t24837 = true := by
  dsimp only [t24837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49016_ok,t49017_ok,t49018_ok,t49019_ok,t49020_ok]
  decide +kernel
def t10017 : CertTree := (.branch false t24849 [(3,t24850),(4,t24851),(5,t24852),(6,t24853),(8,t24854)])
theorem t10017_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,0,2,0,6] [] [] t10017 = true := by
  dsimp only [t10017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24849_ok,t24850_ok,t24851_ok,t24852_ok,t24853_ok,t24854_ok]
  decide +kernel
def t10016 : CertTree := (.conflictDup 1 3 7 9)
theorem t10016_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,0,2,6,0] [] [] t10016 = true := by
  decide +kernel
def t10015 : CertTree := (.conflictDup 1 3 6 8)
theorem t10015_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,6,2,0,0] [] [] t10015 = true := by
  decide +kernel
def t10014 : CertTree := (.dual 10001 [(1667,p 0x2aa94941120e61a58841842082102),(1666,p 0xaa64a5020e71a2108),(1667,p 0xa528294a)] [])
theorem t10014_ok : checkTreeNode 11 72 7 [1,3,5,0,0,6,0,2,0,0] [] [] t10014 = true := by
  decide +kernel
def t10013 : CertTree := (.branch false t24843 [(3,t24844),(5,t24845),(6,t24846),(8,t24847),(9,t24848)])
theorem t10013_ok : checkTreeNode 11 72 7 [1,3,5,0,6,0,0,2,0,0] [] [] t10013 = true := by
  dsimp only [t10013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24843_ok,t24844_ok,t24845_ok,t24846_ok,t24847_ok,t24848_ok]
  decide +kernel
def t10012 : CertTree := (.dual 10001 [(833,p 0xaaa52505533462903146),(834,p 0xaaa52504d13462902946)] [])
theorem t10012_ok : checkTreeNode 11 72 7 [1,3,5,6,0,0,0,2,0,0] [] [] t10012 = true := by
  decide +kernel
def t10011 : CertTree := (.dual 30 [(1,p 0x55529282aaa278c41852082902),(2,p 0x55529282a89e68a41842082102),(2,p 0x55529281e79a2908),(1,p 0x1529291e6962108),(9,p 0x5294)] [])
theorem t10011_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,0,2,0,0] [6] [] t10011 = true := by
  decide +kernel
def t10010 : CertTree := (.dual 10000 [(833,p 0x111cc51658e1882),(834,p 0xf18c51648e1882),(833,p 0x1cc61648a1082),(833,p 0x1cc61638a1082)] [])
theorem t10010_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,2,6,4,3] [] [] t10010 = true := by
  decide +kernel
def t10009 : CertTree := (.advance 8 10 t24842)
theorem t10009_ok : checkTreeNode 11 72 7 [1,0,0,0,5,6,2,0,4,3] [] [] t10009 = true := by
  dsimp only [t10009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24842_ok]
  decide +kernel
def t10008 : CertTree := (.advance 8 10 t24841)
theorem t10008_ok : checkTreeNode 11 72 7 [1,0,0,6,5,0,2,0,4,3] [] [] t10008 = true := by
  dsimp only [t10008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24841_ok]
  decide +kernel
def t10007 : CertTree := (.advance 8 10 t24840)
theorem t10007_ok : checkTreeNode 11 72 7 [1,0,6,0,5,0,2,0,4,3] [] [] t10007 = true := by
  dsimp only [t10007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24840_ok]
  decide +kernel
def t10006 : CertTree := (.conflictDup 0 2 8 10)
theorem t10006_ok : checkTreeNode 11 72 7 [1,6,0,0,5,0,2,0,4,3] [] [] t10006 = true := by
  decide +kernel
def t10005 : CertTree := (.dual 10000 [(333,p 0xa94839520c51e6962882),(1334,p 0xa92838f1cc51658e1882),(1000,p 0x318c10840a1082)] [])
theorem t10005_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,2,0,4,3] [6] [] t10005 = true := by
  decide +kernel
def t10004 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t10004_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,2,6,4,3] [] [] t10004 = true := by
  decide +kernel
def t10003 : CertTree := (.advance 8 10 t24839)
theorem t10003_ok : checkTreeNode 11 72 7 [1,0,0,5,0,6,2,0,4,3] [] [] t10003 = true := by
  dsimp only [t10003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24839_ok]
  decide +kernel
def t10002 : CertTree := (.advance 8 10 t24838)
theorem t10002_ok : checkTreeNode 11 72 7 [1,0,0,5,6,0,2,0,4,3] [] [] t10002 = true := by
  dsimp only [t10002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24838_ok]
  decide +kernel
def t10001 : CertTree := (.advance 8 10 t24837)
theorem t10001_ok : checkTreeNode 11 72 7 [1,0,6,5,0,0,2,0,4,3] [] [] t10001 = true := by
  dsimp only [t10001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24837_ok]
  decide +kernel
def t10000 : CertTree := (.conflictDup 0 2 8 10)
theorem t10000_ok : checkTreeNode 11 72 7 [1,6,0,5,0,0,2,0,4,3] [] [] t10000 = true := by
  decide +kernel
def t9999 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t9999_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,2,0,4,3] [6] [] t9999 = true := by
  decide +kernel
def t3105 : CertTree := (.branch false t10011 [(3,t10012),(4,t10013),(5,t10014),(6,t10015),(8,t10016),(9,t10017)])
theorem t3105_ok : checkTreeNode 11 72 6 [1,3,5,0,0,0,0,2,0,0] [] [] t3105 = true := by
  dsimp only [t3105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10011_ok,t10012_ok,t10013_ok,t10014_ok,t10015_ok,t10016_ok,t10017_ok]
  decide +kernel
def t3104 : CertTree := (.dual 30 [(1,p 0xaaa525055544f34518828c2),(2,p 0xaaa52505513cd2c418820c2),(2,p 0xaaa52503cf34b1c318818c2),(1,p 0x1529291e6962108),(9,p 0x5294)] [])
theorem t3104_ok : checkTreeNode 11 72 6 [1,3,0,0,0,0,0,2,0,0] [5] [] t3104 = true := by
  decide +kernel
def t3103 : CertTree := (.conflictDup 6 8 8 10)
theorem t3103_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,2,5,4,3] [] [] t3103 = true := by
  decide +kernel
def t3102 : CertTree := (.conflictDup 5 7 8 10)
theorem t3102_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,2,0,4,3] [] [] t3102 = true := by
  decide +kernel
def t3101 : CertTree := (.branch false t10005 [(1,t10006),(2,t10007),(3,t10008),(5,t10009),(7,t10010)])
theorem t3101_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,2,0,4,3] [] [] t3101 = true := by
  dsimp only [t3101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10005_ok,t10006_ok,t10007_ok,t10008_ok,t10009_ok,t10010_ok]
  decide +kernel
def t3100 : CertTree := (.branch false t9999 [(1,t10000),(2,t10001),(4,t10002),(5,t10003),(7,t10004)])
theorem t3100_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,2,0,4,3] [] [] t3100 = true := by
  dsimp only [t3100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9999_ok,t10000_ok,t10001_ok,t10002_ok,t10003_ok,t10004_ok]
  decide +kernel
end Pure11L72
