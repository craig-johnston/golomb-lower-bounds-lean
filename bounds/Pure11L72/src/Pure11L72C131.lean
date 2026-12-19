import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221481 : CertTree := (.conflictDup 1 3 7 9)
theorem t221481_ok : checkTreeNode 11 72 15 [1,10,7,12,9,4,2,14,3,5] [] [] t221481 = true := by
  decide +kernel
def t221480 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221480_ok : checkTreeNode 11 72 15 [1,10,7,12,9,4,2,0,3,5] [14] [] t221480 = true := by
  decide +kernel
def t210272 : CertTree := (.branch false t221480 [(7,t221481)])
theorem t210272_ok : checkTreeNode 11 72 14 [1,10,7,12,9,4,2,0,3,5] [] [] t210272 = true := by
  dsimp only [t210272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221480_ok,t221481_ok]
  decide +kernel
def t188447 : CertTree := (.conflictDup 3 6 7 10)
theorem t188447_ok : checkTreeNode 11 72 13 [1,10,0,7,9,4,2,12,3,5] [] [] t188447 = true := by
  decide +kernel
def t188446 : CertTree := (.conflictDup 1 3 3 7)
theorem t188446_ok : checkTreeNode 11 72 13 [1,10,12,7,9,4,2,0,3,5] [] [] t188446 = true := by
  decide +kernel
def t188445 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188445_ok : checkTreeNode 11 72 13 [1,10,0,7,9,4,2,0,3,5] [12] [] t188445 = true := by
  decide +kernel
def t188444 : CertTree := (.conflictDup 0 3 7 10)
theorem t188444_ok : checkTreeNode 11 72 13 [1,10,9,7,0,4,2,12,3,5] [] [] t188444 = true := by
  decide +kernel
def t188443 : CertTree := (.conflictDup 2 4 4 6)
theorem t188443_ok : checkTreeNode 11 72 13 [1,10,9,7,12,4,2,0,3,5] [] [] t188443 = true := by
  decide +kernel
def t188442 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188442_ok : checkTreeNode 11 72 13 [1,10,9,7,0,4,2,0,3,5] [12] [] t188442 = true := by
  decide +kernel
def t188441 : CertTree := (.conflictDup 4 6 7 9)
theorem t188441_ok : checkTreeNode 11 72 13 [1,9,0,7,11,4,2,12,3,5] [] [] t188441 = true := by
  decide +kernel
def t188440 : CertTree := (.conflictDup 0 3 3 6)
theorem t188440_ok : checkTreeNode 11 72 13 [1,9,12,7,11,4,2,0,3,5] [] [] t188440 = true := by
  decide +kernel
def t188439 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t188439_ok : checkTreeNode 11 72 13 [1,9,0,7,11,4,2,0,3,5] [12] [] t188439 = true := by
  decide +kernel
def t188438 : CertTree := (.conflictDup 1 3 7 10)
theorem t188438_ok : checkTreeNode 11 72 13 [1,9,11,7,0,4,2,12,3,5] [] [] t188438 = true := by
  decide +kernel
def t188437 : CertTree := (.conflictDup 2 4 4 7)
theorem t188437_ok : checkTreeNode 11 72 13 [1,9,11,7,12,4,2,0,3,5] [] [] t188437 = true := by
  decide +kernel
def t188436 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188436_ok : checkTreeNode 11 72 13 [1,9,11,7,0,4,2,0,3,5] [12] [] t188436 = true := by
  decide +kernel
def t188435 : CertTree := (.conflictDup 4 7 7 9)
theorem t188435_ok : checkTreeNode 11 72 13 [1,10,7,0,9,4,2,12,3,5] [] [] t188435 = true := by
  decide +kernel
def t188434 : CertTree := (.advance 4 6 t210272)
theorem t188434_ok : checkTreeNode 11 72 13 [1,10,7,12,9,4,2,0,3,5] [] [] t188434 = true := by
  dsimp only [t188434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210272_ok]
  decide +kernel
def t188433 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t188433_ok : checkTreeNode 11 72 13 [1,10,7,0,9,4,2,0,3,5] [12] [] t188433 = true := by
  decide +kernel
def t188432 : CertTree := (.conflictDup 1 3 6 9)
theorem t188432_ok : checkTreeNode 11 72 13 [1,10,7,9,0,4,2,12,3,5] [] [] t188432 = true := by
  decide +kernel
def t188431 : CertTree := (.conflictDup 0 3 4 7)
theorem t188431_ok : checkTreeNode 11 72 13 [1,10,7,9,12,4,2,0,3,5] [] [] t188431 = true := by
  decide +kernel
def t188430 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188430_ok : checkTreeNode 11 72 13 [1,10,7,9,0,4,2,0,3,5] [12] [] t188430 = true := by
  decide +kernel
def t188429 : CertTree := (.conflictDup 0 3 6 9)
theorem t188429_ok : checkTreeNode 11 72 13 [1,9,7,11,0,4,2,12,3,5] [] [] t188429 = true := by
  decide +kernel
def t188428 : CertTree := (.conflictDup 2 4 4 7)
theorem t188428_ok : checkTreeNode 11 72 13 [1,9,7,11,12,4,2,0,3,5] [] [] t188428 = true := by
  decide +kernel
def t188427 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188427_ok : checkTreeNode 11 72 13 [1,9,7,11,0,4,2,0,3,5] [12] [] t188427 = true := by
  decide +kernel
def t188426 : CertTree := (.conflictDup 3 7 7 10)
theorem t188426_ok : checkTreeNode 11 72 13 [1,8,0,5,11,4,2,12,3,7] [] [] t188426 = true := by
  decide +kernel
def t188425 : CertTree := (.conflictDup 2 4 4 7)
theorem t188425_ok : checkTreeNode 11 72 13 [1,8,12,5,11,4,2,0,3,7] [] [] t188425 = true := by
  decide +kernel
def t188424 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188424_ok : checkTreeNode 11 72 13 [1,8,0,5,11,4,2,0,3,7] [12] [] t188424 = true := by
  decide +kernel
def t188423 : CertTree := (.conflictDup 1 4 6 10)
theorem t188423_ok : checkTreeNode 11 72 13 [1,8,11,5,0,4,2,12,3,7] [] [] t188423 = true := by
  decide +kernel
def t188422 : CertTree := (.conflictDup 2 4 4 6)
theorem t188422_ok : checkTreeNode 11 72 13 [1,8,11,5,12,4,2,0,3,7] [] [] t188422 = true := by
  decide +kernel
def t188421 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t188421_ok : checkTreeNode 11 72 13 [1,8,11,5,0,4,2,0,3,7] [12] [] t188421 = true := by
  decide +kernel
def t188420 : CertTree := (.conflictDup 4 6 7 9)
theorem t188420_ok : checkTreeNode 11 72 13 [1,8,5,0,11,4,2,12,3,7] [] [] t188420 = true := by
  decide +kernel
def t188419 : CertTree := (.conflictDup 2 4 4 7)
theorem t188419_ok : checkTreeNode 11 72 13 [1,8,5,12,11,4,2,0,3,7] [] [] t188419 = true := by
  decide +kernel
def t188418 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t188418_ok : checkTreeNode 11 72 13 [1,8,5,0,11,4,2,0,3,7] [12] [] t188418 = true := by
  decide +kernel
def t188417 : CertTree := (.conflictDup 1 4 6 10)
theorem t188417_ok : checkTreeNode 11 72 13 [1,8,5,11,0,4,2,12,3,7] [] [] t188417 = true := by
  decide +kernel
def t188416 : CertTree := (.conflictDup 2 4 4 6)
theorem t188416_ok : checkTreeNode 11 72 13 [1,8,5,11,12,4,2,0,3,7] [] [] t188416 = true := by
  decide +kernel
def t188415 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t188415_ok : checkTreeNode 11 72 13 [1,8,5,11,0,4,2,0,3,7] [12] [] t188415 = true := by
  decide +kernel
def t157972 : CertTree := (.conflictDup 3 5 6 9)
theorem t157972_ok : checkTreeNode 11 72 12 [1,0,10,7,9,4,2,11,3,5] [] [] t157972 = true := by
  decide +kernel
def t157971 : CertTree := (.conflictDup 0 3 3 7)
theorem t157971_ok : checkTreeNode 11 72 12 [1,11,10,7,9,4,2,0,3,5] [] [] t157971 = true := by
  decide +kernel
def t157970 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t157970_ok : checkTreeNode 11 72 12 [1,0,10,7,9,4,2,0,3,5] [11] [] t157970 = true := by
  decide +kernel
def t157969 : CertTree := (.branch false t188445 [(2,t188446),(7,t188447)])
theorem t157969_ok : checkTreeNode 11 72 12 [1,10,0,7,9,4,2,0,3,5] [] [] t157969 = true := by
  dsimp only [t157969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188445_ok,t188446_ok,t188447_ok]
  decide +kernel
def t157968 : CertTree := (.branch false t188442 [(4,t188443),(7,t188444)])
theorem t157968_ok : checkTreeNode 11 72 12 [1,10,9,7,0,4,2,0,3,5] [] [] t157968 = true := by
  dsimp only [t157968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188442_ok,t188443_ok,t188444_ok]
  decide +kernel
def t157967 : CertTree := (.dual 8 [(2,p 0x1a314824318818c2)] [])
theorem t157967_ok : checkTreeNode 11 72 12 [1,9,0,7,0,4,2,11,3,5] [] [] t157967 = true := by
  decide +kernel
def t157966 : CertTree := (.branch false t188439 [(2,t188440),(7,t188441)])
theorem t157966_ok : checkTreeNode 11 72 12 [1,9,0,7,11,4,2,0,3,5] [] [] t157966 = true := by
  dsimp only [t157966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188439_ok,t188440_ok,t188441_ok]
  decide +kernel
def t157965 : CertTree := (.branch false t188436 [(4,t188437),(7,t188438)])
theorem t157965_ok : checkTreeNode 11 72 12 [1,9,11,7,0,4,2,0,3,5] [] [] t157965 = true := by
  dsimp only [t157965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188436_ok,t188437_ok,t188438_ok]
  decide +kernel
def t157964 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t157964_ok : checkTreeNode 11 72 12 [1,9,0,7,0,4,2,0,3,5] [11] [] t157964 = true := by
  decide +kernel
def t157963 : CertTree := (.conflictDup 3 5 7 10)
theorem t157963_ok : checkTreeNode 11 72 12 [1,0,7,10,9,4,2,11,3,5] [] [] t157963 = true := by
  decide +kernel
def t157962 : CertTree := (.conflictDup 0 3 3 5)
theorem t157962_ok : checkTreeNode 11 72 12 [1,11,7,10,9,4,2,0,3,5] [] [] t157962 = true := by
  decide +kernel
def t157961 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t157961_ok : checkTreeNode 11 72 12 [1,0,7,10,9,4,2,0,3,5] [11] [] t157961 = true := by
  decide +kernel
def t157960 : CertTree := (.branch false t188433 [(3,t188434),(7,t188435)])
theorem t157960_ok : checkTreeNode 11 72 12 [1,10,7,0,9,4,2,0,3,5] [] [] t157960 = true := by
  dsimp only [t157960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188433_ok,t188434_ok,t188435_ok]
  decide +kernel
def t157959 : CertTree := (.branch false t188430 [(4,t188431),(7,t188432)])
theorem t157959_ok : checkTreeNode 11 72 12 [1,10,7,9,0,4,2,0,3,5] [] [] t157959 = true := by
  dsimp only [t157959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188430_ok,t188431_ok,t188432_ok]
  decide +kernel
def t157958 : CertTree := (.conflictDup 1 3 6 9)
theorem t157958_ok : checkTreeNode 11 72 12 [1,9,7,0,0,4,2,11,3,5] [] [] t157958 = true := by
  decide +kernel
def t157957 : CertTree := (.conflictDup 0 3 4 7)
theorem t157957_ok : checkTreeNode 11 72 12 [1,9,7,0,11,4,2,0,3,5] [] [] t157957 = true := by
  decide +kernel
def t157956 : CertTree := (.branch false t188427 [(4,t188428),(7,t188429)])
theorem t157956_ok : checkTreeNode 11 72 12 [1,9,7,11,0,4,2,0,3,5] [] [] t157956 = true := by
  dsimp only [t157956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188427_ok,t188428_ok,t188429_ok]
  decide +kernel
def t157955 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t157955_ok : checkTreeNode 11 72 12 [1,9,7,0,0,4,2,0,3,5] [11] [] t157955 = true := by
  decide +kernel
def t157954 : CertTree := (.dual 8 [(2,p 0x1a314824318818c2)] [])
theorem t157954_ok : checkTreeNode 11 72 12 [1,8,0,5,0,4,2,11,3,7] [] [] t157954 = true := by
  decide +kernel
def t157953 : CertTree := (.branch false t188424 [(2,t188425),(7,t188426)])
theorem t157953_ok : checkTreeNode 11 72 12 [1,8,0,5,11,4,2,0,3,7] [] [] t157953 = true := by
  dsimp only [t157953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188424_ok,t188425_ok,t188426_ok]
  decide +kernel
def t157952 : CertTree := (.branch false t188421 [(4,t188422),(7,t188423)])
theorem t157952_ok : checkTreeNode 11 72 12 [1,8,11,5,0,4,2,0,3,7] [] [] t157952 = true := by
  dsimp only [t157952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188421_ok,t188422_ok,t188423_ok]
  decide +kernel
def t157951 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t157951_ok : checkTreeNode 11 72 12 [1,8,0,5,0,4,2,0,3,7] [11] [] t157951 = true := by
  decide +kernel
def t157950 : CertTree := (.conflictDup 0 3 7 9)
theorem t157950_ok : checkTreeNode 11 72 12 [1,8,5,0,0,4,2,11,3,7] [] [] t157950 = true := by
  decide +kernel
def t157949 : CertTree := (.branch false t188418 [(3,t188419),(7,t188420)])
theorem t157949_ok : checkTreeNode 11 72 12 [1,8,5,0,11,4,2,0,3,7] [] [] t157949 = true := by
  dsimp only [t157949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188418_ok,t188419_ok,t188420_ok]
  decide +kernel
def t157948 : CertTree := (.branch false t188415 [(4,t188416),(7,t188417)])
theorem t157948_ok : checkTreeNode 11 72 12 [1,8,5,11,0,4,2,0,3,7] [] [] t157948 = true := by
  dsimp only [t157948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188415_ok,t188416_ok,t188417_ok]
  decide +kernel
def t157947 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t157947_ok : checkTreeNode 11 72 12 [1,8,5,0,0,4,2,0,3,7] [11] [] t157947 = true := by
  decide +kernel
def t121032 : CertTree := (.conflictDup 4 6 7 9)
theorem t121032_ok : checkTreeNode 11 72 11 [1,0,0,7,9,4,2,10,3,5] [] [] t121032 = true := by
  decide +kernel
def t121031 : CertTree := (.branch false t157970 [(1,t157971),(7,t157972)])
theorem t121031_ok : checkTreeNode 11 72 11 [1,0,10,7,9,4,2,0,3,5] [] [] t121031 = true := by
  dsimp only [t121031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157970_ok,t157971_ok,t157972_ok]
  decide +kernel
def t121030 : CertTree := (.advance 0 2 t157969)
theorem t121030_ok : checkTreeNode 11 72 11 [1,10,0,7,9,4,2,0,3,5] [] [] t121030 = true := by
  dsimp only [t121030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157969_ok]
  decide +kernel
def t121029 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t121029_ok : checkTreeNode 11 72 11 [1,0,0,7,9,4,2,0,3,5] [10] [] t121029 = true := by
  decide +kernel
def t121028 : CertTree := (.conflictDup 2 4 5 8)
theorem t121028_ok : checkTreeNode 11 72 11 [1,0,9,7,0,4,2,10,3,5] [] [] t121028 = true := by
  decide +kernel
def t121027 : CertTree := (.conflictDup 2 4 4 7)
theorem t121027_ok : checkTreeNode 11 72 11 [1,0,9,7,10,4,2,0,3,5] [] [] t121027 = true := by
  decide +kernel
def t121026 : CertTree := (.advance 0 2 t157968)
theorem t121026_ok : checkTreeNode 11 72 11 [1,10,9,7,0,4,2,0,3,5] [] [] t121026 = true := by
  dsimp only [t121026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157968_ok]
  decide +kernel
def t121025 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t121025_ok : checkTreeNode 11 72 11 [1,0,9,7,0,4,2,0,3,5] [10] [] t121025 = true := by
  decide +kernel
def t121024 : CertTree := (.branch false t157964 [(2,t157965),(4,t157966),(7,t157967)])
theorem t121024_ok : checkTreeNode 11 72 11 [1,9,0,7,0,4,2,0,3,5] [] [] t121024 = true := by
  dsimp only [t121024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157964_ok,t157965_ok,t157966_ok,t157967_ok]
  decide +kernel
def t121023 : CertTree := (.conflictDup 4 6 7 9)
theorem t121023_ok : checkTreeNode 11 72 11 [1,0,7,0,9,4,2,10,3,5] [] [] t121023 = true := by
  decide +kernel
def t121022 : CertTree := (.branch false t157961 [(1,t157962),(7,t157963)])
theorem t121022_ok : checkTreeNode 11 72 11 [1,0,7,10,9,4,2,0,3,5] [] [] t121022 = true := by
  dsimp only [t121022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157961_ok,t157962_ok,t157963_ok]
  decide +kernel
def t121021 : CertTree := (.advance 0 2 t157960)
theorem t121021_ok : checkTreeNode 11 72 11 [1,10,7,0,9,4,2,0,3,5] [] [] t121021 = true := by
  dsimp only [t121021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157960_ok]
  decide +kernel
def t121020 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t121020_ok : checkTreeNode 11 72 11 [1,0,7,0,9,4,2,0,3,5] [10] [] t121020 = true := by
  decide +kernel
def t121019 : CertTree := (.conflictDup 2 4 5 8)
theorem t121019_ok : checkTreeNode 11 72 11 [1,0,7,9,0,4,2,10,3,5] [] [] t121019 = true := by
  decide +kernel
def t121018 : CertTree := (.conflictDup 2 4 4 7)
theorem t121018_ok : checkTreeNode 11 72 11 [1,0,7,9,10,4,2,0,3,5] [] [] t121018 = true := by
  decide +kernel
def t121017 : CertTree := (.advance 0 2 t157959)
theorem t121017_ok : checkTreeNode 11 72 11 [1,10,7,9,0,4,2,0,3,5] [] [] t121017 = true := by
  dsimp only [t121017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157959_ok]
  decide +kernel
def t121016 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t121016_ok : checkTreeNode 11 72 11 [1,0,7,9,0,4,2,0,3,5] [10] [] t121016 = true := by
  decide +kernel
def t121015 : CertTree := (.branch false t157955 [(3,t157956),(4,t157957),(7,t157958)])
theorem t121015_ok : checkTreeNode 11 72 11 [1,9,7,0,0,4,2,0,3,5] [] [] t121015 = true := by
  dsimp only [t121015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157955_ok,t157956_ok,t157957_ok,t157958_ok]
  decide +kernel
def t121014 : CertTree := (.branch false t157951 [(2,t157952),(4,t157953),(7,t157954)])
theorem t121014_ok : checkTreeNode 11 72 11 [1,8,0,5,0,4,2,0,3,7] [] [] t121014 = true := by
  dsimp only [t121014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157951_ok,t157952_ok,t157953_ok,t157954_ok]
  decide +kernel
def t121013 : CertTree := (.branch false t157947 [(3,t157948),(4,t157949),(7,t157950)])
theorem t121013_ok : checkTreeNode 11 72 11 [1,8,5,0,0,4,2,0,3,7] [] [] t121013 = true := by
  dsimp only [t121013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157947_ok,t157948_ok,t157949_ok,t157950_ok]
  decide +kernel
def t82475 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t82475_ok : checkTreeNode 11 72 10 [1,0,0,7,0,4,2,9,3,5] [] [] t82475 = true := by
  decide +kernel
def t82474 : CertTree := (.branch false t121029 [(1,t121030),(2,t121031),(7,t121032)])
theorem t82474_ok : checkTreeNode 11 72 10 [1,0,0,7,9,4,2,0,3,5] [] [] t82474 = true := by
  dsimp only [t82474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121029_ok,t121030_ok,t121031_ok,t121032_ok]
  decide +kernel
def t82473 : CertTree := (.branch false t121025 [(1,t121026),(4,t121027),(7,t121028)])
theorem t82473_ok : checkTreeNode 11 72 10 [1,0,9,7,0,4,2,0,3,5] [] [] t82473 = true := by
  dsimp only [t82473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121025_ok,t121026_ok,t121027_ok,t121028_ok]
  decide +kernel
def t82472 : CertTree := (.advance 0 2 t121024)
theorem t82472_ok : checkTreeNode 11 72 10 [1,9,0,7,0,4,2,0,3,5] [] [] t82472 = true := by
  dsimp only [t82472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121024_ok]
  decide +kernel
def t82471 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t82471_ok : checkTreeNode 11 72 10 [1,0,0,7,0,4,2,0,3,5] [9] [] t82471 = true := by
  decide +kernel
def t82470 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t82470_ok : checkTreeNode 11 72 10 [1,0,7,0,0,4,2,9,3,5] [] [] t82470 = true := by
  decide +kernel
def t82469 : CertTree := (.branch false t121020 [(1,t121021),(3,t121022),(7,t121023)])
theorem t82469_ok : checkTreeNode 11 72 10 [1,0,7,0,9,4,2,0,3,5] [] [] t82469 = true := by
  dsimp only [t82469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121020_ok,t121021_ok,t121022_ok,t121023_ok]
  decide +kernel
def t82468 : CertTree := (.branch false t121016 [(1,t121017),(4,t121018),(7,t121019)])
theorem t82468_ok : checkTreeNode 11 72 10 [1,0,7,9,0,4,2,0,3,5] [] [] t82468 = true := by
  dsimp only [t82468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121016_ok,t121017_ok,t121018_ok,t121019_ok]
  decide +kernel
def t82467 : CertTree := (.advance 0 2 t121015)
theorem t82467_ok : checkTreeNode 11 72 10 [1,9,7,0,0,4,2,0,3,5] [] [] t82467 = true := by
  dsimp only [t82467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121015_ok]
  decide +kernel
def t82466 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t82466_ok : checkTreeNode 11 72 10 [1,0,7,0,0,4,2,0,3,5] [9] [] t82466 = true := by
  decide +kernel
def t82465 : CertTree := (.advance 8 10 t121014)
theorem t82465_ok : checkTreeNode 11 72 10 [1,8,0,5,0,4,2,0,3,7] [] [] t82465 = true := by
  dsimp only [t82465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121014_ok]
  decide +kernel
def t82464 : CertTree := (.conflictDup 4 6 7 9)
theorem t82464_ok : checkTreeNode 11 72 10 [1,0,5,0,8,4,2,9,3,7] [] [] t82464 = true := by
  decide +kernel
def t82463 : CertTree := (.conflictDup 2 4 4 7)
theorem t82463_ok : checkTreeNode 11 72 10 [1,0,5,9,8,4,2,0,3,7] [] [] t82463 = true := by
  decide +kernel
def t82462 : CertTree := (.conflictDup 0 2 8 10)
theorem t82462_ok : checkTreeNode 11 72 10 [1,9,5,0,8,4,2,0,3,7] [] [] t82462 = true := by
  decide +kernel
def t82461 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t82461_ok : checkTreeNode 11 72 10 [1,0,5,0,8,4,2,0,3,7] [9] [] t82461 = true := by
  decide +kernel
def t82460 : CertTree := (.advance 8 10 t121013)
theorem t82460_ok : checkTreeNode 11 72 10 [1,8,5,0,0,4,2,0,3,7] [] [] t82460 = true := by
  dsimp only [t82460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121013_ok]
  decide +kernel
def t82459 : CertTree := (.conflictDup 1 3 8 10)
theorem t82459_ok : checkTreeNode 11 72 10 [1,7,5,0,0,4,2,0,3,9] [] [] t82459 = true := by
  decide +kernel
def t82458 : CertTree := (.conflictDup 1 3 7 9)
theorem t82458_ok : checkTreeNode 11 72 10 [1,7,5,0,0,4,2,9,3,0] [] [] t82458 = true := by
  decide +kernel
def t82457 : CertTree := (.conflictDup 0 3 4 6)
theorem t82457_ok : checkTreeNode 11 72 10 [1,7,5,0,9,4,2,0,3,0] [] [] t82457 = true := by
  decide +kernel
def t82456 : CertTree := (.dual 4999 [(156,p 0xa94a49529071483131ca40e51872883942),(469,p 0x1529492a4a0e25061e3148)] [])
theorem t82456_ok : checkTreeNode 11 72 10 [1,7,5,9,0,4,2,0,3,0] [] [] t82456 = true := by
  decide +kernel
def t82455 : CertTree := (.dual 30 [(1,p 0x1529492a520e29062278c41852082902),(2,p 0x1529492a520e21061e68a41842082102),(2,p 0x2a529229081a2908),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t82455_ok : checkTreeNode 11 72 10 [1,7,5,0,0,4,2,0,3,0] [9] [] t82455 = true := by
  decide +kernel
def t48632 : CertTree := (.branch false t82471 [(1,t82472),(2,t82473),(4,t82474),(7,t82475)])
theorem t48632_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,2,0,3,5] [] [] t48632 = true := by
  dsimp only [t48632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82471_ok,t82472_ok,t82473_ok,t82474_ok,t82475_ok]
  decide +kernel
def t48631 : CertTree := (.branch false t82466 [(1,t82467),(3,t82468),(4,t82469),(7,t82470)])
theorem t48631_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,2,0,3,5] [] [] t48631 = true := by
  dsimp only [t48631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82466_ok,t82467_ok,t82468_ok,t82469_ok,t82470_ok]
  decide +kernel
def t48630 : CertTree := (.conflictDup 6 8 8 10)
theorem t48630_ok : checkTreeNode 11 72 9 [1,0,0,5,0,4,2,8,3,7] [] [] t48630 = true := by
  decide +kernel
def t48629 : CertTree := (.dual 9998 [(833,p 0x2a520e29061282884107922082),(2500,p 0x38a1082)] [])
theorem t48629_ok : checkTreeNode 11 72 9 [1,0,0,5,8,4,2,0,3,7] [] [] t48629 = true := by
  decide +kernel
def t48628 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t48628_ok : checkTreeNode 11 72 9 [1,0,8,5,0,4,2,0,3,7] [] [] t48628 = true := by
  decide +kernel
def t48627 : CertTree := (.advance 0 2 t82465)
theorem t48627_ok : checkTreeNode 11 72 9 [1,8,0,5,0,4,2,0,3,7] [] [] t48627 = true := by
  dsimp only [t48627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82465_ok]
  decide +kernel
def t48626 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t48626_ok : checkTreeNode 11 72 9 [1,0,0,5,0,4,2,0,3,7] [8] [] t48626 = true := by
  decide +kernel
def t48625 : CertTree := (.conflictDup 6 8 8 10)
theorem t48625_ok : checkTreeNode 11 72 9 [1,0,5,0,0,4,2,8,3,7] [] [] t48625 = true := by
  decide +kernel
def t48624 : CertTree := (.branch false t82461 [(1,t82462),(3,t82463),(7,t82464)])
theorem t48624_ok : checkTreeNode 11 72 9 [1,0,5,0,8,4,2,0,3,7] [] [] t48624 = true := by
  dsimp only [t48624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82461_ok,t82462_ok,t82463_ok,t82464_ok]
  decide +kernel
def t48623 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t48623_ok : checkTreeNode 11 72 9 [1,0,5,8,0,4,2,0,3,7] [] [] t48623 = true := by
  decide +kernel
def t48622 : CertTree := (.advance 0 2 t82460)
theorem t48622_ok : checkTreeNode 11 72 9 [1,8,5,0,0,4,2,0,3,7] [] [] t48622 = true := by
  dsimp only [t48622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82460_ok]
  decide +kernel
def t48621 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48621_ok : checkTreeNode 11 72 9 [1,0,5,0,0,4,2,0,3,7] [8] [] t48621 = true := by
  decide +kernel
def t48620 : CertTree := (.branch false t82455 [(3,t82456),(4,t82457),(7,t82458),(9,t82459)])
theorem t48620_ok : checkTreeNode 11 72 9 [1,7,5,0,0,4,2,0,3,0] [] [] t48620 = true := by
  dsimp only [t48620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82455_ok,t82456_ok,t82457_ok,t82458_ok,t82459_ok]
  decide +kernel
def t24587 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t24587_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,2,7,3,5] [] [] t24587 = true := by
  decide +kernel
def t24586 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e7922082),(1667,p 0x1238a1082),(833,p 0x38a1082)] [])
theorem t24586_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,2,0,3,5] [] [] t24586 = true := by
  decide +kernel
def t24585 : CertTree := (.advance 8 10 t48632)
theorem t24585_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,2,0,3,5] [] [] t24585 = true := by
  dsimp only [t24585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48632_ok]
  decide +kernel
def t24584 : CertTree := (.advance 8 10 t48631)
theorem t24584_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,2,0,3,5] [] [] t24584 = true := by
  dsimp only [t24584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48631_ok]
  decide +kernel
def t24583 : CertTree := (.conflictDup 0 2 8 10)
theorem t24583_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,2,0,3,5] [] [] t24583 = true := by
  decide +kernel
def t24582 : CertTree := (.dual 30 [(1,p 0xa94838a41889e6962882),(2,p 0xa94838841879a5922082),(2,p 0xa42069638e1882),(1,p 0xb10840a1082)] [])
theorem t24582_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,2,0,3,5] [7] [] t24582 = true := by
  decide +kernel
def t24581 : CertTree := (.branch false t48626 [(1,t48627),(2,t48628),(4,t48629),(7,t48630)])
theorem t24581_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,2,0,3,7] [] [] t24581 = true := by
  dsimp only [t24581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48626_ok,t48627_ok,t48628_ok,t48629_ok,t48630_ok]
  decide +kernel
def t24580 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t24580_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,2,7,3,0] [] [] t24580 = true := by
  decide +kernel
def t24579 : CertTree := (.dual 9999 [(667,p 0x54a524a9483894185962082),(666,p 0x54a524a9483884185922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t24579_ok : checkTreeNode 11 72 8 [1,0,0,5,7,4,2,0,3,0] [] [] t24579 = true := by
  decide +kernel
def t24578 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e394814a3162082),(666,p 0x1529492a520e21061e394814a3122082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t24578_ok : checkTreeNode 11 72 8 [1,0,7,5,0,4,2,0,3,0] [] [] t24578 = true := by
  decide +kernel
def t24577 : CertTree := (.dual 9999 [(115,p 0x1529492a520e29062641483c718838c2),(1034,p 0x1529492a4a0e25061e394824418820c2),(345,p 0x15294926420e21061e314824418820c2),(5632,p 0x5294)] [])
theorem t24577_ok : checkTreeNode 11 72 8 [1,7,0,5,0,4,2,0,3,0] [] [] t24577 = true := by
  decide +kernel
def t24576 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t24576_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,2,0,3,0] [7] [] t24576 = true := by
  decide +kernel
def t24575 : CertTree := (.branch false t48621 [(1,t48622),(3,t48623),(4,t48624),(7,t48625)])
theorem t24575_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,2,0,3,7] [] [] t24575 = true := by
  dsimp only [t24575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48621_ok,t48622_ok,t48623_ok,t48624_ok,t48625_ok]
  decide +kernel
def t24574 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t24574_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,2,7,3,0] [] [] t24574 = true := by
  decide +kernel
def t24573 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t24573_ok : checkTreeNode 11 72 8 [1,0,5,0,7,4,2,0,3,0] [] [] t24573 = true := by
  decide +kernel
def t24572 : CertTree := (.dual 10001 [(159,p 0x1529492a520e29061e39481ca31e3882),(952,p 0x1529492a520e29061e394818a3122082),(1111,p 0x294a0a1082),(2857,p 0x5294)] [])
theorem t24572_ok : checkTreeNode 11 72 8 [1,0,5,7,0,4,2,0,3,0] [] [] t24572 = true := by
  decide +kernel
def t24571 : CertTree := (.advance 0 2 t48620)
theorem t24571_ok : checkTreeNode 11 72 8 [1,7,5,0,0,4,2,0,3,0] [] [] t24571 = true := by
  dsimp only [t24571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48620_ok]
  decide +kernel
def t24570 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t24570_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,2,0,3,0] [7] [] t24570 = true := by
  decide +kernel
def t9865 : CertTree := (.branch false t24582 [(1,t24583),(2,t24584),(3,t24585),(4,t24586),(7,t24587)])
theorem t9865_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,2,0,3,5] [] [] t9865 = true := by
  dsimp only [t9865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24582_ok,t24583_ok,t24584_ok,t24585_ok,t24586_ok,t24587_ok]
  decide +kernel
def t9864 : CertTree := (.branch false t24576 [(1,t24577),(2,t24578),(4,t24579),(7,t24580),(9,t24581)])
theorem t9864_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,2,0,3,0] [] [] t9864 = true := by
  dsimp only [t9864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24576_ok,t24577_ok,t24578_ok,t24579_ok,t24580_ok,t24581_ok]
  decide +kernel
def t9863 : CertTree := (.branch false t24570 [(1,t24571),(3,t24572),(4,t24573),(7,t24574),(9,t24575)])
theorem t9863_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,2,0,3,0] [] [] t9863 = true := by
  dsimp only [t9863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24570_ok,t24571_ok,t24572_ok,t24573_ok,t24574_ok,t24575_ok]
  decide +kernel
def t3053 : CertTree := (.advance 5 7 t9865)
theorem t3053_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,2,0,3,5] [] [] t3053 = true := by
  dsimp only [t3053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9865_ok]
  decide +kernel
def t3052 : CertTree := (.dual 30 [(1,p 0x2a5292294814a38a51889e6962882),(2,p 0x15294914a40a51c79a5922082),(2,p 0xa94a48a52069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t3052_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,2,5,3,0] [] [] t3052 = true := by
  decide +kernel
def t3051 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3051_ok : checkTreeNode 11 72 6 [1,0,0,0,5,4,2,0,3,0] [] [] t3051 = true := by
  decide +kernel
def t3050 : CertTree := (.advance 5 7 t9864)
theorem t3050_ok : checkTreeNode 11 72 6 [1,0,0,5,0,4,2,0,3,0] [] [] t3050 = true := by
  dsimp only [t3050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9864_ok]
  decide +kernel
def t3049 : CertTree := (.advance 5 7 t9863)
theorem t3049_ok : checkTreeNode 11 72 6 [1,0,5,0,0,4,2,0,3,0] [] [] t3049 = true := by
  dsimp only [t3049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9863_ok]
  decide +kernel
def t3048 : CertTree := (.conflictDup 0 2 5 7)
theorem t3048_ok : checkTreeNode 11 72 6 [1,5,0,0,0,4,2,0,3,0] [] [] t3048 = true := by
  decide +kernel
def t3047 : CertTree := (.dual 30 [(1,p 0x54a524a94838a41889e6962882),(2,p 0x54a524a94838841879a5922082),(2,p 0xa94a48a42069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t3047_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,2,0,3,0] [5] [] t3047 = true := by
  decide +kernel
def t668 : CertTree := (.dual 30 [(1,p 0x55529072a89e6962882),(2,p 0x55529072279a5922082),(2,p 0x1529081e69638e1882),(1,p 0x525234b10840a1082)] [])
theorem t668_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,2,0,0,3] [4] [] t668 = true := by
  decide +kernel
def t666 : CertTree := (.dual 10001 [(833,p 0x54a524529029472279a5922082),(834,p 0x54a524529029472279658e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t666_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,2,4,3,0] [] [] t666 = true := by
  decide +kernel
def t665 : CertTree := (.branch false t3047 [(1,t3048),(2,t3049),(3,t3050),(4,t3051),(7,t3052),(9,t3053)])
theorem t665_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,2,0,3,0] [] [] t665 = true := by
  dsimp only [t665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3047_ok,t3048_ok,t3049_ok,t3050_ok,t3051_ok,t3052_ok,t3053_ok]
  decide +kernel
end Pure11L72
