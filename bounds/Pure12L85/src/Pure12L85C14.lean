import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210284 : CertTree := (.conflictDup 3 5 8 11)
theorem t210284_ok : checkTreeNode 12 85 17 [1,7,3,16,6,15,2,12,13,5,4] [] [] t210284 = true := by
  decide +kernel
def t210283 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210283_ok : checkTreeNode 12 85 17 [1,7,3,0,6,15,2,12,13,5,4] [16] [] t210283 = true := by
  decide +kernel
def t208534 : CertTree := (.branch false t210283 [(3,t210284)])
theorem t208534_ok : checkTreeNode 12 85 16 [1,7,3,0,6,15,2,12,13,5,4] [] [] t208534 = true := by
  dsimp only [t208534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210283_ok,t210284_ok]
  decide +kernel
def t208533 : CertTree := (.conflictDup 2 4 8 10)
theorem t208533_ok : checkTreeNode 12 85 16 [1,7,3,15,6,0,2,12,13,5,4] [] [] t208533 = true := by
  decide +kernel
def t208532 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208532_ok : checkTreeNode 12 85 16 [1,7,3,0,6,0,2,12,13,5,4] [15] [] t208532 = true := by
  decide +kernel
def t202547 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t202547_ok : checkTreeNode 12 85 15 [1,7,3,0,6,14,2,13,12,5,4] [] [] t202547 = true := by
  decide +kernel
def t202546 : CertTree := (.conflictDup 2 4 8 10)
theorem t202546_ok : checkTreeNode 12 85 15 [1,7,3,14,6,0,2,13,12,5,4] [] [] t202546 = true := by
  decide +kernel
def t202545 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202545_ok : checkTreeNode 12 85 15 [1,7,3,0,6,0,2,13,12,5,4] [14] [] t202545 = true := by
  decide +kernel
def t202544 : CertTree := (.branch false t208532 [(3,t208533),(5,t208534)])
theorem t202544_ok : checkTreeNode 12 85 15 [1,7,3,0,6,0,2,12,13,5,4] [] [] t202544 = true := by
  dsimp only [t202544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208532_ok,t208533_ok,t208534_ok]
  decide +kernel
def t188992 : CertTree := (.branch false t202545 [(3,t202546),(5,t202547)])
theorem t188992_ok : checkTreeNode 12 85 14 [1,7,3,0,6,0,2,13,12,5,4] [] [] t188992 = true := by
  dsimp only [t188992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202545_ok,t202546_ok,t202547_ok]
  decide +kernel
def t188991 : CertTree := (.conflictDup 4 7 8 11)
theorem t188991_ok : checkTreeNode 12 85 14 [1,7,3,0,6,13,2,0,12,5,4] [] [] t188991 = true := by
  decide +kernel
def t188990 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t188990_ok : checkTreeNode 12 85 14 [1,7,3,13,6,0,2,0,12,5,4] [] [] t188990 = true := by
  decide +kernel
def t188989 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t188989_ok : checkTreeNode 12 85 14 [1,7,3,0,6,0,2,0,12,5,4] [13] [] t188989 = true := by
  decide +kernel
def t188988 : CertTree := (.advance 6 8 t202544)
theorem t188988_ok : checkTreeNode 12 85 14 [1,7,3,0,6,0,2,12,13,5,4] [] [] t188988 = true := by
  dsimp only [t188988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202544_ok]
  decide +kernel
def t188987 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t188987_ok : checkTreeNode 12 85 14 [1,7,3,0,6,13,2,12,0,5,4] [] [] t188987 = true := by
  decide +kernel
def t188986 : CertTree := (.dual 3 [(1,p 0x2d291e318a)] [])
theorem t188986_ok : checkTreeNode 12 85 14 [1,7,3,13,6,0,2,12,0,5,4] [] [] t188986 = true := by
  decide +kernel
def t188985 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t188985_ok : checkTreeNode 12 85 14 [1,7,3,0,6,0,2,12,0,5,4] [13] [] t188985 = true := by
  decide +kernel
def t162359 : CertTree := (.branch false t188989 [(3,t188990),(5,t188991),(7,t188992)])
theorem t162359_ok : checkTreeNode 12 85 13 [1,7,3,0,6,0,2,0,12,5,4] [] [] t162359 = true := by
  dsimp only [t162359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188989_ok,t188990_ok,t188991_ok,t188992_ok]
  decide +kernel
def t162358 : CertTree := (.branch false t188985 [(3,t188986),(5,t188987),(8,t188988)])
theorem t162358_ok : checkTreeNode 12 85 13 [1,7,3,0,6,0,2,12,0,5,4] [] [] t162358 = true := by
  dsimp only [t162358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188985_ok,t188986_ok,t188987_ok,t188988_ok]
  decide +kernel
def t162357 : CertTree := (.dual 9999 [(833,p 0x1744841c58a41842082102),(2500,p 0x5d12107122106)] [])
theorem t162357_ok : checkTreeNode 12 85 13 [1,7,3,0,6,12,2,0,0,5,4] [] [] t162357 = true := by
  decide +kernel
def t162356 : CertTree := (.dual 20 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143188),(1,p 0xbaa420e3c73143188)] [])
theorem t162356_ok : checkTreeNode 12 85 13 [1,7,3,12,6,0,2,0,0,5,4] [] [] t162356 = true := by
  decide +kernel
def t162355 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t162355_ok : checkTreeNode 12 85 13 [1,7,3,0,6,0,2,0,0,5,4] [12] [] t162355 = true := by
  decide +kernel
def t124403 : CertTree := (.branch false t162355 [(3,t162356),(5,t162357),(7,t162358),(8,t162359)])
theorem t124403_ok : checkTreeNode 12 85 12 [1,7,3,0,6,0,2,0,0,5,4] [] [] t124403 = true := by
  dsimp only [t124403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162355_ok,t162356_ok,t162357_ok,t162358_ok,t162359_ok]
  decide +kernel
def t87405 : CertTree := (.advance 0 3 t124403)
theorem t87405_ok : checkTreeNode 12 85 11 [1,7,3,0,6,0,2,0,0,5,4] [] [] t87405 = true := by
  dsimp only [t87405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124403_ok]
  decide +kernel
def t51501 : CertTree := (.advance 1 3 t87405)
theorem t51501_ok : checkTreeNode 12 85 10 [1,7,3,0,6,0,2,0,0,5,4] [] [] t51501 = true := by
  dsimp only [t51501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87405_ok]
  decide +kernel
def t27004 : CertTree := (.advance 9 11 t51501)
theorem t27004_ok : checkTreeNode 12 85 9 [1,7,3,0,6,0,2,0,0,5,4] [] [] t27004 = true := by
  dsimp only [t27004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51501_ok]
  decide +kernel
def t13462 : CertTree := (.conflictDup 6 8 9 11)
theorem t13462_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,2,7,6,5,4] [] [] t13462 = true := by
  decide +kernel
def t13461 : CertTree := (.conflictDup 5 7 9 11)
theorem t13461_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,2,0,6,5,4] [] [] t13461 = true := by
  decide +kernel
def t13460 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13460_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,2,0,6,5,4] [] [] t13460 = true := by
  decide +kernel
def t13459 : CertTree := (.dual 10000 [(667,p 0x5cb41c99e39481ca3162882),(266,p 0x5ca41c89e394814a3122082),(400,p 0x26420e3cb14a4122082),(334,p 0x1cc60a1082)] [])
theorem t13459_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,2,0,6,5,4] [] [] t13459 = true := by
  decide +kernel
def t13458 : CertTree := (.conflictDup 0 3 8 10)
theorem t13458_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,2,0,6,5,4] [] [] t13458 = true := by
  decide +kernel
def t13457 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t13457_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,2,0,6,5,4] [7] [] t13457 = true := by
  decide +kernel
def t13456 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13456_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,2,0,7,5,4] [] [] t13456 = true := by
  decide +kernel
def t13455 : CertTree := (.conflictDup 6 8 9 11)
theorem t13455_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,2,7,0,5,4] [] [] t13455 = true := by
  decide +kernel
def t13454 : CertTree := (.conflictDup 5 7 9 11)
theorem t13454_ok : checkTreeNode 12 85 8 [1,0,3,0,6,7,2,0,0,5,4] [] [] t13454 = true := by
  decide +kernel
def t13453 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t13453_ok : checkTreeNode 12 85 8 [1,0,3,7,6,0,2,0,0,5,4] [] [] t13453 = true := by
  decide +kernel
def t13452 : CertTree := (.advance 0 2 t27004)
theorem t13452_ok : checkTreeNode 12 85 8 [1,7,3,0,6,0,2,0,0,5,4] [] [] t13452 = true := by
  dsimp only [t13452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27004_ok]
  decide +kernel
def t13451 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13451_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,2,0,0,5,4] [7] [] t13451 = true := by
  decide +kernel
def t13450 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t13450_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,2,7,5,6,4] [] [] t13450 = true := by
  decide +kernel
def t13449 : CertTree := (.dual 16 [(1,p 0x5cb41c5a0c44f1c83162882),(1,p 0x4a1034910830e1882),(1,p 0x421034910830e1882)] [])
theorem t13449_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,2,0,5,6,4] [] [] t13449 = true := by
  decide +kernel
def t13448 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13448_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,2,0,5,6,4] [] [] t13448 = true := by
  decide +kernel
def t13447 : CertTree := (.conflictDup 2 4 9 11)
theorem t13447_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,2,0,5,6,4] [] [] t13447 = true := by
  decide +kernel
def t13446 : CertTree := (.conflictDup 1 3 9 11)
theorem t13446_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,2,0,5,6,4] [] [] t13446 = true := by
  decide +kernel
def t13445 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t13445_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,2,0,5,6,4] [7] [] t13445 = true := by
  decide +kernel
def t13444 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13444_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,2,0,7,6,4] [] [] t13444 = true := by
  decide +kernel
def t13443 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t13443_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,2,7,0,6,4] [] [] t13443 = true := by
  decide +kernel
def t13442 : CertTree := (.dual 10000 [(117,p 0xbae5a0e250610828f1c83162882),(430,p 0xbae5a0e250610828f1883162882),(117,p 0xbae5a0e210610828f1883162882),(78,p 0x5d72d0710830b1483122082),(860,p 0x2e890838910830e1882),(195,p 0x26890838910830e1882)] [])
theorem t13442_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,2,0,0,6,4] [] [] t13442 = true := by
  decide +kernel
def t13441 : CertTree := (.conflictDup 2 4 9 11)
theorem t13441_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,2,0,0,6,4] [] [] t13441 = true := by
  decide +kernel
def t13440 : CertTree := (.conflictDup 1 3 9 11)
theorem t13440_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,2,0,0,6,4] [] [] t13440 = true := by
  decide +kernel
def t13439 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13439_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,2,0,0,6,4] [7] [] t13439 = true := by
  decide +kernel
def t13438 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13438_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,2,0,7,4,5] [] [] t13438 = true := by
  decide +kernel
def t13437 : CertTree := (.conflictDup 6 8 9 11)
theorem t13437_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,2,7,0,4,5] [] [] t13437 = true := by
  decide +kernel
def t13436 : CertTree := (.conflictDup 5 7 9 11)
theorem t13436_ok : checkTreeNode 12 85 8 [1,0,3,0,6,7,2,0,0,4,5] [] [] t13436 = true := by
  decide +kernel
def t13435 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t13435_ok : checkTreeNode 12 85 8 [1,0,3,7,6,0,2,0,0,4,5] [] [] t13435 = true := by
  decide +kernel
def t13434 : CertTree := (.dual 2 [(1,p 0xaa2420e1cc6122106)] [])
theorem t13434_ok : checkTreeNode 12 85 8 [1,7,3,0,6,0,2,0,0,4,5] [] [] t13434 = true := by
  decide +kernel
def t13433 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13433_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,2,0,0,4,5] [7] [] t13433 = true := by
  decide +kernel
def t13432 : CertTree := (.dual 10001 [(488,p 0x5cb41c990628f1883162882),(244,p 0x54a41c88e628b14830e1882),(731,p 0x4c841c78e628b14830e1882),(244,p 0x4c841c78e628b10830e1882)] [])
theorem t13432_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,2,0,7,6,5] [] [] t13432 = true := by
  decide +kernel
def t13431 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t13431_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,2,7,0,6,5] [] [] t13431 = true := by
  decide +kernel
def t13430 : CertTree := (.conflictDup 4 6 9 11)
theorem t13430_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,2,0,0,6,5] [] [] t13430 = true := by
  decide +kernel
def t13429 : CertTree := (.conflictDup 3 5 9 11)
theorem t13429_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,2,0,0,6,5] [] [] t13429 = true := by
  decide +kernel
def t13428 : CertTree := (.conflictDup 0 3 9 11)
theorem t13428_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,2,0,0,6,5] [] [] t13428 = true := by
  decide +kernel
def t13427 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13427_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,2,0,0,6,5] [7] [] t13427 = true := by
  decide +kernel
def t6005 : CertTree := (.branch false t13457 [(1,t13458),(3,t13459),(4,t13460),(5,t13461),(7,t13462)])
theorem t6005_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,0,6,5,4] [] [] t6005 = true := by
  dsimp only [t6005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13457_ok,t13458_ok,t13459_ok,t13460_ok,t13461_ok,t13462_ok]
  decide +kernel
def t6004 : CertTree := (.dual 10004 [(610,p 0x172d2816939344f1883162882),(488,p 0x172d2814939144b1483122082),(182,p 0xf2c910830e1882),(183,p 0xf14a50e1882),(61,p 0x1cc60e1882),(122,p 0x18c60e1882)] [])
theorem t6004_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,6,0,5,4] [] [] t6004 = true := by
  decide +kernel
def t6003 : CertTree := (.dual 10000 [(588,p 0x175cb41c520c44f1c83162882),(98,p 0x1744841c420c3cb1483122082),(294,p 0x1744841c420c3c910830e1882),(98,p 0xba2420e3c910830e1882),(491,p 0xba2420e34910830e1882),(294,p 0xaa2420e2c910830e1882)] [])
theorem t6003_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,2,0,0,5,4] [] [] t6003 = true := by
  decide +kernel
def t6002 : CertTree := (.branch false t13451 [(1,t13452),(3,t13453),(5,t13454),(7,t13455),(8,t13456)])
theorem t6002_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,2,0,0,5,4] [] [] t6002 = true := by
  dsimp only [t6002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13451_ok,t13452_ok,t13453_ok,t13454_ok,t13455_ok,t13456_ok]
  decide +kernel
def t6001 : CertTree := (.conflictDup 2 4 9 11)
theorem t6001_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,2,0,0,5,4] [] [] t6001 = true := by
  decide +kernel
def t6000 : CertTree := (.conflictDup 1 3 9 11)
theorem t6000_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,2,0,0,5,4] [] [] t6000 = true := by
  decide +kernel
def t5999 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t5999_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,0,0,5,4] [6] [] t5999 = true := by
  decide +kernel
def t5998 : CertTree := (.branch false t13445 [(1,t13446),(3,t13447),(4,t13448),(5,t13449),(7,t13450)])
theorem t5998_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,0,5,6,4] [] [] t5998 = true := by
  dsimp only [t5998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13445_ok,t13446_ok,t13447_ok,t13448_ok,t13449_ok,t13450_ok]
  decide +kernel
def t5997 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t5997_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,6,5,0,4] [] [] t5997 = true := by
  decide +kernel
def t5996 : CertTree := (.dual 10000 [(145,p 0x2e5a925cb41c5a0c4cf1c831e3882),(362,p 0x2e5a925cb41c5a0c4cf1c83162882),(218,p 0x2e5a924c941c420c3cb1483122082),(362,p 0x2e5a924c941c420c3c910830e1882),(652,p 0x2e5a922c910830e1882)] [])
theorem t5996_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,2,0,5,0,4] [] [] t5996 = true := by
  decide +kernel
def t5995 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5995_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,2,0,5,0,4] [] [] t5995 = true := by
  decide +kernel
def t5994 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t5994_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,2,0,5,0,4] [] [] t5994 = true := by
  decide +kernel
def t5993 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58a41842082102),(1,p 0xb96a49325071e7922106)] [])
theorem t5993_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,2,0,5,0,4] [] [] t5993 = true := by
  decide +kernel
def t5992 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t5992_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,0,5,0,4] [6] [] t5992 = true := by
  decide +kernel
def t5991 : CertTree := (.branch false t13439 [(1,t13440),(3,t13441),(5,t13442),(7,t13443),(8,t13444)])
theorem t5991_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,2,0,0,6,4] [] [] t5991 = true := by
  dsimp only [t5991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13439_ok,t13440_ok,t13441_ok,t13442_ok,t13443_ok,t13444_ok]
  decide +kernel
def t5990 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5990_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,2,0,6,0,4] [] [] t5990 = true := by
  decide +kernel
def t5989 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t5989_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,2,6,0,0,4] [] [] t5989 = true := by
  decide +kernel
def t5988 : CertTree := (.dual 10000 [(511,p 0x2ebae5a0e2d0610828f1c831a3082),(57,p 0x2ebae5a0e2d0610828f1483122082),(227,p 0x175d321071083091083121882),(569,p 0x175d1210710830910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t5988_ok : checkTreeNode 12 85 7 [1,0,3,0,5,6,2,0,0,0,4] [] [] t5988 = true := by
  decide +kernel
def t5987 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t5987_ok : checkTreeNode 12 85 7 [1,0,3,6,5,0,2,0,0,0,4] [] [] t5987 = true := by
  decide +kernel
def t5986 : CertTree := (.dual 10002 [(1667,p 0x2eba64a0e44731458a41842082102),(833,p 0x5d344841c398c),(833,p 0x2e4a52)] [])
theorem t5986_ok : checkTreeNode 12 85 7 [1,6,3,0,5,0,2,0,0,0,4] [] [] t5986 = true := by
  decide +kernel
def t5985 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5985_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,2,0,0,0,4] [6] [] t5985 = true := by
  decide +kernel
def t5984 : CertTree := (.dual 10003 [(455,p 0xb96839344f1c83162882),(454,p 0xb94838f3cb1483122082),(682,p 0x890838f3c910830e1882),(227,p 0x890838f2c910830e1882)] [])
theorem t5984_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,0,6,4,5] [] [] t5984 = true := by
  decide +kernel
def t5983 : CertTree := (.dual 10002 [(556,p 0x172d2816939344f1883162882),(555,p 0x172d2814939144b1483122082),(278,p 0x112c910830e1882),(278,p 0xd14a50e1882)] [])
theorem t5983_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,6,0,4,5] [] [] t5983 = true := by
  decide +kernel
def t5982 : CertTree := (.dual 10006 [(556,p 0x175cb41c5a0c44f1c831a3082),(833,p 0x1744841c420c34910830e1882),(278,p 0x2e421034910830e1882)] [])
theorem t5982_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,2,0,0,4,5] [] [] t5982 = true := by
  decide +kernel
def t5981 : CertTree := (.branch false t13433 [(1,t13434),(3,t13435),(5,t13436),(7,t13437),(8,t13438)])
theorem t5981_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,2,0,0,4,5] [] [] t5981 = true := by
  dsimp only [t5981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13433_ok,t13434_ok,t13435_ok,t13436_ok,t13437_ok,t13438_ok]
  decide +kernel
def t5980 : CertTree := (.conflictDup 2 4 9 11)
theorem t5980_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,2,0,0,4,5] [] [] t5980 = true := by
  decide +kernel
def t5979 : CertTree := (.conflictDup 1 3 9 11)
theorem t5979_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,2,0,0,4,5] [] [] t5979 = true := by
  decide +kernel
def t5978 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t5978_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,2,0,0,4,5] [6] [] t5978 = true := by
  decide +kernel
def t5977 : CertTree := (.branch false t13427 [(1,t13428),(3,t13429),(5,t13430),(7,t13431),(8,t13432)])
theorem t5977_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,2,0,0,6,5] [] [] t5977 = true := by
  dsimp only [t5977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13427_ok,t13428_ok,t13429_ok,t13430_ok,t13431_ok,t13432_ok]
  decide +kernel
def t5976 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5976_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,2,0,6,0,5] [] [] t5976 = true := by
  decide +kernel
def t5975 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t5975_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,2,6,0,0,5] [] [] t5975 = true := by
  decide +kernel
def t5974 : CertTree := (.dual 10000 [(511,p 0x2ebae5a0e2d0610828f1c831a3082),(57,p 0x2ebae5a0e2d0610828f1483122082),(227,p 0x175d321071083091083121882),(569,p 0x175d1210710830910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t5974_ok : checkTreeNode 12 85 7 [1,0,3,0,4,6,2,0,0,0,5] [] [] t5974 = true := by
  decide +kernel
def t5973 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t5973_ok : checkTreeNode 12 85 7 [1,0,3,6,4,0,2,0,0,0,5] [] [] t5973 = true := by
  decide +kernel
def t5972 : CertTree := (.dual 10000 [(588,p 0x2ebae520e44831468a41852082902),(1177,p 0xbae990838f1cc5162906),(588,p 0x174d121071a318a)] [])
theorem t5972_ok : checkTreeNode 12 85 7 [1,6,3,0,4,0,2,0,0,0,5] [] [] t5972 = true := by
  decide +kernel
def t5971 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5971_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,2,0,0,0,5] [6] [] t5971 = true := by
  decide +kernel
def t2217 : CertTree := (.branch false t5999 [(1,t6000),(3,t6001),(4,t6002),(5,t6003),(7,t6004),(8,t6005)])
theorem t2217_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,2,0,0,5,4] [] [] t2217 = true := by
  dsimp only [t2217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5999_ok,t6000_ok,t6001_ok,t6002_ok,t6003_ok,t6004_ok,t6005_ok]
  decide +kernel
def t2216 : CertTree := (.branch false t5992 [(1,t5993),(3,t5994),(4,t5995),(5,t5996),(7,t5997),(9,t5998)])
theorem t2216_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,2,0,5,0,4] [] [] t2216 = true := by
  dsimp only [t2216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5992_ok,t5993_ok,t5994_ok,t5995_ok,t5996_ok,t5997_ok,t5998_ok]
  decide +kernel
def t2215 : CertTree := (.dual 10002 [(667,p 0x5d72d2816939344f1883162882),(333,p 0x5d72d2814939344b1483122082),(333,p 0xb9294912c910830e1882),(334,p 0x5a9414a50e1882)] [])
theorem t2215_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,2,5,0,0,4] [] [] t2215 = true := by
  decide +kernel
def t2214 : CertTree := (.dual 10000 [(625,p 0x5d75cb41c520c44f1c83162882),(313,p 0x5d744841c420c3c910830e1882),(312,p 0x2eba2420e34910830e1882),(312,p 0x2eaa2420e34910830e1882),(313,p 0xbaa42102c910830e1882)] [])
theorem t2214_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,2,0,0,0,4] [] [] t2214 = true := by
  decide +kernel
def t2213 : CertTree := (.branch false t5985 [(1,t5986),(3,t5987),(5,t5988),(7,t5989),(8,t5990),(9,t5991)])
theorem t2213_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,2,0,0,0,4] [] [] t2213 = true := by
  dsimp only [t2213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5985_ok,t5986_ok,t5987_ok,t5988_ok,t5989_ok,t5990_ok,t5991_ok]
  decide +kernel
def t2212 : CertTree := (.dual 10002 [(833,p 0x5d75c941c89e314814a3122082),(834,p 0x5d74c941c89e314814a3122082)] [])
theorem t2212_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,2,0,0,0,4] [] [] t2212 = true := by
  decide +kernel
def t2211 : CertTree := (.dual 10003 [(1429,p 0x5d754941c89e58a41852082102),(1428,p 0x5d321081e294a)] [])
theorem t2211_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,2,0,0,0,4] [] [] t2211 = true := by
  decide +kernel
def t2210 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t2210_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,2,0,0,0,4] [5] [] t2210 = true := by
  decide +kernel
def t2209 : CertTree := (.branch false t5978 [(1,t5979),(3,t5980),(4,t5981),(5,t5982),(7,t5983),(8,t5984)])
theorem t2209_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,2,0,0,4,5] [] [] t2209 = true := by
  dsimp only [t2209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5978_ok,t5979_ok,t5980_ok,t5981_ok,t5982_ok,t5983_ok,t5984_ok]
  decide +kernel
def t2208 : CertTree := (.dual 10002 [(39,p 0xb96b50b5a4b96839344f1c83162882),(581,p 0xb96b50b5a4b96839344f1883162882),(39,p 0xb96b50b5a4b94839144f1883162882),(194,p 0xb96b50b5a4a9283913cb1483122082),(775,p 0xb96b50b5a4890838f34910830e1882),(116,p 0x172d6a10840d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t2208_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,2,0,5,4,0] [] [] t2208 = true := by
  decide +kernel
def t2207 : CertTree := (.dual 10002 [(39,p 0xb96b5172d2816939344f1c83162882),(581,p 0xb96b5172d2816939344f1883162882),(39,p 0xb96b5172d2814939144f1883162882),(194,p 0xb96b51729281293913cb1483122082),(775,p 0x172d6a16948f34910830e1882),(116,p 0xb96b50d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t2207_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,2,5,0,4,0] [] [] t2207 = true := by
  decide +kernel
def t2206 : CertTree := (.dual 10002 [(357,p 0xb96b5175cb41c520c44f1c83162882),(429,p 0xb96b5175ca41c4a0c3cd1883122082),(71,p 0xb96b51754941c420c3c910830e1882),(357,p 0x5cb5a8ba2420e3c910830e1882),(715,p 0x172d6a26421034910830e1882)] [])
theorem t2206_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,2,0,0,4,0] [] [] t2206 = true := by
  decide +kernel
def t2205 : CertTree := (.dual 10002 [(349,p 0xb96b5175cb41c990628f1883162882),(349,p 0xb96b5175cb41c890628d1483162882),(116,p 0xb96b51754a41c88e628b1483122082),(698,p 0xb96b51744841c78e628b10830e1882),(232,p 0x2e5ad455121071e318a10840e1882)] [])
theorem t2205_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,2,0,0,4,0] [] [] t2205 = true := by
  decide +kernel
def t2204 : CertTree := (.dual 10002 [(39,p 0xb96b5175cb41c9a239481ca3162882),(581,p 0xb96b5175cb41c9a2394818a3162882),(39,p 0xb96b5175ca41c8a2394818a3162882),(194,p 0xb96b51754941c89e294814a3122082),(775,p 0x172d6a2e890838f18a50e1882),(116,p 0x172d6a10840d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t2204_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,2,0,0,4,0] [] [] t2204 = true := by
  decide +kernel
def t2203 : CertTree := (.dual 10001 [(1429,p 0xb96b5174c941c89e58841842082102),(1428,p 0x2e5ad455121071e5922106)] [])
theorem t2203_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,2,0,0,4,0] [] [] t2203 = true := by
  decide +kernel
def t2202 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f1883162882),(1,p 0x172d6a2eb9283913cd1483122082),(2,p 0x172d6a2eb9083913cd1083122082),(3,p 0x5cb5a8ba2420e3cd14840e1882),(1,p 0x5cb5a8421034b10840a1082),(15,p 0x5ad6)] [])
theorem t2202_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,2,0,0,4,0] [5] [] t2202 = true := by
  decide +kernel
def t2201 : CertTree := (.branch false t5971 [(1,t5972),(3,t5973),(5,t5974),(7,t5975),(8,t5976),(9,t5977)])
theorem t2201_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,2,0,0,0,5] [] [] t2201 = true := by
  dsimp only [t2201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5971_ok,t5972_ok,t5973_ok,t5974_ok,t5975_ok,t5976_ok,t5977_ok]
  decide +kernel
def t2200 : CertTree := (.dual 10001 [(417,p 0xb96b5175cb41c890628f1883162882),(416,p 0xb96b5175cb41c890628d1483162882),(834,p 0x2e5ad45d121071e398a14840e1882)] [])
theorem t2200_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,2,0,0,5,0] [] [] t2200 = true := by
  decide +kernel
def t2199 : CertTree := (.dual 10000 [(288,p 0xbae5a925cb41c990628f1883162882),(385,p 0xbae5a925cb41c98e628f1483162882),(385,p 0xbae5a924c941c78e628b10830e1882),(480,p 0xbae5a924c841c78e628b10830e1882),(193,p 0x5d72d491e318a14840a1082),(384,p 0x17294a0a1082)] [])
theorem t2199_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,2,0,5,0,0] [] [] t2199 = true := by
  decide +kernel
def t2198 : CertTree := (.dual 9998 [(526,p 0xbaeb96940b49c990628f1883162882),(181,p 0xbaeb96940b49c990628b1483162882),(115,p 0xbaeb96940b49c990628b1483122082),(181,p 0xbaeb96940b49c890628b1483122082),(148,p 0x5d7252910630910830e1882),(148,p 0x5cb528418c10840e1882),(543,p 0x5cb528318c10840a1082),(148,p 0x2e5a9418c60a1082)] [])
theorem t2198_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,2,5,0,0,0] [] [] t2198 = true := by
  decide +kernel
def t2197 : CertTree := (.dual 9998 [(294,p 0xbaebae5a0e29061482911c831a3082),(294,p 0xbaebae520e250612828f18831a3082),(294,p 0xbaeba6420e18840e1882),(294,p 0x2ebae4a1018840e1882),(883,p 0x175d321080a1082),(882,p 0x2e5294)] [])
theorem t2197_ok : checkTreeNode 12 85 6 [1,0,3,0,4,5,2,0,0,0,0] [] [] t2197 = true := by
  decide +kernel
def t2196 : CertTree := (.dual 48 [(2,p 0xbaebae5a0e4c8314398818c3162882),(1,p 0x5d75d7250722398a18c4122082),(2,p 0x5d75d7210722398a18c4122082),(3,p 0x2ebae890838f18c50e1882),(1,p 0x5cb528421018c60a1082),(15,p 0x5ad6)] [])
theorem t2196_ok : checkTreeNode 12 85 6 [1,0,3,5,4,0,2,0,0,0,0] [] [] t2196 = true := by
  decide +kernel
def t2195 : CertTree := (.dual 25 [(1,p 0xbaebae5a0e4c831478a41852082902),(1,p 0xbaebae520e44831478a41852082902),(1,p 0x2ebae990838f1cc5162106),(1,p 0xbaeba2420e3c73142908),(2,p 0x2e5294)] [])
theorem t2195_ok : checkTreeNode 12 85 6 [1,5,3,0,4,0,2,0,0,0,0] [] [] t2195 = true := by
  decide +kernel
def t2194 : CertTree := (.dual 48 [(2,p 0x175d75cb41c990628f1883162882),(1,p 0x175d75c941c88e628d1483122082),(2,p 0x175d75c841c88e628d1083122082),(3,p 0x5d75d121071e318a14840e1882),(1,p 0xb96a508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t2194_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,2,0,0,0,0] [5] [] t2194 = true := by
  decide +kernel
def t627 : CertTree := (.branch false t2210 [(1,t2211),(3,t2212),(4,t2213),(5,t2214),(7,t2215),(8,t2216),(9,t2217)])
theorem t627_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,2,0,0,0,4] [] [] t627 = true := by
  dsimp only [t627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2210_ok,t2211_ok,t2212_ok,t2213_ok,t2214_ok,t2215_ok,t2216_ok,t2217_ok]
  decide +kernel
def t626 : CertTree := (.branch false t2202 [(1,t2203),(3,t2204),(4,t2205),(5,t2206),(7,t2207),(8,t2208),(10,t2209)])
theorem t626_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,2,0,0,4,0] [] [] t626 = true := by
  dsimp only [t626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2202_ok,t2203_ok,t2204_ok,t2205_ok,t2206_ok,t2207_ok,t2208_ok,t2209_ok]
  decide +kernel
def t625 : CertTree := (.dual 10003 [(481,p 0x175cb524b96839344f1c83162882),(192,p 0x175cb524a94838f3cb1483122082),(289,p 0x175cb524990838f3cb14830e1882),(865,p 0x175cb524990838f34910830e1882),(96,p 0x5d72d4910840f2c910830e1882)] [])
theorem t625_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,2,0,4,0,0] [] [] t625 = true := by
  decide +kernel
def t624 : CertTree := (.dual 9998 [(526,p 0x175d72d2816939344f1883162882),(181,p 0x175d72d2816939344b1483162882),(115,p 0x175d72d2816939344b1483122082),(181,p 0x175d72d2816939144b1483122082),(148,p 0x2eb9294912c910830e1882),(148,p 0x2e5a9444b10840e1882),(543,p 0x2e5a9434b10840a1082),(148,p 0xb96a50d14a50a1082)] [])
theorem t624_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,2,4,0,0,0] [] [] t624 = true := by
  decide +kernel
def t623 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t623_ok : checkTreeNode 12 85 5 [1,0,3,0,0,4,2,0,0,0,0] [] [] t623 = true := by
  decide +kernel
def t622 : CertTree := (.branch false t2194 [(1,t2195),(3,t2196),(5,t2197),(7,t2198),(8,t2199),(9,t2200),(10,t2201)])
theorem t622_ok : checkTreeNode 12 85 5 [1,0,3,0,4,0,2,0,0,0,0] [] [] t622 = true := by
  dsimp only [t622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2194_ok,t2195_ok,t2196_ok,t2197_ok,t2198_ok,t2199_ok,t2200_ok,t2201_ok]
  decide +kernel
def t621 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c89e394814a3122082),(477,p 0x175d74c941c89e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t621_ok : checkTreeNode 12 85 5 [1,0,3,4,0,0,2,0,0,0,0] [] [] t621 = true := by
  decide +kernel
def t620 : CertTree := (.dual 10000 [(117,p 0x175d75cb41c9a278e41852082902),(430,p 0x175d75cb41c9a278c41852082902),(117,p 0x175d75cb41c8a278c41852082902),(78,p 0x175d75cb41c89e58a41842082102),(860,p 0x5d75d121071e6922106),(195,p 0x5d74d121071e5922106),(234,p 0x2e5294),(2969,p 0x5ad6)] [])
theorem t620_ok : checkTreeNode 12 85 5 [1,4,3,0,0,0,2,0,0,0,0] [] [] t620 = true := by
  decide +kernel
def t619 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839344f1883162882),(1,p 0x2ebaeb9283913cd1483122082),(2,p 0x2ebaeb9083913cd1083122082),(3,p 0xbaeba2420e3cd14840e1882),(1,p 0x5cb528421034b10840a1082),(15,p 0x5ad6)] [])
theorem t619_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,2,0,0,0,0] [4] [] t619 = true := by
  decide +kernel
def t112 : CertTree := (.branch false t619 [(1,t620),(3,t621),(4,t622),(5,t623),(7,t624),(8,t625),(9,t626),(10,t627)])
theorem t112_ok : checkTreeNode 12 85 4 [1,0,3,0,0,0,2,0,0,0,0] [] [] t112 = true := by
  dsimp only [t112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t619_ok,t620_ok,t621_ok,t622_ok,t623_ok,t624_ok,t625_ok,t626_ok,t627_ok]
  decide +kernel
end Pure12L85
