import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230576 : CertTree := (.conflictDup 2 5 6 9)
theorem t230576_ok : checkTreeNode 11 72 20 [1,5,9,3,13,7,4,19,2,8] [] [] t230576 = true := by
  decide +kernel
def t230575 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230575_ok : checkTreeNode 11 72 20 [1,5,9,3,13,7,4,0,2,8] [19] [] t230575 = true := by
  decide +kernel
def t230408 : CertTree := (.branch false t230575 [(7,t230576)])
theorem t230408_ok : checkTreeNode 11 72 19 [1,5,9,3,13,7,4,0,2,8] [] [] t230408 = true := by
  dsimp only [t230408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230575_ok,t230576_ok]
  decide +kernel
def t229963 : CertTree := (.advance 0 4 t230408)
theorem t229963_ok : checkTreeNode 11 72 18 [1,5,9,3,13,7,4,0,2,8] [] [] t229963 = true := by
  dsimp only [t229963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230408_ok]
  decide +kernel
def t228886 : CertTree := (.advance 1 4 t229963)
theorem t228886_ok : checkTreeNode 11 72 17 [1,5,9,3,13,7,4,0,2,8] [] [] t228886 = true := by
  dsimp only [t228886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229963_ok]
  decide +kernel
def t226564 : CertTree := (.conflictDup 2 5 7 10)
theorem t226564_ok : checkTreeNode 11 72 16 [1,10,13,3,6,8,4,15,2,5] [] [] t226564 = true := by
  decide +kernel
def t226563 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226563_ok : checkTreeNode 11 72 16 [1,10,13,3,6,8,4,0,2,5] [15] [] t226563 = true := by
  decide +kernel
def t226562 : CertTree := (.conflictDup 2 5 7 10)
theorem t226562_ok : checkTreeNode 11 72 16 [1,5,11,3,10,8,4,15,2,7] [] [] t226562 = true := by
  decide +kernel
def t226561 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226561_ok : checkTreeNode 11 72 16 [1,5,11,3,10,8,4,0,2,7] [15] [] t226561 = true := by
  decide +kernel
def t226560 : CertTree := (.conflictDup 1 4 6 10)
theorem t226560_ok : checkTreeNode 11 72 16 [1,5,15,3,8,13,4,10,2,7] [] [] t226560 = true := by
  decide +kernel
def t226559 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226559_ok : checkTreeNode 11 72 16 [1,5,0,3,8,13,4,10,2,7] [15] [] t226559 = true := by
  decide +kernel
def t226558 : CertTree := (.advance 3 5 t228886)
theorem t226558_ok : checkTreeNode 11 72 16 [1,5,9,3,13,7,4,0,2,8] [] [] t226558 = true := by
  dsimp only [t226558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228886_ok]
  decide +kernel
def t221971 : CertTree := (.branch false t226563 [(7,t226564)])
theorem t221971_ok : checkTreeNode 11 72 15 [1,10,13,3,6,8,4,0,2,5] [] [] t221971 = true := by
  dsimp only [t221971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226563_ok,t226564_ok]
  decide +kernel
def t221970 : CertTree := (.branch false t226561 [(7,t226562)])
theorem t221970_ok : checkTreeNode 11 72 15 [1,5,11,3,10,8,4,0,2,7] [] [] t221970 = true := by
  dsimp only [t221970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226561_ok,t226562_ok]
  decide +kernel
def t221969 : CertTree := (.branch false t226559 [(2,t226560)])
theorem t221969_ok : checkTreeNode 11 72 15 [1,5,0,3,8,13,4,10,2,7] [] [] t221969 = true := by
  dsimp only [t221969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226559_ok,t226560_ok]
  decide +kernel
def t221968 : CertTree := (.advance 0 3 t226558)
theorem t221968_ok : checkTreeNode 11 72 15 [1,5,9,3,13,7,4,0,2,8] [] [] t221968 = true := by
  dsimp only [t221968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226558_ok]
  decide +kernel
def t211260 : CertTree := (.conflictDup 3 6 6 8)
theorem t211260_ok : checkTreeNode 11 72 14 [1,10,0,3,6,8,4,13,2,5] [] [] t211260 = true := by
  decide +kernel
def t211259 : CertTree := (.advance 4 6 t221971)
theorem t211259_ok : checkTreeNode 11 72 14 [1,10,13,3,6,8,4,0,2,5] [] [] t211259 = true := by
  dsimp only [t211259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221971_ok]
  decide +kernel
def t211258 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211258_ok : checkTreeNode 11 72 14 [1,10,0,3,6,8,4,0,2,5] [13] [] t211258 = true := by
  decide +kernel
def t211257 : CertTree := (.conflictDup 0 4 7 10)
theorem t211257_ok : checkTreeNode 11 72 14 [1,10,6,3,0,8,4,13,2,5] [] [] t211257 = true := by
  decide +kernel
def t211256 : CertTree := (.conflictDup 1 3 3 5)
theorem t211256_ok : checkTreeNode 11 72 14 [1,10,6,3,13,8,4,0,2,5] [] [] t211256 = true := by
  decide +kernel
def t211255 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211255_ok : checkTreeNode 11 72 14 [1,10,6,3,0,8,4,0,2,5] [13] [] t211255 = true := by
  decide +kernel
def t211254 : CertTree := (.conflictDup 1 4 7 10)
theorem t211254_ok : checkTreeNode 11 72 14 [1,11,7,3,0,5,4,13,2,6] [] [] t211254 = true := by
  decide +kernel
def t211253 : CertTree := (.conflictDup 0 4 4 7)
theorem t211253_ok : checkTreeNode 11 72 14 [1,11,7,3,13,5,4,0,2,6] [] [] t211253 = true := by
  decide +kernel
def t211252 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211252_ok : checkTreeNode 11 72 14 [1,11,7,3,0,5,4,0,2,6] [13] [] t211252 = true := by
  decide +kernel
def t211251 : CertTree := (.advance 2 4 t221970)
theorem t211251_ok : checkTreeNode 11 72 14 [1,5,11,3,10,8,4,0,2,7] [] [] t211251 = true := by
  dsimp only [t211251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221970_ok]
  decide +kernel
def t211250 : CertTree := (.advance 6 8 t221969)
theorem t211250_ok : checkTreeNode 11 72 14 [1,5,0,3,8,13,4,10,2,7] [] [] t211250 = true := by
  dsimp only [t211250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221969_ok]
  decide +kernel
def t211249 : CertTree := (.conflictDup 0 3 7 10)
theorem t211249_ok : checkTreeNode 11 72 14 [1,5,13,3,8,0,4,10,2,7] [] [] t211249 = true := by
  decide +kernel
def t211248 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211248_ok : checkTreeNode 11 72 14 [1,5,0,3,8,0,4,10,2,7] [13] [] t211248 = true := by
  decide +kernel
def t211247 : CertTree := (.conflictDup 3 7 7 10)
theorem t211247_ok : checkTreeNode 11 72 14 [1,5,0,3,9,7,4,13,2,8] [] [] t211247 = true := by
  decide +kernel
def t211246 : CertTree := (.conflictDup 2 4 4 6)
theorem t211246_ok : checkTreeNode 11 72 14 [1,5,13,3,9,7,4,0,2,8] [] [] t211246 = true := by
  decide +kernel
def t211245 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211245_ok : checkTreeNode 11 72 14 [1,5,0,3,9,7,4,0,2,8] [13] [] t211245 = true := by
  decide +kernel
def t211244 : CertTree := (.conflictDup 0 3 7 9)
theorem t211244_ok : checkTreeNode 11 72 14 [1,5,9,3,0,7,4,13,2,8] [] [] t211244 = true := by
  decide +kernel
def t211243 : CertTree := (.advance 1 3 t221968)
theorem t211243_ok : checkTreeNode 11 72 14 [1,5,9,3,13,7,4,0,2,8] [] [] t211243 = true := by
  dsimp only [t211243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221968_ok]
  decide +kernel
def t211242 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211242_ok : checkTreeNode 11 72 14 [1,5,9,3,0,7,4,0,2,8] [13] [] t211242 = true := by
  decide +kernel
def t190317 : CertTree := (.conflictDup 3 5 7 9)
theorem t190317_ok : checkTreeNode 11 72 13 [1,8,0,3,11,6,4,12,2,5] [] [] t190317 = true := by
  decide +kernel
def t190316 : CertTree := (.conflictDup 0 3 4 7)
theorem t190316_ok : checkTreeNode 11 72 13 [1,8,12,3,11,6,4,0,2,5] [] [] t190316 = true := by
  decide +kernel
def t190315 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t190315_ok : checkTreeNode 11 72 13 [1,8,0,3,11,6,4,0,2,5] [12] [] t190315 = true := by
  decide +kernel
def t190314 : CertTree := (.conflictDup 1 3 7 10)
theorem t190314_ok : checkTreeNode 11 72 13 [1,8,11,3,0,6,4,12,2,5] [] [] t190314 = true := by
  decide +kernel
def t190313 : CertTree := (.conflictDup 1 4 4 7)
theorem t190313_ok : checkTreeNode 11 72 13 [1,8,11,3,12,6,4,0,2,5] [] [] t190313 = true := by
  decide +kernel
def t190312 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190312_ok : checkTreeNode 11 72 13 [1,8,11,3,0,6,4,0,2,5] [12] [] t190312 = true := by
  decide +kernel
def t190311 : CertTree := (.branch false t211258 [(2,t211259),(7,t211260)])
theorem t190311_ok : checkTreeNode 11 72 13 [1,10,0,3,6,8,4,0,2,5] [] [] t190311 = true := by
  dsimp only [t190311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211258_ok,t211259_ok,t211260_ok]
  decide +kernel
def t190310 : CertTree := (.branch false t211255 [(4,t211256),(7,t211257)])
theorem t190310_ok : checkTreeNode 11 72 13 [1,10,6,3,0,8,4,0,2,5] [] [] t190310 = true := by
  dsimp only [t190310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211255_ok,t211256_ok,t211257_ok]
  decide +kernel
def t190309 : CertTree := (.branch false t211252 [(4,t211253),(7,t211254)])
theorem t190309_ok : checkTreeNode 11 72 13 [1,11,7,3,0,5,4,0,2,6] [] [] t190309 = true := by
  dsimp only [t190309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211252_ok,t211253_ok,t211254_ok]
  decide +kernel
def t190308 : CertTree := (.conflictDup 3 5 7 9)
theorem t190308_ok : checkTreeNode 11 72 13 [1,6,0,3,11,5,4,12,2,8] [] [] t190308 = true := by
  decide +kernel
def t190307 : CertTree := (.conflictDup 0 3 3 6)
theorem t190307_ok : checkTreeNode 11 72 13 [1,6,12,3,11,5,4,0,2,8] [] [] t190307 = true := by
  decide +kernel
def t190306 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190306_ok : checkTreeNode 11 72 13 [1,6,0,3,11,5,4,0,2,8] [12] [] t190306 = true := by
  decide +kernel
def t190305 : CertTree := (.conflictDup 2 4 7 9)
theorem t190305_ok : checkTreeNode 11 72 13 [1,6,11,3,0,5,4,12,2,8] [] [] t190305 = true := by
  decide +kernel
def t190304 : CertTree := (.conflictDup 0 4 4 7)
theorem t190304_ok : checkTreeNode 11 72 13 [1,6,11,3,12,5,4,0,2,8] [] [] t190304 = true := by
  decide +kernel
def t190303 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190303_ok : checkTreeNode 11 72 13 [1,6,11,3,0,5,4,0,2,8] [12] [] t190303 = true := by
  decide +kernel
def t190302 : CertTree := (.advance 3 5 t211251)
theorem t190302_ok : checkTreeNode 11 72 13 [1,5,11,3,10,8,4,0,2,7] [] [] t190302 = true := by
  dsimp only [t190302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211251_ok]
  decide +kernel
def t190301 : CertTree := (.branch false t211248 [(2,t211249),(5,t211250)])
theorem t190301_ok : checkTreeNode 11 72 13 [1,5,0,3,8,0,4,10,2,7] [] [] t190301 = true := by
  dsimp only [t190301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211248_ok,t211249_ok,t211250_ok]
  decide +kernel
def t190300 : CertTree := (.conflictDup 3 6 7 10)
theorem t190300_ok : checkTreeNode 11 72 13 [1,5,0,3,8,10,4,12,2,7] [] [] t190300 = true := by
  decide +kernel
def t190299 : CertTree := (.conflictDup 0 3 4 6)
theorem t190299_ok : checkTreeNode 11 72 13 [1,5,12,3,8,10,4,0,2,7] [] [] t190299 = true := by
  decide +kernel
def t190298 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190298_ok : checkTreeNode 11 72 13 [1,5,0,3,8,10,4,0,2,7] [12] [] t190298 = true := by
  decide +kernel
def t190297 : CertTree := (.branch false t211245 [(2,t211246),(7,t211247)])
theorem t190297_ok : checkTreeNode 11 72 13 [1,5,0,3,9,7,4,0,2,8] [] [] t190297 = true := by
  dsimp only [t190297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211245_ok,t211246_ok,t211247_ok]
  decide +kernel
def t190296 : CertTree := (.branch false t211242 [(4,t211243),(7,t211244)])
theorem t190296_ok : checkTreeNode 11 72 13 [1,5,9,3,0,7,4,0,2,8] [] [] t190296 = true := by
  dsimp only [t190296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211242_ok,t211243_ok,t211244_ok]
  decide +kernel
def t160546 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t160546_ok : checkTreeNode 11 72 12 [1,8,0,3,0,6,4,11,2,5] [] [] t160546 = true := by
  decide +kernel
def t160545 : CertTree := (.branch false t190315 [(2,t190316),(7,t190317)])
theorem t160545_ok : checkTreeNode 11 72 12 [1,8,0,3,11,6,4,0,2,5] [] [] t160545 = true := by
  dsimp only [t160545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190315_ok,t190316_ok,t190317_ok]
  decide +kernel
def t160544 : CertTree := (.branch false t190312 [(4,t190313),(7,t190314)])
theorem t160544_ok : checkTreeNode 11 72 12 [1,8,11,3,0,6,4,0,2,5] [] [] t160544 = true := by
  dsimp only [t160544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190312_ok,t190313_ok,t190314_ok]
  decide +kernel
def t160543 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t160543_ok : checkTreeNode 11 72 12 [1,8,0,3,0,6,4,0,2,5] [11] [] t160543 = true := by
  decide +kernel
def t160542 : CertTree := (.advance 5 7 t190311)
theorem t160542_ok : checkTreeNode 11 72 12 [1,10,0,3,6,8,4,0,2,5] [] [] t160542 = true := by
  dsimp only [t160542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190311_ok]
  decide +kernel
def t160541 : CertTree := (.advance 5 7 t190310)
theorem t160541_ok : checkTreeNode 11 72 12 [1,10,6,3,0,8,4,0,2,5] [] [] t160541 = true := by
  dsimp only [t160541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190310_ok]
  decide +kernel
def t160540 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t160540_ok : checkTreeNode 11 72 12 [1,0,7,3,0,5,4,11,2,6] [] [] t160540 = true := by
  decide +kernel
def t160539 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t160539_ok : checkTreeNode 11 72 12 [1,0,7,3,11,5,4,0,2,6] [] [] t160539 = true := by
  decide +kernel
def t160538 : CertTree := (.advance 0 2 t190309)
theorem t160538_ok : checkTreeNode 11 72 12 [1,11,7,3,0,5,4,0,2,6] [] [] t160538 = true := by
  dsimp only [t160538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190309_ok]
  decide +kernel
def t160537 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t160537_ok : checkTreeNode 11 72 12 [1,0,7,3,0,5,4,0,2,6] [11] [] t160537 = true := by
  decide +kernel
def t160536 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t160536_ok : checkTreeNode 11 72 12 [1,6,0,3,0,5,4,11,2,8] [] [] t160536 = true := by
  decide +kernel
def t160535 : CertTree := (.branch false t190306 [(2,t190307),(7,t190308)])
theorem t160535_ok : checkTreeNode 11 72 12 [1,6,0,3,11,5,4,0,2,8] [] [] t160535 = true := by
  dsimp only [t160535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190306_ok,t190307_ok,t190308_ok]
  decide +kernel
def t160534 : CertTree := (.branch false t190303 [(4,t190304),(7,t190305)])
theorem t160534_ok : checkTreeNode 11 72 12 [1,6,11,3,0,5,4,0,2,8] [] [] t160534 = true := by
  dsimp only [t160534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190303_ok,t190304_ok,t190305_ok]
  decide +kernel
def t160533 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t160533_ok : checkTreeNode 11 72 12 [1,6,0,3,0,5,4,0,2,8] [11] [] t160533 = true := by
  decide +kernel
def t160532 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t160532_ok : checkTreeNode 11 72 12 [1,5,0,3,0,11,4,8,2,7] [] [] t160532 = true := by
  decide +kernel
def t160531 : CertTree := (.conflictDup 3 5 6 9)
theorem t160531_ok : checkTreeNode 11 72 12 [1,5,0,3,11,0,4,8,2,7] [] [] t160531 = true := by
  decide +kernel
def t160530 : CertTree := (.conflictDup 0 3 7 10)
theorem t160530_ok : checkTreeNode 11 72 12 [1,5,11,3,0,0,4,8,2,7] [] [] t160530 = true := by
  decide +kernel
def t160529 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t160529_ok : checkTreeNode 11 72 12 [1,5,0,3,0,0,4,8,2,7] [11] [] t160529 = true := by
  decide +kernel
def t160528 : CertTree := (.conflictDup 3 5 7 9)
theorem t160528_ok : checkTreeNode 11 72 12 [1,5,0,3,10,8,4,11,2,7] [] [] t160528 = true := by
  decide +kernel
def t160527 : CertTree := (.advance 5 7 t190302)
theorem t160527_ok : checkTreeNode 11 72 12 [1,5,11,3,10,8,4,0,2,7] [] [] t160527 = true := by
  dsimp only [t160527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190302_ok]
  decide +kernel
def t160526 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t160526_ok : checkTreeNode 11 72 12 [1,5,0,3,10,8,4,0,2,7] [11] [] t160526 = true := by
  decide +kernel
def t160525 : CertTree := (.conflictDup 2 4 7 9)
theorem t160525_ok : checkTreeNode 11 72 12 [1,5,10,3,0,8,4,11,2,7] [] [] t160525 = true := by
  decide +kernel
def t160524 : CertTree := (.conflictDup 0 4 4 6)
theorem t160524_ok : checkTreeNode 11 72 12 [1,5,10,3,11,8,4,0,2,7] [] [] t160524 = true := by
  decide +kernel
def t160523 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t160523_ok : checkTreeNode 11 72 12 [1,5,10,3,0,8,4,0,2,7] [11] [] t160523 = true := by
  decide +kernel
def t160522 : CertTree := (.advance 7 9 t190301)
theorem t160522_ok : checkTreeNode 11 72 12 [1,5,0,3,8,0,4,10,2,7] [] [] t160522 = true := by
  dsimp only [t160522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190301_ok]
  decide +kernel
def t160521 : CertTree := (.branch false t190298 [(2,t190299),(7,t190300)])
theorem t160521_ok : checkTreeNode 11 72 12 [1,5,0,3,8,10,4,0,2,7] [] [] t160521 = true := by
  dsimp only [t160521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190298_ok,t190299_ok,t190300_ok]
  decide +kernel
def t160520 : CertTree := (.advance 3 5 t190297)
theorem t160520_ok : checkTreeNode 11 72 12 [1,5,0,3,9,7,4,0,2,8] [] [] t160520 = true := by
  dsimp only [t160520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190297_ok]
  decide +kernel
def t160519 : CertTree := (.advance 2 4 t190296)
theorem t160519_ok : checkTreeNode 11 72 12 [1,5,9,3,0,7,4,0,2,8] [] [] t160519 = true := by
  dsimp only [t160519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190296_ok]
  decide +kernel
def t124236 : CertTree := (.branch false t160543 [(2,t160544),(4,t160545),(7,t160546)])
theorem t124236_ok : checkTreeNode 11 72 11 [1,8,0,3,0,6,4,0,2,5] [] [] t124236 = true := by
  dsimp only [t124236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160543_ok,t160544_ok,t160545_ok,t160546_ok]
  decide +kernel
def t124235 : CertTree := (.conflictDup 3 6 7 10)
theorem t124235_ok : checkTreeNode 11 72 11 [1,0,0,3,6,8,4,10,2,5] [] [] t124235 = true := by
  decide +kernel
def t124234 : CertTree := (.dual 10000 [(833,p 0x54a41c4a0c2105162882),(417,p 0x152907162882)] [])
theorem t124234_ok : checkTreeNode 11 72 11 [1,0,10,3,6,8,4,0,2,5] [] [] t124234 = true := by
  decide +kernel
def t124233 : CertTree := (.advance 0 2 t160542)
theorem t124233_ok : checkTreeNode 11 72 11 [1,10,0,3,6,8,4,0,2,5] [] [] t124233 = true := by
  dsimp only [t124233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160542_ok]
  decide +kernel
def t124232 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t124232_ok : checkTreeNode 11 72 11 [1,0,0,3,6,8,4,0,2,5] [10] [] t124232 = true := by
  decide +kernel
def t124231 : CertTree := (.conflictDup 2 5 7 10)
theorem t124231_ok : checkTreeNode 11 72 11 [1,0,8,3,6,0,4,10,2,5] [] [] t124231 = true := by
  decide +kernel
def t124230 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t124230_ok : checkTreeNode 11 72 11 [1,0,8,3,6,10,4,0,2,5] [] [] t124230 = true := by
  decide +kernel
def t124229 : CertTree := (.conflictDup 0 2 2 4)
theorem t124229_ok : checkTreeNode 11 72 11 [1,10,8,3,6,0,4,0,2,5] [] [] t124229 = true := by
  decide +kernel
def t124228 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124228_ok : checkTreeNode 11 72 11 [1,0,8,3,6,0,4,0,2,5] [10] [] t124228 = true := by
  decide +kernel
def t124227 : CertTree := (.conflictDup 5 7 7 9)
theorem t124227_ok : checkTreeNode 11 72 11 [1,0,6,3,0,8,4,10,2,5] [] [] t124227 = true := by
  decide +kernel
def t124226 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t124226_ok : checkTreeNode 11 72 11 [1,0,6,3,10,8,4,0,2,5] [] [] t124226 = true := by
  decide +kernel
def t124225 : CertTree := (.advance 0 2 t160541)
theorem t124225_ok : checkTreeNode 11 72 11 [1,10,6,3,0,8,4,0,2,5] [] [] t124225 = true := by
  dsimp only [t124225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160541_ok]
  decide +kernel
def t124224 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124224_ok : checkTreeNode 11 72 11 [1,0,6,3,0,8,4,0,2,5] [10] [] t124224 = true := by
  decide +kernel
def t124223 : CertTree := (.conflictDup 2 5 7 10)
theorem t124223_ok : checkTreeNode 11 72 11 [1,0,6,3,8,0,4,10,2,5] [] [] t124223 = true := by
  decide +kernel
def t124222 : CertTree := (.dual 10000 [(833,p 0x54a41c4a0c2105162882),(417,p 0x152907162882)] [])
theorem t124222_ok : checkTreeNode 11 72 11 [1,0,6,3,8,10,4,0,2,5] [] [] t124222 = true := by
  decide +kernel
def t124221 : CertTree := (.conflictDup 0 2 3 5)
theorem t124221_ok : checkTreeNode 11 72 11 [1,10,6,3,8,0,4,0,2,5] [] [] t124221 = true := by
  decide +kernel
def t124220 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124220_ok : checkTreeNode 11 72 11 [1,0,6,3,8,0,4,0,2,5] [10] [] t124220 = true := by
  decide +kernel
def t124219 : CertTree := (.branch false t160537 [(1,t160538),(4,t160539),(7,t160540)])
theorem t124219_ok : checkTreeNode 11 72 11 [1,0,7,3,0,5,4,0,2,6] [] [] t124219 = true := by
  dsimp only [t124219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160537_ok,t160538_ok,t160539_ok,t160540_ok]
  decide +kernel
def t124218 : CertTree := (.branch false t160533 [(2,t160534),(4,t160535),(7,t160536)])
theorem t124218_ok : checkTreeNode 11 72 11 [1,6,0,3,0,5,4,0,2,8] [] [] t124218 = true := by
  dsimp only [t124218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160533_ok,t160534_ok,t160535_ok,t160536_ok]
  decide +kernel
def t124217 : CertTree := (.branch false t160529 [(2,t160530),(4,t160531),(5,t160532)])
theorem t124217_ok : checkTreeNode 11 72 11 [1,5,0,3,0,0,4,8,2,7] [] [] t124217 = true := by
  dsimp only [t124217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160529_ok,t160530_ok,t160531_ok,t160532_ok]
  decide +kernel
def t124216 : CertTree := (.conflictDup 5 7 7 9)
theorem t124216_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,4,10,2,7] [] [] t124216 = true := by
  decide +kernel
def t124215 : CertTree := (.branch false t160526 [(2,t160527),(7,t160528)])
theorem t124215_ok : checkTreeNode 11 72 11 [1,5,0,3,10,8,4,0,2,7] [] [] t124215 = true := by
  dsimp only [t124215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160526_ok,t160527_ok,t160528_ok]
  decide +kernel
def t124214 : CertTree := (.branch false t160523 [(4,t160524),(7,t160525)])
theorem t124214_ok : checkTreeNode 11 72 11 [1,5,10,3,0,8,4,0,2,7] [] [] t124214 = true := by
  dsimp only [t124214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160523_ok,t160524_ok,t160525_ok]
  decide +kernel
def t124213 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t124213_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,4,0,2,7] [10] [] t124213 = true := by
  decide +kernel
def t124212 : CertTree := (.advance 3 5 t160522)
theorem t124212_ok : checkTreeNode 11 72 11 [1,5,0,3,8,0,4,10,2,7] [] [] t124212 = true := by
  dsimp only [t124212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160522_ok]
  decide +kernel
def t124211 : CertTree := (.advance 3 5 t160521)
theorem t124211_ok : checkTreeNode 11 72 11 [1,5,0,3,8,10,4,0,2,7] [] [] t124211 = true := by
  dsimp only [t124211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160521_ok]
  decide +kernel
def t124210 : CertTree := (.dual 13 [(1,p 0x2a520e4c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t124210_ok : checkTreeNode 11 72 11 [1,5,10,3,8,0,4,0,2,7] [] [] t124210 = true := by
  decide +kernel
def t124209 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t124209_ok : checkTreeNode 11 72 11 [1,5,0,3,8,0,4,0,2,7] [10] [] t124209 = true := by
  decide +kernel
def t124208 : CertTree := (.advance 5 7 t160520)
theorem t124208_ok : checkTreeNode 11 72 11 [1,5,0,3,9,7,4,0,2,8] [] [] t124208 = true := by
  dsimp only [t124208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160520_ok]
  decide +kernel
def t124207 : CertTree := (.advance 5 7 t160519)
theorem t124207_ok : checkTreeNode 11 72 11 [1,5,9,3,0,7,4,0,2,8] [] [] t124207 = true := by
  dsimp only [t124207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160519_ok]
  decide +kernel
def t85386 : CertTree := (.conflictDup 3 5 7 9)
theorem t85386_ok : checkTreeNode 11 72 10 [1,0,0,3,8,6,4,9,2,5] [] [] t85386 = true := by
  decide +kernel
def t85385 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t85385_ok : checkTreeNode 11 72 10 [1,0,9,3,8,6,4,0,2,5] [] [] t85385 = true := by
  decide +kernel
def t85384 : CertTree := (.conflictDup 0 2 5 7)
theorem t85384_ok : checkTreeNode 11 72 10 [1,9,0,3,8,6,4,0,2,5] [] [] t85384 = true := by
  decide +kernel
def t85383 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85383_ok : checkTreeNode 11 72 10 [1,0,0,3,8,6,4,0,2,5] [9] [] t85383 = true := by
  decide +kernel
def t85382 : CertTree := (.conflictDup 2 4 7 9)
theorem t85382_ok : checkTreeNode 11 72 10 [1,0,8,3,0,6,4,9,2,5] [] [] t85382 = true := by
  decide +kernel
def t85381 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t85381_ok : checkTreeNode 11 72 10 [1,0,8,3,9,6,4,0,2,5] [] [] t85381 = true := by
  decide +kernel
def t85380 : CertTree := (.conflictDup 0 2 5 7)
theorem t85380_ok : checkTreeNode 11 72 10 [1,9,8,3,0,6,4,0,2,5] [] [] t85380 = true := by
  decide +kernel
def t85379 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85379_ok : checkTreeNode 11 72 10 [1,0,8,3,0,6,4,0,2,5] [9] [] t85379 = true := by
  decide +kernel
def t85378 : CertTree := (.advance 5 7 t124236)
theorem t85378_ok : checkTreeNode 11 72 10 [1,8,0,3,0,6,4,0,2,5] [] [] t85378 = true := by
  dsimp only [t85378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124236_ok]
  decide +kernel
def t85377 : CertTree := (.branch false t124232 [(1,t124233),(2,t124234),(7,t124235)])
theorem t85377_ok : checkTreeNode 11 72 10 [1,0,0,3,6,8,4,0,2,5] [] [] t85377 = true := by
  dsimp only [t85377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124232_ok,t124233_ok,t124234_ok,t124235_ok]
  decide +kernel
def t85376 : CertTree := (.branch false t124228 [(1,t124229),(5,t124230),(7,t124231)])
theorem t85376_ok : checkTreeNode 11 72 10 [1,0,8,3,6,0,4,0,2,5] [] [] t85376 = true := by
  dsimp only [t85376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124228_ok,t124229_ok,t124230_ok,t124231_ok]
  decide +kernel
def t85375 : CertTree := (.branch false t124224 [(1,t124225),(4,t124226),(7,t124227)])
theorem t85375_ok : checkTreeNode 11 72 10 [1,0,6,3,0,8,4,0,2,5] [] [] t85375 = true := by
  dsimp only [t85375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124224_ok,t124225_ok,t124226_ok,t124227_ok]
  decide +kernel
def t85374 : CertTree := (.branch false t124220 [(1,t124221),(5,t124222),(7,t124223)])
theorem t85374_ok : checkTreeNode 11 72 10 [1,0,6,3,8,0,4,0,2,5] [] [] t85374 = true := by
  dsimp only [t85374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124220_ok,t124221_ok,t124222_ok,t124223_ok]
  decide +kernel
def t85373 : CertTree := (.advance 2 4 t124219)
theorem t85373_ok : checkTreeNode 11 72 10 [1,0,7,3,0,5,4,0,2,6] [] [] t85373 = true := by
  dsimp only [t85373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124219_ok]
  decide +kernel
def t85372 : CertTree := (.advance 8 10 t124218)
theorem t85372_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,4,0,2,8] [] [] t85372 = true := by
  dsimp only [t85372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124218_ok]
  decide +kernel
def t85371 : CertTree := (.advance 7 9 t124217)
theorem t85371_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,4,8,2,7] [] [] t85371 = true := by
  dsimp only [t85371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124217_ok]
  decide +kernel
def t85370 : CertTree := (.branch false t124213 [(2,t124214),(4,t124215),(7,t124216)])
theorem t85370_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,4,0,2,7] [] [] t85370 = true := by
  dsimp only [t85370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124213_ok,t124214_ok,t124215_ok,t124216_ok]
  decide +kernel
def t85369 : CertTree := (.branch false t124209 [(2,t124210),(5,t124211),(7,t124212)])
theorem t85369_ok : checkTreeNode 11 72 10 [1,5,0,3,8,0,4,0,2,7] [] [] t85369 = true := by
  dsimp only [t85369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124209_ok,t124210_ok,t124211_ok,t124212_ok]
  decide +kernel
def t85368 : CertTree := (.conflictDup 5 7 7 9)
theorem t85368_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,4,9,2,8] [] [] t85368 = true := by
  decide +kernel
def t85367 : CertTree := (.advance 8 10 t124208)
theorem t85367_ok : checkTreeNode 11 72 10 [1,5,0,3,9,7,4,0,2,8] [] [] t85367 = true := by
  dsimp only [t85367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124208_ok]
  decide +kernel
def t85366 : CertTree := (.advance 8 10 t124207)
theorem t85366_ok : checkTreeNode 11 72 10 [1,5,9,3,0,7,4,0,2,8] [] [] t85366 = true := by
  dsimp only [t85366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124207_ok]
  decide +kernel
def t85365 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t85365_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,4,0,2,8] [9] [] t85365 = true := by
  decide +kernel
def t51111 : CertTree := (.conflictDup 5 7 7 9)
theorem t51111_ok : checkTreeNode 11 72 9 [1,0,0,3,0,6,4,8,2,5] [] [] t51111 = true := by
  decide +kernel
def t51110 : CertTree := (.branch false t85383 [(1,t85384),(2,t85385),(7,t85386)])
theorem t51110_ok : checkTreeNode 11 72 9 [1,0,0,3,8,6,4,0,2,5] [] [] t51110 = true := by
  dsimp only [t51110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85383_ok,t85384_ok,t85385_ok,t85386_ok]
  decide +kernel
def t51109 : CertTree := (.branch false t85379 [(1,t85380),(4,t85381),(7,t85382)])
theorem t51109_ok : checkTreeNode 11 72 9 [1,0,8,3,0,6,4,0,2,5] [] [] t51109 = true := by
  dsimp only [t51109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85379_ok,t85380_ok,t85381_ok,t85382_ok]
  decide +kernel
def t51108 : CertTree := (.advance 0 2 t85378)
theorem t51108_ok : checkTreeNode 11 72 9 [1,8,0,3,0,6,4,0,2,5] [] [] t51108 = true := by
  dsimp only [t51108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85378_ok]
  decide +kernel
def t51107 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t51107_ok : checkTreeNode 11 72 9 [1,0,0,3,0,6,4,0,2,5] [8] [] t51107 = true := by
  decide +kernel
def t51106 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t51106_ok : checkTreeNode 11 72 9 [1,0,0,3,6,0,4,8,2,5] [] [] t51106 = true := by
  decide +kernel
def t51105 : CertTree := (.advance 3 5 t85377)
theorem t51105_ok : checkTreeNode 11 72 9 [1,0,0,3,6,8,4,0,2,5] [] [] t51105 = true := by
  dsimp only [t51105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85377_ok]
  decide +kernel
def t51104 : CertTree := (.advance 3 5 t85376)
theorem t51104_ok : checkTreeNode 11 72 9 [1,0,8,3,6,0,4,0,2,5] [] [] t51104 = true := by
  dsimp only [t51104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85376_ok]
  decide +kernel
def t51103 : CertTree := (.conflictDup 0 2 3 5)
theorem t51103_ok : checkTreeNode 11 72 9 [1,8,0,3,6,0,4,0,2,5] [] [] t51103 = true := by
  decide +kernel
def t51102 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t51102_ok : checkTreeNode 11 72 9 [1,0,0,3,6,0,4,0,2,5] [8] [] t51102 = true := by
  decide +kernel
def t51101 : CertTree := (.dual 2 [(1,p 0x3cb14a40a1082)] [])
theorem t51101_ok : checkTreeNode 11 72 9 [1,0,6,3,0,0,4,8,2,5] [] [] t51101 = true := by
  decide +kernel
def t51100 : CertTree := (.advance 2 4 t85375)
theorem t51100_ok : checkTreeNode 11 72 9 [1,0,6,3,0,8,4,0,2,5] [] [] t51100 = true := by
  dsimp only [t51100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85375_ok]
  decide +kernel
def t51099 : CertTree := (.advance 2 4 t85374)
theorem t51099_ok : checkTreeNode 11 72 9 [1,0,6,3,8,0,4,0,2,5] [] [] t51099 = true := by
  dsimp only [t51099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85374_ok]
  decide +kernel
def t51098 : CertTree := (.conflictDup 0 2 2 4)
theorem t51098_ok : checkTreeNode 11 72 9 [1,8,6,3,0,0,4,0,2,5] [] [] t51098 = true := by
  decide +kernel
def t51097 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t51097_ok : checkTreeNode 11 72 9 [1,0,6,3,0,0,4,0,2,5] [8] [] t51097 = true := by
  decide +kernel
def t51096 : CertTree := (.advance 5 7 t85373)
theorem t51096_ok : checkTreeNode 11 72 9 [1,0,7,3,0,5,4,0,2,6] [] [] t51096 = true := by
  dsimp only [t51096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85373_ok]
  decide +kernel
def t51095 : CertTree := (.advance 5 7 t85372)
theorem t51095_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,4,0,2,8] [] [] t51095 = true := by
  dsimp only [t51095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85372_ok]
  decide +kernel
def t51094 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51094_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,4,8,2,0] [] [] t51094 = true := by
  decide +kernel
def t51093 : CertTree := (.dual 41 [(1,p 0xa94a495290714830a4144a083c718838c2),(1,p 0xa94a495290714830a4144a083c618830c2),(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t51093_ok : checkTreeNode 11 72 9 [1,6,0,3,8,5,4,0,2,0] [] [] t51093 = true := by
  decide +kernel
def t51092 : CertTree := (.dual 10003 [(417,p 0xa94a49529071483111ca40e51862883142),(833,p 0x1529492a4a0e25061e3148),(5417,p 0x5294)] [])
theorem t51092_ok : checkTreeNode 11 72 9 [1,6,8,3,0,5,4,0,2,0] [] [] t51092 = true := by
  decide +kernel
def t51091 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51091_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,4,0,2,0] [8] [] t51091 = true := by
  decide +kernel
def t51090 : CertTree := (.advance 8 10 t85371)
theorem t51090_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,4,8,2,7] [] [] t51090 = true := by
  dsimp only [t51090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85371_ok]
  decide +kernel
def t51089 : CertTree := (.advance 8 10 t85370)
theorem t51089_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,4,0,2,7] [] [] t51089 = true := by
  dsimp only [t51089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85370_ok]
  decide +kernel
def t51088 : CertTree := (.advance 8 10 t85369)
theorem t51088_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,4,0,2,7] [] [] t51088 = true := by
  dsimp only [t51088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85369_ok]
  decide +kernel
def t51087 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t51087_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,4,0,2,7] [] [] t51087 = true := by
  decide +kernel
def t51086 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51086_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,4,0,2,7] [8] [] t51086 = true := by
  decide +kernel
def t51085 : CertTree := (.branch false t85365 [(2,t85366),(4,t85367),(7,t85368)])
theorem t51085_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,4,0,2,8] [] [] t51085 = true := by
  dsimp only [t51085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85365_ok,t85366_ok,t85367_ok,t85368_ok]
  decide +kernel
def t51084 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t51084_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,4,8,2,0] [] [] t51084 = true := by
  decide +kernel
def t51083 : CertTree := (.conflictDup 3 5 5 7)
theorem t51083_ok : checkTreeNode 11 72 9 [1,5,0,3,8,7,4,0,2,0] [] [] t51083 = true := by
  decide +kernel
def t51082 : CertTree := (.conflictDup 2 4 5 7)
theorem t51082_ok : checkTreeNode 11 72 9 [1,5,8,3,0,7,4,0,2,0] [] [] t51082 = true := by
  decide +kernel
def t51081 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51081_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,4,0,2,0] [8] [] t51081 = true := by
  decide +kernel
def t51080 : CertTree := (.conflictDup 3 5 8 10)
theorem t51080_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,4,0,2,8] [] [] t51080 = true := by
  decide +kernel
def t51079 : CertTree := (.conflictDup 3 5 7 9)
theorem t51079_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,4,8,2,0] [] [] t51079 = true := by
  decide +kernel
def t51078 : CertTree := (.dual 41 [(1,p 0xa94a495290714830a4144a083c718838c2),(1,p 0xa94a495290714830a4144a083c618830c2),(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t51078_ok : checkTreeNode 11 72 9 [1,5,0,3,7,8,4,0,2,0] [] [] t51078 = true := by
  decide +kernel
def t51077 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51077_ok : checkTreeNode 11 72 9 [1,5,8,3,7,0,4,0,2,0] [] [] t51077 = true := by
  decide +kernel
def t51076 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51076_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,4,0,2,0] [8] [] t51076 = true := by
  decide +kernel
def t26193 : CertTree := (.branch false t51107 [(1,t51108),(2,t51109),(4,t51110),(7,t51111)])
theorem t26193_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,4,0,2,5] [] [] t26193 = true := by
  dsimp only [t26193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51107_ok,t51108_ok,t51109_ok,t51110_ok,t51111_ok]
  decide +kernel
def t26192 : CertTree := (.branch false t51102 [(1,t51103),(2,t51104),(5,t51105),(7,t51106)])
theorem t26192_ok : checkTreeNode 11 72 8 [1,0,0,3,6,0,4,0,2,5] [] [] t26192 = true := by
  dsimp only [t26192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51102_ok,t51103_ok,t51104_ok,t51105_ok,t51106_ok]
  decide +kernel
def t26191 : CertTree := (.branch false t51097 [(1,t51098),(4,t51099),(5,t51100),(7,t51101)])
theorem t26191_ok : checkTreeNode 11 72 8 [1,0,6,3,0,0,4,0,2,5] [] [] t26191 = true := by
  dsimp only [t26191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51097_ok,t51098_ok,t51099_ok,t51100_ok,t51101_ok]
  decide +kernel
def t26190 : CertTree := (.conflictDup 5 7 7 9)
theorem t26190_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,4,7,2,6] [] [] t26190 = true := by
  decide +kernel
def t26189 : CertTree := (.dual 10001 [(313,p 0x2a520e290614828941079a3082),(312,p 0x15290714830a41479a3082),(1875,p 0x842038a1082)] [])
theorem t26189_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,4,0,2,6] [] [] t26189 = true := by
  decide +kernel
def t26188 : CertTree := (.advance 8 10 t51096)
theorem t26188_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,4,0,2,6] [] [] t26188 = true := by
  dsimp only [t26188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51096_ok]
  decide +kernel
def t26187 : CertTree := (.conflictDup 0 2 8 10)
theorem t26187_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,4,0,2,6] [] [] t26187 = true := by
  decide +kernel
def t26186 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t26186_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,4,0,2,6] [7] [] t26186 = true := by
  decide +kernel
def t26185 : CertTree := (.branch false t51091 [(2,t51092),(4,t51093),(7,t51094),(9,t51095)])
theorem t26185_ok : checkTreeNode 11 72 8 [1,6,0,3,0,5,4,0,2,0] [] [] t26185 = true := by
  dsimp only [t26185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51091_ok,t51092_ok,t51093_ok,t51094_ok,t51095_ok]
  decide +kernel
def t26184 : CertTree := (.branch false t51086 [(2,t51087),(4,t51088),(5,t51089),(7,t51090)])
theorem t26184_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,4,0,2,7] [] [] t26184 = true := by
  dsimp only [t26184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51086_ok,t51087_ok,t51088_ok,t51089_ok,t51090_ok]
  decide +kernel
def t26183 : CertTree := (.dual 9 [(1,p 0x15294914a40a51c99e31482c418820c2),(1,p 0x15294914a40d2c529020c6),(1,p 0x1529491a294a)] [])
theorem t26183_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,4,7,2,0] [] [] t26183 = true := by
  decide +kernel
def t26182 : CertTree := (.branch false t51081 [(2,t51082),(4,t51083),(7,t51084),(9,t51085)])
theorem t26182_ok : checkTreeNode 11 72 8 [1,5,0,3,0,7,4,0,2,0] [] [] t26182 = true := by
  dsimp only [t26182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51081_ok,t51082_ok,t51083_ok,t51084_ok,t51085_ok]
  decide +kernel
def t26181 : CertTree := (.branch false t51076 [(2,t51077),(5,t51078),(7,t51079),(9,t51080)])
theorem t26181_ok : checkTreeNode 11 72 8 [1,5,0,3,7,0,4,0,2,0] [] [] t26181 = true := by
  dsimp only [t26181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51076_ok,t51077_ok,t51078_ok,t51079_ok,t51080_ok]
  decide +kernel
def t26180 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t26180_ok : checkTreeNode 11 72 8 [1,5,7,3,0,0,4,0,2,0] [] [] t26180 = true := by
  decide +kernel
def t26179 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t26179_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,4,0,2,0] [7] [] t26179 = true := by
  decide +kernel
def t10720 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t10720_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,4,6,2,5] [] [] t10720 = true := by
  decide +kernel
def t10719 : CertTree := (.advance 8 10 t26193)
theorem t10719_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,4,0,2,5] [] [] t10719 = true := by
  dsimp only [t10719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26193_ok]
  decide +kernel
def t10718 : CertTree := (.advance 8 10 t26192)
theorem t10718_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,4,0,2,5] [] [] t10718 = true := by
  dsimp only [t10718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26192_ok]
  decide +kernel
def t10717 : CertTree := (.advance 8 10 t26191)
theorem t10717_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,4,0,2,5] [] [] t10717 = true := by
  dsimp only [t10717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26191_ok]
  decide +kernel
def t10716 : CertTree := (.conflictDup 0 2 8 10)
theorem t10716_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,4,0,2,5] [] [] t10716 = true := by
  decide +kernel
def t10715 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t10715_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,4,0,2,5] [6] [] t10715 = true := by
  decide +kernel
def t10714 : CertTree := (.branch false t26186 [(1,t26187),(2,t26188),(4,t26189),(7,t26190)])
theorem t10714_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,4,0,2,6] [] [] t10714 = true := by
  dsimp only [t10714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26186_ok,t26187_ok,t26188_ok,t26189_ok,t26190_ok]
  decide +kernel
def t10713 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10713_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,4,6,2,0] [] [] t10713 = true := by
  decide +kernel
def t10712 : CertTree := (.conflictDup 3 5 5 7)
theorem t10712_ok : checkTreeNode 11 72 7 [1,0,0,3,6,5,4,0,2,0] [] [] t10712 = true := by
  decide +kernel
def t10711 : CertTree := (.conflictDup 2 4 5 7)
theorem t10711_ok : checkTreeNode 11 72 7 [1,0,6,3,0,5,4,0,2,0] [] [] t10711 = true := by
  decide +kernel
def t10710 : CertTree := (.advance 0 2 t26185)
theorem t10710_ok : checkTreeNode 11 72 7 [1,6,0,3,0,5,4,0,2,0] [] [] t10710 = true := by
  dsimp only [t10710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26185_ok]
  decide +kernel
def t10709 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10709_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,4,0,2,0] [6] [] t10709 = true := by
  decide +kernel
def t10708 : CertTree := (.conflictDup 3 5 8 10)
theorem t10708_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,4,0,2,6] [] [] t10708 = true := by
  decide +kernel
def t10707 : CertTree := (.conflictDup 3 5 7 9)
theorem t10707_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,4,6,2,0] [] [] t10707 = true := by
  decide +kernel
def t10706 : CertTree := (.dual 9998 [(637,p 0xa94a495290714830a41479a3082),(196,p 0xa94a495290714830a41438e1882),(1128,p 0x54a52438a1082),(294,p 0x1529490a1082)] [])
theorem t10706_ok : checkTreeNode 11 72 7 [1,0,0,3,5,6,4,0,2,0] [] [] t10706 = true := by
  decide +kernel
def t10705 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10705_ok : checkTreeNode 11 72 7 [1,0,6,3,5,0,4,0,2,0] [] [] t10705 = true := by
  decide +kernel
def t10704 : CertTree := (.dual 10000 [(1111,p 0x1529492a520e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t10704_ok : checkTreeNode 11 72 7 [1,6,0,3,5,0,4,0,2,0] [] [] t10704 = true := by
  decide +kernel
def t10703 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t10703_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,4,0,2,0] [6] [] t10703 = true := by
  decide +kernel
def t10702 : CertTree := (.conflictDup 2 4 8 10)
theorem t10702_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,4,0,2,6] [] [] t10702 = true := by
  decide +kernel
def t10701 : CertTree := (.conflictDup 2 4 7 9)
theorem t10701_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,4,6,2,0] [] [] t10701 = true := by
  decide +kernel
def t10700 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10700_ok : checkTreeNode 11 72 7 [1,0,5,3,0,6,4,0,2,0] [] [] t10700 = true := by
  decide +kernel
def t10699 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10699_ok : checkTreeNode 11 72 7 [1,0,5,3,6,0,4,0,2,0] [] [] t10699 = true := by
  decide +kernel
def t10698 : CertTree := (.dual 10 [(1,p 0x54a524992838f3c52902946),(3,p 0xa94a49121071e294a),(2,p 0xa528294a)] [])
theorem t10698_ok : checkTreeNode 11 72 7 [1,6,5,3,0,0,4,0,2,0] [] [] t10698 = true := by
  decide +kernel
def t10697 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t10697_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,4,0,2,0] [6] [] t10697 = true := by
  decide +kernel
def t10696 : CertTree := (.branch false t26179 [(2,t26180),(4,t26181),(5,t26182),(7,t26183),(9,t26184)])
theorem t10696_ok : checkTreeNode 11 72 7 [1,5,0,3,0,0,4,0,2,0] [] [] t10696 = true := by
  dsimp only [t10696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26179_ok,t26180_ok,t26181_ok,t26182_ok,t26183_ok,t26184_ok]
  decide +kernel
def t3382 : CertTree := (.branch false t10715 [(1,t10716),(2,t10717),(4,t10718),(5,t10719),(7,t10720)])
theorem t3382_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,0,2,5] [] [] t3382 = true := by
  dsimp only [t3382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10715_ok,t10716_ok,t10717_ok,t10718_ok,t10719_ok,t10720_ok]
  decide +kernel
def t3381 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t3381_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,5,2,0] [] [] t3381 = true := by
  decide +kernel
def t3380 : CertTree := (.branch false t10709 [(1,t10710),(2,t10711),(4,t10712),(7,t10713),(9,t10714)])
theorem t3380_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,4,0,2,0] [] [] t3380 = true := by
  dsimp only [t3380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10709_ok,t10710_ok,t10711_ok,t10712_ok,t10713_ok,t10714_ok]
  decide +kernel
def t3379 : CertTree := (.branch false t10703 [(1,t10704),(2,t10705),(5,t10706),(7,t10707),(9,t10708)])
theorem t3379_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,4,0,2,0] [] [] t3379 = true := by
  dsimp only [t3379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10703_ok,t10704_ok,t10705_ok,t10706_ok,t10707_ok,t10708_ok]
  decide +kernel
def t3378 : CertTree := (.branch false t10697 [(1,t10698),(4,t10699),(5,t10700),(7,t10701),(9,t10702)])
theorem t3378_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,4,0,2,0] [] [] t3378 = true := by
  dsimp only [t3378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10697_ok,t10698_ok,t10699_ok,t10700_ok,t10701_ok,t10702_ok]
  decide +kernel
def t3377 : CertTree := (.advance 0 2 t10696)
theorem t3377_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,4,0,2,0] [] [] t3377 = true := by
  dsimp only [t3377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10696_ok]
  decide +kernel
def t3376 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t3376_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,0,2,0] [5] [] t3376 = true := by
  decide +kernel
def t747 : CertTree := (.branch false t3376 [(1,t3377),(2,t3378),(4,t3379),(5,t3380),(7,t3381),(9,t3382)])
theorem t747_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,4,0,2,0] [] [] t747 = true := by
  dsimp only [t747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3376_ok,t3377_ok,t3378_ok,t3379_ok,t3380_ok,t3381_ok,t3382_ok]
  decide +kernel
end Pure11L72
