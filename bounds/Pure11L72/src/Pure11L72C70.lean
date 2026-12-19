import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225986 : CertTree := (.conflictDup 1 3 7 10)
theorem t225986_ok : checkTreeNode 11 72 16 [1,5,15,2,8,14,3,9,4,7] [] [] t225986 = true := by
  decide +kernel
def t225985 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225985_ok : checkTreeNode 11 72 16 [1,5,0,2,8,14,3,9,4,7] [15] [] t225985 = true := by
  decide +kernel
def t220608 : CertTree := (.conflictDup 3 6 7 10)
theorem t220608_ok : checkTreeNode 11 72 15 [1,6,10,2,13,8,3,14,4,5] [] [] t220608 = true := by
  decide +kernel
def t220607 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t220607_ok : checkTreeNode 11 72 15 [1,6,10,2,13,8,3,0,4,5] [14] [] t220607 = true := by
  decide +kernel
def t220606 : CertTree := (.branch false t225985 [(2,t225986)])
theorem t220606_ok : checkTreeNode 11 72 15 [1,5,0,2,8,14,3,9,4,7] [] [] t220606 = true := by
  dsimp only [t220606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225985_ok,t225986_ok]
  decide +kernel
def t220605 : CertTree := (.conflictDup 0 3 7 10)
theorem t220605_ok : checkTreeNode 11 72 15 [1,5,14,2,8,0,3,9,4,7] [] [] t220605 = true := by
  decide +kernel
def t220604 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220604_ok : checkTreeNode 11 72 15 [1,5,0,2,8,0,3,9,4,7] [14] [] t220604 = true := by
  decide +kernel
def t208377 : CertTree := (.conflictDup 1 3 7 9)
theorem t208377_ok : checkTreeNode 11 72 14 [1,11,6,2,0,7,3,13,4,5] [] [] t208377 = true := by
  decide +kernel
def t208376 : CertTree := (.conflictDup 0 4 4 6)
theorem t208376_ok : checkTreeNode 11 72 14 [1,11,6,2,13,7,3,0,4,5] [] [] t208376 = true := by
  decide +kernel
def t208375 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208375_ok : checkTreeNode 11 72 14 [1,11,6,2,0,7,3,0,4,5] [13] [] t208375 = true := by
  decide +kernel
def t208374 : CertTree := (.conflictDup 3 6 6 9)
theorem t208374_ok : checkTreeNode 11 72 14 [1,6,0,2,10,8,3,13,4,5] [] [] t208374 = true := by
  decide +kernel
def t208373 : CertTree := (.conflictDup 1 4 4 7)
theorem t208373_ok : checkTreeNode 11 72 14 [1,6,13,2,10,8,3,0,4,5] [] [] t208373 = true := by
  decide +kernel
def t208372 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208372_ok : checkTreeNode 11 72 14 [1,6,0,2,10,8,3,0,4,5] [13] [] t208372 = true := by
  decide +kernel
def t208371 : CertTree := (.conflictDup 0 3 7 9)
theorem t208371_ok : checkTreeNode 11 72 14 [1,6,10,2,0,8,3,13,4,5] [] [] t208371 = true := by
  decide +kernel
def t208370 : CertTree := (.branch false t220607 [(7,t220608)])
theorem t208370_ok : checkTreeNode 11 72 14 [1,6,10,2,13,8,3,0,4,5] [] [] t208370 = true := by
  dsimp only [t208370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220607_ok,t220608_ok]
  decide +kernel
def t208369 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208369_ok : checkTreeNode 11 72 14 [1,6,10,2,0,8,3,0,4,5] [13] [] t208369 = true := by
  decide +kernel
def t208368 : CertTree := (.branch false t220604 [(2,t220605),(5,t220606)])
theorem t208368_ok : checkTreeNode 11 72 14 [1,5,0,2,8,0,3,9,4,7] [] [] t208368 = true := by
  dsimp only [t208368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220604_ok,t220605_ok,t220606_ok]
  decide +kernel
def t208367 : CertTree := (.conflictDup 4 6 7 9)
theorem t208367_ok : checkTreeNode 11 72 14 [1,5,0,2,8,9,3,13,4,7] [] [] t208367 = true := by
  decide +kernel
def t208366 : CertTree := (.conflictDup 1 4 4 7)
theorem t208366_ok : checkTreeNode 11 72 14 [1,5,13,2,8,9,3,0,4,7] [] [] t208366 = true := by
  decide +kernel
def t208365 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208365_ok : checkTreeNode 11 72 14 [1,5,0,2,8,9,3,0,4,7] [13] [] t208365 = true := by
  decide +kernel
def t208364 : CertTree := (.conflictDup 0 3 7 9)
theorem t208364_ok : checkTreeNode 11 72 14 [1,8,10,2,0,4,3,13,6,5] [] [] t208364 = true := by
  decide +kernel
def t208363 : CertTree := (.conflictDup 1 4 4 7)
theorem t208363_ok : checkTreeNode 11 72 14 [1,8,10,2,13,4,3,0,6,5] [] [] t208363 = true := by
  decide +kernel
def t208362 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208362_ok : checkTreeNode 11 72 14 [1,8,10,2,0,4,3,0,6,5] [13] [] t208362 = true := by
  decide +kernel
def t208361 : CertTree := (.conflictDup 1 3 7 9)
theorem t208361_ok : checkTreeNode 11 72 14 [1,8,10,2,0,4,3,13,5,6] [] [] t208361 = true := by
  decide +kernel
def t208360 : CertTree := (.conflictDup 1 4 4 7)
theorem t208360_ok : checkTreeNode 11 72 14 [1,8,10,2,13,4,3,0,5,6] [] [] t208360 = true := by
  decide +kernel
def t208359 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208359_ok : checkTreeNode 11 72 14 [1,8,10,2,0,4,3,0,5,6] [13] [] t208359 = true := by
  decide +kernel
def t185249 : CertTree := (.branch false t208375 [(4,t208376),(7,t208377)])
theorem t185249_ok : checkTreeNode 11 72 13 [1,11,6,2,0,7,3,0,4,5] [] [] t185249 = true := by
  dsimp only [t185249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208375_ok,t208376_ok,t208377_ok]
  decide +kernel
def t185248 : CertTree := (.branch false t208372 [(2,t208373),(7,t208374)])
theorem t185248_ok : checkTreeNode 11 72 13 [1,6,0,2,10,8,3,0,4,5] [] [] t185248 = true := by
  dsimp only [t185248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208372_ok,t208373_ok,t208374_ok]
  decide +kernel
def t185247 : CertTree := (.branch false t208369 [(4,t208370),(7,t208371)])
theorem t185247_ok : checkTreeNode 11 72 13 [1,6,10,2,0,8,3,0,4,5] [] [] t185247 = true := by
  dsimp only [t185247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208369_ok,t208370_ok,t208371_ok]
  decide +kernel
def t185246 : CertTree := (.conflictDup 4 6 7 10)
theorem t185246_ok : checkTreeNode 11 72 13 [1,6,0,2,8,12,3,11,4,5] [] [] t185246 = true := by
  decide +kernel
def t185245 : CertTree := (.conflictDup 1 4 7 10)
theorem t185245_ok : checkTreeNode 11 72 13 [1,6,12,2,8,0,3,11,4,5] [] [] t185245 = true := by
  decide +kernel
def t185244 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185244_ok : checkTreeNode 11 72 13 [1,6,0,2,8,0,3,11,4,5] [12] [] t185244 = true := by
  decide +kernel
def t185243 : CertTree := (.conflictDup 3 6 7 10)
theorem t185243_ok : checkTreeNode 11 72 13 [1,6,0,2,8,11,3,12,4,5] [] [] t185243 = true := by
  decide +kernel
def t185242 : CertTree := (.conflictDup 2 4 5 7)
theorem t185242_ok : checkTreeNode 11 72 13 [1,6,12,2,8,11,3,0,4,5] [] [] t185242 = true := by
  decide +kernel
def t185241 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185241_ok : checkTreeNode 11 72 13 [1,6,0,2,8,11,3,0,4,5] [12] [] t185241 = true := by
  decide +kernel
def t185240 : CertTree := (.conflictDup 5 7 7 9)
theorem t185240_ok : checkTreeNode 11 72 13 [1,8,0,2,5,12,3,11,4,6] [] [] t185240 = true := by
  decide +kernel
def t185239 : CertTree := (.conflictDup 0 3 7 10)
theorem t185239_ok : checkTreeNode 11 72 13 [1,8,12,2,5,0,3,11,4,6] [] [] t185239 = true := by
  decide +kernel
def t185238 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185238_ok : checkTreeNode 11 72 13 [1,8,0,2,5,0,3,11,4,6] [12] [] t185238 = true := by
  decide +kernel
def t185237 : CertTree := (.conflictDup 4 6 7 9)
theorem t185237_ok : checkTreeNode 11 72 13 [1,8,0,2,5,11,3,12,4,6] [] [] t185237 = true := by
  decide +kernel
def t185236 : CertTree := (.conflictDup 2 4 5 7)
theorem t185236_ok : checkTreeNode 11 72 13 [1,8,12,2,5,11,3,0,4,6] [] [] t185236 = true := by
  decide +kernel
def t185235 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185235_ok : checkTreeNode 11 72 13 [1,8,0,2,5,11,3,0,4,6] [12] [] t185235 = true := by
  decide +kernel
def t185234 : CertTree := (.advance 7 9 t208368)
theorem t185234_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,3,9,4,7] [] [] t185234 = true := by
  dsimp only [t185234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208368_ok]
  decide +kernel
def t185233 : CertTree := (.branch false t208365 [(2,t208366),(7,t208367)])
theorem t185233_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,3,0,4,7] [] [] t185233 = true := by
  dsimp only [t185233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208365_ok,t208366_ok,t208367_ok]
  decide +kernel
def t185232 : CertTree := (.branch false t208362 [(4,t208363),(7,t208364)])
theorem t185232_ok : checkTreeNode 11 72 13 [1,8,10,2,0,4,3,0,6,5] [] [] t185232 = true := by
  dsimp only [t185232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208362_ok,t208363_ok,t208364_ok]
  decide +kernel
def t185231 : CertTree := (.branch false t208359 [(4,t208360),(7,t208361)])
theorem t185231_ok : checkTreeNode 11 72 13 [1,8,10,2,0,4,3,0,5,6] [] [] t185231 = true := by
  dsimp only [t185231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208359_ok,t208360_ok,t208361_ok]
  decide +kernel
def t153447 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t153447_ok : checkTreeNode 11 72 12 [1,0,6,2,0,7,3,11,4,5] [] [] t153447 = true := by
  decide +kernel
def t153446 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t153446_ok : checkTreeNode 11 72 12 [1,0,6,2,11,7,3,0,4,5] [] [] t153446 = true := by
  decide +kernel
def t153445 : CertTree := (.advance 0 2 t185249)
theorem t153445_ok : checkTreeNode 11 72 12 [1,11,6,2,0,7,3,0,4,5] [] [] t153445 = true := by
  dsimp only [t153445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185249_ok]
  decide +kernel
def t153444 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153444_ok : checkTreeNode 11 72 12 [1,0,6,2,0,7,3,0,4,5] [11] [] t153444 = true := by
  decide +kernel
def t153443 : CertTree := (.advance 3 5 t185248)
theorem t153443_ok : checkTreeNode 11 72 12 [1,6,0,2,10,8,3,0,4,5] [] [] t153443 = true := by
  dsimp only [t153443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185248_ok]
  decide +kernel
def t153442 : CertTree := (.advance 2 4 t185247)
theorem t153442_ok : checkTreeNode 11 72 12 [1,6,10,2,0,8,3,0,4,5] [] [] t153442 = true := by
  dsimp only [t153442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185247_ok]
  decide +kernel
def t153441 : CertTree := (.branch false t185244 [(2,t185245),(5,t185246)])
theorem t153441_ok : checkTreeNode 11 72 12 [1,6,0,2,8,0,3,11,4,5] [] [] t153441 = true := by
  dsimp only [t153441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185244_ok,t185245_ok,t185246_ok]
  decide +kernel
def t153440 : CertTree := (.branch false t185241 [(2,t185242),(7,t185243)])
theorem t153440_ok : checkTreeNode 11 72 12 [1,6,0,2,8,11,3,0,4,5] [] [] t153440 = true := by
  dsimp only [t153440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185241_ok,t185242_ok,t185243_ok]
  decide +kernel
def t153439 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t153439_ok : checkTreeNode 11 72 12 [1,6,11,2,8,0,3,0,4,5] [] [] t153439 = true := by
  decide +kernel
def t153438 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153438_ok : checkTreeNode 11 72 12 [1,6,0,2,8,0,3,0,4,5] [11] [] t153438 = true := by
  decide +kernel
def t153437 : CertTree := (.branch false t185238 [(2,t185239),(5,t185240)])
theorem t153437_ok : checkTreeNode 11 72 12 [1,8,0,2,5,0,3,11,4,6] [] [] t153437 = true := by
  dsimp only [t153437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185238_ok,t185239_ok,t185240_ok]
  decide +kernel
def t153436 : CertTree := (.branch false t185235 [(2,t185236),(7,t185237)])
theorem t153436_ok : checkTreeNode 11 72 12 [1,8,0,2,5,11,3,0,4,6] [] [] t153436 = true := by
  dsimp only [t153436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185235_ok,t185236_ok,t185237_ok]
  decide +kernel
def t153435 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153435_ok : checkTreeNode 11 72 12 [1,8,11,2,5,0,3,0,4,6] [] [] t153435 = true := by
  decide +kernel
def t153434 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153434_ok : checkTreeNode 11 72 12 [1,8,0,2,5,0,3,0,4,6] [11] [] t153434 = true := by
  decide +kernel
def t153433 : CertTree := (.advance 6 8 t185234)
theorem t153433_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,3,9,4,7] [] [] t153433 = true := by
  dsimp only [t153433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185234_ok]
  decide +kernel
def t153432 : CertTree := (.advance 5 7 t185233)
theorem t153432_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,3,0,4,7] [] [] t153432 = true := by
  dsimp only [t153432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185233_ok]
  decide +kernel
def t153431 : CertTree := (.advance 2 4 t185232)
theorem t153431_ok : checkTreeNode 11 72 12 [1,8,10,2,0,4,3,0,6,5] [] [] t153431 = true := by
  dsimp only [t153431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185232_ok]
  decide +kernel
def t153430 : CertTree := (.advance 2 4 t185231)
theorem t153430_ok : checkTreeNode 11 72 12 [1,8,10,2,0,4,3,0,5,6] [] [] t153430 = true := by
  dsimp only [t153430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185231_ok]
  decide +kernel
def t115614 : CertTree := (.branch false t153444 [(1,t153445),(4,t153446),(7,t153447)])
theorem t115614_ok : checkTreeNode 11 72 11 [1,0,6,2,0,7,3,0,4,5] [] [] t115614 = true := by
  dsimp only [t115614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153444_ok,t153445_ok,t153446_ok,t153447_ok]
  decide +kernel
def t115613 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t115613_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,3,8,4,5] [] [] t115613 = true := by
  decide +kernel
def t115612 : CertTree := (.conflictDup 3 5 7 9)
theorem t115612_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,3,8,4,5] [] [] t115612 = true := by
  decide +kernel
def t115611 : CertTree := (.conflictDup 0 3 7 10)
theorem t115611_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,3,8,4,5] [] [] t115611 = true := by
  decide +kernel
def t115610 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115610_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,3,8,4,5] [10] [] t115610 = true := by
  decide +kernel
def t115609 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t115609_ok : checkTreeNode 11 72 11 [1,6,0,2,0,8,3,10,4,5] [] [] t115609 = true := by
  decide +kernel
def t115608 : CertTree := (.advance 5 7 t153443)
theorem t115608_ok : checkTreeNode 11 72 11 [1,6,0,2,10,8,3,0,4,5] [] [] t115608 = true := by
  dsimp only [t115608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153443_ok]
  decide +kernel
def t115607 : CertTree := (.advance 5 7 t153442)
theorem t115607_ok : checkTreeNode 11 72 11 [1,6,10,2,0,8,3,0,4,5] [] [] t115607 = true := by
  dsimp only [t115607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153442_ok]
  decide +kernel
def t115606 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115606_ok : checkTreeNode 11 72 11 [1,6,0,2,0,8,3,0,4,5] [10] [] t115606 = true := by
  decide +kernel
def t115605 : CertTree := (.branch false t153438 [(2,t153439),(5,t153440),(7,t153441)])
theorem t115605_ok : checkTreeNode 11 72 11 [1,6,0,2,8,0,3,0,4,5] [] [] t115605 = true := by
  dsimp only [t115605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153438_ok,t153439_ok,t153440_ok,t153441_ok]
  decide +kernel
def t115604 : CertTree := (.branch false t153434 [(2,t153435),(5,t153436),(7,t153437)])
theorem t115604_ok : checkTreeNode 11 72 11 [1,8,0,2,5,0,3,0,4,6] [] [] t115604 = true := by
  dsimp only [t115604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153434_ok,t153435_ok,t153436_ok,t153437_ok]
  decide +kernel
def t115603 : CertTree := (.advance 8 10 t153433)
theorem t115603_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,3,9,4,7] [] [] t115603 = true := by
  dsimp only [t115603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153433_ok]
  decide +kernel
def t115602 : CertTree := (.advance 8 10 t153432)
theorem t115602_ok : checkTreeNode 11 72 11 [1,5,0,2,8,9,3,0,4,7] [] [] t115602 = true := by
  dsimp only [t115602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153432_ok]
  decide +kernel
def t115601 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t115601_ok : checkTreeNode 11 72 11 [1,8,0,2,0,4,3,10,6,5] [] [] t115601 = true := by
  decide +kernel
def t115600 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t115600_ok : checkTreeNode 11 72 11 [1,8,0,2,10,4,3,0,6,5] [] [] t115600 = true := by
  decide +kernel
def t115599 : CertTree := (.advance 8 10 t153431)
theorem t115599_ok : checkTreeNode 11 72 11 [1,8,10,2,0,4,3,0,6,5] [] [] t115599 = true := by
  dsimp only [t115599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153431_ok]
  decide +kernel
def t115598 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115598_ok : checkTreeNode 11 72 11 [1,8,0,2,0,4,3,0,6,5] [10] [] t115598 = true := by
  decide +kernel
def t115597 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t115597_ok : checkTreeNode 11 72 11 [1,8,0,2,0,4,3,10,5,6] [] [] t115597 = true := by
  decide +kernel
def t115596 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t115596_ok : checkTreeNode 11 72 11 [1,8,0,2,10,4,3,0,5,6] [] [] t115596 = true := by
  decide +kernel
def t115595 : CertTree := (.advance 8 10 t153430)
theorem t115595_ok : checkTreeNode 11 72 11 [1,8,10,2,0,4,3,0,5,6] [] [] t115595 = true := by
  dsimp only [t115595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153430_ok]
  decide +kernel
def t115594 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115594_ok : checkTreeNode 11 72 11 [1,8,0,2,0,4,3,0,5,6] [10] [] t115594 = true := by
  decide +kernel
def t77144 : CertTree := (.advance 5 7 t115614)
theorem t77144_ok : checkTreeNode 11 72 10 [1,0,6,2,0,7,3,0,4,5] [] [] t77144 = true := by
  dsimp only [t77144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115614_ok]
  decide +kernel
def t77143 : CertTree := (.branch false t115610 [(2,t115611),(4,t115612),(5,t115613)])
theorem t77143_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,3,8,4,5] [] [] t77143 = true := by
  dsimp only [t77143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115610_ok,t115611_ok,t115612_ok,t115613_ok]
  decide +kernel
def t77142 : CertTree := (.branch false t115606 [(2,t115607),(4,t115608),(7,t115609)])
theorem t77142_ok : checkTreeNode 11 72 10 [1,6,0,2,0,8,3,0,4,5] [] [] t77142 = true := by
  dsimp only [t77142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115606_ok,t115607_ok,t115608_ok,t115609_ok]
  decide +kernel
def t77141 : CertTree := (.advance 3 5 t115605)
theorem t77141_ok : checkTreeNode 11 72 10 [1,6,0,2,8,0,3,0,4,5] [] [] t77141 = true := by
  dsimp only [t77141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115605_ok]
  decide +kernel
def t77140 : CertTree := (.conflictDup 5 7 7 9)
theorem t77140_ok : checkTreeNode 11 72 10 [1,0,0,2,5,9,3,8,4,6] [] [] t77140 = true := by
  decide +kernel
def t77139 : CertTree := (.conflictDup 2 4 6 8)
theorem t77139_ok : checkTreeNode 11 72 10 [1,0,9,2,5,0,3,8,4,6] [] [] t77139 = true := by
  decide +kernel
def t77138 : CertTree := (.conflictDup 0 2 8 10)
theorem t77138_ok : checkTreeNode 11 72 10 [1,9,0,2,5,0,3,8,4,6] [] [] t77138 = true := by
  decide +kernel
def t77137 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77137_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,3,8,4,6] [9] [] t77137 = true := by
  decide +kernel
def t77136 : CertTree := (.advance 8 10 t115604)
theorem t77136_ok : checkTreeNode 11 72 10 [1,8,0,2,5,0,3,0,4,6] [] [] t77136 = true := by
  dsimp only [t77136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115604_ok]
  decide +kernel
def t77135 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77135_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,3,9,4,6] [] [] t77135 = true := by
  decide +kernel
def t77134 : CertTree := (.conflictDup 3 5 5 7)
theorem t77134_ok : checkTreeNode 11 72 10 [1,0,5,2,9,8,3,0,4,6] [] [] t77134 = true := by
  decide +kernel
def t77133 : CertTree := (.conflictDup 0 2 8 10)
theorem t77133_ok : checkTreeNode 11 72 10 [1,9,5,2,0,8,3,0,4,6] [] [] t77133 = true := by
  decide +kernel
def t77132 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77132_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,3,0,4,6] [9] [] t77132 = true := by
  decide +kernel
def t77131 : CertTree := (.advance 3 5 t115603)
theorem t77131_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,3,9,4,7] [] [] t77131 = true := by
  dsimp only [t77131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115603_ok]
  decide +kernel
def t77130 : CertTree := (.advance 3 5 t115602)
theorem t77130_ok : checkTreeNode 11 72 10 [1,5,0,2,8,9,3,0,4,7] [] [] t77130 = true := by
  dsimp only [t77130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115602_ok]
  decide +kernel
def t77129 : CertTree := (.conflictDup 2 4 8 10)
theorem t77129_ok : checkTreeNode 11 72 10 [1,5,9,2,8,0,3,0,4,7] [] [] t77129 = true := by
  decide +kernel
def t77128 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t77128_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,3,0,4,7] [9] [] t77128 = true := by
  decide +kernel
def t77127 : CertTree := (.conflictDup 6 8 8 10)
theorem t77127_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,3,9,4,8] [] [] t77127 = true := by
  decide +kernel
def t77126 : CertTree := (.dual 9998 [(345,p 0x1529071483094144a083c718838c2),(689,p 0x54a41c4a0c2c418820c2)] [])
theorem t77126_ok : checkTreeNode 11 72 10 [1,5,0,2,9,7,3,0,4,8] [] [] t77126 = true := by
  decide +kernel
def t77125 : CertTree := (.dual 5 [(1,p 0x132107162948),(1,p 0x2108162948),(1,p 0x8420294a)] [])
theorem t77125_ok : checkTreeNode 11 72 10 [1,5,9,2,0,7,3,0,4,8] [] [] t77125 = true := by
  decide +kernel
def t77124 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77124_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,3,0,4,8] [9] [] t77124 = true := by
  decide +kernel
def t77123 : CertTree := (.branch false t115598 [(2,t115599),(4,t115600),(7,t115601)])
theorem t77123_ok : checkTreeNode 11 72 10 [1,8,0,2,0,4,3,0,6,5] [] [] t77123 = true := by
  dsimp only [t77123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115598_ok,t115599_ok,t115600_ok,t115601_ok]
  decide +kernel
def t77122 : CertTree := (.branch false t115594 [(2,t115595),(4,t115596),(7,t115597)])
theorem t77122_ok : checkTreeNode 11 72 10 [1,8,0,2,0,4,3,0,5,6] [] [] t77122 = true := by
  dsimp only [t77122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115594_ok,t115595_ok,t115596_ok,t115597_ok]
  decide +kernel
def t44040 : CertTree := (.advance 8 10 t77144)
theorem t44040_ok : checkTreeNode 11 72 9 [1,0,6,2,0,7,3,0,4,5] [] [] t44040 = true := by
  dsimp only [t44040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77144_ok]
  decide +kernel
def t44039 : CertTree := (.advance 8 10 t77143)
theorem t44039_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,3,8,4,5] [] [] t44039 = true := by
  dsimp only [t44039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77143_ok]
  decide +kernel
def t44038 : CertTree := (.advance 8 10 t77142)
theorem t44038_ok : checkTreeNode 11 72 9 [1,6,0,2,0,8,3,0,4,5] [] [] t44038 = true := by
  dsimp only [t44038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77142_ok]
  decide +kernel
def t44037 : CertTree := (.advance 8 10 t77141)
theorem t44037_ok : checkTreeNode 11 72 9 [1,6,0,2,8,0,3,0,4,5] [] [] t44037 = true := by
  dsimp only [t44037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77141_ok]
  decide +kernel
def t44036 : CertTree := (.dual 10001 [(1667,p 0x4c941c7962948),(3333,p 0x84207962948)] [])
theorem t44036_ok : checkTreeNode 11 72 9 [1,6,8,2,0,0,3,0,4,5] [] [] t44036 = true := by
  decide +kernel
def t44035 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t44035_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,3,0,4,5] [8] [] t44035 = true := by
  decide +kernel
def t44034 : CertTree := (.branch false t77137 [(1,t77138),(2,t77139),(5,t77140)])
theorem t44034_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,3,8,4,6] [] [] t44034 = true := by
  dsimp only [t44034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77137_ok,t77138_ok,t77139_ok,t77140_ok]
  decide +kernel
def t44033 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t44033_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,3,0,4,6] [] [] t44033 = true := by
  decide +kernel
def t44032 : CertTree := (.conflictDup 2 4 8 10)
theorem t44032_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,3,0,4,6] [] [] t44032 = true := by
  decide +kernel
def t44031 : CertTree := (.advance 0 2 t77136)
theorem t44031_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,3,0,4,6] [] [] t44031 = true := by
  dsimp only [t44031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77136_ok]
  decide +kernel
def t44030 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t44030_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,3,0,4,6] [8] [] t44030 = true := by
  decide +kernel
def t44029 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t44029_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,3,8,4,6] [] [] t44029 = true := by
  decide +kernel
def t44028 : CertTree := (.branch false t77132 [(1,t77133),(4,t77134),(7,t77135)])
theorem t44028_ok : checkTreeNode 11 72 9 [1,0,5,2,0,8,3,0,4,6] [] [] t44028 = true := by
  dsimp only [t44028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77132_ok,t77133_ok,t77134_ok,t77135_ok]
  decide +kernel
def t44027 : CertTree := (.conflictDup 3 5 8 10)
theorem t44027_ok : checkTreeNode 11 72 9 [1,0,5,2,8,0,3,0,4,6] [] [] t44027 = true := by
  decide +kernel
def t44026 : CertTree := (.dual 3 [(1,p 0x4c841c79a2948)] [])
theorem t44026_ok : checkTreeNode 11 72 9 [1,8,5,2,0,0,3,0,4,6] [] [] t44026 = true := by
  decide +kernel
def t44025 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t44025_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,3,0,4,6] [8] [] t44025 = true := by
  decide +kernel
def t44024 : CertTree := (.conflictDup 6 8 8 10)
theorem t44024_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,3,8,4,7] [] [] t44024 = true := by
  decide +kernel
def t44023 : CertTree := (.conflictDup 5 7 8 10)
theorem t44023_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,3,0,4,7] [] [] t44023 = true := by
  decide +kernel
def t44022 : CertTree := (.branch false t77128 [(2,t77129),(5,t77130),(7,t77131)])
theorem t44022_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,3,0,4,7] [] [] t44022 = true := by
  dsimp only [t44022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77128_ok,t77129_ok,t77130_ok,t77131_ok]
  decide +kernel
def t44021 : CertTree := (.dual 3 [(1,p 0x4c841c79a2948)] [])
theorem t44021_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,3,0,4,7] [] [] t44021 = true := by
  decide +kernel
def t44020 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44020_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,3,0,4,7] [8] [] t44020 = true := by
  decide +kernel
def t44019 : CertTree := (.branch false t77124 [(2,t77125),(4,t77126),(7,t77127)])
theorem t44019_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,3,0,4,8] [] [] t44019 = true := by
  dsimp only [t44019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77124_ok,t77125_ok,t77126_ok,t77127_ok]
  decide +kernel
def t44018 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44018_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,3,8,4,0] [] [] t44018 = true := by
  decide +kernel
def t44017 : CertTree := (.conflictDup 3 5 5 7)
theorem t44017_ok : checkTreeNode 11 72 9 [1,5,0,2,8,7,3,0,4,0] [] [] t44017 = true := by
  decide +kernel
def t44016 : CertTree := (.conflictDup 2 4 5 7)
theorem t44016_ok : checkTreeNode 11 72 9 [1,5,8,2,0,7,3,0,4,0] [] [] t44016 = true := by
  decide +kernel
def t44015 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t44015_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,3,0,4,0] [8] [] t44015 = true := by
  decide +kernel
def t44014 : CertTree := (.conflictDup 6 8 8 10)
theorem t44014_ok : checkTreeNode 11 72 9 [1,0,0,2,0,4,3,8,6,5] [] [] t44014 = true := by
  decide +kernel
def t44013 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t44013_ok : checkTreeNode 11 72 9 [1,0,0,2,8,4,3,0,6,5] [] [] t44013 = true := by
  decide +kernel
def t44012 : CertTree := (.dual 9998 [(588,p 0x2a520e29061e39481ca3122082),(588,p 0x2a520e25061e394818a3122082),(1471,p 0xa1082)] [])
theorem t44012_ok : checkTreeNode 11 72 9 [1,0,8,2,0,4,3,0,6,5] [] [] t44012 = true := by
  decide +kernel
def t44011 : CertTree := (.advance 0 2 t77123)
theorem t44011_ok : checkTreeNode 11 72 9 [1,8,0,2,0,4,3,0,6,5] [] [] t44011 = true := by
  dsimp only [t44011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77123_ok]
  decide +kernel
def t44010 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t44010_ok : checkTreeNode 11 72 9 [1,0,0,2,0,4,3,0,6,5] [8] [] t44010 = true := by
  decide +kernel
def t44009 : CertTree := (.conflictDup 6 8 8 10)
theorem t44009_ok : checkTreeNode 11 72 9 [1,0,0,2,0,4,3,8,5,6] [] [] t44009 = true := by
  decide +kernel
def t44008 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t44008_ok : checkTreeNode 11 72 9 [1,0,0,2,8,4,3,0,5,6] [] [] t44008 = true := by
  decide +kernel
def t44007 : CertTree := (.dual 9998 [(588,p 0x2a520e29061e39481ca3122082),(588,p 0x2a520e25061e394818a3122082),(1471,p 0xa1082)] [])
theorem t44007_ok : checkTreeNode 11 72 9 [1,0,8,2,0,4,3,0,5,6] [] [] t44007 = true := by
  decide +kernel
def t44006 : CertTree := (.advance 0 2 t77122)
theorem t44006_ok : checkTreeNode 11 72 9 [1,8,0,2,0,4,3,0,5,6] [] [] t44006 = true := by
  dsimp only [t44006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77122_ok]
  decide +kernel
def t44005 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t44005_ok : checkTreeNode 11 72 9 [1,0,0,2,0,4,3,0,5,6] [8] [] t44005 = true := by
  decide +kernel
def t21529 : CertTree := (.dual 2 [(1,p 0x731848a1082)] [])
theorem t21529_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,3,7,4,5] [] [] t21529 = true := by
  decide +kernel
def t21528 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t21528_ok : checkTreeNode 11 72 8 [1,0,0,2,6,7,3,0,4,5] [] [] t21528 = true := by
  decide +kernel
def t21527 : CertTree := (.conflictDup 2 4 8 10)
theorem t21527_ok : checkTreeNode 11 72 8 [1,0,7,2,6,0,3,0,4,5] [] [] t21527 = true := by
  decide +kernel
def t21526 : CertTree := (.conflictDup 0 2 3 5)
theorem t21526_ok : checkTreeNode 11 72 8 [1,7,0,2,6,0,3,0,4,5] [] [] t21526 = true := by
  decide +kernel
def t21525 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t21525_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,3,0,4,5] [7] [] t21525 = true := by
  decide +kernel
def t21524 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t21524_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,3,7,4,5] [] [] t21524 = true := by
  decide +kernel
def t21523 : CertTree := (.advance 2 4 t44040)
theorem t21523_ok : checkTreeNode 11 72 8 [1,0,6,2,0,7,3,0,4,5] [] [] t21523 = true := by
  dsimp only [t21523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44040_ok]
  decide +kernel
def t21522 : CertTree := (.conflictDup 3 5 8 10)
theorem t21522_ok : checkTreeNode 11 72 8 [1,0,6,2,7,0,3,0,4,5] [] [] t21522 = true := by
  decide +kernel
def t21521 : CertTree := (.conflictDup 0 2 2 4)
theorem t21521_ok : checkTreeNode 11 72 8 [1,7,6,2,0,0,3,0,4,5] [] [] t21521 = true := by
  decide +kernel
def t21520 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t21520_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,3,0,4,5] [7] [] t21520 = true := by
  decide +kernel
def t21519 : CertTree := (.branch false t44035 [(2,t44036),(4,t44037),(5,t44038),(7,t44039)])
theorem t21519_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,3,0,4,5] [] [] t21519 = true := by
  dsimp only [t21519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44035_ok,t44036_ok,t44037_ok,t44038_ok,t44039_ok]
  decide +kernel
def t21518 : CertTree := (.conflictDup 6 8 8 10)
theorem t21518_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,3,7,4,6] [] [] t21518 = true := by
  decide +kernel
def t21517 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t21517_ok : checkTreeNode 11 72 8 [1,0,0,2,7,5,3,0,4,6] [] [] t21517 = true := by
  decide +kernel
def t21516 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394818a3122082),(1,p 0xa1082)] [])
theorem t21516_ok : checkTreeNode 11 72 8 [1,0,7,2,0,5,3,0,4,6] [] [] t21516 = true := by
  decide +kernel
def t21515 : CertTree := (.conflictDup 0 2 5 7)
theorem t21515_ok : checkTreeNode 11 72 8 [1,7,0,2,0,5,3,0,4,6] [] [] t21515 = true := by
  decide +kernel
def t21514 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t21514_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,3,0,4,6] [7] [] t21514 = true := by
  decide +kernel
def t21513 : CertTree := (.branch false t44030 [(1,t44031),(2,t44032),(5,t44033),(7,t44034)])
theorem t21513_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,3,0,4,6] [] [] t21513 = true := by
  dsimp only [t21513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44030_ok,t44031_ok,t44032_ok,t44033_ok,t44034_ok]
  decide +kernel
def t21512 : CertTree := (.branch false t44025 [(1,t44026),(4,t44027),(5,t44028),(7,t44029)])
theorem t21512_ok : checkTreeNode 11 72 8 [1,0,5,2,0,0,3,0,4,6] [] [] t21512 = true := by
  dsimp only [t21512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44025_ok,t44026_ok,t44027_ok,t44028_ok,t44029_ok]
  decide +kernel
def t21511 : CertTree := (.branch false t44020 [(2,t44021),(4,t44022),(5,t44023),(7,t44024)])
theorem t21511_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,3,0,4,7] [] [] t21511 = true := by
  dsimp only [t21511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44020_ok,t44021_ok,t44022_ok,t44023_ok,t44024_ok]
  decide +kernel
def t21510 : CertTree := (.dual 10002 [(1176,p 0x15294914a40a51c99e39482c418820c2),(295,p 0x15294914a40a51c796294824418820c2),(588,p 0x152949162948)] [])
theorem t21510_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,3,7,4,0] [] [] t21510 = true := by
  decide +kernel
def t21509 : CertTree := (.branch false t44015 [(2,t44016),(4,t44017),(7,t44018),(9,t44019)])
theorem t21509_ok : checkTreeNode 11 72 8 [1,5,0,2,0,7,3,0,4,0] [] [] t21509 = true := by
  dsimp only [t21509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44015_ok,t44016_ok,t44017_ok,t44018_ok,t44019_ok]
  decide +kernel
def t21508 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t21508_ok : checkTreeNode 11 72 8 [1,5,0,2,7,0,3,0,4,0] [] [] t21508 = true := by
  decide +kernel
def t21507 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t21507_ok : checkTreeNode 11 72 8 [1,5,7,2,0,0,3,0,4,0] [] [] t21507 = true := by
  decide +kernel
def t21506 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t21506_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,3,0,4,0] [7] [] t21506 = true := by
  decide +kernel
def t21505 : CertTree := (.branch false t44010 [(1,t44011),(2,t44012),(4,t44013),(7,t44014)])
theorem t21505_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,3,0,6,5] [] [] t21505 = true := by
  dsimp only [t21505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44010_ok,t44011_ok,t44012_ok,t44013_ok,t44014_ok]
  decide +kernel
def t21504 : CertTree := (.branch false t44005 [(1,t44006),(2,t44007),(4,t44008),(7,t44009)])
theorem t21504_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,3,0,5,6] [] [] t21504 = true := by
  dsimp only [t21504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44005_ok,t44006_ok,t44007_ok,t44008_ok,t44009_ok]
  decide +kernel
def t8040 : CertTree := (.conflictDup 6 8 8 10)
theorem t8040_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,3,6,4,5] [] [] t8040 = true := by
  decide +kernel
def t8039 : CertTree := (.conflictDup 5 7 8 10)
theorem t8039_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,3,0,4,5] [] [] t8039 = true := by
  decide +kernel
def t8038 : CertTree := (.branch false t21525 [(1,t21526),(2,t21527),(5,t21528),(7,t21529)])
theorem t8038_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,3,0,4,5] [] [] t8038 = true := by
  dsimp only [t8038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21525_ok,t21526_ok,t21527_ok,t21528_ok,t21529_ok]
  decide +kernel
def t8037 : CertTree := (.branch false t21520 [(1,t21521),(4,t21522),(5,t21523),(7,t21524)])
theorem t8037_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,3,0,4,5] [] [] t8037 = true := by
  dsimp only [t8037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21520_ok,t21521_ok,t21522_ok,t21523_ok,t21524_ok]
  decide +kernel
def t8036 : CertTree := (.advance 0 2 t21519)
theorem t8036_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,3,0,4,5] [] [] t8036 = true := by
  dsimp only [t8036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21519_ok]
  decide +kernel
def t8035 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t8035_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,3,0,4,5] [6] [] t8035 = true := by
  decide +kernel
def t8034 : CertTree := (.branch false t21514 [(1,t21515),(2,t21516),(4,t21517),(7,t21518)])
theorem t8034_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,3,0,4,6] [] [] t8034 = true := by
  dsimp only [t8034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21514_ok,t21515_ok,t21516_ok,t21517_ok,t21518_ok]
  decide +kernel
def t8033 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8033_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,3,6,4,0] [] [] t8033 = true := by
  decide +kernel
def t8032 : CertTree := (.conflictDup 3 5 5 7)
theorem t8032_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,3,0,4,0] [] [] t8032 = true := by
  decide +kernel
def t8031 : CertTree := (.conflictDup 2 4 5 7)
theorem t8031_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,3,0,4,0] [] [] t8031 = true := by
  decide +kernel
def t8030 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394834418820c2),(2,p 0x5294)] [])
theorem t8030_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,3,0,4,0] [] [] t8030 = true := by
  decide +kernel
def t8029 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8029_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,3,0,4,0] [6] [] t8029 = true := by
  decide +kernel
def t8028 : CertTree := (.advance 3 5 t21513)
theorem t8028_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,3,0,4,6] [] [] t8028 = true := by
  dsimp only [t8028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21513_ok]
  decide +kernel
def t8027 : CertTree := (.dual 9998 [(690,p 0x15294914a40a51c99062883106962882),(344,p 0x15294914a40a51c88e62873105962882),(863,p 0x294a0a1082)] [])
theorem t8027_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,3,6,4,0] [] [] t8027 = true := by
  decide +kernel
def t8026 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t8026_ok : checkTreeNode 11 72 7 [1,0,0,2,5,6,3,0,4,0] [] [] t8026 = true := by
  decide +kernel
def t8025 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8025_ok : checkTreeNode 11 72 7 [1,0,6,2,5,0,3,0,4,0] [] [] t8025 = true := by
  decide +kernel
def t8024 : CertTree := (.conflictDup 0 2 3 5)
theorem t8024_ok : checkTreeNode 11 72 7 [1,6,0,2,5,0,3,0,4,0] [] [] t8024 = true := by
  decide +kernel
def t8023 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t8023_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,3,0,4,0] [6] [] t8023 = true := by
  decide +kernel
def t8022 : CertTree := (.advance 2 4 t21512)
theorem t8022_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,3,0,4,6] [] [] t8022 = true := by
  dsimp only [t8022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21512_ok]
  decide +kernel
def t8021 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394818a3162882),(2,p 0x15294914a40a51c89e314814a3122082),(2,p 0x54a52452903cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t8021_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,3,6,4,0] [] [] t8021 = true := by
  decide +kernel
def t8020 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t8020_ok : checkTreeNode 11 72 7 [1,0,5,2,0,6,3,0,4,0] [] [] t8020 = true := by
  decide +kernel
def t8019 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8019_ok : checkTreeNode 11 72 7 [1,0,5,2,6,0,3,0,4,0] [] [] t8019 = true := by
  decide +kernel
def t8018 : CertTree := (.conflictDup 0 2 2 4)
theorem t8018_ok : checkTreeNode 11 72 7 [1,6,5,2,0,0,3,0,4,0] [] [] t8018 = true := by
  decide +kernel
def t8017 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t8017_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,3,0,4,0] [6] [] t8017 = true := by
  decide +kernel
def t8016 : CertTree := (.branch false t21506 [(2,t21507),(4,t21508),(5,t21509),(7,t21510),(9,t21511)])
theorem t8016_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,3,0,4,0] [] [] t8016 = true := by
  dsimp only [t8016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21506_ok,t21507_ok,t21508_ok,t21509_ok,t21510_ok,t21511_ok]
  decide +kernel
def t8015 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8015_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,3,4,6,5] [] [] t8015 = true := by
  decide +kernel
def t8014 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t8014_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,3,4,0,5] [] [] t8014 = true := by
  decide +kernel
def t8013 : CertTree := (.dual 16 [(1,p 0xa94940a49c99062883105962882),(1,p 0xa94940a49c88e62863105922082),(1,p 0x1525280a1082)] [])
theorem t8013_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,3,4,0,5] [] [] t8013 = true := by
  decide +kernel
def t8012 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t8012_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,3,4,0,5] [] [] t8012 = true := by
  decide +kernel
def t8011 : CertTree := (.conflictDup 0 2 6 8)
theorem t8011_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,3,4,0,5] [] [] t8011 = true := by
  decide +kernel
def t8010 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t8010_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,3,4,0,5] [6] [] t8010 = true := by
  decide +kernel
def t8009 : CertTree := (.advance 5 7 t21505)
theorem t8009_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,3,0,6,5] [] [] t8009 = true := by
  dsimp only [t8009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21505_ok]
  decide +kernel
def t8008 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t8008_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,3,6,0,5] [] [] t8008 = true := by
  decide +kernel
def t8007 : CertTree := (.dual 10001 [(171,p 0xaaa520e290614828a41079a3082),(641,p 0xaaa520e250610828841069a3082),(43,p 0x54a42048a1082),(897,p 0x1521080a1082)] [])
theorem t8007_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,3,0,0,5] [] [] t8007 = true := by
  decide +kernel
def t8006 : CertTree := (.dual 10001 [(159,p 0xaaa520e29061e39481ca31e3882),(952,p 0xaaa520e29061e394818a3122082),(1111,p 0x25290a1082)] [])
theorem t8006_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,3,0,0,5] [] [] t8006 = true := by
  decide +kernel
def t8005 : CertTree := (.conflictDup 0 2 5 7)
theorem t8005_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,3,0,0,5] [] [] t8005 = true := by
  decide +kernel
def t8004 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t8004_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,3,0,0,5] [6] [] t8004 = true := by
  decide +kernel
def t8003 : CertTree := (.advance 5 7 t21504)
theorem t8003_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,3,0,5,6] [] [] t8003 = true := by
  dsimp only [t8003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21504_ok]
  decide +kernel
def t8002 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8002_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,3,6,5,0] [] [] t8002 = true := by
  decide +kernel
def t8001 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t8001_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,3,0,5,0] [] [] t8001 = true := by
  decide +kernel
def t8000 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t8000_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,3,0,5,0] [] [] t8000 = true := by
  decide +kernel
def t7999 : CertTree := (.conflictDup 0 2 5 7)
theorem t7999_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,3,0,5,0] [] [] t7999 = true := by
  decide +kernel
def t7998 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t7998_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,3,0,5,0] [6] [] t7998 = true := by
  decide +kernel
def t2339 : CertTree := (.branch false t8035 [(1,t8036),(2,t8037),(4,t8038),(5,t8039),(7,t8040)])
theorem t2339_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,0,4,5] [] [] t2339 = true := by
  dsimp only [t2339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8035_ok,t8036_ok,t8037_ok,t8038_ok,t8039_ok,t8040_ok]
  decide +kernel
def t2338 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t2338_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,5,4,0] [] [] t2338 = true := by
  decide +kernel
def t2337 : CertTree := (.branch false t8029 [(1,t8030),(2,t8031),(4,t8032),(7,t8033),(9,t8034)])
theorem t2337_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,3,0,4,0] [] [] t2337 = true := by
  dsimp only [t2337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8029_ok,t8030_ok,t8031_ok,t8032_ok,t8033_ok,t8034_ok]
  decide +kernel
def t2336 : CertTree := (.branch false t8023 [(1,t8024),(2,t8025),(5,t8026),(7,t8027),(9,t8028)])
theorem t2336_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,3,0,4,0] [] [] t2336 = true := by
  dsimp only [t2336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8023_ok,t8024_ok,t8025_ok,t8026_ok,t8027_ok,t8028_ok]
  decide +kernel
def t2335 : CertTree := (.branch false t8017 [(1,t8018),(4,t8019),(5,t8020),(7,t8021),(9,t8022)])
theorem t2335_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,3,0,4,0] [] [] t2335 = true := by
  dsimp only [t2335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8017_ok,t8018_ok,t8019_ok,t8020_ok,t8021_ok,t8022_ok]
  decide +kernel
def t2334 : CertTree := (.advance 0 2 t8016)
theorem t2334_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,3,0,4,0] [] [] t2334 = true := by
  dsimp only [t2334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8016_ok]
  decide +kernel
def t2333 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t2333_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,0,4,0] [5] [] t2333 = true := by
  decide +kernel
def t2332 : CertTree := (.branch false t8010 [(1,t8011),(2,t8012),(4,t8013),(5,t8014),(8,t8015)])
theorem t2332_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,4,0,5] [] [] t2332 = true := by
  dsimp only [t2332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8010_ok,t8011_ok,t8012_ok,t8013_ok,t8014_ok,t8015_ok]
  decide +kernel
def t2331 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t2331_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,4,5,0] [] [] t2331 = true := by
  decide +kernel
def t2330 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2330_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,3,4,0,0] [] [] t2330 = true := by
  decide +kernel
def t2329 : CertTree := (.conflictDup 3 5 6 8)
theorem t2329_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,3,4,0,0] [] [] t2329 = true := by
  decide +kernel
def t2328 : CertTree := (.conflictDup 2 4 6 8)
theorem t2328_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,3,4,0,0] [] [] t2328 = true := by
  decide +kernel
def t2327 : CertTree := (.dual 10003 [(490,p 0x2aa94940a49c9a239482c418820c2),(883,p 0x2aa94940a49c89e31482c418820c2),(98,p 0x2aa94940a49c896294824318818c2),(588,p 0x5494a4294a),(98,p 0x2a4a52),(3431,p 0x5294)] [])
theorem t2327_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,3,4,0,0] [] [] t2327 = true := by
  decide +kernel
def t2326 : CertTree := (.dual 30 [(1,p 0x55529281493954472906962882),(2,p 0x55529281493913c62905922082),(2,p 0x2aa94940f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t2326_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,4,0,0] [5] [] t2326 = true := by
  decide +kernel
def t2325 : CertTree := (.branch false t8004 [(1,t8005),(2,t8006),(4,t8007),(7,t8008),(8,t8009)])
theorem t2325_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,3,0,0,5] [] [] t2325 = true := by
  dsimp only [t2325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8004_ok,t8005_ok,t8006_ok,t8007_ok,t8008_ok,t8009_ok]
  decide +kernel
def t2324 : CertTree := (.branch false t7998 [(1,t7999),(2,t8000),(4,t8001),(7,t8002),(9,t8003)])
theorem t2324_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,3,0,5,0] [] [] t2324 = true := by
  dsimp only [t2324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7998_ok,t7999_ok,t8000_ok,t8001_ok,t8002_ok,t8003_ok]
  decide +kernel
def t2323 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2323_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,3,5,0,0] [] [] t2323 = true := by
  decide +kernel
def t2322 : CertTree := (.conflictDup 3 5 5 7)
theorem t2322_ok : checkTreeNode 11 72 6 [1,0,0,2,5,4,3,0,0,0] [] [] t2322 = true := by
  decide +kernel
def t2321 : CertTree := (.conflictDup 2 4 5 7)
theorem t2321_ok : checkTreeNode 11 72 6 [1,0,5,2,0,4,3,0,0,0] [] [] t2321 = true := by
  decide +kernel
def t2320 : CertTree := (.dual 16 [(1,p 0x2aaaa520e29061e394834418820c2),(1,p 0x2aaaa4a0e25061e394834418820c2),(2,p 0x2a4a52),(6,p 0x5294)] [])
theorem t2320_ok : checkTreeNode 11 72 6 [1,5,0,2,0,4,3,0,0,0] [] [] t2320 = true := by
  decide +kernel
def t2319 : CertTree := (.dual 30 [(1,p 0x55554a41c520c4472906962882),(2,p 0x55554a41c420c3c62905922082),(2,p 0xaaa521034529038e1882),(1,p 0x2a525214a50a1082),(9,p 0x5294)] [])
theorem t2319_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,3,0,0,0] [5] [] t2319 = true := by
  decide +kernel
def t479 : CertTree := (.branch false t2333 [(1,t2334),(2,t2335),(4,t2336),(5,t2337),(7,t2338),(9,t2339)])
theorem t479_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,3,0,4,0] [] [] t479 = true := by
  dsimp only [t479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2333_ok,t2334_ok,t2335_ok,t2336_ok,t2337_ok,t2338_ok,t2339_ok]
  decide +kernel
def t478 : CertTree := (.branch false t2326 [(1,t2327),(2,t2328),(4,t2329),(5,t2330),(8,t2331),(9,t2332)])
theorem t478_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,3,4,0,0] [] [] t478 = true := by
  dsimp only [t478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2326_ok,t2327_ok,t2328_ok,t2329_ok,t2330_ok,t2331_ok,t2332_ok]
  decide +kernel
def t477 : CertTree := (.branch false t2319 [(1,t2320),(2,t2321),(4,t2322),(7,t2323),(8,t2324),(9,t2325)])
theorem t477_ok : checkTreeNode 11 72 5 [1,0,0,2,0,4,3,0,0,0] [] [] t477 = true := by
  dsimp only [t477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2319_ok,t2320_ok,t2321_ok,t2322_ok,t2323_ok,t2324_ok,t2325_ok]
  decide +kernel
end Pure11L72
