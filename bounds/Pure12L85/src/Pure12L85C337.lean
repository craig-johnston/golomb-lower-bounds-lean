import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209516 : CertTree := (.conflictDup 4 6 6 8)
theorem t209516_ok : checkTreeNode 12 85 16 [1,6,0,4,8,10,3,15,5,9,2] [] [] t209516 = true := by
  decide +kernel
def t209515 : CertTree := (.conflictDup 1 3 4 7)
theorem t209515_ok : checkTreeNode 12 85 16 [1,6,15,4,8,10,3,0,5,9,2] [] [] t209515 = true := by
  decide +kernel
def t209514 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209514_ok : checkTreeNode 12 85 16 [1,6,0,4,8,10,3,0,5,9,2] [15] [] t209514 = true := by
  decide +kernel
def t205729 : CertTree := (.branch false t209514 [(2,t209515),(7,t209516)])
theorem t205729_ok : checkTreeNode 12 85 15 [1,6,0,4,8,10,3,0,5,9,2] [] [] t205729 = true := by
  dsimp only [t205729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209514_ok,t209515_ok,t209516_ok]
  decide +kernel
def t195731 : CertTree := (.conflictDup 6 8 8 11)
theorem t195731_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,3,13,5,9,2] [] [] t195731 = true := by
  decide +kernel
def t195730 : CertTree := (.conflictDup 0 3 4 7)
theorem t195730_ok : checkTreeNode 12 85 14 [1,7,13,4,6,12,3,0,5,9,2] [] [] t195730 = true := by
  decide +kernel
def t195729 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195729_ok : checkTreeNode 12 85 14 [1,7,0,4,6,12,3,0,5,9,2] [13] [] t195729 = true := by
  decide +kernel
def t195728 : CertTree := (.advance 8 10 t205729)
theorem t195728_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,3,0,5,9,2] [] [] t195728 = true := by
  dsimp only [t195728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205729_ok]
  decide +kernel
def t175151 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t175151_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,3,12,5,9,2] [] [] t175151 = true := by
  decide +kernel
def t175150 : CertTree := (.branch false t195729 [(2,t195730),(7,t195731)])
theorem t175150_ok : checkTreeNode 12 85 13 [1,7,0,4,6,12,3,0,5,9,2] [] [] t175150 = true := by
  dsimp only [t175150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195729_ok,t195730_ok,t195731_ok]
  decide +kernel
def t175149 : CertTree := (.conflictDup 2 4 8 11)
theorem t175149_ok : checkTreeNode 12 85 13 [1,7,12,4,6,0,3,0,5,9,2] [] [] t175149 = true := by
  decide +kernel
def t175148 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175148_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,3,0,5,9,2] [12] [] t175148 = true := by
  decide +kernel
def t175147 : CertTree := (.advance 5 7 t195728)
theorem t175147_ok : checkTreeNode 12 85 13 [1,6,0,4,8,10,3,0,5,9,2] [] [] t175147 = true := by
  dsimp only [t175147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195728_ok]
  decide +kernel
def t141448 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t141448_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,3,11,5,10,2] [] [] t141448 = true := by
  decide +kernel
def t141447 : CertTree := (.conflictDup 4 6 8 11)
theorem t141447_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,3,0,5,10,2] [] [] t141447 = true := by
  decide +kernel
def t141446 : CertTree := (.conflictDup 2 4 8 10)
theorem t141446_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,3,0,5,10,2] [] [] t141446 = true := by
  decide +kernel
def t141445 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141445_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,3,0,5,10,2] [11] [] t141445 = true := by
  decide +kernel
def t141444 : CertTree := (.branch false t175148 [(2,t175149),(5,t175150),(7,t175151)])
theorem t141444_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,3,0,5,9,2] [] [] t141444 = true := by
  dsimp only [t141444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175148_ok,t175149_ok,t175150_ok,t175151_ok]
  decide +kernel
def t141443 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t141443_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,3,11,5,8,2] [] [] t141443 = true := by
  decide +kernel
def t141442 : CertTree := (.conflictDup 3 5 8 11)
theorem t141442_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,3,0,5,8,2] [] [] t141442 = true := by
  decide +kernel
def t141441 : CertTree := (.conflictDup 2 4 8 11)
theorem t141441_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,3,0,5,8,2] [] [] t141441 = true := by
  decide +kernel
def t141440 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141440_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,3,0,5,8,2] [11] [] t141440 = true := by
  decide +kernel
def t141439 : CertTree := (.advance 3 5 t175147)
theorem t141439_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,3,0,5,9,2] [] [] t141439 = true := by
  dsimp only [t141439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175147_ok]
  decide +kernel
def t102479 : CertTree := (.branch false t141445 [(2,t141446),(4,t141447),(7,t141448)])
theorem t102479_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,3,0,5,10,2] [] [] t102479 = true := by
  dsimp only [t102479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141445_ok,t141446_ok,t141447_ok,t141448_ok]
  decide +kernel
def t102478 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102478_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,3,10,5,0,2] [] [] t102478 = true := by
  decide +kernel
def t102477 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102477_ok : checkTreeNode 12 85 11 [1,7,0,4,10,6,3,0,5,0,2] [] [] t102477 = true := by
  decide +kernel
def t102476 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t102476_ok : checkTreeNode 12 85 11 [1,7,10,4,0,6,3,0,5,0,2] [] [] t102476 = true := by
  decide +kernel
def t102475 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102475_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,3,0,5,0,2] [10] [] t102475 = true := by
  decide +kernel
def t102474 : CertTree := (.advance 9 11 t141444)
theorem t102474_ok : checkTreeNode 12 85 11 [1,7,0,4,6,0,3,0,5,9,2] [] [] t102474 = true := by
  dsimp only [t102474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141444_ok]
  decide +kernel
def t102473 : CertTree := (.branch false t141440 [(2,t141441),(4,t141442),(7,t141443)])
theorem t102473_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,3,0,5,8,2] [] [] t102473 = true := by
  dsimp only [t102473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141440_ok,t141441_ok,t141442_ok,t141443_ok]
  decide +kernel
def t102472 : CertTree := (.conflictDup 4 6 8 11)
theorem t102472_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,3,0,5,10,2] [] [] t102472 = true := by
  decide +kernel
def t102471 : CertTree := (.conflictDup 3 5 6 8)
theorem t102471_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,3,10,5,0,2] [] [] t102471 = true := by
  decide +kernel
def t102470 : CertTree := (.conflictDup 1 4 4 7)
theorem t102470_ok : checkTreeNode 12 85 11 [1,6,10,4,9,8,3,0,5,0,2] [] [] t102470 = true := by
  decide +kernel
def t102469 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102469_ok : checkTreeNode 12 85 11 [1,6,0,4,9,8,3,0,5,0,2] [10] [] t102469 = true := by
  decide +kernel
def t102468 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t102468_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,3,10,5,9,2] [] [] t102468 = true := by
  decide +kernel
def t102467 : CertTree := (.advance 9 11 t141439)
theorem t102467_ok : checkTreeNode 12 85 11 [1,6,0,4,8,10,3,0,5,9,2] [] [] t102467 = true := by
  dsimp only [t102467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141439_ok]
  decide +kernel
def t102466 : CertTree := (.conflictDup 1 3 8 11)
theorem t102466_ok : checkTreeNode 12 85 11 [1,6,10,4,8,0,3,0,5,9,2] [] [] t102466 = true := by
  decide +kernel
def t102465 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102465_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,3,0,5,9,2] [10] [] t102465 = true := by
  decide +kernel
def t102464 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t102464_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,3,5,10,9,2] [] [] t102464 = true := by
  decide +kernel
def t102463 : CertTree := (.dual 10001 [(667,p 0x5cb4a05a4e25262241482c518828c2),(333,p 0x5cb4a05a4e25262239482c418820c2),(1667,p 0x18c6)] [])
theorem t102463_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,3,5,0,9,2] [] [] t102463 = true := by
  decide +kernel
def t102462 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t102462_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,3,5,0,9,2] [] [] t102462 = true := by
  decide +kernel
def t102461 : CertTree := (.dual 9999 [(769,p 0x5cb4a05a4e4d120a40a51852882942),(257,p 0xb92940949c8962948),(512,p 0x4c94a08962948)] [])
theorem t102461_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,3,5,0,9,2] [] [] t102461 = true := by
  decide +kernel
def t102460 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102460_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,3,5,0,9,2] [10] [] t102460 = true := by
  decide +kernel
def t64440 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t64440_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,3,9,5,6,2] [] [] t64440 = true := by
  decide +kernel
def t64439 : CertTree := (.conflictDup 3 5 8 11)
theorem t64439_ok : checkTreeNode 12 85 10 [1,0,0,4,9,7,3,0,5,6,2] [] [] t64439 = true := by
  decide +kernel
def t64438 : CertTree := (.conflictDup 2 4 8 11)
theorem t64438_ok : checkTreeNode 12 85 10 [1,0,9,4,0,7,3,0,5,6,2] [] [] t64438 = true := by
  decide +kernel
def t64437 : CertTree := (.conflictDup 0 2 5 7)
theorem t64437_ok : checkTreeNode 12 85 10 [1,9,0,4,0,7,3,0,5,6,2] [] [] t64437 = true := by
  decide +kernel
def t64436 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t64436_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,3,0,5,6,2] [9] [] t64436 = true := by
  decide +kernel
def t64435 : CertTree := (.branch false t102475 [(2,t102476),(4,t102477),(7,t102478),(9,t102479)])
theorem t64435_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,3,0,5,0,2] [] [] t64435 = true := by
  dsimp only [t64435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102475_ok,t102476_ok,t102477_ok,t102478_ok,t102479_ok]
  decide +kernel
def t64434 : CertTree := (.advance 3 5 t102474)
theorem t64434_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,3,0,5,9,2] [] [] t64434 = true := by
  dsimp only [t64434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102474_ok]
  decide +kernel
def t64433 : CertTree := (.dual 10001 [(680,p 0xb96a48b5205a8e4c8314398834518828c2),(194,p 0xb96a48b5205a8e4c831439882c418820c2),(97,p 0x5cb5245a902d4726318a2c418820c2),(194,p 0x5cb5245a902d4726318a24418820c2)] [])
theorem t64433_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,3,9,5,0,2] [] [] t64433 = true := by
  decide +kernel
def t64432 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2),(3666,p 0x5294)] [])
theorem t64432_ok : checkTreeNode 12 85 10 [1,7,0,4,6,9,3,0,5,0,2] [] [] t64432 = true := by
  decide +kernel
def t64431 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64431_ok : checkTreeNode 12 85 10 [1,7,9,4,6,0,3,0,5,0,2] [] [] t64431 = true := by
  decide +kernel
def t64430 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64430_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,3,0,5,0,2] [9] [] t64430 = true := by
  decide +kernel
def t64429 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t64429_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,3,9,5,8,2] [] [] t64429 = true := by
  decide +kernel
def t64428 : CertTree := (.advance 9 11 t102473)
theorem t64428_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,3,0,5,8,2] [] [] t64428 = true := by
  dsimp only [t64428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102473_ok]
  decide +kernel
def t64427 : CertTree := (.conflictDup 3 5 8 10)
theorem t64427_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,3,0,5,8,2] [] [] t64427 = true := by
  decide +kernel
def t64426 : CertTree := (.conflictDup 1 3 8 11)
theorem t64426_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,3,0,5,8,2] [] [] t64426 = true := by
  decide +kernel
def t64425 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t64425_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,3,0,5,8,2] [9] [] t64425 = true := by
  decide +kernel
def t64424 : CertTree := (.conflictDup 5 7 9 11)
theorem t64424_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,3,0,5,9,2] [] [] t64424 = true := by
  decide +kernel
def t64423 : CertTree := (.dual 10002 [(680,p 0x5cb5245a902d4722394834518828c2),(194,p 0x5cb5245a902d472239482c418820c2),(97,p 0x5cb5245a902d471a29482c418820c2),(194,p 0x5cb5245a902d471a294824418820c2)] [])
theorem t64423_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,3,9,5,0,2] [] [] t64423 = true := by
  decide +kernel
def t64422 : CertTree := (.branch false t102469 [(2,t102470),(7,t102471),(9,t102472)])
theorem t64422_ok : checkTreeNode 12 85 10 [1,6,0,4,9,8,3,0,5,0,2] [] [] t64422 = true := by
  dsimp only [t64422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102469_ok,t102470_ok,t102471_ok,t102472_ok]
  decide +kernel
def t64421 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64421_ok : checkTreeNode 12 85 10 [1,6,9,4,0,8,3,0,5,0,2] [] [] t64421 = true := by
  decide +kernel
def t64420 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64420_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,3,0,5,0,2] [9] [] t64420 = true := by
  decide +kernel
def t64419 : CertTree := (.branch false t102465 [(2,t102466),(5,t102467),(7,t102468)])
theorem t64419_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,3,0,5,9,2] [] [] t64419 = true := by
  dsimp only [t64419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102465_ok,t102466_ok,t102467_ok,t102468_ok]
  decide +kernel
def t64418 : CertTree := (.conflictDup 3 5 6 8)
theorem t64418_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,3,9,5,0,2] [] [] t64418 = true := by
  decide +kernel
def t64417 : CertTree := (.conflictDup 3 5 5 7)
theorem t64417_ok : checkTreeNode 12 85 10 [1,6,0,4,8,9,3,0,5,0,2] [] [] t64417 = true := by
  decide +kernel
def t64416 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64416_ok : checkTreeNode 12 85 10 [1,6,9,4,8,0,3,0,5,0,2] [] [] t64416 = true := by
  decide +kernel
def t64415 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64415_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,3,0,5,0,2] [9] [] t64415 = true := by
  decide +kernel
def t64414 : CertTree := (.branch false t102460 [(2,t102461),(4,t102462),(5,t102463),(8,t102464)])
theorem t64414_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,3,5,0,9,2] [] [] t64414 = true := by
  dsimp only [t64414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102460_ok,t102461_ok,t102462_ok,t102463_ok,t102464_ok]
  decide +kernel
def t64413 : CertTree := (.dual 10002 [(680,p 0x172d4916a40b51c9a2394834518828c2),(194,p 0x172d4916a40b51c9a239482c418820c2),(97,p 0x172d4916a40b51c99a29482c418820c2),(194,p 0x172d4916a40b51c99a294824418820c2)] [])
theorem t64413_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,3,5,9,0,2] [] [] t64413 = true := by
  decide +kernel
def t64412 : CertTree := (.dual 10003 [(732,p 0x175cb4a05a4e25262241482c518828c2),(203,p 0x175cb4a05a4e25262239482c418820c2),(163,p 0xbaa4a50252716294824418820c2),(1016,p 0xb52818c6)] [])
theorem t64412_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,3,5,0,0,2] [] [] t64412 = true := by
  decide +kernel
def t64411 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t64411_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,3,5,0,0,2] [] [] t64411 = true := by
  decide +kernel
def t64410 : CertTree := (.dual 9998 [(833,p 0x175cb4a05a4e4d11ca40c51852882942),(417,p 0x2ea92940949c8962948),(417,p 0xa528318c)] [])
theorem t64410_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,3,5,0,0,2] [] [] t64410 = true := by
  decide +kernel
def t64409 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t64409_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,3,5,0,0,2] [9] [] t64409 = true := by
  decide +kernel
def t34477 : CertTree := (.branch false t64436 [(1,t64437),(2,t64438),(4,t64439),(7,t64440)])
theorem t34477_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,3,0,5,6,2] [] [] t34477 = true := by
  dsimp only [t34477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64436_ok,t64437_ok,t64438_ok,t64439_ok,t64440_ok]
  decide +kernel
def t34476 : CertTree := (.advance 5 7 t64435)
theorem t34476_ok : checkTreeNode 12 85 9 [1,7,0,4,0,6,3,0,5,0,2] [] [] t34476 = true := by
  dsimp only [t34476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64435_ok]
  decide +kernel
def t34475 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t34475_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,3,8,5,7,2] [] [] t34475 = true := by
  decide +kernel
def t34474 : CertTree := (.conflictDup 4 6 8 11)
theorem t34474_ok : checkTreeNode 12 85 9 [1,0,0,4,6,8,3,0,5,7,2] [] [] t34474 = true := by
  decide +kernel
def t34473 : CertTree := (.conflictDup 2 4 8 10)
theorem t34473_ok : checkTreeNode 12 85 9 [1,0,8,4,6,0,3,0,5,7,2] [] [] t34473 = true := by
  decide +kernel
def t34472 : CertTree := (.conflictDup 0 2 9 11)
theorem t34472_ok : checkTreeNode 12 85 9 [1,8,0,4,6,0,3,0,5,7,2] [] [] t34472 = true := by
  decide +kernel
def t34471 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t34471_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,3,0,5,7,2] [8] [] t34471 = true := by
  decide +kernel
def t34470 : CertTree := (.branch false t64430 [(2,t64431),(5,t64432),(7,t64433),(9,t64434)])
theorem t34470_ok : checkTreeNode 12 85 9 [1,7,0,4,6,0,3,0,5,0,2] [] [] t34470 = true := by
  dsimp only [t34470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64430_ok,t64431_ok,t64432_ok,t64433_ok,t64434_ok]
  decide +kernel
def t34469 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t34469_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,3,8,5,7,2] [] [] t34469 = true := by
  decide +kernel
def t34468 : CertTree := (.dual 10001 [(667,p 0x2e5a0e25061e39481ca3162882),(333,p 0x2e5a0e25061e394818a3122082),(1333,p 0xa1082)] [])
theorem t34468_ok : checkTreeNode 12 85 9 [1,0,6,4,0,8,3,0,5,7,2] [] [] t34468 = true := by
  decide +kernel
def t34467 : CertTree := (.conflictDup 3 5 8 10)
theorem t34467_ok : checkTreeNode 12 85 9 [1,0,6,4,8,0,3,0,5,7,2] [] [] t34467 = true := by
  decide +kernel
def t34466 : CertTree := (.conflictDup 0 2 9 11)
theorem t34466_ok : checkTreeNode 12 85 9 [1,8,6,4,0,0,3,0,5,7,2] [] [] t34466 = true := by
  decide +kernel
def t34465 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34465_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,3,0,5,7,2] [8] [] t34465 = true := by
  decide +kernel
def t34464 : CertTree := (.branch false t64425 [(2,t64426),(4,t64427),(5,t64428),(7,t64429)])
theorem t34464_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,3,0,5,8,2] [] [] t34464 = true := by
  dsimp only [t34464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64425_ok,t64426_ok,t64427_ok,t64428_ok,t64429_ok]
  decide +kernel
def t34463 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34463_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,3,8,5,0,2] [] [] t34463 = true := by
  decide +kernel
def t34462 : CertTree := (.branch false t64420 [(2,t64421),(4,t64422),(7,t64423),(9,t64424)])
theorem t34462_ok : checkTreeNode 12 85 9 [1,6,0,4,0,8,3,0,5,0,2] [] [] t34462 = true := by
  dsimp only [t34462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64420_ok,t64421_ok,t64422_ok,t64423_ok,t64424_ok]
  decide +kernel
def t34461 : CertTree := (.branch false t64415 [(2,t64416),(5,t64417),(7,t64418),(9,t64419)])
theorem t34461_ok : checkTreeNode 12 85 9 [1,6,0,4,8,0,3,0,5,0,2] [] [] t34461 = true := by
  dsimp only [t34461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64415_ok,t64416_ok,t64417_ok,t64418_ok,t64419_ok]
  decide +kernel
def t34460 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34460_ok : checkTreeNode 12 85 9 [1,6,8,4,0,0,3,0,5,0,2] [] [] t34460 = true := by
  decide +kernel
def t34459 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t34459_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,3,0,5,0,2] [8] [] t34459 = true := by
  decide +kernel
def t34458 : CertTree := (.branch false t64409 [(2,t64410),(4,t64411),(5,t64412),(8,t64413),(9,t64414)])
theorem t34458_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,3,5,0,0,2] [] [] t34458 = true := by
  dsimp only [t34458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64409_ok,t64410_ok,t64411_ok,t64412_ok,t64413_ok,t64414_ok]
  decide +kernel
def t17435 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t17435_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,3,7,5,6,2] [] [] t17435 = true := by
  decide +kernel
def t17434 : CertTree := (.advance 9 11 t34477)
theorem t17434_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,3,0,5,6,2] [] [] t17434 = true := by
  dsimp only [t17434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34477_ok]
  decide +kernel
def t17433 : CertTree := (.conflictDup 3 5 8 10)
theorem t17433_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,3,0,5,6,2] [] [] t17433 = true := by
  decide +kernel
def t17432 : CertTree := (.conflictDup 2 4 8 10)
theorem t17432_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,3,0,5,6,2] [] [] t17432 = true := by
  decide +kernel
def t17431 : CertTree := (.conflictDup 0 2 9 11)
theorem t17431_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,3,0,5,6,2] [] [] t17431 = true := by
  decide +kernel
def t17430 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t17430_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,3,0,5,6,2] [7] [] t17430 = true := by
  decide +kernel
def t17429 : CertTree := (.conflictDup 5 7 9 11)
theorem t17429_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,3,0,5,7,2] [] [] t17429 = true := by
  decide +kernel
def t17428 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17428_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,3,7,5,0,2] [] [] t17428 = true := by
  decide +kernel
def t17427 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17427_ok : checkTreeNode 12 85 8 [1,0,0,4,7,6,3,0,5,0,2] [] [] t17427 = true := by
  decide +kernel
def t17426 : CertTree := (.dual 10000 [(870,p 0x172d492e520e25061e394818a3122082),(434,p 0x172d49264a0e21061e394814a3122082),(1087,p 0x2d4a0a1082)] [])
theorem t17426_ok : checkTreeNode 12 85 8 [1,0,7,4,0,6,3,0,5,0,2] [] [] t17426 = true := by
  decide +kernel
def t17425 : CertTree := (.advance 0 2 t34476)
theorem t17425_ok : checkTreeNode 12 85 8 [1,7,0,4,0,6,3,0,5,0,2] [] [] t17425 = true := by
  dsimp only [t17425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34476_ok]
  decide +kernel
def t17424 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17424_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,3,0,5,0,2] [7] [] t17424 = true := by
  decide +kernel
def t17423 : CertTree := (.branch false t34471 [(1,t34472),(2,t34473),(5,t34474),(7,t34475)])
theorem t17423_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,3,0,5,7,2] [] [] t17423 = true := by
  dsimp only [t17423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34471_ok,t34472_ok,t34473_ok,t34474_ok,t34475_ok]
  decide +kernel
def t17422 : CertTree := (.conflictDup 3 5 6 8)
theorem t17422_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,3,7,5,0,2] [] [] t17422 = true := by
  decide +kernel
def t17421 : CertTree := (.conflictDup 3 5 5 7)
theorem t17421_ok : checkTreeNode 12 85 8 [1,0,0,4,6,7,3,0,5,0,2] [] [] t17421 = true := by
  decide +kernel
def t17420 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17420_ok : checkTreeNode 12 85 8 [1,0,7,4,6,0,3,0,5,0,2] [] [] t17420 = true := by
  decide +kernel
def t17419 : CertTree := (.advance 0 2 t34470)
theorem t17419_ok : checkTreeNode 12 85 8 [1,7,0,4,6,0,3,0,5,0,2] [] [] t17419 = true := by
  dsimp only [t17419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34470_ok]
  decide +kernel
def t17418 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t17418_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,3,0,5,0,2] [7] [] t17418 = true := by
  decide +kernel
def t17417 : CertTree := (.branch false t34465 [(1,t34466),(4,t34467),(5,t34468),(7,t34469)])
theorem t17417_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,3,0,5,7,2] [] [] t17417 = true := by
  dsimp only [t17417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34465_ok,t34466_ok,t34467_ok,t34468_ok,t34469_ok]
  decide +kernel
def t17416 : CertTree := (.conflictDup 2 4 6 8)
theorem t17416_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,3,7,5,0,2] [] [] t17416 = true := by
  decide +kernel
def t17415 : CertTree := (.conflictDup 2 4 5 7)
theorem t17415_ok : checkTreeNode 12 85 8 [1,0,6,4,0,7,3,0,5,0,2] [] [] t17415 = true := by
  decide +kernel
def t17414 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17414_ok : checkTreeNode 12 85 8 [1,0,6,4,7,0,3,0,5,0,2] [] [] t17414 = true := by
  decide +kernel
def t17413 : CertTree := (.dual 10000 [(357,p 0x172d492e5a0e4d11ca40c51852882942),(357,p 0x5cb524b9283913c62902946),(357,p 0x2e5a924c841c89a2948),(715,p 0x2e5a9244841c79a2948),(357,p 0x5a9444841c7962948)] [])
theorem t17413_ok : checkTreeNode 12 85 8 [1,7,6,4,0,0,3,0,5,0,2] [] [] t17413 = true := by
  decide +kernel
def t17412 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394818a3162882),(1,p 0x2e5a925c941c89e314814a3122082),(2,p 0x172d492e420e44f18a4122082),(3,p 0x172d4922420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t17412_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,3,0,5,0,2] [7] [] t17412 = true := by
  decide +kernel
def t17411 : CertTree := (.branch false t34459 [(2,t34460),(4,t34461),(5,t34462),(7,t34463),(9,t34464)])
theorem t17411_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,3,0,5,0,2] [] [] t17411 = true := by
  dsimp only [t17411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34459_ok,t34460_ok,t34461_ok,t34462_ok,t34463_ok,t34464_ok]
  decide +kernel
def t17410 : CertTree := (.advance 6 8 t34458)
theorem t17410_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,3,5,0,0,2] [] [] t17410 = true := by
  dsimp only [t17410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34458_ok]
  decide +kernel
def t8121 : CertTree := (.branch false t17430 [(1,t17431),(2,t17432),(4,t17433),(5,t17434),(7,t17435)])
theorem t8121_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,0,5,6,2] [] [] t8121 = true := by
  dsimp only [t8121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17430_ok,t17431_ok,t17432_ok,t17433_ok,t17434_ok,t17435_ok]
  decide +kernel
def t8120 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t8120_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,6,5,0,2] [] [] t8120 = true := by
  decide +kernel
def t8119 : CertTree := (.branch false t17424 [(1,t17425),(2,t17426),(4,t17427),(7,t17428),(9,t17429)])
theorem t8119_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,3,0,5,0,2] [] [] t8119 = true := by
  dsimp only [t8119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17424_ok,t17425_ok,t17426_ok,t17427_ok,t17428_ok,t17429_ok]
  decide +kernel
def t8118 : CertTree := (.branch false t17418 [(1,t17419),(2,t17420),(5,t17421),(7,t17422),(9,t17423)])
theorem t8118_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,3,0,5,0,2] [] [] t8118 = true := by
  dsimp only [t8118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17418_ok,t17419_ok,t17420_ok,t17421_ok,t17422_ok,t17423_ok]
  decide +kernel
def t8117 : CertTree := (.branch false t17412 [(1,t17413),(4,t17414),(5,t17415),(7,t17416),(9,t17417)])
theorem t8117_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,3,0,5,0,2] [] [] t8117 = true := by
  dsimp only [t8117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17412_ok,t17413_ok,t17414_ok,t17415_ok,t17416_ok,t17417_ok]
  decide +kernel
def t8116 : CertTree := (.advance 0 2 t17411)
theorem t8116_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,3,0,5,0,2] [] [] t8116 = true := by
  dsimp only [t8116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17411_ok]
  decide +kernel
def t8115 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t8115_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,0,5,0,2] [6] [] t8115 = true := by
  decide +kernel
def t8114 : CertTree := (.conflictDup 6 8 9 11)
theorem t8114_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,5,0,6,2] [] [] t8114 = true := by
  decide +kernel
def t8113 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t8113_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,5,6,0,2] [] [] t8113 = true := by
  decide +kernel
def t8112 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t8112_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,3,5,0,0,2] [] [] t8112 = true := by
  decide +kernel
def t8111 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c99062873106962882)] [])
theorem t8111_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,3,5,0,0,2] [] [] t8111 = true := by
  decide +kernel
def t8110 : CertTree := (.dual 10002 [(676,p 0x2eb96940b49c9a2394818a3162882),(135,p 0x2eb96940b49c9a2394818a3122082),(270,p 0x2eb92940949c896294814a3122082),(541,p 0xb92948f14a50e1882)] [])
theorem t8110_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,3,5,0,0,2] [] [] t8110 = true := by
  decide +kernel
def t8109 : CertTree := (.advance 0 2 t17410)
theorem t8109_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,3,5,0,0,2] [] [] t8109 = true := by
  dsimp only [t8109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17410_ok]
  decide +kernel
def t8108 : CertTree := (.dual 48 [(2,p 0x5d72d281693934472906962882),(1,p 0x5d72d281293913c62905922082),(2,p 0x2eb9694113c62904922082),(3,p 0xb96948f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t8108_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,5,0,0,2] [6] [] t8108 = true := by
  decide +kernel
def t3082 : CertTree := (.branch false t8115 [(1,t8116),(2,t8117),(4,t8118),(5,t8119),(7,t8120),(9,t8121)])
theorem t3082_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,3,0,5,0,2] [] [] t3082 = true := by
  dsimp only [t3082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8115_ok,t8116_ok,t8117_ok,t8118_ok,t8119_ok,t8120_ok,t8121_ok]
  decide +kernel
def t3081 : CertTree := (.branch false t8108 [(1,t8109),(2,t8110),(4,t8111),(5,t8112),(8,t8113),(9,t8114)])
theorem t3081_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,3,5,0,0,2] [] [] t3081 = true := by
  dsimp only [t3081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8108_ok,t8109_ok,t8110_ok,t8111_ok,t8112_ok,t8113_ok,t8114_ok]
  decide +kernel
end Pure12L85
