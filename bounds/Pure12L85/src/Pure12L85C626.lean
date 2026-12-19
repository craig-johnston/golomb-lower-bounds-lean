import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209927 : CertTree := (.conflictDup 3 6 7 9)
theorem t209927_ok : checkTreeNode 12 85 16 [2,1,0,8,4,10,9,15,7,6,5] [] [] t209927 = true := by
  decide +kernel
def t209926 : CertTree := (.conflictDup 0 3 8 11)
theorem t209926_ok : checkTreeNode 12 85 16 [2,1,15,8,4,10,9,0,7,6,5] [] [] t209926 = true := by
  decide +kernel
def t209925 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209925_ok : checkTreeNode 12 85 16 [2,1,0,8,4,10,9,0,7,6,5] [15] [] t209925 = true := by
  decide +kernel
def t207038 : CertTree := (.branch false t209925 [(2,t209926),(7,t209927)])
theorem t207038_ok : checkTreeNode 12 85 15 [2,1,0,8,4,10,9,0,7,6,5] [] [] t207038 = true := by
  dsimp only [t207038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209925_ok,t209926_ok,t209927_ok]
  decide +kernel
def t198561 : CertTree := (.advance 4 6 t207038)
theorem t198561_ok : checkTreeNode 12 85 14 [2,1,0,8,4,10,9,0,7,6,5] [] [] t198561 = true := by
  dsimp only [t198561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207038_ok]
  decide +kernel
def t198560 : CertTree := (.conflictDup 6 8 8 11)
theorem t198560_ok : checkTreeNode 12 85 14 [2,1,0,8,4,10,7,13,9,6,5] [] [] t198560 = true := by
  decide +kernel
def t198559 : CertTree := (.conflictDup 2 4 4 7)
theorem t198559_ok : checkTreeNode 12 85 14 [2,1,13,8,4,10,7,0,9,6,5] [] [] t198559 = true := by
  decide +kernel
def t198558 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198558_ok : checkTreeNode 12 85 14 [2,1,0,8,4,10,7,0,9,6,5] [13] [] t198558 = true := by
  decide +kernel
def t179600 : CertTree := (.advance 8 10 t198561)
theorem t179600_ok : checkTreeNode 12 85 13 [2,1,0,8,4,10,9,0,7,6,5] [] [] t179600 = true := by
  dsimp only [t179600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198561_ok]
  decide +kernel
def t179599 : CertTree := (.branch false t198558 [(2,t198559),(7,t198560)])
theorem t179599_ok : checkTreeNode 12 85 13 [2,1,0,8,4,10,7,0,9,6,5] [] [] t179599 = true := by
  dsimp only [t179599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198558_ok,t198559_ok,t198560_ok]
  decide +kernel
def t147201 : CertTree := (.advance 3 5 t179600)
theorem t147201_ok : checkTreeNode 12 85 12 [2,1,0,8,4,10,9,0,7,6,5] [] [] t147201 = true := by
  dsimp only [t147201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179600_ok]
  decide +kernel
def t147200 : CertTree := (.advance 3 5 t179599)
theorem t147200_ok : checkTreeNode 12 85 12 [2,1,0,8,4,10,7,0,9,6,5] [] [] t147200 = true := by
  dsimp only [t147200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179599_ok]
  decide +kernel
def t107523 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t107523_ok : checkTreeNode 12 85 11 [2,1,0,6,0,4,10,9,8,7,5] [] [] t107523 = true := by
  decide +kernel
def t107522 : CertTree := (.conflictDup 3 6 8 11)
theorem t107522_ok : checkTreeNode 12 85 11 [2,1,0,6,10,4,0,9,8,7,5] [] [] t107522 = true := by
  decide +kernel
def t107521 : CertTree := (.conflictDup 1 4 7 9)
theorem t107521_ok : checkTreeNode 12 85 11 [2,1,10,6,0,4,0,9,8,7,5] [] [] t107521 = true := by
  decide +kernel
def t107520 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107520_ok : checkTreeNode 12 85 11 [2,1,0,6,0,4,0,9,8,7,5] [10] [] t107520 = true := by
  decide +kernel
def t107519 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t107519_ok : checkTreeNode 12 85 11 [2,1,0,6,0,4,9,10,8,7,5] [] [] t107519 = true := by
  decide +kernel
def t107518 : CertTree := (.conflictDup 3 6 8 11)
theorem t107518_ok : checkTreeNode 12 85 11 [2,1,0,6,10,4,9,0,8,7,5] [] [] t107518 = true := by
  decide +kernel
def t107517 : CertTree := (.conflictDup 0 3 5 7)
theorem t107517_ok : checkTreeNode 12 85 11 [2,1,10,6,0,4,9,0,8,7,5] [] [] t107517 = true := by
  decide +kernel
def t107516 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107516_ok : checkTreeNode 12 85 11 [2,1,0,6,0,4,9,0,8,7,5] [10] [] t107516 = true := by
  decide +kernel
def t107515 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t107515_ok : checkTreeNode 12 85 11 [2,1,0,6,0,4,10,8,9,7,5] [] [] t107515 = true := by
  decide +kernel
def t107514 : CertTree := (.conflictDup 3 5 8 10)
theorem t107514_ok : checkTreeNode 12 85 11 [2,1,0,6,10,4,0,8,9,7,5] [] [] t107514 = true := by
  decide +kernel
def t107513 : CertTree := (.conflictDup 2 4 8 10)
theorem t107513_ok : checkTreeNode 12 85 11 [2,1,10,6,0,4,0,8,9,7,5] [] [] t107513 = true := by
  decide +kernel
def t107512 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107512_ok : checkTreeNode 12 85 11 [2,1,0,6,0,4,0,8,9,7,5] [10] [] t107512 = true := by
  decide +kernel
def t107511 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107511_ok : checkTreeNode 12 85 11 [2,1,0,6,0,4,10,9,7,8,5] [] [] t107511 = true := by
  decide +kernel
def t107510 : CertTree := (.conflictDup 3 6 8 11)
theorem t107510_ok : checkTreeNode 12 85 11 [2,1,0,6,10,4,0,9,7,8,5] [] [] t107510 = true := by
  decide +kernel
def t107509 : CertTree := (.conflictDup 0 3 9 11)
theorem t107509_ok : checkTreeNode 12 85 11 [2,1,10,6,0,4,0,9,7,8,5] [] [] t107509 = true := by
  decide +kernel
def t107508 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107508_ok : checkTreeNode 12 85 11 [2,1,0,6,0,4,0,9,7,8,5] [10] [] t107508 = true := by
  decide +kernel
def t107483 : CertTree := (.conflictDup 5 7 8 11)
theorem t107483_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,10,9,7,6,5] [] [] t107483 = true := by
  decide +kernel
def t107482 : CertTree := (.conflictDup 3 6 7 10)
theorem t107482_ok : checkTreeNode 12 85 11 [2,1,0,10,4,8,0,9,7,6,5] [] [] t107482 = true := by
  decide +kernel
def t107481 : CertTree := (.conflictDup 1 3 9 11)
theorem t107481_ok : checkTreeNode 12 85 11 [2,1,10,0,4,8,0,9,7,6,5] [] [] t107481 = true := by
  decide +kernel
def t107480 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107480_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,0,9,7,6,5] [10] [] t107480 = true := by
  decide +kernel
def t107479 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t107479_ok : checkTreeNode 12 85 11 [2,1,0,8,4,0,10,9,7,6,5] [] [] t107479 = true := by
  decide +kernel
def t107478 : CertTree := (.conflictDup 3 6 7 10)
theorem t107478_ok : checkTreeNode 12 85 11 [2,1,0,8,4,10,0,9,7,6,5] [] [] t107478 = true := by
  decide +kernel
def t107477 : CertTree := (.conflictDup 1 3 9 11)
theorem t107477_ok : checkTreeNode 12 85 11 [2,1,10,8,4,0,0,9,7,6,5] [] [] t107477 = true := by
  decide +kernel
def t107476 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107476_ok : checkTreeNode 12 85 11 [2,1,0,8,4,0,0,9,7,6,5] [10] [] t107476 = true := by
  decide +kernel
def t107475 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t107475_ok : checkTreeNode 12 85 11 [2,1,0,8,4,0,9,10,7,6,5] [] [] t107475 = true := by
  decide +kernel
def t107474 : CertTree := (.advance 9 11 t147201)
theorem t107474_ok : checkTreeNode 12 85 11 [2,1,0,8,4,10,9,0,7,6,5] [] [] t107474 = true := by
  dsimp only [t107474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147201_ok]
  decide +kernel
def t107473 : CertTree := (.conflictDup 1 3 9 11)
theorem t107473_ok : checkTreeNode 12 85 11 [2,1,10,8,4,0,9,0,7,6,5] [] [] t107473 = true := by
  decide +kernel
def t107472 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107472_ok : checkTreeNode 12 85 11 [2,1,0,8,4,0,9,0,7,6,5] [10] [] t107472 = true := by
  decide +kernel
def t107471 : CertTree := (.conflictDup 5 7 8 11)
theorem t107471_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,10,7,8,6,5] [] [] t107471 = true := by
  decide +kernel
def t107470 : CertTree := (.conflictDup 3 5 8 10)
theorem t107470_ok : checkTreeNode 12 85 11 [2,1,0,10,4,9,0,7,8,6,5] [] [] t107470 = true := by
  decide +kernel
def t107469 : CertTree := (.conflictDup 1 3 9 11)
theorem t107469_ok : checkTreeNode 12 85 11 [2,1,10,0,4,9,0,7,8,6,5] [] [] t107469 = true := by
  decide +kernel
def t107468 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107468_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,0,7,8,6,5] [10] [] t107468 = true := by
  decide +kernel
def t107467 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t107467_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,10,7,8,6,5] [] [] t107467 = true := by
  decide +kernel
def t107466 : CertTree := (.conflictDup 4 6 8 10)
theorem t107466_ok : checkTreeNode 12 85 11 [2,1,0,9,4,10,0,7,8,6,5] [] [] t107466 = true := by
  decide +kernel
def t107465 : CertTree := (.conflictDup 1 3 9 11)
theorem t107465_ok : checkTreeNode 12 85 11 [2,1,10,9,4,0,0,7,8,6,5] [] [] t107465 = true := by
  decide +kernel
def t107464 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107464_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,0,7,8,6,5] [10] [] t107464 = true := by
  decide +kernel
def t107463 : CertTree := (.conflictDup 4 7 8 11)
theorem t107463_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,8,7,10,6,5] [] [] t107463 = true := by
  decide +kernel
def t107462 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107462_ok : checkTreeNode 12 85 11 [2,1,0,10,4,9,8,7,0,6,5] [] [] t107462 = true := by
  decide +kernel
def t107461 : CertTree := (.conflictDup 1 3 9 11)
theorem t107461_ok : checkTreeNode 12 85 11 [2,1,10,0,4,9,8,7,0,6,5] [] [] t107461 = true := by
  decide +kernel
def t107460 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107460_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,8,7,0,6,5] [10] [] t107460 = true := by
  decide +kernel
def t107459 : CertTree := (.conflictDup 4 7 7 10)
theorem t107459_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,10,7,9,6,5] [] [] t107459 = true := by
  decide +kernel
def t107458 : CertTree := (.conflictDup 3 6 7 10)
theorem t107458_ok : checkTreeNode 12 85 11 [2,1,0,10,4,8,0,7,9,6,5] [] [] t107458 = true := by
  decide +kernel
def t107457 : CertTree := (.conflictDup 1 3 9 11)
theorem t107457_ok : checkTreeNode 12 85 11 [2,1,10,0,4,8,0,7,9,6,5] [] [] t107457 = true := by
  decide +kernel
def t107456 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107456_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,0,7,9,6,5] [10] [] t107456 = true := by
  decide +kernel
def t107455 : CertTree := (.conflictDup 4 7 8 11)
theorem t107455_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,9,7,10,6,5] [] [] t107455 = true := by
  decide +kernel
def t107454 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107454_ok : checkTreeNode 12 85 11 [2,1,0,10,4,8,9,7,0,6,5] [] [] t107454 = true := by
  decide +kernel
def t107453 : CertTree := (.conflictDup 1 3 9 11)
theorem t107453_ok : checkTreeNode 12 85 11 [2,1,10,0,4,8,9,7,0,6,5] [] [] t107453 = true := by
  decide +kernel
def t107452 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107452_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,9,7,0,6,5] [10] [] t107452 = true := by
  decide +kernel
def t107451 : CertTree := (.conflictDup 3 6 8 11)
theorem t107451_ok : checkTreeNode 12 85 11 [2,1,0,9,4,8,0,7,10,6,5] [] [] t107451 = true := by
  decide +kernel
def t107450 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107450_ok : checkTreeNode 12 85 11 [2,1,0,9,4,8,10,7,0,6,5] [] [] t107450 = true := by
  decide +kernel
def t107449 : CertTree := (.conflictDup 1 3 9 11)
theorem t107449_ok : checkTreeNode 12 85 11 [2,1,10,9,4,8,0,7,0,6,5] [] [] t107449 = true := by
  decide +kernel
def t107448 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107448_ok : checkTreeNode 12 85 11 [2,1,0,9,4,8,0,7,0,6,5] [10] [] t107448 = true := by
  decide +kernel
def t107447 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t107447_ok : checkTreeNode 12 85 11 [2,1,0,8,4,0,10,7,9,6,5] [] [] t107447 = true := by
  decide +kernel
def t107446 : CertTree := (.conflictDup 3 6 7 10)
theorem t107446_ok : checkTreeNode 12 85 11 [2,1,0,8,4,10,0,7,9,6,5] [] [] t107446 = true := by
  decide +kernel
def t107445 : CertTree := (.conflictDup 1 3 9 11)
theorem t107445_ok : checkTreeNode 12 85 11 [2,1,10,8,4,0,0,7,9,6,5] [] [] t107445 = true := by
  decide +kernel
def t107444 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107444_ok : checkTreeNode 12 85 11 [2,1,0,8,4,0,0,7,9,6,5] [10] [] t107444 = true := by
  decide +kernel
def t107443 : CertTree := (.conflictDup 3 6 8 11)
theorem t107443_ok : checkTreeNode 12 85 11 [2,1,0,8,4,9,0,7,10,6,5] [] [] t107443 = true := by
  decide +kernel
def t107442 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107442_ok : checkTreeNode 12 85 11 [2,1,0,8,4,9,10,7,0,6,5] [] [] t107442 = true := by
  decide +kernel
def t107441 : CertTree := (.conflictDup 1 3 9 11)
theorem t107441_ok : checkTreeNode 12 85 11 [2,1,10,8,4,9,0,7,0,6,5] [] [] t107441 = true := by
  decide +kernel
def t107440 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107440_ok : checkTreeNode 12 85 11 [2,1,0,8,4,9,0,7,0,6,5] [10] [] t107440 = true := by
  decide +kernel
def t107439 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t107439_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,7,10,8,6,5] [] [] t107439 = true := by
  decide +kernel
def t107438 : CertTree := (.conflictDup 3 5 8 10)
theorem t107438_ok : checkTreeNode 12 85 11 [2,1,0,10,4,9,7,0,8,6,5] [] [] t107438 = true := by
  decide +kernel
def t107437 : CertTree := (.conflictDup 1 3 9 11)
theorem t107437_ok : checkTreeNode 12 85 11 [2,1,10,0,4,9,7,0,8,6,5] [] [] t107437 = true := by
  decide +kernel
def t107436 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107436_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,7,0,8,6,5] [10] [] t107436 = true := by
  decide +kernel
def t107435 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t107435_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,7,10,8,6,5] [] [] t107435 = true := by
  decide +kernel
def t107434 : CertTree := (.conflictDup 4 6 8 10)
theorem t107434_ok : checkTreeNode 12 85 11 [2,1,0,9,4,10,7,0,8,6,5] [] [] t107434 = true := by
  decide +kernel
def t107433 : CertTree := (.conflictDup 1 3 9 11)
theorem t107433_ok : checkTreeNode 12 85 11 [2,1,10,9,4,0,7,0,8,6,5] [] [] t107433 = true := by
  decide +kernel
def t107432 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107432_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,7,0,8,6,5] [10] [] t107432 = true := by
  decide +kernel
def t107431 : CertTree := (.conflictDup 5 7 8 10)
theorem t107431_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,7,8,10,6,5] [] [] t107431 = true := by
  decide +kernel
def t107430 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107430_ok : checkTreeNode 12 85 11 [2,1,0,10,4,9,7,8,0,6,5] [] [] t107430 = true := by
  decide +kernel
def t107429 : CertTree := (.conflictDup 1 3 9 11)
theorem t107429_ok : checkTreeNode 12 85 11 [2,1,10,0,4,9,7,8,0,6,5] [] [] t107429 = true := by
  decide +kernel
def t107428 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107428_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,7,8,0,6,5] [10] [] t107428 = true := by
  decide +kernel
def t107427 : CertTree := (.conflictDup 6 8 8 10)
theorem t107427_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,7,9,10,6,5] [] [] t107427 = true := by
  decide +kernel
def t107426 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107426_ok : checkTreeNode 12 85 11 [2,1,0,10,4,8,7,9,0,6,5] [] [] t107426 = true := by
  decide +kernel
def t107425 : CertTree := (.conflictDup 1 3 9 11)
theorem t107425_ok : checkTreeNode 12 85 11 [2,1,10,0,4,8,7,9,0,6,5] [] [] t107425 = true := by
  decide +kernel
def t107424 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107424_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,7,9,0,6,5] [10] [] t107424 = true := by
  decide +kernel
def t107423 : CertTree := (.conflictDup 3 6 8 11)
theorem t107423_ok : checkTreeNode 12 85 11 [2,1,0,9,4,8,7,0,10,6,5] [] [] t107423 = true := by
  decide +kernel
def t107422 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107422_ok : checkTreeNode 12 85 11 [2,1,0,9,4,8,7,10,0,6,5] [] [] t107422 = true := by
  decide +kernel
def t107421 : CertTree := (.conflictDup 1 3 9 11)
theorem t107421_ok : checkTreeNode 12 85 11 [2,1,10,9,4,8,7,0,0,6,5] [] [] t107421 = true := by
  decide +kernel
def t107420 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107420_ok : checkTreeNode 12 85 11 [2,1,0,9,4,8,7,0,0,6,5] [10] [] t107420 = true := by
  decide +kernel
def t107419 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t107419_ok : checkTreeNode 12 85 11 [2,1,0,8,4,0,7,10,9,6,5] [] [] t107419 = true := by
  decide +kernel
def t107418 : CertTree := (.advance 9 11 t147200)
theorem t107418_ok : checkTreeNode 12 85 11 [2,1,0,8,4,10,7,0,9,6,5] [] [] t107418 = true := by
  dsimp only [t107418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147200_ok]
  decide +kernel
def t107417 : CertTree := (.conflictDup 1 3 9 11)
theorem t107417_ok : checkTreeNode 12 85 11 [2,1,10,8,4,0,7,0,9,6,5] [] [] t107417 = true := by
  decide +kernel
def t107416 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107416_ok : checkTreeNode 12 85 11 [2,1,0,8,4,0,7,0,9,6,5] [10] [] t107416 = true := by
  decide +kernel
def t107415 : CertTree := (.conflictDup 3 6 8 11)
theorem t107415_ok : checkTreeNode 12 85 11 [2,1,0,8,4,9,7,0,10,6,5] [] [] t107415 = true := by
  decide +kernel
def t107414 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107414_ok : checkTreeNode 12 85 11 [2,1,0,8,4,9,7,10,0,6,5] [] [] t107414 = true := by
  decide +kernel
def t107413 : CertTree := (.conflictDup 1 3 9 11)
theorem t107413_ok : checkTreeNode 12 85 11 [2,1,10,8,4,9,7,0,0,6,5] [] [] t107413 = true := by
  decide +kernel
def t107412 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107412_ok : checkTreeNode 12 85 11 [2,1,0,8,4,9,7,0,0,6,5] [10] [] t107412 = true := by
  decide +kernel
def t69495 : CertTree := (.branch false t107520 [(2,t107521),(4,t107522),(6,t107523)])
theorem t69495_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,0,9,8,7,5] [] [] t69495 = true := by
  dsimp only [t69495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107520_ok,t107521_ok,t107522_ok,t107523_ok]
  decide +kernel
def t69494 : CertTree := (.branch false t107516 [(2,t107517),(4,t107518),(7,t107519)])
theorem t69494_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,9,0,8,7,5] [] [] t69494 = true := by
  dsimp only [t69494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107516_ok,t107517_ok,t107518_ok,t107519_ok]
  decide +kernel
def t69493 : CertTree := (.conflictDup 3 5 8 10)
theorem t69493_ok : checkTreeNode 12 85 10 [2,1,0,6,9,4,0,0,8,7,5] [] [] t69493 = true := by
  decide +kernel
def t69492 : CertTree := (.conflictDup 0 3 9 11)
theorem t69492_ok : checkTreeNode 12 85 10 [2,1,9,6,0,4,0,0,8,7,5] [] [] t69492 = true := by
  decide +kernel
def t69491 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69491_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,0,0,8,7,5] [9] [] t69491 = true := by
  decide +kernel
def t69490 : CertTree := (.branch false t107512 [(2,t107513),(4,t107514),(6,t107515)])
theorem t69490_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,0,8,9,7,5] [] [] t69490 = true := by
  dsimp only [t69490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107512_ok,t107513_ok,t107514_ok,t107515_ok]
  decide +kernel
def t69489 : CertTree := (.dual 10003 [(417,p 0x5cb4a05a4e2d2622414834618830c2),(833,p 0x2e525025271e314824418820c2)] [])
theorem t69489_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,9,8,0,7,5] [] [] t69489 = true := by
  decide +kernel
def t69488 : CertTree := (.dual 12 [(1,p 0x5cb4a0a94730839441c834618830c2)] [])
theorem t69488_ok : checkTreeNode 12 85 10 [2,1,0,6,9,4,0,8,0,7,5] [] [] t69488 = true := by
  decide +kernel
def t69487 : CertTree := (.conflictDup 0 3 9 11)
theorem t69487_ok : checkTreeNode 12 85 10 [2,1,9,6,0,4,0,8,0,7,5] [] [] t69487 = true := by
  decide +kernel
def t69486 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69486_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,0,8,0,7,5] [9] [] t69486 = true := by
  decide +kernel
def t69485 : CertTree := (.branch false t107508 [(2,t107509),(4,t107510),(6,t107511)])
theorem t69485_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,0,9,7,8,5] [] [] t69485 = true := by
  dsimp only [t69485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107508_ok,t107509_ok,t107510_ok,t107511_ok]
  decide +kernel
def t69484 : CertTree := (.conflictDup 5 7 9 11)
theorem t69484_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,9,0,7,8,5] [] [] t69484 = true := by
  decide +kernel
def t69483 : CertTree := (.conflictDup 4 6 9 11)
theorem t69483_ok : checkTreeNode 12 85 10 [2,1,0,6,9,4,0,0,7,8,5] [] [] t69483 = true := by
  decide +kernel
def t69482 : CertTree := (.conflictDup 2 4 8 10)
theorem t69482_ok : checkTreeNode 12 85 10 [2,1,9,6,0,4,0,0,7,8,5] [] [] t69482 = true := by
  decide +kernel
def t69481 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69481_ok : checkTreeNode 12 85 10 [2,1,0,6,0,4,0,0,7,8,5] [9] [] t69481 = true := by
  decide +kernel
def t69435 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t69435_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,9,8,7,6,5] [] [] t69435 = true := by
  decide +kernel
def t69434 : CertTree := (.conflictDup 4 6 8 10)
theorem t69434_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,0,8,7,6,5] [] [] t69434 = true := by
  decide +kernel
def t69433 : CertTree := (.conflictDup 3 5 8 10)
theorem t69433_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,0,8,7,6,5] [] [] t69433 = true := by
  decide +kernel
def t69432 : CertTree := (.dual 10000 [(64,p 0x1344731468c41852082902),(1082,p 0x1344731468a41842082102),(128,p 0x1144731458841842082102),(382,p 0x113c63142908),(382,p 0xf3463142108),(64,p 0x79a318a),(382,p 0x1e318c)] [])
theorem t69432_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,0,8,7,6,5] [] [] t69432 = true := by
  decide +kernel
def t69431 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69431_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,0,8,7,6,5] [9] [] t69431 = true := by
  decide +kernel
def t69430 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t69430_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,9,7,6,5] [] [] t69430 = true := by
  decide +kernel
def t69429 : CertTree := (.conflictDup 4 6 8 10)
theorem t69429_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,8,0,7,6,5] [] [] t69429 = true := by
  decide +kernel
def t69428 : CertTree := (.conflictDup 3 5 8 10)
theorem t69428_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,8,0,7,6,5] [] [] t69428 = true := by
  decide +kernel
def t69427 : CertTree := (.dual 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] [])
theorem t69427_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,8,0,7,6,5] [] [] t69427 = true := by
  decide +kernel
def t69426 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69426_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,0,7,6,5] [9] [] t69426 = true := by
  decide +kernel
def t69425 : CertTree := (.branch false t107480 [(2,t107481),(3,t107482),(6,t107483)])
theorem t69425_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,0,9,7,6,5] [] [] t69425 = true := by
  dsimp only [t69425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107480_ok,t107481_ok,t107482_ok,t107483_ok]
  decide +kernel
def t69424 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t69424_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,9,0,7,6,5] [] [] t69424 = true := by
  decide +kernel
def t69423 : CertTree := (.conflictDup 3 5 8 10)
theorem t69423_ok : checkTreeNode 12 85 10 [2,1,0,9,4,8,0,0,7,6,5] [] [] t69423 = true := by
  decide +kernel
def t69422 : CertTree := (.conflictDup 0 3 4 6)
theorem t69422_ok : checkTreeNode 12 85 10 [2,1,9,0,4,8,0,0,7,6,5] [] [] t69422 = true := by
  decide +kernel
def t69421 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69421_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,0,0,7,6,5] [9] [] t69421 = true := by
  decide +kernel
def t69420 : CertTree := (.branch false t107476 [(2,t107477),(5,t107478),(6,t107479)])
theorem t69420_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,0,9,7,6,5] [] [] t69420 = true := by
  dsimp only [t69420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107476_ok,t107477_ok,t107478_ok,t107479_ok]
  decide +kernel
def t69419 : CertTree := (.branch false t107472 [(2,t107473),(5,t107474),(7,t107475)])
theorem t69419_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,9,0,7,6,5] [] [] t69419 = true := by
  dsimp only [t69419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107472_ok,t107473_ok,t107474_ok,t107475_ok]
  decide +kernel
def t69418 : CertTree := (.conflictDup 4 6 8 10)
theorem t69418_ok : checkTreeNode 12 85 10 [2,1,0,8,4,9,0,0,7,6,5] [] [] t69418 = true := by
  decide +kernel
def t69417 : CertTree := (.conflictDup 1 4 8 11)
theorem t69417_ok : checkTreeNode 12 85 10 [2,1,9,8,4,0,0,0,7,6,5] [] [] t69417 = true := by
  decide +kernel
def t69416 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t69416_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,0,0,7,6,5] [9] [] t69416 = true := by
  decide +kernel
def t69415 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t69415_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,9,7,8,6,5] [] [] t69415 = true := by
  decide +kernel
def t69414 : CertTree := (.branch false t107468 [(2,t107469),(3,t107470),(6,t107471)])
theorem t69414_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,0,7,8,6,5] [] [] t69414 = true := by
  dsimp only [t69414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107468_ok,t107469_ok,t107470_ok,t107471_ok]
  decide +kernel
def t69413 : CertTree := (.branch false t107464 [(2,t107465),(5,t107466),(6,t107467)])
theorem t69413_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,0,7,8,6,5] [] [] t69413 = true := by
  dsimp only [t69413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107464_ok,t107465_ok,t107466_ok,t107467_ok]
  decide +kernel
def t69412 : CertTree := (.dual 10000 [(64,p 0x1344731468c41852082902),(1082,p 0x1344731468a41842082102),(128,p 0x1144731458841842082102),(382,p 0x113c63142908),(382,p 0xf3463142108),(64,p 0x79a318a),(382,p 0x1e318c)] [])
theorem t69412_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,0,7,8,6,5] [] [] t69412 = true := by
  decide +kernel
def t69411 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69411_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,0,7,8,6,5] [9] [] t69411 = true := by
  decide +kernel
def t69410 : CertTree := (.conflictDup 6 8 8 10)
theorem t69410_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,7,9,6,5] [] [] t69410 = true := by
  decide +kernel
def t69409 : CertTree := (.branch false t107460 [(2,t107461),(3,t107462),(8,t107463)])
theorem t69409_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,8,7,0,6,5] [] [] t69409 = true := by
  dsimp only [t69409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107460_ok,t107461_ok,t107462_ok,t107463_ok]
  decide +kernel
def t69408 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69408_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,8,7,0,6,5] [] [] t69408 = true := by
  decide +kernel
def t69407 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x4a523463142108),(1,p 0x94a4318c)] [])
theorem t69407_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,8,7,0,6,5] [] [] t69407 = true := by
  decide +kernel
def t69406 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69406_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,7,0,6,5] [9] [] t69406 = true := by
  decide +kernel
def t69405 : CertTree := (.branch false t107456 [(2,t107457),(3,t107458),(6,t107459)])
theorem t69405_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,0,7,9,6,5] [] [] t69405 = true := by
  dsimp only [t69405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107456_ok,t107457_ok,t107458_ok,t107459_ok]
  decide +kernel
def t69404 : CertTree := (.branch false t107452 [(2,t107453),(3,t107454),(8,t107455)])
theorem t69404_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,9,7,0,6,5] [] [] t69404 = true := by
  dsimp only [t69404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107452_ok,t107453_ok,t107454_ok,t107455_ok]
  decide +kernel
def t69403 : CertTree := (.branch false t107448 [(2,t107449),(6,t107450),(8,t107451)])
theorem t69403_ok : checkTreeNode 12 85 10 [2,1,0,9,4,8,0,7,0,6,5] [] [] t69403 = true := by
  dsimp only [t69403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107448_ok,t107449_ok,t107450_ok,t107451_ok]
  decide +kernel
def t69402 : CertTree := (.conflictDup 0 3 4 6)
theorem t69402_ok : checkTreeNode 12 85 10 [2,1,9,0,4,8,0,7,0,6,5] [] [] t69402 = true := by
  decide +kernel
def t69401 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69401_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,0,7,0,6,5] [9] [] t69401 = true := by
  decide +kernel
def t69400 : CertTree := (.branch false t107444 [(2,t107445),(5,t107446),(6,t107447)])
theorem t69400_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,0,7,9,6,5] [] [] t69400 = true := by
  dsimp only [t69400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107444_ok,t107445_ok,t107446_ok,t107447_ok]
  decide +kernel
def t69399 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69399_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,9,7,0,6,5] [] [] t69399 = true := by
  decide +kernel
def t69398 : CertTree := (.branch false t107440 [(2,t107441),(6,t107442),(8,t107443)])
theorem t69398_ok : checkTreeNode 12 85 10 [2,1,0,8,4,9,0,7,0,6,5] [] [] t69398 = true := by
  dsimp only [t69398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107440_ok,t107441_ok,t107442_ok,t107443_ok]
  decide +kernel
def t69397 : CertTree := (.conflictDup 0 3 3 5)
theorem t69397_ok : checkTreeNode 12 85 10 [2,1,9,8,4,0,0,7,0,6,5] [] [] t69397 = true := by
  decide +kernel
def t69396 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t69396_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,0,7,0,6,5] [9] [] t69396 = true := by
  decide +kernel
def t69395 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t69395_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,9,8,6,5] [] [] t69395 = true := by
  decide +kernel
def t69394 : CertTree := (.branch false t107436 [(2,t107437),(3,t107438),(7,t107439)])
theorem t69394_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,7,0,8,6,5] [] [] t69394 = true := by
  dsimp only [t69394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107436_ok,t107437_ok,t107438_ok,t107439_ok]
  decide +kernel
def t69393 : CertTree := (.branch false t107432 [(2,t107433),(5,t107434),(7,t107435)])
theorem t69393_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,7,0,8,6,5] [] [] t69393 = true := by
  dsimp only [t69393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107432_ok,t107433_ok,t107434_ok,t107435_ok]
  decide +kernel
def t69392 : CertTree := (.dual 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] [])
theorem t69392_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,7,0,8,6,5] [] [] t69392 = true := by
  decide +kernel
def t69391 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69391_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,0,8,6,5] [9] [] t69391 = true := by
  decide +kernel
def t69390 : CertTree := (.conflictDup 6 8 8 10)
theorem t69390_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,8,9,6,5] [] [] t69390 = true := by
  decide +kernel
def t69389 : CertTree := (.branch false t107428 [(2,t107429),(3,t107430),(8,t107431)])
theorem t69389_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,7,8,0,6,5] [] [] t69389 = true := by
  dsimp only [t69389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107428_ok,t107429_ok,t107430_ok,t107431_ok]
  decide +kernel
def t69388 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69388_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,7,8,0,6,5] [] [] t69388 = true := by
  decide +kernel
def t69387 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x4a523463142108),(1,p 0x94a4318c)] [])
theorem t69387_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,7,8,0,6,5] [] [] t69387 = true := by
  decide +kernel
def t69386 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69386_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,8,0,6,5] [9] [] t69386 = true := by
  decide +kernel
def t69385 : CertTree := (.conflictDup 5 7 8 10)
theorem t69385_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,7,0,9,6,5] [] [] t69385 = true := by
  decide +kernel
def t69384 : CertTree := (.branch false t107424 [(2,t107425),(3,t107426),(8,t107427)])
theorem t69384_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,7,9,0,6,5] [] [] t69384 = true := by
  dsimp only [t69384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107424_ok,t107425_ok,t107426_ok,t107427_ok]
  decide +kernel
def t69383 : CertTree := (.branch false t107420 [(2,t107421),(7,t107422),(8,t107423)])
theorem t69383_ok : checkTreeNode 12 85 10 [2,1,0,9,4,8,7,0,0,6,5] [] [] t69383 = true := by
  dsimp only [t69383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107420_ok,t107421_ok,t107422_ok,t107423_ok]
  decide +kernel
def t69382 : CertTree := (.conflictDup 0 3 4 6)
theorem t69382_ok : checkTreeNode 12 85 10 [2,1,9,0,4,8,7,0,0,6,5] [] [] t69382 = true := by
  decide +kernel
def t69381 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t69381_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,7,0,0,6,5] [9] [] t69381 = true := by
  decide +kernel
def t69380 : CertTree := (.branch false t107416 [(2,t107417),(5,t107418),(7,t107419)])
theorem t69380_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,7,0,9,6,5] [] [] t69380 = true := by
  dsimp only [t69380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107416_ok,t107417_ok,t107418_ok,t107419_ok]
  decide +kernel
def t69379 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69379_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,7,9,0,6,5] [] [] t69379 = true := by
  decide +kernel
def t69378 : CertTree := (.branch false t107412 [(2,t107413),(7,t107414),(8,t107415)])
theorem t69378_ok : checkTreeNode 12 85 10 [2,1,0,8,4,9,7,0,0,6,5] [] [] t69378 = true := by
  dsimp only [t69378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107412_ok,t107413_ok,t107414_ok,t107415_ok]
  decide +kernel
def t69377 : CertTree := (.conflictDup 0 3 3 5)
theorem t69377_ok : checkTreeNode 12 85 10 [2,1,9,8,4,0,7,0,0,6,5] [] [] t69377 = true := by
  decide +kernel
def t69376 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t69376_ok : checkTreeNode 12 85 10 [2,1,0,8,4,0,7,0,0,6,5] [9] [] t69376 = true := by
  decide +kernel
def t37209 : CertTree := (.branch false t69491 [(2,t69492),(4,t69493),(6,t69494),(7,t69495)])
theorem t37209_ok : checkTreeNode 12 85 9 [2,1,0,6,0,4,0,0,8,7,5] [] [] t37209 = true := by
  dsimp only [t37209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69491_ok,t69492_ok,t69493_ok,t69494_ok,t69495_ok]
  decide +kernel
def t37208 : CertTree := (.branch false t69486 [(2,t69487),(4,t69488),(6,t69489),(8,t69490)])
theorem t37208_ok : checkTreeNode 12 85 9 [2,1,0,6,0,4,0,8,0,7,5] [] [] t37208 = true := by
  dsimp only [t37208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69486_ok,t69487_ok,t69488_ok,t69489_ok,t69490_ok]
  decide +kernel
def t37207 : CertTree := (.conflictDup 5 7 9 11)
theorem t37207_ok : checkTreeNode 12 85 9 [2,1,0,6,0,4,8,0,0,7,5] [] [] t37207 = true := by
  decide +kernel
def t37206 : CertTree := (.conflictDup 4 6 9 11)
theorem t37206_ok : checkTreeNode 12 85 9 [2,1,0,6,8,4,0,0,0,7,5] [] [] t37206 = true := by
  decide +kernel
def t37205 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t37205_ok : checkTreeNode 12 85 9 [2,1,8,6,0,4,0,0,0,7,5] [] [] t37205 = true := by
  decide +kernel
def t37204 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37204_ok : checkTreeNode 12 85 9 [2,1,0,6,0,4,0,0,0,7,5] [8] [] t37204 = true := by
  decide +kernel
def t37203 : CertTree := (.branch false t69481 [(2,t69482),(4,t69483),(6,t69484),(7,t69485)])
theorem t37203_ok : checkTreeNode 12 85 9 [2,1,0,6,0,4,0,0,7,8,5] [] [] t37203 = true := by
  dsimp only [t37203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69481_ok,t69482_ok,t69483_ok,t69484_ok,t69485_ok]
  decide +kernel
def t37202 : CertTree := (.dual 9997 [(208,p 0x172d4916a41728e626414834618830c2),(834,p 0x172d4916a41320e61e314824418820c2),(416,p 0x172d4916a41120e61e314824418820c2),(625,p 0xa528294a)] [])
theorem t37202_ok : checkTreeNode 12 85 9 [2,1,0,6,0,4,0,8,7,0,5] [] [] t37202 = true := by
  decide +kernel
def t37201 : CertTree := (.dual 9997 [(333,p 0x172d492e520e250622394834618830c2),(667,p 0x172d492a4a0e25061e394824418820c2),(333,p 0x172d492a4a0e21061e314824418820c2)] [])
theorem t37201_ok : checkTreeNode 12 85 9 [2,1,0,6,0,4,8,0,7,0,5] [] [] t37201 = true := by
  decide +kernel
def t37200 : CertTree := (.dual 10005 [(312,p 0x172d492eb92730839439c834618830c2),(313,p 0x172d492eb92730839439c834518828c2),(313,p 0x172d492ea92730839439c834518828c2)] [])
theorem t37200_ok : checkTreeNode 12 85 9 [2,1,0,6,8,4,0,0,7,0,5] [] [] t37200 = true := by
  decide +kernel
def t37199 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t37199_ok : checkTreeNode 12 85 9 [2,1,8,6,0,4,0,0,7,0,5] [] [] t37199 = true := by
  decide +kernel
def t37198 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t37198_ok : checkTreeNode 12 85 9 [2,1,0,6,0,4,0,0,7,0,5] [8] [] t37198 = true := by
  decide +kernel
def t37173 : CertTree := (.branch false t69431 [(2,t69432),(3,t69433),(5,t69434),(6,t69435)])
theorem t37173_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,8,7,6,5] [] [] t37173 = true := by
  dsimp only [t37173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69431_ok,t69432_ok,t69433_ok,t69434_ok,t69435_ok]
  decide +kernel
def t37172 : CertTree := (.branch false t69426 [(2,t69427),(3,t69428),(5,t69429),(7,t69430)])
theorem t37172_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,0,7,6,5] [] [] t37172 = true := by
  dsimp only [t37172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69426_ok,t69427_ok,t69428_ok,t69429_ok,t69430_ok]
  decide +kernel
def t37171 : CertTree := (.branch false t69421 [(2,t69422),(3,t69423),(6,t69424),(7,t69425)])
theorem t37171_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,0,7,6,5] [] [] t37171 = true := by
  dsimp only [t37171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69421_ok,t69422_ok,t69423_ok,t69424_ok,t69425_ok]
  decide +kernel
def t37170 : CertTree := (.branch false t69416 [(2,t69417),(5,t69418),(6,t69419),(7,t69420)])
theorem t37170_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,0,7,6,5] [] [] t37170 = true := by
  dsimp only [t37170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69416_ok,t69417_ok,t69418_ok,t69419_ok,t69420_ok]
  decide +kernel
def t37169 : CertTree := (.conflictDup 0 3 9 11)
theorem t37169_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,0,7,6,5] [] [] t37169 = true := by
  decide +kernel
def t37168 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37168_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,0,7,6,5] [8] [] t37168 = true := by
  decide +kernel
def t37167 : CertTree := (.branch false t69411 [(2,t69412),(3,t69413),(5,t69414),(6,t69415)])
theorem t37167_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,7,8,6,5] [] [] t37167 = true := by
  dsimp only [t37167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69411_ok,t69412_ok,t69413_ok,t69414_ok,t69415_ok]
  decide +kernel
def t37166 : CertTree := (.branch false t69406 [(2,t69407),(3,t69408),(5,t69409),(8,t69410)])
theorem t37166_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,7,0,6,5] [] [] t37166 = true := by
  dsimp only [t37166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69406_ok,t69407_ok,t69408_ok,t69409_ok,t69410_ok]
  decide +kernel
def t37165 : CertTree := (.branch false t69401 [(2,t69402),(3,t69403),(6,t69404),(8,t69405)])
theorem t37165_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,7,0,6,5] [] [] t37165 = true := by
  dsimp only [t37165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69401_ok,t69402_ok,t69403_ok,t69404_ok,t69405_ok]
  decide +kernel
def t37164 : CertTree := (.branch false t69396 [(2,t69397),(5,t69398),(6,t69399),(8,t69400)])
theorem t37164_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,7,0,6,5] [] [] t37164 = true := by
  dsimp only [t37164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69396_ok,t69397_ok,t69398_ok,t69399_ok,t69400_ok]
  decide +kernel
def t37163 : CertTree := (.conflictDup 0 3 9 11)
theorem t37163_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,7,0,6,5] [] [] t37163 = true := by
  decide +kernel
def t37162 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37162_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,7,0,6,5] [8] [] t37162 = true := by
  decide +kernel
def t37161 : CertTree := (.branch false t69391 [(2,t69392),(3,t69393),(5,t69394),(7,t69395)])
theorem t37161_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,0,8,6,5] [] [] t37161 = true := by
  dsimp only [t37161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69391_ok,t69392_ok,t69393_ok,t69394_ok,t69395_ok]
  decide +kernel
def t37160 : CertTree := (.branch false t69386 [(2,t69387),(3,t69388),(5,t69389),(8,t69390)])
theorem t37160_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,8,0,6,5] [] [] t37160 = true := by
  dsimp only [t37160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69386_ok,t69387_ok,t69388_ok,t69389_ok,t69390_ok]
  decide +kernel
def t37159 : CertTree := (.branch false t69381 [(2,t69382),(3,t69383),(7,t69384),(8,t69385)])
theorem t37159_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,7,0,0,6,5] [] [] t37159 = true := by
  dsimp only [t37159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69381_ok,t69382_ok,t69383_ok,t69384_ok,t69385_ok]
  decide +kernel
def t37158 : CertTree := (.branch false t69376 [(2,t69377),(5,t69378),(7,t69379),(8,t69380)])
theorem t37158_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,7,0,0,6,5] [] [] t37158 = true := by
  dsimp only [t37158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69376_ok,t69377_ok,t69378_ok,t69379_ok,t69380_ok]
  decide +kernel
def t37157 : CertTree := (.conflictDup 0 3 9 11)
theorem t37157_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,7,0,0,6,5] [] [] t37157 = true := by
  decide +kernel
def t37156 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37156_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,0,0,6,5] [8] [] t37156 = true := by
  decide +kernel
def t18727 : CertTree := (.branch false t37204 [(2,t37205),(4,t37206),(6,t37207),(7,t37208),(8,t37209)])
theorem t18727_ok : checkTreeNode 12 85 8 [2,1,0,6,0,4,0,0,0,7,5] [] [] t18727 = true := by
  dsimp only [t18727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37204_ok,t37205_ok,t37206_ok,t37207_ok,t37208_ok,t37209_ok]
  decide +kernel
def t18726 : CertTree := (.branch false t37198 [(2,t37199),(4,t37200),(6,t37201),(7,t37202),(9,t37203)])
theorem t18726_ok : checkTreeNode 12 85 8 [2,1,0,6,0,4,0,0,7,0,5] [] [] t18726 = true := by
  dsimp only [t18726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37198_ok,t37199_ok,t37200_ok,t37201_ok,t37202_ok,t37203_ok]
  decide +kernel
def t18725 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t18725_ok : checkTreeNode 12 85 8 [2,1,0,6,0,4,0,7,0,0,5] [] [] t18725 = true := by
  decide +kernel
def t18724 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t18724_ok : checkTreeNode 12 85 8 [2,1,0,6,0,4,7,0,0,0,5] [] [] t18724 = true := by
  decide +kernel
def t18723 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t18723_ok : checkTreeNode 12 85 8 [2,1,0,6,7,4,0,0,0,0,5] [] [] t18723 = true := by
  decide +kernel
def t18722 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t18722_ok : checkTreeNode 12 85 8 [2,1,7,6,0,4,0,0,0,0,5] [] [] t18722 = true := by
  decide +kernel
def t18721 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t18721_ok : checkTreeNode 12 85 8 [2,1,0,6,0,4,0,0,0,0,5] [7] [] t18721 = true := by
  decide +kernel
def t18706 : CertTree := (.branch false t37168 [(2,t37169),(3,t37170),(5,t37171),(6,t37172),(7,t37173)])
theorem t18706_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,0,7,6,5] [] [] t18706 = true := by
  dsimp only [t18706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37168_ok,t37169_ok,t37170_ok,t37171_ok,t37172_ok,t37173_ok]
  decide +kernel
def t18705 : CertTree := (.branch false t37162 [(2,t37163),(3,t37164),(5,t37165),(6,t37166),(8,t37167)])
theorem t18705_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,7,0,6,5] [] [] t18705 = true := by
  dsimp only [t18705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37162_ok,t37163_ok,t37164_ok,t37165_ok,t37166_ok,t37167_ok]
  decide +kernel
def t18704 : CertTree := (.branch false t37156 [(2,t37157),(3,t37158),(5,t37159),(7,t37160),(8,t37161)])
theorem t18704_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,7,0,0,6,5] [] [] t18704 = true := by
  dsimp only [t18704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37156_ok,t37157_ok,t37158_ok,t37159_ok,t37160_ok,t37161_ok]
  decide +kernel
def t18703 : CertTree := (.conflictDup 4 6 9 11)
theorem t18703_ok : checkTreeNode 12 85 8 [2,1,0,0,4,7,0,0,0,6,5] [] [] t18703 = true := by
  decide +kernel
def t18702 : CertTree := (.conflictDup 3 5 9 11)
theorem t18702_ok : checkTreeNode 12 85 8 [2,1,0,7,4,0,0,0,0,6,5] [] [] t18702 = true := by
  decide +kernel
def t18701 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t18701_ok : checkTreeNode 12 85 8 [2,1,7,0,4,0,0,0,0,6,5] [] [] t18701 = true := by
  decide +kernel
def t18700 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t18700_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,0,0,6,5] [7] [] t18700 = true := by
  decide +kernel
def t8718 : CertTree := (.branch false t18721 [(2,t18722),(4,t18723),(6,t18724),(7,t18725),(8,t18726),(9,t18727)])
theorem t8718_ok : checkTreeNode 12 85 7 [2,1,0,6,0,4,0,0,0,0,5] [] [] t8718 = true := by
  dsimp only [t8718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18721_ok,t18722_ok,t18723_ok,t18724_ok,t18725_ok,t18726_ok,t18727_ok]
  decide +kernel
def t8717 : CertTree := (.dual 8 [(1,p 0x5d75d320e61e68a41842082102),(1,p 0x5d344f1ce61a2108)] [])
theorem t8717_ok : checkTreeNode 12 85 7 [2,1,6,0,0,4,0,0,0,0,5] [] [] t8717 = true := by
  decide +kernel
def t8716 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t8716_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,0,0,5] [6] [] t8716 = true := by
  decide +kernel
def t8699 : CertTree := (.branch false t18700 [(2,t18701),(3,t18702),(5,t18703),(6,t18704),(7,t18705),(8,t18706)])
theorem t8699_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,0,6,5] [] [] t8699 = true := by
  dsimp only [t8699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18700_ok,t18701_ok,t18702_ok,t18703_ok,t18704_ok,t18705_ok,t18706_ok]
  decide +kernel
end Pure12L85
