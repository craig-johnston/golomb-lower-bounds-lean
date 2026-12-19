import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202571 : CertTree := (.conflictDup 2 4 7 10)
theorem t202571_ok : checkTreeNode 12 85 15 [1,7,12,11,5,0,2,14,3,6,4] [] [] t202571 = true := by
  decide +kernel
def t202570 : CertTree := (.conflictDup 3 5 5 7)
theorem t202570_ok : checkTreeNode 12 85 15 [1,7,12,11,5,14,2,0,3,6,4] [] [] t202570 = true := by
  decide +kernel
def t202569 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202569_ok : checkTreeNode 12 85 15 [1,7,12,11,5,0,2,0,3,6,4] [14] [] t202569 = true := by
  decide +kernel
def t202568 : CertTree := (.conflictDup 6 8 8 11)
theorem t202568_ok : checkTreeNode 12 85 15 [1,5,0,7,11,8,2,14,3,9,4] [] [] t202568 = true := by
  decide +kernel
def t202567 : CertTree := (.conflictDup 2 4 4 7)
theorem t202567_ok : checkTreeNode 12 85 15 [1,5,14,7,11,8,2,0,3,9,4] [] [] t202567 = true := by
  decide +kernel
def t202566 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202566_ok : checkTreeNode 12 85 15 [1,5,0,7,11,8,2,0,3,9,4] [14] [] t202566 = true := by
  decide +kernel
def t189018 : CertTree := (.branch false t202569 [(5,t202570),(7,t202571)])
theorem t189018_ok : checkTreeNode 12 85 14 [1,7,12,11,5,0,2,0,3,6,4] [] [] t189018 = true := by
  dsimp only [t189018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202569_ok,t202570_ok,t202571_ok]
  decide +kernel
def t189017 : CertTree := (.branch false t202566 [(2,t202567),(7,t202568)])
theorem t189017_ok : checkTreeNode 12 85 14 [1,5,0,7,11,8,2,0,3,9,4] [] [] t189017 = true := by
  dsimp only [t189017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202566_ok,t202567_ok,t202568_ok]
  decide +kernel
def t162444 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t162444_ok : checkTreeNode 12 85 13 [1,7,0,11,5,0,2,12,3,6,4] [] [] t162444 = true := by
  decide +kernel
def t162443 : CertTree := (.dual 4 [(1,p 0x264a0e1c318818c2),(1,p 0x18c6)] [])
theorem t162443_ok : checkTreeNode 12 85 13 [1,7,0,11,5,12,2,0,3,6,4] [] [] t162443 = true := by
  decide +kernel
def t162442 : CertTree := (.advance 8 11 t189018)
theorem t162442_ok : checkTreeNode 12 85 13 [1,7,12,11,5,0,2,0,3,6,4] [] [] t162442 = true := by
  dsimp only [t162442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189018_ok]
  decide +kernel
def t162441 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162441_ok : checkTreeNode 12 85 13 [1,7,0,11,5,0,2,0,3,6,4] [12] [] t162441 = true := by
  decide +kernel
def t162440 : CertTree := (.conflictDup 6 8 8 11)
theorem t162440_ok : checkTreeNode 12 85 13 [1,5,0,9,8,0,2,12,3,7,4] [] [] t162440 = true := by
  decide +kernel
def t162439 : CertTree := (.conflictDup 5 7 8 11)
theorem t162439_ok : checkTreeNode 12 85 13 [1,5,0,9,8,12,2,0,3,7,4] [] [] t162439 = true := by
  decide +kernel
def t162438 : CertTree := (.conflictDup 1 3 3 5)
theorem t162438_ok : checkTreeNode 12 85 13 [1,5,12,9,8,0,2,0,3,7,4] [] [] t162438 = true := by
  decide +kernel
def t162437 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162437_ok : checkTreeNode 12 85 13 [1,5,0,9,8,0,2,0,3,7,4] [12] [] t162437 = true := by
  decide +kernel
def t162436 : CertTree := (.conflictDup 6 8 8 11)
theorem t162436_ok : checkTreeNode 12 85 13 [1,5,0,8,9,0,2,12,3,7,4] [] [] t162436 = true := by
  decide +kernel
def t162435 : CertTree := (.conflictDup 5 7 8 11)
theorem t162435_ok : checkTreeNode 12 85 13 [1,5,0,8,9,12,2,0,3,7,4] [] [] t162435 = true := by
  decide +kernel
def t162434 : CertTree := (.conflictDup 1 3 3 5)
theorem t162434_ok : checkTreeNode 12 85 13 [1,5,12,8,9,0,2,0,3,7,4] [] [] t162434 = true := by
  decide +kernel
def t162433 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162433_ok : checkTreeNode 12 85 13 [1,5,0,8,9,0,2,0,3,7,4] [12] [] t162433 = true := by
  decide +kernel
def t162432 : CertTree := (.conflictDup 6 8 9 11)
theorem t162432_ok : checkTreeNode 12 85 13 [1,5,0,8,11,7,2,12,3,10,4] [] [] t162432 = true := by
  decide +kernel
def t162431 : CertTree := (.conflictDup 1 3 8 11)
theorem t162431_ok : checkTreeNode 12 85 13 [1,5,12,8,11,7,2,0,3,10,4] [] [] t162431 = true := by
  decide +kernel
def t162430 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t162430_ok : checkTreeNode 12 85 13 [1,5,0,8,11,7,2,0,3,10,4] [12] [] t162430 = true := by
  decide +kernel
def t162429 : CertTree := (.advance 9 11 t189017)
theorem t162429_ok : checkTreeNode 12 85 13 [1,5,0,7,11,8,2,0,3,9,4] [] [] t162429 = true := by
  dsimp only [t162429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189017_ok]
  decide +kernel
def t124476 : CertTree := (.conflictDup 6 8 8 11)
theorem t124476_ok : checkTreeNode 12 85 12 [1,7,0,0,5,0,2,11,3,6,4] [] [] t124476 = true := by
  decide +kernel
def t124475 : CertTree := (.conflictDup 5 7 8 11)
theorem t124475_ok : checkTreeNode 12 85 12 [1,7,0,0,5,11,2,0,3,6,4] [] [] t124475 = true := by
  decide +kernel
def t124474 : CertTree := (.branch false t162441 [(2,t162442),(5,t162443),(7,t162444)])
theorem t124474_ok : checkTreeNode 12 85 12 [1,7,0,11,5,0,2,0,3,6,4] [] [] t124474 = true := by
  dsimp only [t124474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162441_ok,t162442_ok,t162443_ok,t162444_ok]
  decide +kernel
def t124473 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162106)] [])
theorem t124473_ok : checkTreeNode 12 85 12 [1,7,11,0,5,0,2,0,3,6,4] [] [] t124473 = true := by
  decide +kernel
def t124472 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t124472_ok : checkTreeNode 12 85 12 [1,7,0,0,5,0,2,0,3,6,4] [11] [] t124472 = true := by
  decide +kernel
def t124471 : CertTree := (.branch false t162437 [(2,t162438),(5,t162439),(7,t162440)])
theorem t124471_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,2,0,3,7,4] [] [] t124471 = true := by
  dsimp only [t124471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162437_ok,t162438_ok,t162439_ok,t162440_ok]
  decide +kernel
def t124470 : CertTree := (.branch false t162433 [(2,t162434),(5,t162435),(7,t162436)])
theorem t124470_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,2,0,3,7,4] [] [] t124470 = true := by
  dsimp only [t124470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162433_ok,t162434_ok,t162435_ok,t162436_ok]
  decide +kernel
def t124469 : CertTree := (.conflictDup 7 9 9 11)
theorem t124469_ok : checkTreeNode 12 85 12 [1,5,0,8,0,7,2,11,3,10,4] [] [] t124469 = true := by
  decide +kernel
def t124468 : CertTree := (.branch false t162430 [(2,t162431),(7,t162432)])
theorem t124468_ok : checkTreeNode 12 85 12 [1,5,0,8,11,7,2,0,3,10,4] [] [] t124468 = true := by
  dsimp only [t124468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162430_ok,t162431_ok,t162432_ok]
  decide +kernel
def t124467 : CertTree := (.conflictDup 0 3 8 11)
theorem t124467_ok : checkTreeNode 12 85 12 [1,5,11,8,0,7,2,0,3,10,4] [] [] t124467 = true := by
  decide +kernel
def t124466 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124466_ok : checkTreeNode 12 85 12 [1,5,0,8,0,7,2,0,3,10,4] [11] [] t124466 = true := by
  decide +kernel
def t124465 : CertTree := (.conflictDup 6 8 9 11)
theorem t124465_ok : checkTreeNode 12 85 12 [1,5,0,7,0,8,2,11,3,9,4] [] [] t124465 = true := by
  decide +kernel
def t124464 : CertTree := (.advance 8 10 t162429)
theorem t124464_ok : checkTreeNode 12 85 12 [1,5,0,7,11,8,2,0,3,9,4] [] [] t124464 = true := by
  dsimp only [t124464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162429_ok]
  decide +kernel
def t124463 : CertTree := (.conflictDup 1 3 8 11)
theorem t124463_ok : checkTreeNode 12 85 12 [1,5,11,7,0,8,2,0,3,9,4] [] [] t124463 = true := by
  decide +kernel
def t124462 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124462_ok : checkTreeNode 12 85 12 [1,5,0,7,0,8,2,0,3,9,4] [11] [] t124462 = true := by
  decide +kernel
def t87522 : CertTree := (.branch false t124472 [(2,t124473),(3,t124474),(5,t124475),(7,t124476)])
theorem t87522_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,2,0,3,6,4] [] [] t87522 = true := by
  dsimp only [t87522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124472_ok,t124473_ok,t124474_ok,t124475_ok,t124476_ok]
  decide +kernel
def t87521 : CertTree := (.conflictDup 6 8 9 11)
theorem t87521_ok : checkTreeNode 12 85 11 [1,6,0,9,5,0,2,10,3,8,4] [] [] t87521 = true := by
  decide +kernel
def t87520 : CertTree := (.conflictDup 5 7 9 11)
theorem t87520_ok : checkTreeNode 12 85 11 [1,6,0,9,5,10,2,0,3,8,4] [] [] t87520 = true := by
  decide +kernel
def t87519 : CertTree := (.dual 10001 [(714,p 0x5ca41c89062873103186),(715,p 0x2a4a0e3c73143188)] [])
theorem t87519_ok : checkTreeNode 12 85 11 [1,6,10,9,5,0,2,0,3,8,4] [] [] t87519 = true := by
  decide +kernel
def t87518 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87518_ok : checkTreeNode 12 85 11 [1,6,0,9,5,0,2,0,3,8,4] [10] [] t87518 = true := by
  decide +kernel
def t87517 : CertTree := (.conflictDup 6 8 9 11)
theorem t87517_ok : checkTreeNode 12 85 11 [1,6,0,5,9,0,2,10,3,8,4] [] [] t87517 = true := by
  decide +kernel
def t87516 : CertTree := (.conflictDup 5 7 9 11)
theorem t87516_ok : checkTreeNode 12 85 11 [1,6,0,5,9,10,2,0,3,8,4] [] [] t87516 = true := by
  decide +kernel
def t87515 : CertTree := (.conflictDup 2 4 8 11)
theorem t87515_ok : checkTreeNode 12 85 11 [1,6,10,5,9,0,2,0,3,8,4] [] [] t87515 = true := by
  decide +kernel
def t87514 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87514_ok : checkTreeNode 12 85 11 [1,6,0,5,9,0,2,0,3,8,4] [10] [] t87514 = true := by
  decide +kernel
def t87513 : CertTree := (.advance 9 11 t124471)
theorem t87513_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,2,0,3,7,4] [] [] t87513 = true := by
  dsimp only [t87513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124471_ok]
  decide +kernel
def t87512 : CertTree := (.advance 9 11 t124470)
theorem t87512_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,2,0,3,7,4] [] [] t87512 = true := by
  dsimp only [t87512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124470_ok]
  decide +kernel
def t87511 : CertTree := (.conflictDup 4 7 8 11)
theorem t87511_ok : checkTreeNode 12 85 11 [1,5,0,0,8,7,2,0,3,10,4] [] [] t87511 = true := by
  decide +kernel
def t87510 : CertTree := (.conflictDup 4 6 6 9)
theorem t87510_ok : checkTreeNode 12 85 11 [1,5,0,0,8,7,2,10,3,0,4] [] [] t87510 = true := by
  decide +kernel
def t87509 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t87509_ok : checkTreeNode 12 85 11 [1,5,0,10,8,7,2,0,3,0,4] [] [] t87509 = true := by
  decide +kernel
def t87508 : CertTree := (.conflictDup 1 3 4 6)
theorem t87508_ok : checkTreeNode 12 85 11 [1,5,10,0,8,7,2,0,3,0,4] [] [] t87508 = true := by
  decide +kernel
def t87507 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t87507_ok : checkTreeNode 12 85 11 [1,5,0,0,8,7,2,0,3,0,4] [10] [] t87507 = true := by
  decide +kernel
def t87506 : CertTree := (.branch false t124466 [(2,t124467),(4,t124468),(7,t124469)])
theorem t87506_ok : checkTreeNode 12 85 11 [1,5,0,8,0,7,2,0,3,10,4] [] [] t87506 = true := by
  dsimp only [t87506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124466_ok,t124467_ok,t124468_ok,t124469_ok]
  decide +kernel
def t87505 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t87505_ok : checkTreeNode 12 85 11 [1,5,0,8,0,7,2,10,3,0,4] [] [] t87505 = true := by
  decide +kernel
def t87504 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t87504_ok : checkTreeNode 12 85 11 [1,5,0,8,10,7,2,0,3,0,4] [] [] t87504 = true := by
  decide +kernel
def t87503 : CertTree := (.dual 11 [(1,p 0x2e5a924c941c4a0c3c72902946),(1,p 0x172d49264a0e21061e2948)] [])
theorem t87503_ok : checkTreeNode 12 85 11 [1,5,10,8,0,7,2,0,3,0,4] [] [] t87503 = true := by
  decide +kernel
def t87502 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t87502_ok : checkTreeNode 12 85 11 [1,5,0,8,0,7,2,0,3,0,4] [10] [] t87502 = true := by
  decide +kernel
def t87501 : CertTree := (.conflictDup 6 8 9 11)
theorem t87501_ok : checkTreeNode 12 85 11 [1,5,0,9,7,0,2,10,3,8,4] [] [] t87501 = true := by
  decide +kernel
def t87500 : CertTree := (.conflictDup 5 7 9 11)
theorem t87500_ok : checkTreeNode 12 85 11 [1,5,0,9,7,10,2,0,3,8,4] [] [] t87500 = true := by
  decide +kernel
def t87499 : CertTree := (.conflictDup 1 3 8 11)
theorem t87499_ok : checkTreeNode 12 85 11 [1,5,10,9,7,0,2,0,3,8,4] [] [] t87499 = true := by
  decide +kernel
def t87498 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87498_ok : checkTreeNode 12 85 11 [1,5,0,9,7,0,2,0,3,8,4] [10] [] t87498 = true := by
  decide +kernel
def t87497 : CertTree := (.conflictDup 7 9 9 11)
theorem t87497_ok : checkTreeNode 12 85 11 [1,5,0,8,7,0,2,10,3,9,4] [] [] t87497 = true := by
  decide +kernel
def t87496 : CertTree := (.conflictDup 5 7 8 10)
theorem t87496_ok : checkTreeNode 12 85 11 [1,5,0,8,7,10,2,0,3,9,4] [] [] t87496 = true := by
  decide +kernel
def t87495 : CertTree := (.conflictDup 0 3 8 11)
theorem t87495_ok : checkTreeNode 12 85 11 [1,5,10,8,7,0,2,0,3,9,4] [] [] t87495 = true := by
  decide +kernel
def t87494 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87494_ok : checkTreeNode 12 85 11 [1,5,0,8,7,0,2,0,3,9,4] [10] [] t87494 = true := by
  decide +kernel
def t87493 : CertTree := (.conflictDup 6 8 9 11)
theorem t87493_ok : checkTreeNode 12 85 11 [1,5,0,7,9,0,2,10,3,8,4] [] [] t87493 = true := by
  decide +kernel
def t87492 : CertTree := (.conflictDup 5 7 9 11)
theorem t87492_ok : checkTreeNode 12 85 11 [1,5,0,7,9,10,2,0,3,8,4] [] [] t87492 = true := by
  decide +kernel
def t87491 : CertTree := (.conflictDup 1 3 8 11)
theorem t87491_ok : checkTreeNode 12 85 11 [1,5,10,7,9,0,2,0,3,8,4] [] [] t87491 = true := by
  decide +kernel
def t87490 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87490_ok : checkTreeNode 12 85 11 [1,5,0,7,9,0,2,0,3,8,4] [10] [] t87490 = true := by
  decide +kernel
def t87489 : CertTree := (.branch false t124462 [(2,t124463),(4,t124464),(7,t124465)])
theorem t87489_ok : checkTreeNode 12 85 11 [1,5,0,7,0,8,2,0,3,9,4] [] [] t87489 = true := by
  dsimp only [t87489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124462_ok,t124463_ok,t124464_ok,t124465_ok]
  decide +kernel
def t87488 : CertTree := (.conflictDup 7 9 9 11)
theorem t87488_ok : checkTreeNode 12 85 11 [1,5,0,7,8,0,2,10,3,9,4] [] [] t87488 = true := by
  decide +kernel
def t87487 : CertTree := (.conflictDup 5 7 8 10)
theorem t87487_ok : checkTreeNode 12 85 11 [1,5,0,7,8,10,2,0,3,9,4] [] [] t87487 = true := by
  decide +kernel
def t87486 : CertTree := (.conflictDup 0 3 8 11)
theorem t87486_ok : checkTreeNode 12 85 11 [1,5,10,7,8,0,2,0,3,9,4] [] [] t87486 = true := by
  decide +kernel
def t87485 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87485_ok : checkTreeNode 12 85 11 [1,5,0,7,8,0,2,0,3,9,4] [10] [] t87485 = true := by
  decide +kernel
def t51635 : CertTree := (.advance 9 11 t87522)
theorem t51635_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,2,0,3,6,4] [] [] t51635 = true := by
  dsimp only [t51635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87522_ok]
  decide +kernel
def t51634 : CertTree := (.conflictDup 7 9 9 11)
theorem t51634_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,2,9,3,8,4] [] [] t51634 = true := by
  decide +kernel
def t51633 : CertTree := (.conflictDup 5 7 8 10)
theorem t51633_ok : checkTreeNode 12 85 10 [1,6,0,0,5,9,2,0,3,8,4] [] [] t51633 = true := by
  decide +kernel
def t51632 : CertTree := (.branch false t87518 [(2,t87519),(5,t87520),(7,t87521)])
theorem t51632_ok : checkTreeNode 12 85 10 [1,6,0,9,5,0,2,0,3,8,4] [] [] t51632 = true := by
  dsimp only [t51632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87518_ok,t87519_ok,t87520_ok,t87521_ok]
  decide +kernel
def t51631 : CertTree := (.conflictDup 1 3 8 11)
theorem t51631_ok : checkTreeNode 12 85 10 [1,6,9,0,5,0,2,0,3,8,4] [] [] t51631 = true := by
  decide +kernel
def t51630 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51630_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,2,0,3,8,4] [9] [] t51630 = true := by
  decide +kernel
def t51629 : CertTree := (.conflictDup 7 9 9 11)
theorem t51629_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,2,9,3,8,4] [] [] t51629 = true := by
  decide +kernel
def t51628 : CertTree := (.conflictDup 5 7 8 10)
theorem t51628_ok : checkTreeNode 12 85 10 [1,6,0,5,0,9,2,0,3,8,4] [] [] t51628 = true := by
  decide +kernel
def t51627 : CertTree := (.branch false t87514 [(2,t87515),(5,t87516),(7,t87517)])
theorem t51627_ok : checkTreeNode 12 85 10 [1,6,0,5,9,0,2,0,3,8,4] [] [] t51627 = true := by
  dsimp only [t51627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87514_ok,t87515_ok,t87516_ok,t87517_ok]
  decide +kernel
def t51626 : CertTree := (.conflictDup 1 3 8 11)
theorem t51626_ok : checkTreeNode 12 85 10 [1,6,9,5,0,0,2,0,3,8,4] [] [] t51626 = true := by
  decide +kernel
def t51625 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51625_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,2,0,3,8,4] [9] [] t51625 = true := by
  decide +kernel
def t51624 : CertTree := (.conflictDup 6 8 9 11)
theorem t51624_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,9,3,7,4] [] [] t51624 = true := by
  decide +kernel
def t51623 : CertTree := (.conflictDup 5 7 9 11)
theorem t51623_ok : checkTreeNode 12 85 10 [1,5,0,0,8,9,2,0,3,7,4] [] [] t51623 = true := by
  decide +kernel
def t51622 : CertTree := (.advance 8 10 t87513)
theorem t51622_ok : checkTreeNode 12 85 10 [1,5,0,9,8,0,2,0,3,7,4] [] [] t51622 = true := by
  dsimp only [t51622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87513_ok]
  decide +kernel
def t51621 : CertTree := (.conflictDup 1 3 8 11)
theorem t51621_ok : checkTreeNode 12 85 10 [1,5,9,0,8,0,2,0,3,7,4] [] [] t51621 = true := by
  decide +kernel
def t51620 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51620_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,0,3,7,4] [9] [] t51620 = true := by
  decide +kernel
def t51619 : CertTree := (.conflictDup 6 8 9 11)
theorem t51619_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,9,3,7,4] [] [] t51619 = true := by
  decide +kernel
def t51618 : CertTree := (.conflictDup 5 7 9 11)
theorem t51618_ok : checkTreeNode 12 85 10 [1,5,0,8,0,9,2,0,3,7,4] [] [] t51618 = true := by
  decide +kernel
def t51617 : CertTree := (.advance 8 10 t87512)
theorem t51617_ok : checkTreeNode 12 85 10 [1,5,0,8,9,0,2,0,3,7,4] [] [] t51617 = true := by
  dsimp only [t51617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87512_ok]
  decide +kernel
def t51616 : CertTree := (.conflictDup 1 3 8 11)
theorem t51616_ok : checkTreeNode 12 85 10 [1,5,9,8,0,0,2,0,3,7,4] [] [] t51616 = true := by
  decide +kernel
def t51615 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51615_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,0,3,7,4] [9] [] t51615 = true := by
  decide +kernel
def t51614 : CertTree := (.branch false t87507 [(2,t87508),(3,t87509),(7,t87510),(9,t87511)])
theorem t51614_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,2,0,3,0,4] [] [] t51614 = true := by
  dsimp only [t51614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87507_ok,t87508_ok,t87509_ok,t87510_ok,t87511_ok]
  decide +kernel
def t51613 : CertTree := (.branch false t87502 [(2,t87503),(4,t87504),(7,t87505),(9,t87506)])
theorem t51613_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,2,0,3,0,4] [] [] t51613 = true := by
  dsimp only [t51613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87502_ok,t87503_ok,t87504_ok,t87505_ok,t87506_ok]
  decide +kernel
def t51612 : CertTree := (.conflictDup 7 9 9 11)
theorem t51612_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,2,9,3,8,4] [] [] t51612 = true := by
  decide +kernel
def t51611 : CertTree := (.conflictDup 5 7 8 10)
theorem t51611_ok : checkTreeNode 12 85 10 [1,5,0,0,7,9,2,0,3,8,4] [] [] t51611 = true := by
  decide +kernel
def t51610 : CertTree := (.branch false t87498 [(2,t87499),(5,t87500),(7,t87501)])
theorem t51610_ok : checkTreeNode 12 85 10 [1,5,0,9,7,0,2,0,3,8,4] [] [] t51610 = true := by
  dsimp only [t51610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87498_ok,t87499_ok,t87500_ok,t87501_ok]
  decide +kernel
def t51609 : CertTree := (.conflictDup 0 3 8 11)
theorem t51609_ok : checkTreeNode 12 85 10 [1,5,9,0,7,0,2,0,3,8,4] [] [] t51609 = true := by
  decide +kernel
def t51608 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51608_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,2,0,3,8,4] [9] [] t51608 = true := by
  decide +kernel
def t51607 : CertTree := (.dual 10000 [(1667,p 0x992838b1c318818c2),(1666,p 0x890838b1c318818c2),(3334,p 0x2108)] [])
theorem t51607_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,2,0,3,9,4] [] [] t51607 = true := by
  decide +kernel
def t51606 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t51606_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,2,9,3,0,4] [] [] t51606 = true := by
  decide +kernel
def t51605 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2)] [])
theorem t51605_ok : checkTreeNode 12 85 10 [1,5,0,9,7,8,2,0,3,0,4] [] [] t51605 = true := by
  decide +kernel
def t51604 : CertTree := (.conflictDup 0 3 4 6)
theorem t51604_ok : checkTreeNode 12 85 10 [1,5,9,0,7,8,2,0,3,0,4] [] [] t51604 = true := by
  decide +kernel
def t51603 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t51603_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,2,0,3,0,4] [9] [] t51603 = true := by
  decide +kernel
def t51602 : CertTree := (.branch false t87494 [(2,t87495),(5,t87496),(7,t87497)])
theorem t51602_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,2,0,3,9,4] [] [] t51602 = true := by
  dsimp only [t51602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87494_ok,t87495_ok,t87496_ok,t87497_ok]
  decide +kernel
def t51601 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t51601_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,2,9,3,0,4] [] [] t51601 = true := by
  decide +kernel
def t51600 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2)] [])
theorem t51600_ok : checkTreeNode 12 85 10 [1,5,0,8,7,9,2,0,3,0,4] [] [] t51600 = true := by
  decide +kernel
def t51599 : CertTree := (.conflictDup 0 3 3 5)
theorem t51599_ok : checkTreeNode 12 85 10 [1,5,9,8,7,0,2,0,3,0,4] [] [] t51599 = true := by
  decide +kernel
def t51598 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51598_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,2,0,3,0,4] [9] [] t51598 = true := by
  decide +kernel
def t51597 : CertTree := (.conflictDup 7 9 9 11)
theorem t51597_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,2,9,3,8,4] [] [] t51597 = true := by
  decide +kernel
def t51596 : CertTree := (.conflictDup 5 7 8 10)
theorem t51596_ok : checkTreeNode 12 85 10 [1,5,0,7,0,9,2,0,3,8,4] [] [] t51596 = true := by
  decide +kernel
def t51595 : CertTree := (.branch false t87490 [(2,t87491),(5,t87492),(7,t87493)])
theorem t51595_ok : checkTreeNode 12 85 10 [1,5,0,7,9,0,2,0,3,8,4] [] [] t51595 = true := by
  dsimp only [t51595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87490_ok,t87491_ok,t87492_ok,t87493_ok]
  decide +kernel
def t51594 : CertTree := (.conflictDup 0 3 8 11)
theorem t51594_ok : checkTreeNode 12 85 10 [1,5,9,7,0,0,2,0,3,8,4] [] [] t51594 = true := by
  decide +kernel
def t51593 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51593_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,2,0,3,8,4] [9] [] t51593 = true := by
  decide +kernel
def t51592 : CertTree := (.advance 5 7 t87489)
theorem t51592_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,2,0,3,9,4] [] [] t51592 = true := by
  dsimp only [t51592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87489_ok]
  decide +kernel
def t51591 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t51591_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,2,9,3,0,4] [] [] t51591 = true := by
  decide +kernel
def t51590 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2)] [])
theorem t51590_ok : checkTreeNode 12 85 10 [1,5,0,7,9,8,2,0,3,0,4] [] [] t51590 = true := by
  decide +kernel
def t51589 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t51589_ok : checkTreeNode 12 85 10 [1,5,9,7,0,8,2,0,3,0,4] [] [] t51589 = true := by
  decide +kernel
def t51588 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t51588_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,2,0,3,0,4] [9] [] t51588 = true := by
  decide +kernel
def t51587 : CertTree := (.branch false t87485 [(2,t87486),(5,t87487),(7,t87488)])
theorem t51587_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,2,0,3,9,4] [] [] t51587 = true := by
  dsimp only [t51587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87485_ok,t87486_ok,t87487_ok,t87488_ok]
  decide +kernel
def t51586 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t51586_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,2,9,3,0,4] [] [] t51586 = true := by
  decide +kernel
def t51585 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2)] [])
theorem t51585_ok : checkTreeNode 12 85 10 [1,5,0,7,8,9,2,0,3,0,4] [] [] t51585 = true := by
  decide +kernel
def t51584 : CertTree := (.conflictDup 0 3 3 5)
theorem t51584_ok : checkTreeNode 12 85 10 [1,5,9,7,8,0,2,0,3,0,4] [] [] t51584 = true := by
  decide +kernel
def t51583 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51583_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,2,0,3,0,4] [9] [] t51583 = true := by
  decide +kernel
def t27110 : CertTree := (.advance 8 10 t51635)
theorem t27110_ok : checkTreeNode 12 85 9 [1,7,0,0,5,0,2,0,3,6,4] [] [] t27110 = true := by
  dsimp only [t27110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51635_ok]
  decide +kernel
def t27109 : CertTree := (.branch false t51630 [(2,t51631),(3,t51632),(5,t51633),(7,t51634)])
theorem t27109_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,2,0,3,8,4] [] [] t27109 = true := by
  dsimp only [t27109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51630_ok,t51631_ok,t51632_ok,t51633_ok,t51634_ok]
  decide +kernel
def t27108 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t27108_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,2,8,3,0,4] [] [] t27108 = true := by
  decide +kernel
def t27107 : CertTree := (.dual 10004 [(392,p 0x172d492e5a0e2d061482933c718838c2),(66,p 0x172d492e5a0e290612828f24418820c2),(1241,p 0x5cb524890838b1c318818c2)] [])
theorem t27107_ok : checkTreeNode 12 85 9 [1,6,0,0,5,8,2,0,3,0,4] [] [] t27107 = true := by
  decide +kernel
def t27106 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4c931439883c518828c2),(526,p 0x172d492e5a0e4c8314398834518828c2),(264,p 0x172d49264a0e3c731439882c418820c2)] [])
theorem t27106_ok : checkTreeNode 12 85 9 [1,6,0,8,5,0,2,0,3,0,4] [] [] t27106 = true := by
  decide +kernel
def t27105 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t27105_ok : checkTreeNode 12 85 9 [1,6,8,0,5,0,2,0,3,0,4] [] [] t27105 = true := by
  decide +kernel
def t27104 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27104_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,2,0,3,0,4] [8] [] t27104 = true := by
  decide +kernel
def t27103 : CertTree := (.branch false t51625 [(2,t51626),(4,t51627),(5,t51628),(7,t51629)])
theorem t27103_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,2,0,3,8,4] [] [] t27103 = true := by
  dsimp only [t27103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51625_ok,t51626_ok,t51627_ok,t51628_ok,t51629_ok]
  decide +kernel
def t27102 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t27102_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,2,8,3,0,4] [] [] t27102 = true := by
  decide +kernel
def t27101 : CertTree := (.dual 7 [(1,p 0x172d492a4a0e25061e39482c418820c2)] [])
theorem t27101_ok : checkTreeNode 12 85 9 [1,6,0,5,0,8,2,0,3,0,4] [] [] t27101 = true := by
  decide +kernel
def t27100 : CertTree := (.dual 10001 [(811,p 0x172d492e5a0e4c8314398834518828c2),(270,p 0x172d49264a0e3c731439882c418820c2),(270,p 0xa528318c)] [])
theorem t27100_ok : checkTreeNode 12 85 9 [1,6,0,5,8,0,2,0,3,0,4] [] [] t27100 = true := by
  decide +kernel
def t27099 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27099_ok : checkTreeNode 12 85 9 [1,6,8,5,0,0,2,0,3,0,4] [] [] t27099 = true := by
  decide +kernel
def t27098 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27098_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,2,0,3,0,4] [8] [] t27098 = true := by
  decide +kernel
def t27097 : CertTree := (.conflictDup 7 9 9 11)
theorem t27097_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,8,3,7,4] [] [] t27097 = true := by
  decide +kernel
def t27096 : CertTree := (.conflictDup 5 7 8 10)
theorem t27096_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,2,0,3,7,4] [] [] t27096 = true := by
  decide +kernel
def t27095 : CertTree := (.branch false t51620 [(2,t51621),(3,t51622),(5,t51623),(7,t51624)])
theorem t27095_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,2,0,3,7,4] [] [] t27095 = true := by
  dsimp only [t27095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51620_ok,t51621_ok,t51622_ok,t51623_ok,t51624_ok]
  decide +kernel
def t27094 : CertTree := (.branch false t51615 [(2,t51616),(4,t51617),(5,t51618),(7,t51619)])
theorem t27094_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,2,0,3,7,4] [] [] t27094 = true := by
  dsimp only [t27094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51615_ok,t51616_ok,t51617_ok,t51618_ok,t51619_ok]
  decide +kernel
def t27093 : CertTree := (.conflictDup 0 3 8 11)
theorem t27093_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,2,0,3,7,4] [] [] t27093 = true := by
  decide +kernel
def t27092 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t27092_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,0,3,7,4] [8] [] t27092 = true := by
  decide +kernel
def t27091 : CertTree := (.dual 10000 [(952,p 0x5ca41c4a0c3cf24418820c2),(477,p 0x26420e3c91c318818c2),(2857,p 0x59218c6)] [])
theorem t27091_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,2,0,3,8,4] [] [] t27091 = true := by
  decide +kernel
def t27090 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t27090_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,2,8,3,0,4] [] [] t27090 = true := by
  decide +kernel
def t27089 : CertTree := (.advance 5 7 t51614)
theorem t27089_ok : checkTreeNode 12 85 9 [1,5,0,0,8,7,2,0,3,0,4] [] [] t27089 = true := by
  dsimp only [t27089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51614_ok]
  decide +kernel
def t27088 : CertTree := (.advance 5 7 t51613)
theorem t27088_ok : checkTreeNode 12 85 9 [1,5,0,8,0,7,2,0,3,0,4] [] [] t27088 = true := by
  dsimp only [t27088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51613_ok]
  decide +kernel
def t27087 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e5a924c841c7962106)] [])
theorem t27087_ok : checkTreeNode 12 85 9 [1,5,8,0,0,7,2,0,3,0,4] [] [] t27087 = true := by
  decide +kernel
def t27086 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t27086_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,2,0,3,0,4] [8] [] t27086 = true := by
  decide +kernel
def t27085 : CertTree := (.branch false t51608 [(2,t51609),(3,t51610),(5,t51611),(7,t51612)])
theorem t27085_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,2,0,3,8,4] [] [] t27085 = true := by
  dsimp only [t27085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51608_ok,t51609_ok,t51610_ok,t51611_ok,t51612_ok]
  decide +kernel
def t27084 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t27084_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,2,8,3,0,4] [] [] t27084 = true := by
  decide +kernel
def t27083 : CertTree := (.branch false t51603 [(2,t51604),(3,t51605),(7,t51606),(9,t51607)])
theorem t27083_ok : checkTreeNode 12 85 9 [1,5,0,0,7,8,2,0,3,0,4] [] [] t27083 = true := by
  dsimp only [t27083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51603_ok,t51604_ok,t51605_ok,t51606_ok,t51607_ok]
  decide +kernel
def t27082 : CertTree := (.branch false t51598 [(2,t51599),(5,t51600),(7,t51601),(9,t51602)])
theorem t27082_ok : checkTreeNode 12 85 9 [1,5,0,8,7,0,2,0,3,0,4] [] [] t27082 = true := by
  dsimp only [t27082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51598_ok,t51599_ok,t51600_ok,t51601_ok,t51602_ok]
  decide +kernel
def t27081 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t27081_ok : checkTreeNode 12 85 9 [1,5,8,0,7,0,2,0,3,0,4] [] [] t27081 = true := by
  decide +kernel
def t27080 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27080_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,2,0,3,0,4] [8] [] t27080 = true := by
  decide +kernel
def t27079 : CertTree := (.branch false t51593 [(2,t51594),(4,t51595),(5,t51596),(7,t51597)])
theorem t27079_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,2,0,3,8,4] [] [] t27079 = true := by
  dsimp only [t27079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51593_ok,t51594_ok,t51595_ok,t51596_ok,t51597_ok]
  decide +kernel
def t27078 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t27078_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,2,8,3,0,4] [] [] t27078 = true := by
  decide +kernel
def t27077 : CertTree := (.branch false t51588 [(2,t51589),(4,t51590),(7,t51591),(9,t51592)])
theorem t27077_ok : checkTreeNode 12 85 9 [1,5,0,7,0,8,2,0,3,0,4] [] [] t27077 = true := by
  dsimp only [t27077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51588_ok,t51589_ok,t51590_ok,t51591_ok,t51592_ok]
  decide +kernel
def t27076 : CertTree := (.branch false t51583 [(2,t51584),(5,t51585),(7,t51586),(9,t51587)])
theorem t27076_ok : checkTreeNode 12 85 9 [1,5,0,7,8,0,2,0,3,0,4] [] [] t27076 = true := by
  dsimp only [t27076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51583_ok,t51584_ok,t51585_ok,t51586_ok,t51587_ok]
  decide +kernel
def t27075 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27075_ok : checkTreeNode 12 85 9 [1,5,8,7,0,0,2,0,3,0,4] [] [] t27075 = true := by
  decide +kernel
def t27074 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27074_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,2,0,3,0,4] [8] [] t27074 = true := by
  decide +kernel
def t13563 : CertTree := (.conflictDup 7 9 9 11)
theorem t13563_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,2,7,3,6,4] [] [] t13563 = true := by
  decide +kernel
def t13562 : CertTree := (.conflictDup 5 7 8 10)
theorem t13562_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,2,0,3,6,4] [] [] t13562 = true := by
  decide +kernel
def t13561 : CertTree := (.dual 20 [(1,p 0x5cb41c99062873106962882),(1,p 0x5cb41c88e62873106962882),(2,p 0x18c60a1082)] [])
theorem t13561_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,2,0,3,6,4] [] [] t13561 = true := by
  decide +kernel
def t13560 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13560_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,2,0,3,6,4] [] [] t13560 = true := by
  decide +kernel
def t13559 : CertTree := (.advance 0 2 t27110)
theorem t13559_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,2,0,3,6,4] [] [] t13559 = true := by
  dsimp only [t13559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27110_ok]
  decide +kernel
def t13558 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13558_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,2,0,3,6,4] [7] [] t13558 = true := by
  decide +kernel
def t13557 : CertTree := (.branch false t27104 [(2,t27105),(3,t27106),(5,t27107),(7,t27108),(9,t27109)])
theorem t13557_ok : checkTreeNode 12 85 8 [1,6,0,0,5,0,2,0,3,0,4] [] [] t13557 = true := by
  dsimp only [t13557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27104_ok,t27105_ok,t27106_ok,t27107_ok,t27108_ok,t27109_ok]
  decide +kernel
def t13556 : CertTree := (.branch false t27098 [(2,t27099),(4,t27100),(5,t27101),(7,t27102),(9,t27103)])
theorem t13556_ok : checkTreeNode 12 85 8 [1,6,0,5,0,0,2,0,3,0,4] [] [] t13556 = true := by
  dsimp only [t13556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27098_ok,t27099_ok,t27100_ok,t27101_ok,t27102_ok,t27103_ok]
  decide +kernel
def t13555 : CertTree := (.conflictDup 7 9 9 11)
theorem t13555_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,2,7,3,6,4] [] [] t13555 = true := by
  decide +kernel
def t13554 : CertTree := (.conflictDup 5 7 8 10)
theorem t13554_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,2,0,3,6,4] [] [] t13554 = true := by
  decide +kernel
def t13553 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13553_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,2,0,3,6,4] [] [] t13553 = true := by
  decide +kernel
def t13552 : CertTree := (.dual 10000 [(667,p 0x5cb41c99e39481ca3162882),(266,p 0x5ca41c89e394814a3122082),(400,p 0x26420e3cb14a4122082),(334,p 0x1cc60a1082)] [])
theorem t13552_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,2,0,3,6,4] [] [] t13552 = true := by
  decide +kernel
def t13551 : CertTree := (.conflictDup 0 3 8 11)
theorem t13551_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,2,0,3,6,4] [] [] t13551 = true := by
  decide +kernel
def t13550 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t13550_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,2,0,3,6,4] [7] [] t13550 = true := by
  decide +kernel
def t13549 : CertTree := (.branch false t27092 [(2,t27093),(3,t27094),(4,t27095),(5,t27096),(7,t27097)])
theorem t13549_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,2,0,3,7,4] [] [] t13549 = true := by
  dsimp only [t13549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27092_ok,t27093_ok,t27094_ok,t27095_ok,t27096_ok,t27097_ok]
  decide +kernel
def t13548 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t13548_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,2,7,3,0,4] [] [] t13548 = true := by
  decide +kernel
def t13547 : CertTree := (.branch false t27086 [(2,t27087),(3,t27088),(4,t27089),(7,t27090),(9,t27091)])
theorem t13547_ok : checkTreeNode 12 85 8 [1,5,0,0,0,7,2,0,3,0,4] [] [] t13547 = true := by
  dsimp only [t13547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27086_ok,t27087_ok,t27088_ok,t27089_ok,t27090_ok,t27091_ok]
  decide +kernel
def t13546 : CertTree := (.branch false t27080 [(2,t27081),(3,t27082),(5,t27083),(7,t27084),(9,t27085)])
theorem t13546_ok : checkTreeNode 12 85 8 [1,5,0,0,7,0,2,0,3,0,4] [] [] t13546 = true := by
  dsimp only [t13546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27080_ok,t27081_ok,t27082_ok,t27083_ok,t27084_ok,t27085_ok]
  decide +kernel
def t13545 : CertTree := (.branch false t27074 [(2,t27075),(4,t27076),(5,t27077),(7,t27078),(9,t27079)])
theorem t13545_ok : checkTreeNode 12 85 8 [1,5,0,7,0,0,2,0,3,0,4] [] [] t13545 = true := by
  dsimp only [t13545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27074_ok,t27075_ok,t27076_ok,t27077_ok,t27078_ok,t27079_ok]
  decide +kernel
def t13544 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79e58841842082102),(833,p 0xb96a49325071e7922106)] [])
theorem t13544_ok : checkTreeNode 12 85 8 [1,5,7,0,0,0,2,0,3,0,4] [] [] t13544 = true := by
  decide +kernel
def t13543 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t13543_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,2,0,3,0,4] [7] [] t13543 = true := by
  decide +kernel
def t6086 : CertTree := (.dual 10000 [(714,p 0xb96838b41879e7922082),(179,p 0xb92838941879248e1882),(1518,p 0x69238a1082),(982,p 0x1238a1082)] [])
theorem t6086_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,2,0,3,6,4] [] [] t6086 = true := by
  decide +kernel
def t6085 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t6085_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,2,6,3,0,4] [] [] t6085 = true := by
  decide +kernel
def t6084 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6084_ok : checkTreeNode 12 85 7 [1,0,0,0,6,5,2,0,3,0,4] [] [] t6084 = true := by
  decide +kernel
def t6083 : CertTree := (.dual 13 [(1,p 0x2e5a9254a41c4a0c3c72905922082),(1,p 0x2e5a924c941c420c3c72904922082)] [])
theorem t6083_ok : checkTreeNode 12 85 7 [1,0,0,6,0,5,2,0,3,0,4] [] [] t6083 = true := by
  decide +kernel
def t6082 : CertTree := (.dual 10002 [(132,p 0x2e5a925cb41c5a0c4cf1c831e3882),(394,p 0x2e5a925cb41c5a0c4cf1c83162882),(263,p 0x2e5a924c941c420c3cb1083122082),(329,p 0x172d49264a0e3c910830e1882),(593,p 0x2e5a922c910830e1882)] [])
theorem t6082_ok : checkTreeNode 12 85 7 [1,0,6,0,0,5,2,0,3,0,4] [] [] t6082 = true := by
  decide +kernel
def t6081 : CertTree := (.conflictDup 0 2 5 7)
theorem t6081_ok : checkTreeNode 12 85 7 [1,6,0,0,0,5,2,0,3,0,4] [] [] t6081 = true := by
  decide +kernel
def t6080 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t6080_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,2,0,3,0,4] [6] [] t6080 = true := by
  decide +kernel
def t6079 : CertTree := (.branch false t13558 [(1,t13559),(2,t13560),(3,t13561),(5,t13562),(7,t13563)])
theorem t6079_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,0,3,6,4] [] [] t6079 = true := by
  dsimp only [t6079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13558_ok,t13559_ok,t13560_ok,t13561_ok,t13562_ok,t13563_ok]
  decide +kernel
def t6078 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6078_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,6,3,0,4] [] [] t6078 = true := by
  decide +kernel
def t6077 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6077_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,2,0,3,0,4] [] [] t6077 = true := by
  decide +kernel
def t6076 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t6076_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,2,0,3,0,4] [] [] t6076 = true := by
  decide +kernel
def t6075 : CertTree := (.dual 10000 [(408,p 0x2e5a925cb41c990628f1883162882),(306,p 0x2e5a924c941c78e628b1483122082),(1021,p 0x2e5a924c941c78e628b10830e1882),(204,p 0xb96a48842078c628b10830e1882)] [])
theorem t6075_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,2,0,3,0,4] [] [] t6075 = true := by
  decide +kernel
def t6074 : CertTree := (.advance 0 2 t13557)
theorem t6074_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,2,0,3,0,4] [] [] t6074 = true := by
  dsimp only [t6074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13557_ok]
  decide +kernel
def t6073 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6073_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,0,3,0,4] [6] [] t6073 = true := by
  decide +kernel
def t6072 : CertTree := (.dual 20 [(1,p 0xb9683933c72905962882),(1,p 0xb9683933c72905922082),(1,p 0xf2c529048a1082),(2,p 0x34529438a1082)] [])
theorem t6072_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,0,3,6,4] [] [] t6072 = true := by
  decide +kernel
def t6071 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t6071_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,6,3,0,4] [] [] t6071 = true := by
  decide +kernel
def t6070 : CertTree := (.dual 13 [(1,p 0x2e5a9254a41c4a0c3c72905922082),(1,p 0x2e5a924c941c420c3c72904922082)] [])
theorem t6070_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,2,0,3,0,4] [] [] t6070 = true := by
  decide +kernel
def t6069 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t6069_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,2,0,3,0,4] [] [] t6069 = true := by
  decide +kernel
def t6068 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t6068_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,2,0,3,0,4] [] [] t6068 = true := by
  decide +kernel
def t6067 : CertTree := (.advance 0 2 t13556)
theorem t6067_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,2,0,3,0,4] [] [] t6067 = true := by
  dsimp only [t6067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13556_ok]
  decide +kernel
def t6066 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t6066_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,0,3,0,4] [6] [] t6066 = true := by
  decide +kernel
def t6065 : CertTree := (.branch false t13550 [(1,t13551),(3,t13552),(4,t13553),(5,t13554),(7,t13555)])
theorem t6065_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,0,3,6,4] [] [] t6065 = true := by
  dsimp only [t6065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13550_ok,t13551_ok,t13552_ok,t13553_ok,t13554_ok,t13555_ok]
  decide +kernel
def t6064 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t6064_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,6,3,0,4] [] [] t6064 = true := by
  decide +kernel
def t6063 : CertTree := (.dual 10002 [(132,p 0x2e5a925cb41c5a0c4cf1c831e3882),(394,p 0x2e5a925cb41c5a0c4cf1c83162882),(263,p 0x2e5a924c941c420c3cb1083122082),(329,p 0x172d49264a0e3c910830e1882),(593,p 0x2e5a922c910830e1882)] [])
theorem t6063_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,2,0,3,0,4] [] [] t6063 = true := by
  decide +kernel
def t6062 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6062_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,2,0,3,0,4] [] [] t6062 = true := by
  decide +kernel
def t6061 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t6061_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,2,0,3,0,4] [] [] t6061 = true := by
  decide +kernel
def t6060 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58a41842082102),(1,p 0xb96a49325071e7922106)] [])
theorem t6060_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,2,0,3,0,4] [] [] t6060 = true := by
  decide +kernel
def t6059 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t6059_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,0,3,0,4] [6] [] t6059 = true := by
  decide +kernel
def t6058 : CertTree := (.branch false t13543 [(2,t13544),(3,t13545),(4,t13546),(5,t13547),(7,t13548),(9,t13549)])
theorem t6058_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,2,0,3,0,4] [] [] t6058 = true := by
  dsimp only [t6058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13543_ok,t13544_ok,t13545_ok,t13546_ok,t13547_ok,t13548_ok,t13549_ok]
  decide +kernel
def t2249 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t2249_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,5,3,0,4] [] [] t2249 = true := by
  decide +kernel
def t2248 : CertTree := (.branch false t6080 [(1,t6081),(2,t6082),(3,t6083),(4,t6084),(7,t6085),(9,t6086)])
theorem t2248_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,2,0,3,0,4] [] [] t2248 = true := by
  dsimp only [t2248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6080_ok,t6081_ok,t6082_ok,t6083_ok,t6084_ok,t6085_ok,t6086_ok]
  decide +kernel
def t2247 : CertTree := (.branch false t6073 [(1,t6074),(2,t6075),(3,t6076),(5,t6077),(7,t6078),(9,t6079)])
theorem t2247_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,2,0,3,0,4] [] [] t2247 = true := by
  dsimp only [t2247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6073_ok,t6074_ok,t6075_ok,t6076_ok,t6077_ok,t6078_ok,t6079_ok]
  decide +kernel
def t2246 : CertTree := (.branch false t6066 [(1,t6067),(2,t6068),(4,t6069),(5,t6070),(7,t6071),(9,t6072)])
theorem t2246_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,2,0,3,0,4] [] [] t2246 = true := by
  dsimp only [t2246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6066_ok,t6067_ok,t6068_ok,t6069_ok,t6070_ok,t6071_ok,t6072_ok]
  decide +kernel
def t2245 : CertTree := (.branch false t6059 [(1,t6060),(3,t6061),(4,t6062),(5,t6063),(7,t6064),(9,t6065)])
theorem t2245_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,2,0,3,0,4] [] [] t2245 = true := by
  dsimp only [t2245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6059_ok,t6060_ok,t6061_ok,t6062_ok,t6063_ok,t6064_ok,t6065_ok]
  decide +kernel
def t2244 : CertTree := (.advance 0 2 t6058)
theorem t2244_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,2,0,3,0,4] [] [] t2244 = true := by
  dsimp only [t2244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6058_ok]
  decide +kernel
end Pure12L85
