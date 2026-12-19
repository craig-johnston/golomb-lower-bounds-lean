import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t88393 : CertTree := (.conflictDup 7 9 9 11)
theorem t88393_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,2,10,7,5] [] [] t88393 = true := by
  decide +kernel
def t88392 : CertTree := (.conflictDup 6 8 9 11)
theorem t88392_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,10,2,0,7,5] [] [] t88392 = true := by
  decide +kernel
def t88391 : CertTree := (.conflictDup 0 3 4 6)
theorem t88391_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,0,2,0,7,5] [] [] t88391 = true := by
  decide +kernel
def t88390 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88390_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,2,0,7,5] [10] [] t88390 = true := by
  decide +kernel
def t88389 : CertTree := (.conflictDup 7 9 9 11)
theorem t88389_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,9,2,10,7,5] [] [] t88389 = true := by
  decide +kernel
def t88388 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88388_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,9,2,0,7,5] [] [] t88388 = true := by
  decide +kernel
def t88387 : CertTree := (.dual 4 [(1,p 0x5494a0314a),(1,p 0x94a4314a)] [])
theorem t88387_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,9,2,0,7,5] [] [] t88387 = true := by
  decide +kernel
def t88386 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t88386_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,9,2,0,7,5] [10] [] t88386 = true := by
  decide +kernel
def t88385 : CertTree := (.conflictDup 7 9 9 11)
theorem t88385_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,2,10,7,5] [] [] t88385 = true := by
  decide +kernel
def t88384 : CertTree := (.conflictDup 6 8 9 11)
theorem t88384_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,10,2,0,7,5] [] [] t88384 = true := by
  decide +kernel
def t88383 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t88383_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,0,2,0,7,5] [] [] t88383 = true := by
  decide +kernel
def t88382 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88382_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,2,0,7,5] [10] [] t88382 = true := by
  decide +kernel
def t88381 : CertTree := (.conflictDup 6 8 9 11)
theorem t88381_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,10,2,9,7,5] [] [] t88381 = true := by
  decide +kernel
def t88380 : CertTree := (.conflictDup 3 5 8 10)
theorem t88380_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,0,2,9,7,5] [] [] t88380 = true := by
  decide +kernel
def t88379 : CertTree := (.conflictDup 0 3 4 6)
theorem t88379_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,0,2,9,7,5] [] [] t88379 = true := by
  decide +kernel
def t88378 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88378_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,2,9,7,5] [10] [] t88378 = true := by
  decide +kernel
def t88377 : CertTree := (.conflictDup 7 9 9 11)
theorem t88377_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,2,10,7,5] [] [] t88377 = true := by
  decide +kernel
def t88376 : CertTree := (.conflictDup 6 8 9 11)
theorem t88376_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,10,2,0,7,5] [] [] t88376 = true := by
  decide +kernel
def t88375 : CertTree := (.conflictDup 0 3 4 6)
theorem t88375_ok : checkTreeNode 12 85 11 [1,3,10,9,6,8,0,2,0,7,5] [] [] t88375 = true := by
  decide +kernel
def t88374 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88374_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,2,0,7,5] [10] [] t88374 = true := by
  decide +kernel
def t88373 : CertTree := (.conflictDup 7 9 9 11)
theorem t88373_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,2,10,7,5] [] [] t88373 = true := by
  decide +kernel
def t88372 : CertTree := (.conflictDup 6 8 9 11)
theorem t88372_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,10,2,0,7,5] [] [] t88372 = true := by
  decide +kernel
def t88371 : CertTree := (.conflictDup 0 3 3 5)
theorem t88371_ok : checkTreeNode 12 85 11 [1,3,10,8,6,9,0,2,0,7,5] [] [] t88371 = true := by
  decide +kernel
def t88370 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88370_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,2,0,7,5] [10] [] t88370 = true := by
  decide +kernel
def t52477 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t52477_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,2,9,7,5] [] [] t52477 = true := by
  decide +kernel
def t52476 : CertTree := (.dual 9999 [(357,p 0x5cb4a05a4e292612929134618830c2),(357,p 0x5cb4a05a4e292612929134518828c2),(715,p 0x99294091c318818c2)] [])
theorem t52476_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,9,2,0,7,5] [] [] t52476 = true := by
  decide +kernel
def t52475 : CertTree := (.branch false t88390 [(2,t88391),(6,t88392),(8,t88393)])
theorem t52475_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,0,2,0,7,5] [] [] t52475 = true := by
  dsimp only [t52475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88390_ok,t88391_ok,t88392_ok,t88393_ok]
  decide +kernel
def t52474 : CertTree := (.conflictDup 1 3 9 11)
theorem t52474_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,0,2,0,7,5] [] [] t52474 = true := by
  decide +kernel
def t52473 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52473_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,2,0,7,5] [9] [] t52473 = true := by
  decide +kernel
def t52472 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t52472_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,2,9,7,5] [] [] t52472 = true := by
  decide +kernel
def t52471 : CertTree := (.branch false t88386 [(2,t88387),(4,t88388),(8,t88389)])
theorem t52471_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,9,2,0,7,5] [] [] t52471 = true := by
  dsimp only [t52471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88386_ok,t88387_ok,t88388_ok,t88389_ok]
  decide +kernel
def t52470 : CertTree := (.branch false t88382 [(2,t88383),(6,t88384),(8,t88385)])
theorem t52470_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,0,2,0,7,5] [] [] t52470 = true := by
  dsimp only [t52470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88382_ok,t88383_ok,t88384_ok,t88385_ok]
  decide +kernel
def t52469 : CertTree := (.conflictDup 1 3 9 11)
theorem t52469_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,0,2,0,7,5] [] [] t52469 = true := by
  decide +kernel
def t52468 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52468_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,2,0,7,5] [9] [] t52468 = true := by
  decide +kernel
def t52467 : CertTree := (.branch false t88378 [(2,t88379),(3,t88380),(6,t88381)])
theorem t52467_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,2,9,7,5] [] [] t52467 = true := by
  dsimp only [t52467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88378_ok,t88379_ok,t88380_ok,t88381_ok]
  decide +kernel
def t52466 : CertTree := (.dual 9999 [(357,p 0x5cb4a05a4e292612929134618830c2),(357,p 0x5cb4a05a4e292612929134518828c2),(715,p 0x99294091c318818c2)] [])
theorem t52466_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,9,2,0,7,5] [] [] t52466 = true := by
  decide +kernel
def t52465 : CertTree := (.branch false t88374 [(2,t88375),(6,t88376),(8,t88377)])
theorem t52465_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,0,2,0,7,5] [] [] t52465 = true := by
  dsimp only [t52465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88374_ok,t88375_ok,t88376_ok,t88377_ok]
  decide +kernel
def t52464 : CertTree := (.conflictDup 1 3 9 11)
theorem t52464_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,0,2,0,7,5] [] [] t52464 = true := by
  decide +kernel
def t52463 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52463_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,2,0,7,5] [9] [] t52463 = true := by
  decide +kernel
def t52462 : CertTree := (.dual 9 [(1,p 0x154c831431882c518828c2)] [])
theorem t52462_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,2,9,7,5] [] [] t52462 = true := by
  decide +kernel
def t52461 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t52461_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,9,2,0,7,5] [] [] t52461 = true := by
  decide +kernel
def t52460 : CertTree := (.branch false t88370 [(2,t88371),(6,t88372),(8,t88373)])
theorem t52460_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,0,2,0,7,5] [] [] t52460 = true := by
  dsimp only [t52460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88370_ok,t88371_ok,t88372_ok,t88373_ok]
  decide +kernel
def t52459 : CertTree := (.conflictDup 1 3 9 11)
theorem t52459_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,0,2,0,7,5] [] [] t52459 = true := by
  decide +kernel
def t52458 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52458_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,2,0,7,5] [9] [] t52458 = true := by
  decide +kernel
def t27659 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t27659_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,2,8,7,5] [] [] t27659 = true := by
  decide +kernel
def t27658 : CertTree := (.dual 33 [(2,p 0xb96940b49c524c45134518828c2),(1,p 0xb96940a49c4a4c44d2c418820c2),(2,p 0x4a522c91c318818c2)] [])
theorem t27658_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,2,0,7,5] [] [] t27658 = true := by
  decide +kernel
def t27657 : CertTree := (.branch false t52473 [(2,t52474),(3,t52475),(6,t52476),(8,t52477)])
theorem t27657_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,2,0,7,5] [] [] t27657 = true := by
  dsimp only [t27657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52473_ok,t52474_ok,t52475_ok,t52476_ok,t52477_ok]
  decide +kernel
def t27656 : CertTree := (.branch false t52468 [(2,t52469),(4,t52470),(6,t52471),(8,t52472)])
theorem t27656_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,2,0,7,5] [] [] t27656 = true := by
  dsimp only [t27656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52468_ok,t52469_ok,t52470_ok,t52471_ok,t52472_ok]
  decide +kernel
def t27655 : CertTree := (.conflictDup 0 3 9 11)
theorem t27655_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,2,0,7,5] [] [] t27655 = true := by
  decide +kernel
def t27654 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27654_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,2,0,7,5] [8] [] t27654 = true := by
  decide +kernel
def t27653 : CertTree := (.conflictDup 4 6 9 11)
theorem t27653_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,2,0,8,5] [] [] t27653 = true := by
  decide +kernel
def t27652 : CertTree := (.dual 9 [(1,p 0x172d4916a41524e610728d2c518828c2)] [])
theorem t27652_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,2,8,0,5] [] [] t27652 = true := by
  decide +kernel
def t27651 : CertTree := (.dual 7 [(1,p 0x5d72d2812938d2c418820c2)] [])
theorem t27651_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,8,2,0,0,5] [] [] t27651 = true := by
  decide +kernel
def t27650 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t27650_ok : checkTreeNode 12 85 9 [1,3,0,8,7,6,0,2,0,0,5] [] [] t27650 = true := by
  decide +kernel
def t27649 : CertTree := (.dual 9998 [(833,p 0x175cb4a0992730839468c41852082902),(1667,p 0x2e992940839c2108)] [])
theorem t27649_ok : checkTreeNode 12 85 9 [1,3,8,0,7,6,0,2,0,0,5] [] [] t27649 = true := by
  decide +kernel
def t27648 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t27648_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,2,0,0,5] [8] [] t27648 = true := by
  decide +kernel
def t27647 : CertTree := (.dual 11 [(1,p 0x2688e628d2c418820c2),(1,p 0x2688c628d24318818c2)] [])
theorem t27647_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,2,8,7,5] [] [] t27647 = true := by
  decide +kernel
def t27646 : CertTree := (.dual 10000 [(476,p 0xb96940b49c990628f2c518828c2),(476,p 0xb96940a49c990628d2c518828c2),(477,p 0x4c94a088c628b1c318818c2)] [])
theorem t27646_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,2,0,7,5] [] [] t27646 = true := by
  decide +kernel
def t27645 : CertTree := (.branch false t52463 [(2,t52464),(3,t52465),(6,t52466),(8,t52467)])
theorem t27645_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,2,0,7,5] [] [] t27645 = true := by
  dsimp only [t27645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52463_ok,t52464_ok,t52465_ok,t52466_ok,t52467_ok]
  decide +kernel
def t27644 : CertTree := (.branch false t52458 [(2,t52459),(5,t52460),(6,t52461),(8,t52462)])
theorem t27644_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,2,0,7,5] [] [] t27644 = true := by
  dsimp only [t27644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52458_ok,t52459_ok,t52460_ok,t52461_ok,t52462_ok]
  decide +kernel
def t27643 : CertTree := (.conflictDup 0 3 9 11)
theorem t27643_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,2,0,7,5] [] [] t27643 = true := by
  decide +kernel
def t27642 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27642_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,2,0,7,5] [8] [] t27642 = true := by
  decide +kernel
def t27641 : CertTree := (.conflictDup 4 6 9 11)
theorem t27641_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,2,0,8,5] [] [] t27641 = true := by
  decide +kernel
def t27640 : CertTree := (.dual 9 [(1,p 0x172d4916a41524e610728d2c518828c2)] [])
theorem t27640_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,2,8,0,5] [] [] t27640 = true := by
  decide +kernel
def t27639 : CertTree := (.dual 7 [(1,p 0x5d72d2812938d2c418820c2)] [])
theorem t27639_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,8,2,0,0,5] [] [] t27639 = true := by
  decide +kernel
def t27638 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t27638_ok : checkTreeNode 12 85 9 [1,3,0,8,6,7,0,2,0,0,5] [] [] t27638 = true := by
  decide +kernel
def t27637 : CertTree := (.dual 11 [(1,p 0x175cb4a0990730839468a41852082902),(2,p 0x2e992940839c2108)] [])
theorem t27637_ok : checkTreeNode 12 85 9 [1,3,8,0,6,7,0,2,0,0,5] [] [] t27637 = true := by
  decide +kernel
def t27636 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t27636_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,2,0,0,5] [8] [] t27636 = true := by
  decide +kernel
def t13924 : CertTree := (.branch false t27654 [(2,t27655),(3,t27656),(4,t27657),(6,t27658),(8,t27659)])
theorem t13924_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,2,0,7,5] [] [] t13924 = true := by
  dsimp only [t13924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27654_ok,t27655_ok,t27656_ok,t27657_ok,t27658_ok,t27659_ok]
  decide +kernel
def t13923 : CertTree := (.dual 9999 [(1250,p 0x2e5a922d482649cc3cd2c418820c2),(208,p 0x2e5a922d482641cc3cd24318818c2),(417,p 0x5ca52469218c6)] [])
theorem t13923_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,2,7,0,5] [] [] t13923 = true := by
  decide +kernel
def t13922 : CertTree := (.dual 9 [(1,p 0x2eb96940949c4a4c44f24418820c2),(1,p 0x2e4a523491c318818c2),(1,p 0xa5282108)] [])
theorem t13922_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,7,2,0,0,5] [] [] t13922 = true := by
  decide +kernel
def t13921 : CertTree := (.branch false t27648 [(2,t27649),(3,t27650),(6,t27651),(8,t27652),(9,t27653)])
theorem t13921_ok : checkTreeNode 12 85 8 [1,3,0,0,7,6,0,2,0,0,5] [] [] t13921 = true := by
  dsimp only [t13921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27648_ok,t27649_ok,t27650_ok,t27651_ok,t27652_ok,t27653_ok]
  decide +kernel
def t13920 : CertTree := (.dual 25 [(1,p 0x2eb96941728e622414834618830c2),(1,p 0x2eb96941320e61e31482c418820c2),(1,p 0x2eb96941320e61e314824418820c2)] [])
theorem t13920_ok : checkTreeNode 12 85 8 [1,3,0,7,0,6,0,2,0,0,5] [] [] t13920 = true := by
  decide +kernel
def t13919 : CertTree := (.dual 10000 [(435,p 0x2eb96941320e62268a41852082902),(869,p 0x2ea94941120e61a58841842082102),(1739,p 0xba64a5020e71a2108)] [])
theorem t13919_ok : checkTreeNode 12 85 8 [1,3,7,0,0,6,0,2,0,0,5] [] [] t13919 = true := by
  decide +kernel
def t13918 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t13918_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,2,0,0,5] [7] [] t13918 = true := by
  decide +kernel
def t13917 : CertTree := (.branch false t27642 [(2,t27643),(3,t27644),(5,t27645),(6,t27646),(8,t27647)])
theorem t13917_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,2,0,7,5] [] [] t13917 = true := by
  dsimp only [t13917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27642_ok,t27643_ok,t27644_ok,t27645_ok,t27646_ok,t27647_ok]
  decide +kernel
def t13916 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482a890628d2c518828c2),(417,p 0x2e5a922d482a890628d24418820c2),(1250,p 0xa528318c)] [])
theorem t13916_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,2,7,0,5] [] [] t13916 = true := by
  decide +kernel
def t13915 : CertTree := (.dual 10002 [(93,p 0x2eb96940b49cb9462913c718838c2),(842,p 0x2eb96940b49c990628f2c518828c2),(280,p 0x5c94a4398c1c318818c2),(187,p 0xa52818c6)] [])
theorem t13915_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,7,2,0,0,5] [] [] t13915 = true := by
  decide +kernel
def t13914 : CertTree := (.branch false t27636 [(2,t27637),(3,t27638),(6,t27639),(8,t27640),(9,t27641)])
theorem t13914_ok : checkTreeNode 12 85 8 [1,3,0,0,6,7,0,2,0,0,5] [] [] t13914 = true := by
  dsimp only [t13914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27636_ok,t27637_ok,t27638_ok,t27639_ok,t27640_ok,t27641_ok]
  decide +kernel
def t13913 : CertTree := (.dual 10002 [(286,p 0x2eb969417549314418834618830c2),(285,p 0x2eb9694154c831431882c518828c2),(572,p 0x2eb96941344731431882c418820c2)] [])
theorem t13913_ok : checkTreeNode 12 85 8 [1,3,0,7,6,0,0,2,0,0,5] [] [] t13913 = true := by
  decide +kernel
def t13912 : CertTree := (.dual 9 [(1,p 0x2eb96941344831468a41852082902),(1,p 0x174c94a089a318a)] [])
theorem t13912_ok : checkTreeNode 12 85 8 [1,3,7,0,6,0,0,2,0,0,5] [] [] t13912 = true := by
  decide +kernel
def t13911 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t13911_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,2,0,0,5] [7] [] t13911 = true := by
  decide +kernel
def t6314 : CertTree := (.dual 10003 [(357,p 0x5cb5245a905d344d2c418820c2),(1072,p 0x5cb5245a904d13cd2c418820c2),(357,p 0x294a1a314a),(357,p 0xa528294a)] [])
theorem t6314_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,2,6,0,5] [] [] t6314 = true := by
  decide +kernel
def t6313 : CertTree := (.dual 9999 [(952,p 0x5d72d2816939344f2c518828c2),(477,p 0xb9294912c91c318818c2)] [])
theorem t6313_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,6,2,0,0,5] [] [] t6313 = true := by
  decide +kernel
def t6312 : CertTree := (.branch false t13918 [(2,t13919),(3,t13920),(4,t13921),(6,t13922),(8,t13923),(9,t13924)])
theorem t6312_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,0,2,0,0,5] [] [] t6312 = true := by
  dsimp only [t6312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13918_ok,t13919_ok,t13920_ok,t13921_ok,t13922_ok,t13923_ok,t13924_ok]
  decide +kernel
def t6311 : CertTree := (.branch false t13911 [(2,t13912),(3,t13913),(5,t13914),(6,t13915),(8,t13916),(9,t13917)])
theorem t6311_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,0,2,0,0,5] [] [] t6311 = true := by
  dsimp only [t6311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13911_ok,t13912_ok,t13913_ok,t13914_ok,t13915_ok,t13916_ok,t13917_ok]
  decide +kernel
end Pure12L85
