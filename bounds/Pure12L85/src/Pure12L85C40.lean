import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208126 : CertTree := (.conflictDup 5 8 8 11)
theorem t208126_ok : checkTreeNode 12 85 15 [3,2,11,0,8,1,14,7,12,6,4] [] [] t208126 = true := by
  decide +kernel
def t208125 : CertTree := (.conflictDup 3 5 8 11)
theorem t208125_ok : checkTreeNode 12 85 15 [3,2,11,14,8,1,0,7,12,6,4] [] [] t208125 = true := by
  decide +kernel
def t208124 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208124_ok : checkTreeNode 12 85 15 [3,2,11,0,8,1,0,7,12,6,4] [14] [] t208124 = true := by
  decide +kernel
def t201609 : CertTree := (.branch false t208124 [(3,t208125),(6,t208126)])
theorem t201609_ok : checkTreeNode 12 85 14 [3,2,11,0,8,1,0,7,12,6,4] [] [] t201609 = true := by
  dsimp only [t201609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208124_ok,t208125_ok,t208126_ok]
  decide +kernel
def t201608 : CertTree := (.conflictDup 4 7 8 11)
theorem t201608_ok : checkTreeNode 12 85 14 [3,2,0,9,13,1,7,12,11,6,4] [] [] t201608 = true := by
  decide +kernel
def t201607 : CertTree := (.dual 5 [(1,p 0x1e3148)] [])
theorem t201607_ok : checkTreeNode 12 85 14 [3,2,13,9,0,1,7,12,11,6,4] [] [] t201607 = true := by
  decide +kernel
def t201606 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201606_ok : checkTreeNode 12 85 14 [3,2,0,9,0,1,7,12,11,6,4] [13] [] t201606 = true := by
  decide +kernel
def t186519 : CertTree := (.conflictDup 4 7 8 11)
theorem t186519_ok : checkTreeNode 12 85 13 [3,2,0,0,8,1,12,7,11,6,4] [] [] t186519 = true := by
  decide +kernel
def t186518 : CertTree := (.conflictDup 3 6 8 11)
theorem t186518_ok : checkTreeNode 12 85 13 [3,2,0,12,8,1,0,7,11,6,4] [] [] t186518 = true := by
  decide +kernel
def t186517 : CertTree := (.conflictDup 0 3 8 10)
theorem t186517_ok : checkTreeNode 12 85 13 [3,2,12,0,8,1,0,7,11,6,4] [] [] t186517 = true := by
  decide +kernel
def t186516 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186516_ok : checkTreeNode 12 85 13 [3,2,0,0,8,1,0,7,11,6,4] [12] [] t186516 = true := by
  decide +kernel
def t186515 : CertTree := (.conflictDup 3 5 7 9)
theorem t186515_ok : checkTreeNode 12 85 13 [3,2,0,11,8,1,0,7,12,6,4] [] [] t186515 = true := by
  decide +kernel
def t186514 : CertTree := (.conflictDup 3 5 6 8)
theorem t186514_ok : checkTreeNode 12 85 13 [3,2,0,11,8,1,12,7,0,6,4] [] [] t186514 = true := by
  decide +kernel
def t186513 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186513_ok : checkTreeNode 12 85 13 [3,2,12,11,8,1,0,7,0,6,4] [] [] t186513 = true := by
  decide +kernel
def t186512 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186512_ok : checkTreeNode 12 85 13 [3,2,0,11,8,1,0,7,0,6,4] [12] [] t186512 = true := by
  decide +kernel
def t186511 : CertTree := (.advance 1 3 t201609)
theorem t186511_ok : checkTreeNode 12 85 13 [3,2,11,0,8,1,0,7,12,6,4] [] [] t186511 = true := by
  dsimp only [t186511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201609_ok]
  decide +kernel
def t186510 : CertTree := (.conflictDup 1 3 5 7)
theorem t186510_ok : checkTreeNode 12 85 13 [3,2,11,0,8,1,12,7,0,6,4] [] [] t186510 = true := by
  decide +kernel
def t186509 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186509_ok : checkTreeNode 12 85 13 [3,2,11,12,8,1,0,7,0,6,4] [] [] t186509 = true := by
  decide +kernel
def t186508 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186508_ok : checkTreeNode 12 85 13 [3,2,11,0,8,1,0,7,0,6,4] [12] [] t186508 = true := by
  decide +kernel
def t186507 : CertTree := (.conflictDup 6 8 8 11)
theorem t186507_ok : checkTreeNode 12 85 13 [3,2,0,11,0,1,7,12,9,6,4] [] [] t186507 = true := by
  decide +kernel
def t186506 : CertTree := (.dual 4 [(1,p 0x4c841c420c24318818c2)] [])
theorem t186506_ok : checkTreeNode 12 85 13 [3,2,0,11,12,1,7,0,9,6,4] [] [] t186506 = true := by
  decide +kernel
def t186505 : CertTree := (.dual 2 [(1,p 0x8420314a)] [])
theorem t186505_ok : checkTreeNode 12 85 13 [3,2,12,11,0,1,7,0,9,6,4] [] [] t186505 = true := by
  decide +kernel
def t186504 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186504_ok : checkTreeNode 12 85 13 [3,2,0,11,0,1,7,0,9,6,4] [12] [] t186504 = true := by
  decide +kernel
def t186503 : CertTree := (.branch false t201606 [(2,t201607),(4,t201608)])
theorem t186503_ok : checkTreeNode 12 85 13 [3,2,0,9,0,1,7,12,11,6,4] [] [] t186503 = true := by
  dsimp only [t186503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201606_ok,t201607_ok,t201608_ok]
  decide +kernel
def t186502 : CertTree := (.conflictDup 3 5 8 11)
theorem t186502_ok : checkTreeNode 12 85 13 [3,2,0,9,12,1,7,0,11,6,4] [] [] t186502 = true := by
  decide +kernel
def t186501 : CertTree := (.conflictDup 2 4 8 11)
theorem t186501_ok : checkTreeNode 12 85 13 [3,2,12,9,0,1,7,0,11,6,4] [] [] t186501 = true := by
  decide +kernel
def t186500 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186500_ok : checkTreeNode 12 85 13 [3,2,0,9,0,1,7,0,11,6,4] [12] [] t186500 = true := by
  decide +kernel
def t186499 : CertTree := (.conflictDup 6 8 8 10)
theorem t186499_ok : checkTreeNode 12 85 13 [3,2,0,9,0,1,7,11,12,6,4] [] [] t186499 = true := by
  decide +kernel
def t186498 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186498_ok : checkTreeNode 12 85 13 [3,2,0,9,12,1,7,11,0,6,4] [] [] t186498 = true := by
  decide +kernel
def t186497 : CertTree := (.dual 5 [(1,p 0x1725281e3148)] [])
theorem t186497_ok : checkTreeNode 12 85 13 [3,2,12,9,0,1,7,11,0,6,4] [] [] t186497 = true := by
  decide +kernel
def t186496 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186496_ok : checkTreeNode 12 85 13 [3,2,0,9,0,1,7,11,0,6,4] [12] [] t186496 = true := by
  decide +kernel
def t186495 : CertTree := (.conflictDup 6 8 8 11)
theorem t186495_ok : checkTreeNode 12 85 13 [3,2,0,0,7,1,12,9,11,6,4] [] [] t186495 = true := by
  decide +kernel
def t186494 : CertTree := (.conflictDup 3 6 7 9)
theorem t186494_ok : checkTreeNode 12 85 13 [3,2,0,12,7,1,0,9,11,6,4] [] [] t186494 = true := by
  decide +kernel
def t186493 : CertTree := (.conflictDup 0 3 8 10)
theorem t186493_ok : checkTreeNode 12 85 13 [3,2,12,0,7,1,0,9,11,6,4] [] [] t186493 = true := by
  decide +kernel
def t186492 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186492_ok : checkTreeNode 12 85 13 [3,2,0,0,7,1,0,9,11,6,4] [12] [] t186492 = true := by
  decide +kernel
def t186491 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t186491_ok : checkTreeNode 12 85 13 [3,2,0,8,0,1,9,12,6,7,4] [] [] t186491 = true := by
  decide +kernel
def t186490 : CertTree := (.conflictDup 4 6 8 10)
theorem t186490_ok : checkTreeNode 12 85 13 [3,2,0,8,12,1,9,0,6,7,4] [] [] t186490 = true := by
  decide +kernel
def t186489 : CertTree := (.conflictDup 0 3 8 11)
theorem t186489_ok : checkTreeNode 12 85 13 [3,2,12,8,0,1,9,0,6,7,4] [] [] t186489 = true := by
  decide +kernel
def t186488 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186488_ok : checkTreeNode 12 85 13 [3,2,0,8,0,1,9,0,6,7,4] [12] [] t186488 = true := by
  decide +kernel
def t157653 : CertTree := (.branch false t186516 [(2,t186517),(3,t186518),(6,t186519)])
theorem t157653_ok : checkTreeNode 12 85 12 [3,2,0,0,8,1,0,7,11,6,4] [] [] t157653 = true := by
  dsimp only [t157653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186516_ok,t186517_ok,t186518_ok,t186519_ok]
  decide +kernel
def t157652 : CertTree := (.dual 10004 [(435,p 0x5cb4a05a4e2d261692913c718830c2),(435,p 0xb96940d24418818c2),(869,p 0x94a448e18c4)] [])
theorem t157652_ok : checkTreeNode 12 85 12 [3,2,0,0,8,1,11,7,0,6,4] [] [] t157652 = true := by
  decide +kernel
def t157651 : CertTree := (.branch false t186512 [(2,t186513),(6,t186514),(8,t186515)])
theorem t157651_ok : checkTreeNode 12 85 12 [3,2,0,11,8,1,0,7,0,6,4] [] [] t157651 = true := by
  dsimp only [t157651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186512_ok,t186513_ok,t186514_ok,t186515_ok]
  decide +kernel
def t157650 : CertTree := (.branch false t186508 [(3,t186509),(6,t186510),(8,t186511)])
theorem t157650_ok : checkTreeNode 12 85 12 [3,2,11,0,8,1,0,7,0,6,4] [] [] t157650 = true := by
  dsimp only [t157650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186508_ok,t186509_ok,t186510_ok,t186511_ok]
  decide +kernel
def t157649 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157649_ok : checkTreeNode 12 85 12 [3,2,0,0,8,1,0,7,0,6,4] [11] [] t157649 = true := by
  decide +kernel
def t157648 : CertTree := (.conflictDup 5 8 8 11)
theorem t157648_ok : checkTreeNode 12 85 12 [3,2,0,0,0,1,7,11,9,6,4] [] [] t157648 = true := by
  decide +kernel
def t157647 : CertTree := (.conflictDup 4 7 8 11)
theorem t157647_ok : checkTreeNode 12 85 12 [3,2,0,0,11,1,7,0,9,6,4] [] [] t157647 = true := by
  decide +kernel
def t157646 : CertTree := (.branch false t186504 [(2,t186505),(4,t186506),(7,t186507)])
theorem t157646_ok : checkTreeNode 12 85 12 [3,2,0,11,0,1,7,0,9,6,4] [] [] t157646 = true := by
  dsimp only [t157646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186504_ok,t186505_ok,t186506_ok,t186507_ok]
  decide +kernel
def t157645 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t157645_ok : checkTreeNode 12 85 12 [3,2,11,0,0,1,7,0,9,6,4] [] [] t157645 = true := by
  decide +kernel
def t157644 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t157644_ok : checkTreeNode 12 85 12 [3,2,0,0,0,1,7,0,9,6,4] [11] [] t157644 = true := by
  decide +kernel
def t157643 : CertTree := (.branch false t186500 [(2,t186501),(4,t186502),(7,t186503)])
theorem t157643_ok : checkTreeNode 12 85 12 [3,2,0,9,0,1,7,0,11,6,4] [] [] t157643 = true := by
  dsimp only [t157643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186500_ok,t186501_ok,t186502_ok,t186503_ok]
  decide +kernel
def t157642 : CertTree := (.branch false t186496 [(2,t186497),(4,t186498),(8,t186499)])
theorem t157642_ok : checkTreeNode 12 85 12 [3,2,0,9,0,1,7,11,0,6,4] [] [] t157642 = true := by
  dsimp only [t157642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186496_ok,t186497_ok,t186498_ok,t186499_ok]
  decide +kernel
def t157641 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t157641_ok : checkTreeNode 12 85 12 [3,2,0,9,11,1,7,0,0,6,4] [] [] t157641 = true := by
  decide +kernel
def t157640 : CertTree := (.dual 5 [(1,p 0xba6420e21061e3148),(1,p 0x264210)] [])
theorem t157640_ok : checkTreeNode 12 85 12 [3,2,11,9,0,1,7,0,0,6,4] [] [] t157640 = true := by
  decide +kernel
def t157639 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157639_ok : checkTreeNode 12 85 12 [3,2,0,9,0,1,7,0,0,6,4] [11] [] t157639 = true := by
  decide +kernel
def t157638 : CertTree := (.branch false t186492 [(2,t186493),(3,t186494),(6,t186495)])
theorem t157638_ok : checkTreeNode 12 85 12 [3,2,0,0,7,1,0,9,11,6,4] [] [] t157638 = true := by
  dsimp only [t157638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186492_ok,t186493_ok,t186494_ok,t186495_ok]
  decide +kernel
def t157637 : CertTree := (.dual 10004 [(435,p 0x5cb4a05a4e2d261692913c718830c2),(435,p 0xb96940d24418818c2),(869,p 0x94a448e18c4)] [])
theorem t157637_ok : checkTreeNode 12 85 12 [3,2,0,0,7,1,11,9,0,6,4] [] [] t157637 = true := by
  decide +kernel
def t157636 : CertTree := (.dual 9997 [(500,p 0x5cb4a0b94730939441c834618830c2),(333,p 0x5cb4a0992730839439c834618830c2)] [])
theorem t157636_ok : checkTreeNode 12 85 12 [3,2,0,11,7,1,0,9,0,6,4] [] [] t157636 = true := by
  decide +kernel
def t157635 : CertTree := (.dual 9998 [(588,p 0x5cb4a0992730839478c41862083102),(2353,p 0x4a523c73982108)] [])
theorem t157635_ok : checkTreeNode 12 85 12 [3,2,11,0,7,1,0,9,0,6,4] [] [] t157635 = true := by
  decide +kernel
def t157634 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157634_ok : checkTreeNode 12 85 12 [3,2,0,0,7,1,0,9,0,6,4] [11] [] t157634 = true := by
  decide +kernel
def t157633 : CertTree := (.branch false t186488 [(2,t186489),(4,t186490),(7,t186491)])
theorem t157633_ok : checkTreeNode 12 85 12 [3,2,0,8,0,1,9,0,6,7,4] [] [] t157633 = true := by
  dsimp only [t157633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186488_ok,t186489_ok,t186490_ok,t186491_ok]
  decide +kernel
def t117694 : CertTree := (.branch false t157649 [(2,t157650),(3,t157651),(6,t157652),(8,t157653)])
theorem t117694_ok : checkTreeNode 12 85 11 [3,2,0,0,8,1,0,7,0,6,4] [] [] t117694 = true := by
  dsimp only [t117694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157649_ok,t157650_ok,t157651_ok,t157652_ok,t157653_ok]
  decide +kernel
def t117693 : CertTree := (.branch false t157644 [(2,t157645),(3,t157646),(4,t157647),(7,t157648)])
theorem t117693_ok : checkTreeNode 12 85 11 [3,2,0,0,0,1,7,0,9,6,4] [] [] t117693 = true := by
  dsimp only [t117693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157644_ok,t157645_ok,t157646_ok,t157647_ok,t157648_ok]
  decide +kernel
def t117692 : CertTree := (.branch false t157639 [(2,t157640),(4,t157641),(7,t157642),(8,t157643)])
theorem t117692_ok : checkTreeNode 12 85 11 [3,2,0,9,0,1,7,0,0,6,4] [] [] t117692 = true := by
  dsimp only [t117692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157639_ok,t157640_ok,t157641_ok,t157642_ok,t157643_ok]
  decide +kernel
def t117691 : CertTree := (.branch false t157634 [(2,t157635),(3,t157636),(6,t157637),(8,t157638)])
theorem t117691_ok : checkTreeNode 12 85 11 [3,2,0,0,7,1,0,9,0,6,4] [] [] t117691 = true := by
  dsimp only [t117691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157634_ok,t157635_ok,t157636_ok,t157637_ok,t157638_ok]
  decide +kernel
def t117690 : CertTree := (.advance 9 11 t157633)
theorem t117690_ok : checkTreeNode 12 85 11 [3,2,0,8,0,1,9,0,6,7,4] [] [] t117690 = true := by
  dsimp only [t117690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157633_ok]
  decide +kernel
def t117689 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t117689_ok : checkTreeNode 12 85 11 [3,2,0,0,8,1,0,6,10,7,4] [] [] t117689 = true := by
  decide +kernel
def t117688 : CertTree := (.conflictDup 5 7 9 11)
theorem t117688_ok : checkTreeNode 12 85 11 [3,2,0,0,8,1,10,6,0,7,4] [] [] t117688 = true := by
  decide +kernel
def t117687 : CertTree := (.dual 9996 [(333,p 0x5cb4a0b96730939441c834618830c2),(500,p 0x5cb4a0992730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t117687_ok : checkTreeNode 12 85 11 [3,2,0,10,8,1,0,6,0,7,4] [] [] t117687 = true := by
  decide +kernel
def t117686 : CertTree := (.dual 9998 [(588,p 0x5cb4a0992730839478c41862083102),(2353,p 0x4a523c73982108),(2941,p 0x4a52)] [])
theorem t117686_ok : checkTreeNode 12 85 11 [3,2,10,0,8,1,0,6,0,7,4] [] [] t117686 = true := by
  decide +kernel
def t117685 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117685_ok : checkTreeNode 12 85 11 [3,2,0,0,8,1,0,6,0,7,4] [10] [] t117685 = true := by
  decide +kernel
def t78846 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t78846_ok : checkTreeNode 12 85 10 [3,2,0,8,0,1,0,9,7,6,4] [] [] t78846 = true := by
  decide +kernel
def t78845 : CertTree := (.conflictDup 5 7 9 11)
theorem t78845_ok : checkTreeNode 12 85 10 [3,2,0,8,0,1,9,0,7,6,4] [] [] t78845 = true := by
  decide +kernel
def t78844 : CertTree := (.conflictDup 4 6 9 11)
theorem t78844_ok : checkTreeNode 12 85 10 [3,2,0,8,9,1,0,0,7,6,4] [] [] t78844 = true := by
  decide +kernel
def t78843 : CertTree := (.conflictDup 2 4 8 11)
theorem t78843_ok : checkTreeNode 12 85 10 [3,2,9,8,0,1,0,0,7,6,4] [] [] t78843 = true := by
  decide +kernel
def t78842 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78842_ok : checkTreeNode 12 85 10 [3,2,0,8,0,1,0,0,7,6,4] [9] [] t78842 = true := by
  decide +kernel
def t78841 : CertTree := (.advance 9 11 t117694)
theorem t78841_ok : checkTreeNode 12 85 10 [3,2,0,0,8,1,0,7,0,6,4] [] [] t78841 = true := by
  dsimp only [t78841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117694_ok]
  decide +kernel
def t78840 : CertTree := (.advance 9 11 t117693)
theorem t78840_ok : checkTreeNode 12 85 10 [3,2,0,0,0,1,7,0,9,6,4] [] [] t78840 = true := by
  dsimp only [t78840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117693_ok]
  decide +kernel
def t78839 : CertTree := (.dual 9999 [(204,p 0xb96940b49c5a4c4d13c618830c2),(612,p 0xb96940949c4a4c44f24418820c2),(1225,p 0x52523491c318818c2),(1428,p 0x2108)] [])
theorem t78839_ok : checkTreeNode 12 85 10 [3,2,0,0,0,1,7,9,0,6,4] [] [] t78839 = true := by
  decide +kernel
def t78838 : CertTree := (.conflictDup 4 6 9 11)
theorem t78838_ok : checkTreeNode 12 85 10 [3,2,0,0,9,1,7,0,0,6,4] [] [] t78838 = true := by
  decide +kernel
def t78837 : CertTree := (.advance 9 11 t117692)
theorem t78837_ok : checkTreeNode 12 85 10 [3,2,0,9,0,1,7,0,0,6,4] [] [] t78837 = true := by
  dsimp only [t78837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117692_ok]
  decide +kernel
def t78836 : CertTree := (.dual 10000 [(3333,p 0x1521081a2108),(3334,p 0x132108162108),(3333,p 0x84202108)] [])
theorem t78836_ok : checkTreeNode 12 85 10 [3,2,9,0,0,1,7,0,0,6,4] [] [] t78836 = true := by
  decide +kernel
def t78835 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t78835_ok : checkTreeNode 12 85 10 [3,2,0,0,0,1,7,0,0,6,4] [9] [] t78835 = true := by
  decide +kernel
def t78834 : CertTree := (.dual 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] [])
theorem t78834_ok : checkTreeNode 12 85 10 [3,2,0,0,7,1,0,0,9,6,4] [] [] t78834 = true := by
  decide +kernel
def t78833 : CertTree := (.advance 9 11 t117691)
theorem t78833_ok : checkTreeNode 12 85 10 [3,2,0,0,7,1,0,9,0,6,4] [] [] t78833 = true := by
  dsimp only [t78833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117691_ok]
  decide +kernel
def t78832 : CertTree := (.conflictDup 5 7 9 11)
theorem t78832_ok : checkTreeNode 12 85 10 [3,2,0,0,7,1,9,0,0,6,4] [] [] t78832 = true := by
  decide +kernel
def t78831 : CertTree := (.dual 9999 [(714,p 0xbae992730839439c834618830c2),(715,p 0x1544f1ce60e18c4),(1071,p 0x2689e39cc),(1786,p 0x264210)] [])
theorem t78831_ok : checkTreeNode 12 85 10 [3,2,0,9,7,1,0,0,0,6,4] [] [] t78831 = true := by
  decide +kernel
def t78830 : CertTree := (.dual 10 [(1,p 0xbae890730839468c41842082102),(2,p 0x5513c73982108)] [])
theorem t78830_ok : checkTreeNode 12 85 10 [3,2,9,0,7,1,0,0,0,6,4] [] [] t78830 = true := by
  decide +kernel
def t78829 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78829_ok : checkTreeNode 12 85 10 [3,2,0,0,7,1,0,0,0,6,4] [9] [] t78829 = true := by
  decide +kernel
def t78828 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t78828_ok : checkTreeNode 12 85 10 [3,2,0,7,0,1,0,9,8,6,4] [] [] t78828 = true := by
  decide +kernel
def t78827 : CertTree := (.conflictDup 5 7 9 11)
theorem t78827_ok : checkTreeNode 12 85 10 [3,2,0,7,0,1,9,0,8,6,4] [] [] t78827 = true := by
  decide +kernel
def t78826 : CertTree := (.conflictDup 4 6 9 11)
theorem t78826_ok : checkTreeNode 12 85 10 [3,2,0,7,9,1,0,0,8,6,4] [] [] t78826 = true := by
  decide +kernel
def t78825 : CertTree := (.conflictDup 1 4 8 11)
theorem t78825_ok : checkTreeNode 12 85 10 [3,2,9,7,0,1,0,0,8,6,4] [] [] t78825 = true := by
  decide +kernel
def t78824 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78824_ok : checkTreeNode 12 85 10 [3,2,0,7,0,1,0,0,8,6,4] [9] [] t78824 = true := by
  decide +kernel
def t78823 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t78823_ok : checkTreeNode 12 85 10 [3,2,0,8,0,1,0,9,6,7,4] [] [] t78823 = true := by
  decide +kernel
def t78822 : CertTree := (.advance 5 7 t117690)
theorem t78822_ok : checkTreeNode 12 85 10 [3,2,0,8,0,1,9,0,6,7,4] [] [] t78822 = true := by
  dsimp only [t78822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117690_ok]
  decide +kernel
def t78821 : CertTree := (.conflictDup 3 5 8 11)
theorem t78821_ok : checkTreeNode 12 85 10 [3,2,0,8,9,1,0,0,6,7,4] [] [] t78821 = true := by
  decide +kernel
def t78820 : CertTree := (.conflictDup 1 3 9 11)
theorem t78820_ok : checkTreeNode 12 85 10 [3,2,9,8,0,1,0,0,6,7,4] [] [] t78820 = true := by
  decide +kernel
def t78819 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78819_ok : checkTreeNode 12 85 10 [3,2,0,8,0,1,0,0,6,7,4] [9] [] t78819 = true := by
  decide +kernel
def t78818 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t78818_ok : checkTreeNode 12 85 10 [3,2,0,7,0,1,0,9,6,8,4] [] [] t78818 = true := by
  decide +kernel
def t78817 : CertTree := (.dual 10002 [(833,p 0x2e4a0e25061e394824418820c2),(834,p 0x26420e21061e394824418820c2)] [])
theorem t78817_ok : checkTreeNode 12 85 10 [3,2,0,7,0,1,9,0,6,8,4] [] [] t78817 = true := by
  decide +kernel
def t78816 : CertTree := (.dual 10000 [(115,p 0x2eb96730a39449c834618830c2),(613,p 0x2e992730839439c834618830c2),(1264,p 0x133c739818c6)] [])
theorem t78816_ok : checkTreeNode 12 85 10 [3,2,0,7,9,1,0,0,6,8,4] [] [] t78816 = true := by
  decide +kernel
def t78815 : CertTree := (.conflictDup 1 4 8 11)
theorem t78815_ok : checkTreeNode 12 85 10 [3,2,9,7,0,1,0,0,6,8,4] [] [] t78815 = true := by
  decide +kernel
def t78814 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78814_ok : checkTreeNode 12 85 10 [3,2,0,7,0,1,0,0,6,8,4] [9] [] t78814 = true := by
  decide +kernel
def t78813 : CertTree := (.branch false t117685 [(2,t117686),(3,t117687),(6,t117688),(8,t117689)])
theorem t78813_ok : checkTreeNode 12 85 10 [3,2,0,0,8,1,0,6,0,7,4] [] [] t78813 = true := by
  dsimp only [t78813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117685_ok,t117686_ok,t117687_ok,t117688_ok,t117689_ok]
  decide +kernel
def t42962 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42962_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,0,8,7,6,4] [] [] t42962 = true := by
  decide +kernel
def t42961 : CertTree := (.dual 10000 [(909,p 0x5c941c4a0c3cd24418820c2),(1818,p 0x21081a48e18c4),(909,p 0x842069218c6),(1819,p 0x2108)] [])
theorem t42961_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,8,0,7,6,4] [] [] t42961 = true := by
  decide +kernel
def t42960 : CertTree := (.dual 4 [(1,p 0x2a78e730d1c318818c2),(1,p 0x44f1ce61218c6)] [])
theorem t42960_ok : checkTreeNode 12 85 9 [3,2,0,0,8,1,0,0,7,6,4] [] [] t42960 = true := by
  decide +kernel
def t42959 : CertTree := (.branch false t78842 [(2,t78843),(4,t78844),(6,t78845),(7,t78846)])
theorem t42959_ok : checkTreeNode 12 85 9 [3,2,0,8,0,1,0,0,7,6,4] [] [] t42959 = true := by
  dsimp only [t42959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78842_ok,t78843_ok,t78844_ok,t78845_ok,t78846_ok]
  decide +kernel
def t42958 : CertTree := (.conflictDup 1 3 9 11)
theorem t42958_ok : checkTreeNode 12 85 9 [3,2,8,0,0,1,0,0,7,6,4] [] [] t42958 = true := by
  decide +kernel
def t42957 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t42957_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,0,0,7,6,4] [8] [] t42957 = true := by
  decide +kernel
def t42956 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42956_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,0,7,8,6,4] [] [] t42956 = true := by
  decide +kernel
def t42955 : CertTree := (.dual 9 [(1,p 0xb96940949c4a4c44f24418820c2),(1,p 0x4a523491c318818c2)] [])
theorem t42955_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,8,7,0,6,4] [] [] t42955 = true := by
  decide +kernel
def t42954 : CertTree := (.advance 4 6 t78841)
theorem t42954_ok : checkTreeNode 12 85 9 [3,2,0,0,8,1,0,7,0,6,4] [] [] t42954 = true := by
  dsimp only [t42954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78841_ok]
  decide +kernel
def t42953 : CertTree := (.dual 9996 [(333,p 0xb9694172ce626414834618830c2),(667,p 0xb96941120e61e314824418820c2),(333,p 0xb94941120e61e314824418820c2)] [])
theorem t42953_ok : checkTreeNode 12 85 9 [3,2,0,8,0,1,0,7,0,6,4] [] [] t42953 = true := by
  decide +kernel
def t42952 : CertTree := (.conflictDup 1 3 9 11)
theorem t42952_ok : checkTreeNode 12 85 9 [3,2,8,0,0,1,0,7,0,6,4] [] [] t42952 = true := by
  decide +kernel
def t42951 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t42951_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,0,7,0,6,4] [8] [] t42951 = true := by
  decide +kernel
def t42950 : CertTree := (.branch false t78835 [(2,t78836),(3,t78837),(4,t78838),(7,t78839),(8,t78840)])
theorem t42950_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,7,0,0,6,4] [] [] t42950 = true := by
  dsimp only [t42950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78835_ok,t78836_ok,t78837_ok,t78838_ok,t78839_ok,t78840_ok]
  decide +kernel
def t42949 : CertTree := (.branch false t78829 [(2,t78830),(3,t78831),(6,t78832),(7,t78833),(8,t78834)])
theorem t42949_ok : checkTreeNode 12 85 9 [3,2,0,0,7,1,0,0,0,6,4] [] [] t42949 = true := by
  dsimp only [t42949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78829_ok,t78830_ok,t78831_ok,t78832_ok,t78833_ok,t78834_ok]
  decide +kernel
def t42948 : CertTree := (.branch false t78824 [(2,t78825),(4,t78826),(6,t78827),(7,t78828)])
theorem t42948_ok : checkTreeNode 12 85 9 [3,2,0,7,0,1,0,0,8,6,4] [] [] t42948 = true := by
  dsimp only [t42948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78824_ok,t78825_ok,t78826_ok,t78827_ok,t78828_ok]
  decide +kernel
def t42947 : CertTree := (.dual 9996 [(333,p 0xb9694172ce626414834618830c2),(667,p 0xb96941120e61e314824418820c2),(333,p 0xb94941120e61e314824418820c2)] [])
theorem t42947_ok : checkTreeNode 12 85 9 [3,2,0,7,0,1,0,8,0,6,4] [] [] t42947 = true := by
  decide +kernel
def t42946 : CertTree := (.dual 10002 [(294,p 0xbae5a0e2d062641483c618830c2),(147,p 0xbae4a0e25061e394824418820c2),(883,p 0xbaa420e21061e314824418820c2),(588,p 0x4a52)] [])
theorem t42946_ok : checkTreeNode 12 85 9 [3,2,0,7,0,1,8,0,0,6,4] [] [] t42946 = true := by
  decide +kernel
def t42945 : CertTree := (.dual 9998 [(833,p 0xbae992730839439c834618830c2),(1250,p 0x2689e39cc),(1250,p 0x264210),(834,p 0x4a52)] [])
theorem t42945_ok : checkTreeNode 12 85 9 [3,2,0,7,8,1,0,0,0,6,4] [] [] t42945 = true := by
  decide +kernel
def t42944 : CertTree := (.conflictDup 1 3 9 11)
theorem t42944_ok : checkTreeNode 12 85 9 [3,2,8,7,0,1,0,0,0,6,4] [] [] t42944 = true := by
  decide +kernel
def t42943 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42943_ok : checkTreeNode 12 85 9 [3,2,0,7,0,1,0,0,0,6,4] [8] [] t42943 = true := by
  decide +kernel
def t42942 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42942_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,0,8,6,7,4] [] [] t42942 = true := by
  decide +kernel
def t42941 : CertTree := (.dual 10000 [(909,p 0x5c941c4a0c3cd24418820c2),(1818,p 0x21081a48e18c4),(909,p 0x842069218c6),(1819,p 0x2108)] [])
theorem t42941_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,8,0,6,7,4] [] [] t42941 = true := by
  decide +kernel
def t42940 : CertTree := (.dual 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] [])
theorem t42940_ok : checkTreeNode 12 85 9 [3,2,0,0,8,1,0,0,6,7,4] [] [] t42940 = true := by
  decide +kernel
def t42939 : CertTree := (.branch false t78819 [(2,t78820),(4,t78821),(6,t78822),(7,t78823)])
theorem t42939_ok : checkTreeNode 12 85 9 [3,2,0,8,0,1,0,0,6,7,4] [] [] t42939 = true := by
  dsimp only [t42939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78819_ok,t78820_ok,t78821_ok,t78822_ok,t78823_ok]
  decide +kernel
def t42938 : CertTree := (.conflictDup 0 3 8 10)
theorem t42938_ok : checkTreeNode 12 85 9 [3,2,8,0,0,1,0,0,6,7,4] [] [] t42938 = true := by
  decide +kernel
def t42937 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t42937_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,0,0,6,7,4] [8] [] t42937 = true := by
  decide +kernel
def t42936 : CertTree := (.branch false t78814 [(2,t78815),(4,t78816),(6,t78817),(7,t78818)])
theorem t42936_ok : checkTreeNode 12 85 9 [3,2,0,7,0,1,0,0,6,8,4] [] [] t42936 = true := by
  dsimp only [t42936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78814_ok,t78815_ok,t78816_ok,t78817_ok,t78818_ok]
  decide +kernel
def t42935 : CertTree := (.dual 10002 [(294,p 0x172d4916a4172ce626414834618830c2),(882,p 0x172d4916a41120e61e314824418820c2),(295,p 0x172d4916a41120e61a314824318818c2)] [])
theorem t42935_ok : checkTreeNode 12 85 9 [3,2,0,7,0,1,0,8,6,0,4] [] [] t42935 = true := by
  decide +kernel
def t42934 : CertTree := (.dual 10002 [(1111,p 0x172d492a4a0e25061e394824418820c2),(556,p 0x172d4926420e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t42934_ok : checkTreeNode 12 85 9 [3,2,0,7,0,1,8,0,6,0,4] [] [] t42934 = true := by
  decide +kernel
def t42933 : CertTree := (.dual 10000 [(128,p 0x172d492eb96730939449c834618830c2),(598,p 0x172d492e992730839439c834618830c2),(1283,p 0xb96a4933c739818c6)] [])
theorem t42933_ok : checkTreeNode 12 85 9 [3,2,0,7,8,1,0,0,6,0,4] [] [] t42933 = true := by
  decide +kernel
def t42932 : CertTree := (.dual 10000 [(833,p 0x5cb524ba641cc3c62902946),(834,p 0x2e5a924d120e61e3148),(416,p 0xb96a4933c7398314a)] [])
theorem t42932_ok : checkTreeNode 12 85 9 [3,2,8,7,0,1,0,0,6,0,4] [] [] t42932 = true := by
  decide +kernel
def t42931 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t42931_ok : checkTreeNode 12 85 9 [3,2,0,7,0,1,0,0,6,0,4] [8] [] t42931 = true := by
  decide +kernel
def t42930 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42930_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,0,6,8,7,4] [] [] t42930 = true := by
  decide +kernel
def t42929 : CertTree := (.dual 10005 [(301,p 0xb96940b49c5a4c4d144718838c2),(564,p 0xb96940a49c524c44d24418820c2),(451,p 0x4a5234924318818c2)] [])
theorem t42929_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,8,6,0,7,4] [] [] t42929 = true := by
  decide +kernel
def t42928 : CertTree := (.advance 4 6 t78813)
theorem t42928_ok : checkTreeNode 12 85 9 [3,2,0,0,8,1,0,6,0,7,4] [] [] t42928 = true := by
  dsimp only [t42928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78813_ok]
  decide +kernel
def t42927 : CertTree := (.dual 10001 [(259,p 0xb9694172ce626414834618830c2),(104,p 0xb96941528e622414834618830c2),(932,p 0xb96941120e61e314824418820c2),(52,p 0x44839818c6)] [])
theorem t42927_ok : checkTreeNode 12 85 9 [3,2,0,8,0,1,0,6,0,7,4] [] [] t42927 = true := by
  decide +kernel
def t42926 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] [])
theorem t42926_ok : checkTreeNode 12 85 9 [3,2,8,0,0,1,0,6,0,7,4] [] [] t42926 = true := by
  decide +kernel
def t42925 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t42925_ok : checkTreeNode 12 85 9 [3,2,0,0,0,1,0,6,0,7,4] [8] [] t42925 = true := by
  decide +kernel
def t21592 : CertTree := (.branch false t42957 [(2,t42958),(3,t42959),(4,t42960),(6,t42961),(7,t42962)])
theorem t21592_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,0,7,6,4] [] [] t21592 = true := by
  dsimp only [t21592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42957_ok,t42958_ok,t42959_ok,t42960_ok,t42961_ok,t42962_ok]
  decide +kernel
def t21591 : CertTree := (.branch false t42951 [(2,t42952),(3,t42953),(4,t42954),(6,t42955),(8,t42956)])
theorem t21591_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,7,0,6,4] [] [] t21591 = true := by
  dsimp only [t21591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42951_ok,t42952_ok,t42953_ok,t42954_ok,t42955_ok,t42956_ok]
  decide +kernel
def t21590 : CertTree := (.advance 5 7 t42950)
theorem t21590_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,7,0,0,6,4] [] [] t21590 = true := by
  dsimp only [t21590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42950_ok]
  decide +kernel
def t21589 : CertTree := (.advance 4 6 t42949)
theorem t21589_ok : checkTreeNode 12 85 8 [3,2,0,0,7,1,0,0,0,6,4] [] [] t21589 = true := by
  dsimp only [t21589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42949_ok]
  decide +kernel
def t21588 : CertTree := (.branch false t42943 [(2,t42944),(4,t42945),(6,t42946),(7,t42947),(8,t42948)])
theorem t21588_ok : checkTreeNode 12 85 8 [3,2,0,7,0,1,0,0,0,6,4] [] [] t21588 = true := by
  dsimp only [t21588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42943_ok,t42944_ok,t42945_ok,t42946_ok,t42947_ok,t42948_ok]
  decide +kernel
def t21587 : CertTree := (.dual 10002 [(1429,p 0x175d120e61e68841842082102),(1428,p 0x1344f1ce61a2108)] [])
theorem t21587_ok : checkTreeNode 12 85 8 [3,2,7,0,0,1,0,0,0,6,4] [] [] t21587 = true := by
  decide +kernel
def t21586 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t21586_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,0,0,6,4] [7] [] t21586 = true := by
  decide +kernel
def t21585 : CertTree := (.branch false t42937 [(2,t42938),(3,t42939),(4,t42940),(6,t42941),(7,t42942)])
theorem t21585_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,0,6,7,4] [] [] t21585 = true := by
  dsimp only [t21585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42937_ok,t42938_ok,t42939_ok,t42940_ok,t42941_ok,t42942_ok]
  decide +kernel
def t21584 : CertTree := (.dual 10000 [(171,p 0x2e5a922d482e59cc4cf34618830c2),(342,p 0x2e5a922d482649cc44d24418820c2),(940,p 0x2e5a922d482241cc3cd24418820c2),(85,p 0x1729491e39cc3491c318818c2),(342,p 0xa528314a)] [])
theorem t21584_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,7,6,0,4] [] [] t21584 = true := by
  decide +kernel
def t21583 : CertTree := (.dual 9997 [(408,p 0x2e5a925cb41c5a0c4cf3c718830c2),(408,p 0x2e5a925c941c4a0c3cd24418820c2),(204,p 0x2e5a924c841c420c3cd24418820c2),(204,p 0x5cb52442103491c318818c2),(1837,p 0x5294)] [])
theorem t21583_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,7,0,6,0,4] [] [] t21583 = true := by
  decide +kernel
def t21582 : CertTree := (.dual 10001 [(430,p 0x2e5a925d72ce612728f34618830c2),(323,p 0x2e5a925d324e610728d34618820c2),(322,p 0x2e5a924cf1ce60e728d1c318818c2),(215,p 0x172d492678e73091c318818c2),(1613,p 0x5294)] [])
theorem t21582_ok : checkTreeNode 12 85 8 [3,2,0,0,7,1,0,0,6,0,4] [] [] t21582 = true := by
  decide +kernel
def t21581 : CertTree := (.branch false t42931 [(2,t42932),(4,t42933),(6,t42934),(7,t42935),(9,t42936)])
theorem t21581_ok : checkTreeNode 12 85 8 [3,2,0,7,0,1,0,0,6,0,4] [] [] t21581 = true := by
  dsimp only [t21581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42931_ok,t42932_ok,t42933_ok,t42934_ok,t42935_ok,t42936_ok]
  decide +kernel
def t21580 : CertTree := (.dual 101 [(1,p 0x2e5a925d528e62678c41862083102),(1,p 0x2e5a925d324e61e68a41842082102),(4,p 0x2e5a925d320e61e68a41842082102),(1,p 0x2e5a925d320e61e68841842082102),(6,p 0x2e5a924d120e61e68841842082102),(11,p 0x2e52924cf1ce61a2108)] [])
theorem t21580_ok : checkTreeNode 12 85 8 [3,2,7,0,0,1,0,0,6,0,4] [] [] t21580 = true := by
  decide +kernel
def t21579 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t21579_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,0,6,0,4] [7] [] t21579 = true := by
  decide +kernel
def t21578 : CertTree := (.branch false t42925 [(2,t42926),(3,t42927),(4,t42928),(6,t42929),(8,t42930)])
theorem t21578_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,6,0,7,4] [] [] t21578 = true := by
  dsimp only [t21578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42925_ok,t42926_ok,t42927_ok,t42928_ok,t42929_ok,t42930_ok]
  decide +kernel
def t21577 : CertTree := (.dual 10000 [(171,p 0x2e5a922d482e59cc4cf34618830c2),(342,p 0x2e5a922d482649cc44d24418820c2),(940,p 0x2e5a922d482241cc3cd24418820c2),(85,p 0x1729491e39cc3491c318818c2),(342,p 0xa528314a)] [])
theorem t21577_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,6,7,0,4] [] [] t21577 = true := by
  decide +kernel
def t21576 : CertTree := (.dual 9998 [(526,p 0x2eb96940b49c5a4c45134618828c2),(263,p 0x2eb96940949c4a4c44d24418820c2),(702,p 0xba64a503491c318818c2),(176,p 0x2e4a522c91c318818c2),(701,p 0xb5282108)] [])
theorem t21576_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,7,6,0,0,4] [] [] t21576 = true := by
  decide +kernel
def t21575 : CertTree := (.dual 10003 [(370,p 0x2eb9694172ce612729134618830c2),(371,p 0x2eb96941528e612728f34618830c2),(1111,p 0x5494a418c6),(2222,p 0x5294)] [])
theorem t21575_ok : checkTreeNode 12 85 8 [3,2,0,0,7,1,0,6,0,0,4] [] [] t21575 = true := by
  decide +kernel
def t21574 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2)] [])
theorem t21574_ok : checkTreeNode 12 85 8 [3,2,0,7,0,1,0,6,0,0,4] [] [] t21574 = true := by
  decide +kernel
def t21573 : CertTree := (.dual 10001 [(417,p 0x2eb96941324e62268c41862082102),(833,p 0x2eb96941120e61e68841842082102),(833,p 0x2e99294111ce61a2108),(834,p 0x5294)] [])
theorem t21573_ok : checkTreeNode 12 85 8 [3,2,7,0,0,1,0,6,0,0,4] [] [] t21573 = true := by
  decide +kernel
def t21572 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t21572_ok : checkTreeNode 12 85 8 [3,2,0,0,0,1,0,6,0,0,4] [7] [] t21572 = true := by
  decide +kernel
def t10443 : CertTree := (.branch false t21586 [(2,t21587),(3,t21588),(4,t21589),(6,t21590),(7,t21591),(8,t21592)])
theorem t10443_ok : checkTreeNode 12 85 7 [3,2,0,0,0,1,0,0,0,6,4] [] [] t10443 = true := by
  dsimp only [t10443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21586_ok,t21587_ok,t21588_ok,t21589_ok,t21590_ok,t21591_ok,t21592_ok]
  decide +kernel
def t10442 : CertTree := (.branch false t21579 [(2,t21580),(3,t21581),(4,t21582),(6,t21583),(7,t21584),(9,t21585)])
theorem t10442_ok : checkTreeNode 12 85 7 [3,2,0,0,0,1,0,0,6,0,4] [] [] t10442 = true := by
  dsimp only [t10442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21579_ok,t21580_ok,t21581_ok,t21582_ok,t21583_ok,t21584_ok,t21585_ok]
  decide +kernel
def t10441 : CertTree := (.branch false t21572 [(2,t21573),(3,t21574),(4,t21575),(6,t21576),(8,t21577),(9,t21578)])
theorem t10441_ok : checkTreeNode 12 85 7 [3,2,0,0,0,1,0,6,0,0,4] [] [] t10441 = true := by
  dsimp only [t10441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21572_ok,t21573_ok,t21574_ok,t21575_ok,t21576_ok,t21577_ok,t21578_ok]
  decide +kernel
def t10440 : CertTree := (.dual 10002 [(667,p 0x5d754941c4a0c3cf24418820c2),(1000,p 0x5d74c841c420c3cd24418818c2),(333,p 0x5d74c841c420c3c91c318818c2)] [])
theorem t10440_ok : checkTreeNode 12 85 7 [3,2,0,0,0,1,6,0,0,0,4] [] [] t10440 = true := by
  decide +kernel
def t10439 : CertTree := (.dual 16 [(1,p 0x5d75d724e612728f34618830c2),(1,p 0x5d74d11ce60e728d1c318818c2),(1,p 0x174c842018c6),(2,p 0x5294)] [])
theorem t10439_ok : checkTreeNode 12 85 7 [3,2,0,0,6,1,0,0,0,0,4] [] [] t10439 = true := by
  decide +kernel
def t10438 : CertTree := (.dual 9996 [(333,p 0x5d75d72ce626414834618830c2),(1000,p 0x5d755120e61e314824418820c2),(667,p 0x2a4a52)] [])
theorem t10438_ok : checkTreeNode 12 85 7 [3,2,0,6,0,1,0,0,0,0,4] [] [] t10438 = true := by
  decide +kernel
def t10437 : CertTree := (.dual 8 [(1,p 0x5d75d320e61e68a41842082102),(1,p 0x5d344f1ce61a2108)] [])
theorem t10437_ok : checkTreeNode 12 85 7 [3,2,6,0,0,1,0,0,0,0,4] [] [] t10437 = true := by
  decide +kernel
def t10436 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t10436_ok : checkTreeNode 12 85 7 [3,2,0,0,0,1,0,0,0,0,4] [6] [] t10436 = true := by
  decide +kernel
def t4243 : CertTree := (.branch false t10436 [(2,t10437),(3,t10438),(4,t10439),(6,t10440),(7,t10441),(8,t10442),(9,t10443)])
theorem t4243_ok : checkTreeNode 12 85 6 [3,2,0,0,0,1,0,0,0,0,4] [] [] t4243 = true := by
  dsimp only [t4243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10436_ok,t10437_ok,t10438_ok,t10439_ok,t10440_ok,t10441_ok,t10442_ok,t10443_ok]
  decide +kernel
def t1492 : CertTree := (.advance 0 2 t4243)
theorem t1492_ok : checkTreeNode 12 85 5 [3,2,0,0,0,1,0,0,0,0,4] [] [] t1492 = true := by
  dsimp only [t1492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4243_ok]
  decide +kernel
def t1491 : CertTree := (.dual 5 [(1,p 0x172d6a2eaa241cc3cd24418818c2),(2,p 0x5ad6)] [])
theorem t1491_ok : checkTreeNode 12 85 5 [3,2,0,0,0,1,0,0,0,4,0] [] [] t1491 = true := by
  decide +kernel
def t1490 : CertTree := (.dual 10 [(1,p 0x175cb524ba649cc3cd24418820c2),(1,p 0x175cb52499e39cc3cd24318818c2)] [])
theorem t1490_ok : checkTreeNode 12 85 5 [3,2,0,0,0,1,0,0,4,0,0] [] [] t1490 = true := by
  decide +kernel
def t1489 : CertTree := (.dual 8 [(1,p 0x175d72d282649cc44d34418820c2),(2,p 0x2e5294),(2,p 0x5ad6)] [])
theorem t1489_ok : checkTreeNode 12 85 5 [3,2,0,0,0,1,0,4,0,0,0] [] [] t1489 = true := by
  decide +kernel
def t1488 : CertTree := (.conflictDup 0 2 5 7)
theorem t1488_ok : checkTreeNode 12 85 5 [3,2,0,0,0,1,4,0,0,0,0] [] [] t1488 = true := by
  decide +kernel
def t1487 : CertTree := (.conflictDup 0 2 4 6)
theorem t1487_ok : checkTreeNode 12 85 5 [3,2,0,0,4,1,0,0,0,0,0] [] [] t1487 = true := by
  decide +kernel
def t1486 : CertTree := (.dual 10003 [(233,p 0x175d75d72ce62641483c618830c2),(465,p 0x175d75d120e61e394824418820c2),(232,p 0x175d75d120e61e314824418820c2),(465,p 0x175d755120e61e314824418820c2),(465,p 0xbaa4a52),(3954,p 0x5ad6)] [])
theorem t1486_ok : checkTreeNode 12 85 5 [3,2,0,4,0,1,0,0,0,0,0] [] [] t1486 = true := by
  decide +kernel
def t1485 : CertTree := (.dual 10000 [(81,p 0x175d75d528e62268c41842082102),(204,p 0x175d75d324e62268c41842082102),(81,p 0x175d75d324e62268a41842082102),(569,p 0x175d75d320e61e68a41842082102),(81,p 0x5d75d74c83987922106),(244,p 0x5d75533c73986922106),(1260,p 0x5d74d13c73986922106),(244,p 0x5d74c8420314a),(2439,p 0x5ad6)] [])
theorem t1485_ok : checkTreeNode 12 85 5 [3,2,4,0,0,1,0,0,0,0,0] [] [] t1485 = true := by
  decide +kernel
def t1484 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f34518828c2),(1,p 0x2ebaeba641cc3cd2c418820c2),(2,p 0x2ebaeba241cc3cd24418820c2),(3,p 0x2ebae8a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t1484_ok : checkTreeNode 12 85 5 [3,2,0,0,0,1,0,0,0,0,0] [4] [] t1484 = true := by
  decide +kernel
def t362 : CertTree := (.branch false t1484 [(2,t1485),(3,t1486),(4,t1487),(6,t1488),(7,t1489),(8,t1490),(9,t1491),(10,t1492)])
theorem t362_ok : checkTreeNode 12 85 4 [3,2,0,0,0,1,0,0,0,0,0] [] [] t362 = true := by
  dsimp only [t362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1484_ok,t1485_ok,t1486_ok,t1487_ok,t1488_ok,t1489_ok,t1490_ok,t1491_ok,t1492_ok]
  decide +kernel
end Pure12L85
