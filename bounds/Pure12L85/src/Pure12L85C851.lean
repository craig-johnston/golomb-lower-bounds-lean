import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210763 : CertTree := (.conflictDup 1 4 8 11)
theorem t210763_ok : checkTreeNode 12 85 17 [1,9,8,4,11,14,6,7,16,3,2] [] [] t210763 = true := by
  decide +kernel
def t210762 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210762_ok : checkTreeNode 12 85 17 [1,9,8,4,11,14,6,7,0,3,2] [16] [] t210762 = true := by
  decide +kernel
def t209833 : CertTree := (.branch false t210762 [(8,t210763)])
theorem t209833_ok : checkTreeNode 12 85 16 [1,9,8,4,11,14,6,7,0,3,2] [] [] t209833 = true := by
  dsimp only [t209833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210762_ok,t210763_ok]
  decide +kernel
def t206574 : CertTree := (.conflictDup 4 6 7 11)
theorem t206574_ok : checkTreeNode 12 85 15 [1,8,0,4,14,11,6,13,7,3,2] [] [] t206574 = true := by
  decide +kernel
def t206573 : CertTree := (.conflictDup 0 3 7 10)
theorem t206573_ok : checkTreeNode 12 85 15 [1,8,14,4,0,11,6,13,7,3,2] [] [] t206573 = true := by
  decide +kernel
def t206572 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206572_ok : checkTreeNode 12 85 15 [1,8,0,4,0,11,6,13,7,3,2] [14] [] t206572 = true := by
  decide +kernel
def t206571 : CertTree := (.conflictDup 4 6 8 11)
theorem t206571_ok : checkTreeNode 12 85 15 [1,9,0,4,8,11,6,7,14,3,2] [] [] t206571 = true := by
  decide +kernel
def t206570 : CertTree := (.conflictDup 0 3 5 8)
theorem t206570_ok : checkTreeNode 12 85 15 [1,9,14,4,8,11,6,7,0,3,2] [] [] t206570 = true := by
  decide +kernel
def t206569 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206569_ok : checkTreeNode 12 85 15 [1,9,0,4,8,11,6,7,0,3,2] [14] [] t206569 = true := by
  decide +kernel
def t206568 : CertTree := (.conflictDup 1 4 7 10)
theorem t206568_ok : checkTreeNode 12 85 15 [1,9,11,4,8,0,6,7,14,3,2] [] [] t206568 = true := by
  decide +kernel
def t206567 : CertTree := (.conflictDup 1 3 5 7)
theorem t206567_ok : checkTreeNode 12 85 15 [1,9,11,4,8,14,6,7,0,3,2] [] [] t206567 = true := by
  decide +kernel
def t206566 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206566_ok : checkTreeNode 12 85 15 [1,9,11,4,8,0,6,7,0,3,2] [14] [] t206566 = true := by
  decide +kernel
def t206565 : CertTree := (.conflictDup 1 3 8 10)
theorem t206565_ok : checkTreeNode 12 85 15 [1,9,8,4,11,0,6,7,14,3,2] [] [] t206565 = true := by
  decide +kernel
def t206564 : CertTree := (.advance 3 5 t209833)
theorem t206564_ok : checkTreeNode 12 85 15 [1,9,8,4,11,14,6,7,0,3,2] [] [] t206564 = true := by
  dsimp only [t206564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209833_ok]
  decide +kernel
def t206563 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206563_ok : checkTreeNode 12 85 15 [1,9,8,4,11,0,6,7,0,3,2] [14] [] t206563 = true := by
  decide +kernel
def t197291 : CertTree := (.branch false t206572 [(2,t206573),(4,t206574)])
theorem t197291_ok : checkTreeNode 12 85 14 [1,8,0,4,0,11,6,13,7,3,2] [] [] t197291 = true := by
  dsimp only [t197291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206572_ok,t206573_ok,t206574_ok]
  decide +kernel
def t197290 : CertTree := (.conflictDup 3 5 5 7)
theorem t197290_ok : checkTreeNode 12 85 14 [1,8,0,4,13,11,6,0,7,3,2] [] [] t197290 = true := by
  decide +kernel
def t197289 : CertTree := (.conflictDup 2 4 5 7)
theorem t197289_ok : checkTreeNode 12 85 14 [1,8,13,4,0,11,6,0,7,3,2] [] [] t197289 = true := by
  decide +kernel
def t197288 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t197288_ok : checkTreeNode 12 85 14 [1,8,0,4,0,11,6,0,7,3,2] [13] [] t197288 = true := by
  decide +kernel
def t197287 : CertTree := (.branch false t206569 [(2,t206570),(8,t206571)])
theorem t197287_ok : checkTreeNode 12 85 14 [1,9,0,4,8,11,6,7,0,3,2] [] [] t197287 = true := by
  dsimp only [t197287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206569_ok,t206570_ok,t206571_ok]
  decide +kernel
def t197286 : CertTree := (.branch false t206566 [(5,t206567),(8,t206568)])
theorem t197286_ok : checkTreeNode 12 85 14 [1,9,11,4,8,0,6,7,0,3,2] [] [] t197286 = true := by
  dsimp only [t197286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206566_ok,t206567_ok,t206568_ok]
  decide +kernel
def t197285 : CertTree := (.branch false t206563 [(5,t206564),(8,t206565)])
theorem t197285_ok : checkTreeNode 12 85 14 [1,9,8,4,11,0,6,7,0,3,2] [] [] t197285 = true := by
  dsimp only [t197285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206563_ok,t206564_ok,t206565_ok]
  decide +kernel
def t177492 : CertTree := (.conflictDup 0 3 8 11)
theorem t177492_ok : checkTreeNode 12 85 13 [1,9,7,4,0,0,8,6,12,3,2] [] [] t177492 = true := by
  decide +kernel
def t177491 : CertTree := (.conflictDup 1 4 5 7)
theorem t177491_ok : checkTreeNode 12 85 13 [1,9,7,4,0,12,8,6,0,3,2] [] [] t177491 = true := by
  decide +kernel
def t177490 : CertTree := (.conflictDup 1 3 3 5)
theorem t177490_ok : checkTreeNode 12 85 13 [1,9,7,4,12,0,8,6,0,3,2] [] [] t177490 = true := by
  decide +kernel
def t177489 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t177489_ok : checkTreeNode 12 85 13 [1,9,7,4,0,0,8,6,0,3,2] [12] [] t177489 = true := by
  decide +kernel
def t177488 : CertTree := (.conflictDup 3 5 8 11)
theorem t177488_ok : checkTreeNode 12 85 13 [1,7,0,4,12,10,9,6,11,3,2] [] [] t177488 = true := by
  decide +kernel
def t177487 : CertTree := (.conflictDup 2 4 8 11)
theorem t177487_ok : checkTreeNode 12 85 13 [1,7,12,4,0,10,9,6,11,3,2] [] [] t177487 = true := by
  decide +kernel
def t177486 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177486_ok : checkTreeNode 12 85 13 [1,7,0,4,0,10,9,6,11,3,2] [12] [] t177486 = true := by
  decide +kernel
def t177485 : CertTree := (.conflictDup 6 8 8 10)
theorem t177485_ok : checkTreeNode 12 85 13 [1,7,0,4,10,11,9,6,12,3,2] [] [] t177485 = true := by
  decide +kernel
def t177484 : CertTree := (.conflictDup 2 5 5 8)
theorem t177484_ok : checkTreeNode 12 85 13 [1,7,12,4,10,11,9,6,0,3,2] [] [] t177484 = true := by
  decide +kernel
def t177483 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177483_ok : checkTreeNode 12 85 13 [1,7,0,4,10,11,9,6,0,3,2] [12] [] t177483 = true := by
  decide +kernel
def t177482 : CertTree := (.conflictDup 1 3 8 11)
theorem t177482_ok : checkTreeNode 12 85 13 [1,7,10,4,0,11,9,6,12,3,2] [] [] t177482 = true := by
  decide +kernel
def t177481 : CertTree := (.conflictDup 2 5 5 8)
theorem t177481_ok : checkTreeNode 12 85 13 [1,7,10,4,12,11,9,6,0,3,2] [] [] t177481 = true := by
  decide +kernel
def t177480 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t177480_ok : checkTreeNode 12 85 13 [1,7,10,4,0,11,9,6,0,3,2] [12] [] t177480 = true := by
  decide +kernel
def t177479 : CertTree := (.conflictDup 4 6 7 11)
theorem t177479_ok : checkTreeNode 12 85 13 [1,7,0,4,12,9,11,6,10,3,2] [] [] t177479 = true := by
  decide +kernel
def t177478 : CertTree := (.conflictDup 1 3 7 10)
theorem t177478_ok : checkTreeNode 12 85 13 [1,7,12,4,0,9,11,6,10,3,2] [] [] t177478 = true := by
  decide +kernel
def t177477 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177477_ok : checkTreeNode 12 85 13 [1,7,0,4,0,9,11,6,10,3,2] [12] [] t177477 = true := by
  decide +kernel
def t177476 : CertTree := (.conflictDup 3 5 8 10)
theorem t177476_ok : checkTreeNode 12 85 13 [1,7,0,4,11,9,10,6,12,3,2] [] [] t177476 = true := by
  decide +kernel
def t177475 : CertTree := (.conflictDup 2 4 6 8)
theorem t177475_ok : checkTreeNode 12 85 13 [1,7,12,4,11,9,10,6,0,3,2] [] [] t177475 = true := by
  decide +kernel
def t177474 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177474_ok : checkTreeNode 12 85 13 [1,7,0,4,11,9,10,6,0,3,2] [12] [] t177474 = true := by
  decide +kernel
def t177473 : CertTree := (.conflictDup 6 8 8 11)
theorem t177473_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,11,6,12,3,2] [] [] t177473 = true := by
  decide +kernel
def t177472 : CertTree := (.conflictDup 2 5 5 8)
theorem t177472_ok : checkTreeNode 12 85 13 [1,7,12,4,10,9,11,6,0,3,2] [] [] t177472 = true := by
  decide +kernel
def t177471 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177471_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,11,6,0,3,2] [12] [] t177471 = true := by
  decide +kernel
def t177470 : CertTree := (.conflictDup 1 3 8 11)
theorem t177470_ok : checkTreeNode 12 85 13 [1,7,10,4,11,9,0,6,12,3,2] [] [] t177470 = true := by
  decide +kernel
def t177469 : CertTree := (.conflictDup 0 3 6 8)
theorem t177469_ok : checkTreeNode 12 85 13 [1,7,10,4,11,9,12,6,0,3,2] [] [] t177469 = true := by
  decide +kernel
def t177468 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177468_ok : checkTreeNode 12 85 13 [1,7,10,4,11,9,0,6,0,3,2] [12] [] t177468 = true := by
  decide +kernel
def t177467 : CertTree := (.conflictDup 5 7 7 10)
theorem t177467_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,10,6,12,3,2] [] [] t177467 = true := by
  decide +kernel
def t177466 : CertTree := (.conflictDup 2 4 6 8)
theorem t177466_ok : checkTreeNode 12 85 13 [1,7,12,4,9,11,10,6,0,3,2] [] [] t177466 = true := by
  decide +kernel
def t177465 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177465_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,10,6,0,3,2] [12] [] t177465 = true := by
  decide +kernel
def t177464 : CertTree := (.conflictDup 2 4 8 10)
theorem t177464_ok : checkTreeNode 12 85 13 [1,7,11,4,9,0,10,6,12,3,2] [] [] t177464 = true := by
  decide +kernel
def t177463 : CertTree := (.conflictDup 1 4 5 7)
theorem t177463_ok : checkTreeNode 12 85 13 [1,7,11,4,9,12,10,6,0,3,2] [] [] t177463 = true := by
  decide +kernel
def t177462 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177462_ok : checkTreeNode 12 85 13 [1,7,11,4,9,0,10,6,0,3,2] [12] [] t177462 = true := by
  decide +kernel
def t177461 : CertTree := (.conflictDup 5 7 7 11)
theorem t177461_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,12,6,11,3,2] [] [] t177461 = true := by
  decide +kernel
def t177460 : CertTree := (.conflictDup 2 4 8 11)
theorem t177460_ok : checkTreeNode 12 85 13 [1,7,12,4,9,10,0,6,11,3,2] [] [] t177460 = true := by
  decide +kernel
def t177459 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177459_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,0,6,11,3,2] [12] [] t177459 = true := by
  decide +kernel
def t177458 : CertTree := (.conflictDup 6 8 8 11)
theorem t177458_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,11,6,12,3,2] [] [] t177458 = true := by
  decide +kernel
def t177457 : CertTree := (.conflictDup 1 3 4 6)
theorem t177457_ok : checkTreeNode 12 85 13 [1,7,12,4,9,10,11,6,0,3,2] [] [] t177457 = true := by
  decide +kernel
def t177456 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177456_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,11,6,0,3,2] [12] [] t177456 = true := by
  decide +kernel
def t177455 : CertTree := (.conflictDup 1 3 8 11)
theorem t177455_ok : checkTreeNode 12 85 13 [1,7,10,4,9,11,0,6,12,3,2] [] [] t177455 = true := by
  decide +kernel
def t177454 : CertTree := (.conflictDup 0 3 6 8)
theorem t177454_ok : checkTreeNode 12 85 13 [1,7,10,4,9,11,12,6,0,3,2] [] [] t177454 = true := by
  decide +kernel
def t177453 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177453_ok : checkTreeNode 12 85 13 [1,7,10,4,9,11,0,6,0,3,2] [12] [] t177453 = true := by
  decide +kernel
def t177452 : CertTree := (.branch false t197288 [(2,t197289),(4,t197290),(7,t197291)])
theorem t177452_ok : checkTreeNode 12 85 13 [1,8,0,4,0,11,6,0,7,3,2] [] [] t177452 = true := by
  dsimp only [t177452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197288_ok,t197289_ok,t197290_ok,t197291_ok]
  decide +kernel
def t177451 : CertTree := (.conflictDup 3 5 8 10)
theorem t177451_ok : checkTreeNode 12 85 13 [1,9,0,4,11,8,6,7,12,3,2] [] [] t177451 = true := by
  decide +kernel
def t177450 : CertTree := (.conflictDup 1 3 5 8)
theorem t177450_ok : checkTreeNode 12 85 13 [1,9,12,4,11,8,6,7,0,3,2] [] [] t177450 = true := by
  decide +kernel
def t177449 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177449_ok : checkTreeNode 12 85 13 [1,9,0,4,11,8,6,7,0,3,2] [12] [] t177449 = true := by
  decide +kernel
def t177448 : CertTree := (.advance 6 8 t197287)
theorem t177448_ok : checkTreeNode 12 85 13 [1,9,0,4,8,11,6,7,0,3,2] [] [] t177448 = true := by
  dsimp only [t177448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197287_ok]
  decide +kernel
def t177447 : CertTree := (.advance 6 8 t197286)
theorem t177447_ok : checkTreeNode 12 85 13 [1,9,11,4,8,0,6,7,0,3,2] [] [] t177447 = true := by
  dsimp only [t177447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197286_ok]
  decide +kernel
def t177446 : CertTree := (.advance 6 8 t197285)
theorem t177446_ok : checkTreeNode 12 85 13 [1,9,8,4,11,0,6,7,0,3,2] [] [] t177446 = true := by
  dsimp only [t177446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197285_ok]
  decide +kernel
def t177445 : CertTree := (.conflictDup 3 5 8 10)
theorem t177445_ok : checkTreeNode 12 85 13 [1,8,0,4,11,10,6,7,12,3,2] [] [] t177445 = true := by
  decide +kernel
def t177444 : CertTree := (.conflictDup 2 4 5 7)
theorem t177444_ok : checkTreeNode 12 85 13 [1,8,12,4,11,10,6,7,0,3,2] [] [] t177444 = true := by
  decide +kernel
def t177443 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177443_ok : checkTreeNode 12 85 13 [1,8,0,4,11,10,6,7,0,3,2] [12] [] t177443 = true := by
  decide +kernel
def t177442 : CertTree := (.conflictDup 5 7 8 11)
theorem t177442_ok : checkTreeNode 12 85 13 [1,8,0,4,10,11,6,7,12,3,2] [] [] t177442 = true := by
  decide +kernel
def t177441 : CertTree := (.conflictDup 1 4 5 8)
theorem t177441_ok : checkTreeNode 12 85 13 [1,8,12,4,10,11,6,7,0,3,2] [] [] t177441 = true := by
  decide +kernel
def t177440 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177440_ok : checkTreeNode 12 85 13 [1,8,0,4,10,11,6,7,0,3,2] [12] [] t177440 = true := by
  decide +kernel
def t177439 : CertTree := (.conflictDup 2 4 8 10)
theorem t177439_ok : checkTreeNode 12 85 13 [1,8,11,4,10,0,6,7,12,3,2] [] [] t177439 = true := by
  decide +kernel
def t177438 : CertTree := (.conflictDup 2 5 5 8)
theorem t177438_ok : checkTreeNode 12 85 13 [1,8,11,4,10,12,6,7,0,3,2] [] [] t177438 = true := by
  decide +kernel
def t177437 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177437_ok : checkTreeNode 12 85 13 [1,8,11,4,10,0,6,7,0,3,2] [12] [] t177437 = true := by
  decide +kernel
def t177436 : CertTree := (.conflictDup 5 7 8 11)
theorem t177436_ok : checkTreeNode 12 85 13 [1,8,10,4,0,11,6,7,12,3,2] [] [] t177436 = true := by
  decide +kernel
def t177435 : CertTree := (.conflictDup 0 4 4 6)
theorem t177435_ok : checkTreeNode 12 85 13 [1,8,10,4,12,11,6,7,0,3,2] [] [] t177435 = true := by
  decide +kernel
def t177434 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t177434_ok : checkTreeNode 12 85 13 [1,8,10,4,0,11,6,7,0,3,2] [12] [] t177434 = true := by
  decide +kernel
def t177433 : CertTree := (.conflictDup 3 5 8 10)
theorem t177433_ok : checkTreeNode 12 85 13 [1,8,10,4,11,0,6,7,12,3,2] [] [] t177433 = true := by
  decide +kernel
def t177432 : CertTree := (.conflictDup 2 5 5 8)
theorem t177432_ok : checkTreeNode 12 85 13 [1,8,10,4,11,12,6,7,0,3,2] [] [] t177432 = true := by
  decide +kernel
def t177431 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177431_ok : checkTreeNode 12 85 13 [1,8,10,4,11,0,6,7,0,3,2] [12] [] t177431 = true := by
  decide +kernel
def t144559 : CertTree := (.branch false t177489 [(4,t177490),(5,t177491),(8,t177492)])
theorem t144559_ok : checkTreeNode 12 85 12 [1,9,7,4,0,0,8,6,0,3,2] [] [] t144559 = true := by
  dsimp only [t144559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177489_ok,t177490_ok,t177491_ok,t177492_ok]
  decide +kernel
def t144558 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t144558_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,11,6,9,3,2] [] [] t144558 = true := by
  decide +kernel
def t144557 : CertTree := (.conflictDup 3 5 7 9)
theorem t144557_ok : checkTreeNode 12 85 12 [1,7,0,4,11,10,0,6,9,3,2] [] [] t144557 = true := by
  decide +kernel
def t144556 : CertTree := (.conflictDup 1 3 7 10)
theorem t144556_ok : checkTreeNode 12 85 12 [1,7,11,4,0,10,0,6,9,3,2] [] [] t144556 = true := by
  decide +kernel
def t144555 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144555_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,0,6,9,3,2] [11] [] t144555 = true := by
  decide +kernel
def t144554 : CertTree := (.branch false t177486 [(2,t177487),(4,t177488)])
theorem t144554_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,9,6,11,3,2] [] [] t144554 = true := by
  dsimp only [t144554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177486_ok,t177487_ok,t177488_ok]
  decide +kernel
def t144553 : CertTree := (.conflictDup 3 5 6 8)
theorem t144553_ok : checkTreeNode 12 85 12 [1,7,0,4,11,10,9,6,0,3,2] [] [] t144553 = true := by
  decide +kernel
def t144552 : CertTree := (.conflictDup 2 4 6 8)
theorem t144552_ok : checkTreeNode 12 85 12 [1,7,11,4,0,10,9,6,0,3,2] [] [] t144552 = true := by
  decide +kernel
def t144551 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144551_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,9,6,0,3,2] [11] [] t144551 = true := by
  decide +kernel
def t144550 : CertTree := (.conflictDup 3 5 8 10)
theorem t144550_ok : checkTreeNode 12 85 12 [1,7,0,4,10,0,9,6,11,3,2] [] [] t144550 = true := by
  decide +kernel
def t144549 : CertTree := (.branch false t177483 [(2,t177484),(8,t177485)])
theorem t144549_ok : checkTreeNode 12 85 12 [1,7,0,4,10,11,9,6,0,3,2] [] [] t144549 = true := by
  dsimp only [t144549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177483_ok,t177484_ok,t177485_ok]
  decide +kernel
def t144548 : CertTree := (.conflictDup 2 4 6 8)
theorem t144548_ok : checkTreeNode 12 85 12 [1,7,11,4,10,0,9,6,0,3,2] [] [] t144548 = true := by
  decide +kernel
def t144547 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144547_ok : checkTreeNode 12 85 12 [1,7,0,4,10,0,9,6,0,3,2] [11] [] t144547 = true := by
  decide +kernel
def t144546 : CertTree := (.conflictDup 2 4 8 10)
theorem t144546_ok : checkTreeNode 12 85 12 [1,7,10,4,0,0,9,6,11,3,2] [] [] t144546 = true := by
  decide +kernel
def t144545 : CertTree := (.branch false t177480 [(4,t177481),(8,t177482)])
theorem t144545_ok : checkTreeNode 12 85 12 [1,7,10,4,0,11,9,6,0,3,2] [] [] t144545 = true := by
  dsimp only [t144545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177480_ok,t177481_ok,t177482_ok]
  decide +kernel
def t144544 : CertTree := (.conflictDup 3 5 6 8)
theorem t144544_ok : checkTreeNode 12 85 12 [1,7,10,4,11,0,9,6,0,3,2] [] [] t144544 = true := by
  decide +kernel
def t144543 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t144543_ok : checkTreeNode 12 85 12 [1,7,10,4,0,0,9,6,0,3,2] [11] [] t144543 = true := by
  decide +kernel
def t144542 : CertTree := (.branch false t177477 [(2,t177478),(4,t177479)])
theorem t144542_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,11,6,10,3,2] [] [] t144542 = true := by
  dsimp only [t144542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177477_ok,t177478_ok,t177479_ok]
  decide +kernel
def t144541 : CertTree := (.conflictDup 3 5 8 11)
theorem t144541_ok : checkTreeNode 12 85 12 [1,7,0,4,11,9,0,6,10,3,2] [] [] t144541 = true := by
  decide +kernel
def t144540 : CertTree := (.conflictDup 2 4 8 11)
theorem t144540_ok : checkTreeNode 12 85 12 [1,7,11,4,0,9,0,6,10,3,2] [] [] t144540 = true := by
  decide +kernel
def t144539 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144539_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,0,6,10,3,2] [11] [] t144539 = true := by
  decide +kernel
def t144538 : CertTree := (.conflictDup 6 8 8 11)
theorem t144538_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,10,6,11,3,2] [] [] t144538 = true := by
  decide +kernel
def t144537 : CertTree := (.branch false t177474 [(2,t177475),(8,t177476)])
theorem t144537_ok : checkTreeNode 12 85 12 [1,7,0,4,11,9,10,6,0,3,2] [] [] t144537 = true := by
  dsimp only [t144537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177474_ok,t177475_ok,t177476_ok]
  decide +kernel
def t144536 : CertTree := (.conflictDup 0 3 5 7)
theorem t144536_ok : checkTreeNode 12 85 12 [1,7,11,4,0,9,10,6,0,3,2] [] [] t144536 = true := by
  decide +kernel
def t144535 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144535_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,10,6,0,3,2] [11] [] t144535 = true := by
  decide +kernel
def t144534 : CertTree := (.conflictDup 3 5 8 10)
theorem t144534_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,0,6,11,3,2] [] [] t144534 = true := by
  decide +kernel
def t144533 : CertTree := (.branch false t177471 [(2,t177472),(8,t177473)])
theorem t144533_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,11,6,0,3,2] [] [] t144533 = true := by
  dsimp only [t144533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177471_ok,t177472_ok,t177473_ok]
  decide +kernel
def t144532 : CertTree := (.conflictDup 0 3 4 6)
theorem t144532_ok : checkTreeNode 12 85 12 [1,7,11,4,10,9,0,6,0,3,2] [] [] t144532 = true := by
  decide +kernel
def t144531 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144531_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,0,6,0,3,2] [11] [] t144531 = true := by
  decide +kernel
def t144530 : CertTree := (.conflictDup 2 4 8 10)
theorem t144530_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,0,6,11,3,2] [] [] t144530 = true := by
  decide +kernel
def t144529 : CertTree := (.conflictDup 1 3 6 8)
theorem t144529_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,11,6,0,3,2] [] [] t144529 = true := by
  decide +kernel
def t144528 : CertTree := (.branch false t177468 [(6,t177469),(8,t177470)])
theorem t144528_ok : checkTreeNode 12 85 12 [1,7,10,4,11,9,0,6,0,3,2] [] [] t144528 = true := by
  dsimp only [t144528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177468_ok,t177469_ok,t177470_ok]
  decide +kernel
def t144527 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144527_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,0,6,0,3,2] [11] [] t144527 = true := by
  decide +kernel
def t144526 : CertTree := (.conflictDup 6 8 8 11)
theorem t144526_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,10,6,11,3,2] [] [] t144526 = true := by
  decide +kernel
def t144525 : CertTree := (.branch false t177465 [(2,t177466),(8,t177467)])
theorem t144525_ok : checkTreeNode 12 85 12 [1,7,0,4,9,11,10,6,0,3,2] [] [] t144525 = true := by
  dsimp only [t144525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177465_ok,t177466_ok,t177467_ok]
  decide +kernel
def t144524 : CertTree := (.branch false t177462 [(5,t177463),(8,t177464)])
theorem t144524_ok : checkTreeNode 12 85 12 [1,7,11,4,9,0,10,6,0,3,2] [] [] t144524 = true := by
  dsimp only [t144524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177462_ok,t177463_ok,t177464_ok]
  decide +kernel
def t144523 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144523_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,10,6,0,3,2] [11] [] t144523 = true := by
  decide +kernel
def t144522 : CertTree := (.branch false t177459 [(2,t177460),(6,t177461)])
theorem t144522_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,0,6,11,3,2] [] [] t144522 = true := by
  dsimp only [t144522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177459_ok,t177460_ok,t177461_ok]
  decide +kernel
def t144521 : CertTree := (.branch false t177456 [(2,t177457),(8,t177458)])
theorem t144521_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,11,6,0,3,2] [] [] t144521 = true := by
  dsimp only [t144521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177456_ok,t177457_ok,t177458_ok]
  decide +kernel
def t144520 : CertTree := (.conflictDup 0 3 4 6)
theorem t144520_ok : checkTreeNode 12 85 12 [1,7,11,4,9,10,0,6,0,3,2] [] [] t144520 = true := by
  decide +kernel
def t144519 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144519_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,0,6,0,3,2] [11] [] t144519 = true := by
  decide +kernel
def t144518 : CertTree := (.conflictDup 2 4 8 10)
theorem t144518_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,0,6,11,3,2] [] [] t144518 = true := by
  decide +kernel
def t144517 : CertTree := (.conflictDup 1 3 6 8)
theorem t144517_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,11,6,0,3,2] [] [] t144517 = true := by
  decide +kernel
def t144516 : CertTree := (.branch false t177453 [(6,t177454),(8,t177455)])
theorem t144516_ok : checkTreeNode 12 85 12 [1,7,10,4,9,11,0,6,0,3,2] [] [] t144516 = true := by
  dsimp only [t144516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177453_ok,t177454_ok,t177455_ok]
  decide +kernel
def t144515 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t144515_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,0,6,0,3,2] [11] [] t144515 = true := by
  decide +kernel
def t144514 : CertTree := (.conflictDup 1 3 8 11)
theorem t144514_ok : checkTreeNode 12 85 12 [1,7,9,4,0,10,0,6,11,3,2] [] [] t144514 = true := by
  decide +kernel
def t144513 : CertTree := (.conflictDup 0 3 6 8)
theorem t144513_ok : checkTreeNode 12 85 12 [1,7,9,4,0,10,11,6,0,3,2] [] [] t144513 = true := by
  decide +kernel
def t144512 : CertTree := (.conflictDup 0 4 4 6)
theorem t144512_ok : checkTreeNode 12 85 12 [1,7,9,4,11,10,0,6,0,3,2] [] [] t144512 = true := by
  decide +kernel
def t144511 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144511_ok : checkTreeNode 12 85 12 [1,7,9,4,0,10,0,6,0,3,2] [11] [] t144511 = true := by
  decide +kernel
def t144510 : CertTree := (.conflictDup 1 3 8 11)
theorem t144510_ok : checkTreeNode 12 85 12 [1,7,9,4,10,0,0,6,11,3,2] [] [] t144510 = true := by
  decide +kernel
def t144509 : CertTree := (.conflictDup 0 3 6 8)
theorem t144509_ok : checkTreeNode 12 85 12 [1,7,9,4,10,0,11,6,0,3,2] [] [] t144509 = true := by
  decide +kernel
def t144508 : CertTree := (.conflictDup 0 4 4 6)
theorem t144508_ok : checkTreeNode 12 85 12 [1,7,9,4,10,11,0,6,0,3,2] [] [] t144508 = true := by
  decide +kernel
def t144507 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t144507_ok : checkTreeNode 12 85 12 [1,7,9,4,10,0,0,6,0,3,2] [11] [] t144507 = true := by
  decide +kernel
def t144506 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144506_ok : checkTreeNode 12 85 12 [1,0,9,4,0,8,6,11,7,3,2] [] [] t144506 = true := by
  decide +kernel
def t144505 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2105122082),(7,p 0x21080a1082)] [])
theorem t144505_ok : checkTreeNode 12 85 12 [1,0,9,4,11,8,6,0,7,3,2] [] [] t144505 = true := by
  decide +kernel
def t144504 : CertTree := (.conflictDup 0 2 8 11)
theorem t144504_ok : checkTreeNode 12 85 12 [1,11,9,4,0,8,6,0,7,3,2] [] [] t144504 = true := by
  decide +kernel
def t144503 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t144503_ok : checkTreeNode 12 85 12 [1,0,9,4,0,8,6,0,7,3,2] [11] [] t144503 = true := by
  decide +kernel
def t144502 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t144502_ok : checkTreeNode 12 85 12 [1,8,0,4,0,0,6,11,7,3,2] [] [] t144502 = true := by
  decide +kernel
def t144501 : CertTree := (.advance 8 11 t177452)
theorem t144501_ok : checkTreeNode 12 85 12 [1,8,0,4,0,11,6,0,7,3,2] [] [] t144501 = true := by
  dsimp only [t144501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177452_ok]
  decide +kernel
def t144500 : CertTree := (.dual 1 [(1,p 0x10840631818c6)] [])
theorem t144500_ok : checkTreeNode 12 85 12 [1,8,0,4,11,0,6,0,7,3,2] [] [] t144500 = true := by
  decide +kernel
def t144499 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t144499_ok : checkTreeNode 12 85 12 [1,8,11,4,0,0,6,0,7,3,2] [] [] t144499 = true := by
  decide +kernel
def t144498 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t144498_ok : checkTreeNode 12 85 12 [1,8,0,4,0,0,6,0,7,3,2] [11] [] t144498 = true := by
  decide +kernel
def t144497 : CertTree := (.conflictDup 5 7 8 10)
theorem t144497_ok : checkTreeNode 12 85 12 [1,9,0,4,0,8,6,7,11,3,2] [] [] t144497 = true := by
  decide +kernel
def t144496 : CertTree := (.branch false t177449 [(2,t177450),(8,t177451)])
theorem t144496_ok : checkTreeNode 12 85 12 [1,9,0,4,11,8,6,7,0,3,2] [] [] t144496 = true := by
  dsimp only [t144496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177449_ok,t177450_ok,t177451_ok]
  decide +kernel
def t144495 : CertTree := (.conflictDup 0 3 5 8)
theorem t144495_ok : checkTreeNode 12 85 12 [1,9,11,4,0,8,6,7,0,3,2] [] [] t144495 = true := by
  decide +kernel
def t144494 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144494_ok : checkTreeNode 12 85 12 [1,9,0,4,0,8,6,7,0,3,2] [11] [] t144494 = true := by
  decide +kernel
def t144493 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t144493_ok : checkTreeNode 12 85 12 [1,9,0,4,8,0,6,7,11,3,2] [] [] t144493 = true := by
  decide +kernel
def t144492 : CertTree := (.advance 3 5 t177448)
theorem t144492_ok : checkTreeNode 12 85 12 [1,9,0,4,8,11,6,7,0,3,2] [] [] t144492 = true := by
  dsimp only [t144492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177448_ok]
  decide +kernel
def t144491 : CertTree := (.advance 3 5 t177447)
theorem t144491_ok : checkTreeNode 12 85 12 [1,9,11,4,8,0,6,7,0,3,2] [] [] t144491 = true := by
  dsimp only [t144491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177447_ok]
  decide +kernel
def t144490 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144490_ok : checkTreeNode 12 85 12 [1,9,0,4,8,0,6,7,0,3,2] [11] [] t144490 = true := by
  decide +kernel
def t144489 : CertTree := (.conflictDup 1 4 7 10)
theorem t144489_ok : checkTreeNode 12 85 12 [1,9,8,4,0,0,6,7,11,3,2] [] [] t144489 = true := by
  decide +kernel
def t144488 : CertTree := (.conflictDup 1 3 5 7)
theorem t144488_ok : checkTreeNode 12 85 12 [1,9,8,4,0,11,6,7,0,3,2] [] [] t144488 = true := by
  decide +kernel
def t144487 : CertTree := (.advance 2 4 t177446)
theorem t144487_ok : checkTreeNode 12 85 12 [1,9,8,4,11,0,6,7,0,3,2] [] [] t144487 = true := by
  dsimp only [t144487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177446_ok]
  decide +kernel
def t144486 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t144486_ok : checkTreeNode 12 85 12 [1,9,8,4,0,0,6,7,0,3,2] [11] [] t144486 = true := by
  decide +kernel
def t144485 : CertTree := (.conflictDup 5 7 8 11)
theorem t144485_ok : checkTreeNode 12 85 12 [1,8,0,4,0,10,6,7,11,3,2] [] [] t144485 = true := by
  decide +kernel
def t144484 : CertTree := (.branch false t177443 [(2,t177444),(8,t177445)])
theorem t144484_ok : checkTreeNode 12 85 12 [1,8,0,4,11,10,6,7,0,3,2] [] [] t144484 = true := by
  dsimp only [t144484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177443_ok,t177444_ok,t177445_ok]
  decide +kernel
def t144483 : CertTree := (.conflictDup 1 4 5 8)
theorem t144483_ok : checkTreeNode 12 85 12 [1,8,11,4,0,10,6,7,0,3,2] [] [] t144483 = true := by
  decide +kernel
def t144482 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144482_ok : checkTreeNode 12 85 12 [1,8,0,4,0,10,6,7,0,3,2] [11] [] t144482 = true := by
  decide +kernel
def t144481 : CertTree := (.conflictDup 3 5 8 10)
theorem t144481_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,6,7,11,3,2] [] [] t144481 = true := by
  decide +kernel
def t144480 : CertTree := (.branch false t177440 [(2,t177441),(8,t177442)])
theorem t144480_ok : checkTreeNode 12 85 12 [1,8,0,4,10,11,6,7,0,3,2] [] [] t144480 = true := by
  dsimp only [t144480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177440_ok,t177441_ok,t177442_ok]
  decide +kernel
def t144479 : CertTree := (.branch false t177437 [(5,t177438),(8,t177439)])
theorem t144479_ok : checkTreeNode 12 85 12 [1,8,11,4,10,0,6,7,0,3,2] [] [] t144479 = true := by
  dsimp only [t144479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177437_ok,t177438_ok,t177439_ok]
  decide +kernel
def t144478 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144478_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,6,7,0,3,2] [11] [] t144478 = true := by
  decide +kernel
def t144477 : CertTree := (.conflictDup 2 4 8 10)
theorem t144477_ok : checkTreeNode 12 85 12 [1,8,10,4,0,0,6,7,11,3,2] [] [] t144477 = true := by
  decide +kernel
def t144476 : CertTree := (.branch false t177434 [(4,t177435),(8,t177436)])
theorem t144476_ok : checkTreeNode 12 85 12 [1,8,10,4,0,11,6,7,0,3,2] [] [] t144476 = true := by
  dsimp only [t144476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177434_ok,t177435_ok,t177436_ok]
  decide +kernel
def t144475 : CertTree := (.branch false t177431 [(5,t177432),(8,t177433)])
theorem t144475_ok : checkTreeNode 12 85 12 [1,8,10,4,11,0,6,7,0,3,2] [] [] t144475 = true := by
  dsimp only [t144475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177431_ok,t177432_ok,t177433_ok]
  decide +kernel
def t144474 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t144474_ok : checkTreeNode 12 85 12 [1,8,10,4,0,0,6,7,0,3,2] [11] [] t144474 = true := by
  decide +kernel
def t105426 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105426_ok : checkTreeNode 12 85 11 [1,0,7,4,0,9,8,6,10,3,2] [] [] t105426 = true := by
  decide +kernel
def t105425 : CertTree := (.conflictDup 3 5 6 8)
theorem t105425_ok : checkTreeNode 12 85 11 [1,0,7,4,10,9,8,6,0,3,2] [] [] t105425 = true := by
  decide +kernel
def t105424 : CertTree := (.conflictDup 1 3 5 7)
theorem t105424_ok : checkTreeNode 12 85 11 [1,10,7,4,0,9,8,6,0,3,2] [] [] t105424 = true := by
  decide +kernel
def t105423 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105423_ok : checkTreeNode 12 85 11 [1,0,7,4,0,9,8,6,0,3,2] [10] [] t105423 = true := by
  decide +kernel
def t105422 : CertTree := (.advance 2 4 t144559)
theorem t105422_ok : checkTreeNode 12 85 11 [1,9,7,4,0,0,8,6,0,3,2] [] [] t105422 = true := by
  dsimp only [t105422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144559_ok]
  decide +kernel
def t105421 : CertTree := (.conflictDup 6 8 8 11)
theorem t105421_ok : checkTreeNode 12 85 11 [1,0,7,4,0,8,9,6,10,3,2] [] [] t105421 = true := by
  decide +kernel
def t105420 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t105420_ok : checkTreeNode 12 85 11 [1,0,7,4,10,8,9,6,0,3,2] [] [] t105420 = true := by
  decide +kernel
def t105419 : CertTree := (.conflictDup 1 3 5 7)
theorem t105419_ok : checkTreeNode 12 85 11 [1,10,7,4,0,8,9,6,0,3,2] [] [] t105419 = true := by
  decide +kernel
def t105418 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105418_ok : checkTreeNode 12 85 11 [1,0,7,4,0,8,9,6,0,3,2] [10] [] t105418 = true := by
  decide +kernel
def t105417 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t105417_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,10,6,9,3,2] [] [] t105417 = true := by
  decide +kernel
def t105416 : CertTree := (.branch false t144555 [(2,t144556),(4,t144557),(6,t144558)])
theorem t105416_ok : checkTreeNode 12 85 11 [1,7,0,4,0,10,0,6,9,3,2] [] [] t105416 = true := by
  dsimp only [t105416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144555_ok,t144556_ok,t144557_ok,t144558_ok]
  decide +kernel
def t105415 : CertTree := (.conflictDup 3 5 8 11)
theorem t105415_ok : checkTreeNode 12 85 11 [1,7,0,4,10,0,0,6,9,3,2] [] [] t105415 = true := by
  decide +kernel
def t105414 : CertTree := (.conflictDup 2 4 8 11)
theorem t105414_ok : checkTreeNode 12 85 11 [1,7,10,4,0,0,0,6,9,3,2] [] [] t105414 = true := by
  decide +kernel
def t105413 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t105413_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,0,6,9,3,2] [10] [] t105413 = true := by
  decide +kernel
def t105412 : CertTree := (.conflictDup 6 8 8 11)
theorem t105412_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,9,6,10,3,2] [] [] t105412 = true := by
  decide +kernel
def t105411 : CertTree := (.branch false t144551 [(2,t144552),(4,t144553),(8,t144554)])
theorem t105411_ok : checkTreeNode 12 85 11 [1,7,0,4,0,10,9,6,0,3,2] [] [] t105411 = true := by
  dsimp only [t105411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144551_ok,t144552_ok,t144553_ok,t144554_ok]
  decide +kernel
def t105410 : CertTree := (.branch false t144547 [(2,t144548),(5,t144549),(8,t144550)])
theorem t105410_ok : checkTreeNode 12 85 11 [1,7,0,4,10,0,9,6,0,3,2] [] [] t105410 = true := by
  dsimp only [t105410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144547_ok,t144548_ok,t144549_ok,t144550_ok]
  decide +kernel
def t105409 : CertTree := (.branch false t144543 [(4,t144544),(5,t144545),(8,t144546)])
theorem t105409_ok : checkTreeNode 12 85 11 [1,7,10,4,0,0,9,6,0,3,2] [] [] t105409 = true := by
  dsimp only [t105409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144543_ok,t144544_ok,t144545_ok,t144546_ok]
  decide +kernel
def t105408 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105408_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,9,6,0,3,2] [10] [] t105408 = true := by
  decide +kernel
def t105407 : CertTree := (.branch false t144539 [(2,t144540),(4,t144541),(6,t144542)])
theorem t105407_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,0,6,10,3,2] [] [] t105407 = true := by
  dsimp only [t105407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144539_ok,t144540_ok,t144541_ok,t144542_ok]
  decide +kernel
def t105406 : CertTree := (.branch false t144535 [(2,t144536),(4,t144537),(8,t144538)])
theorem t105406_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,10,6,0,3,2] [] [] t105406 = true := by
  dsimp only [t105406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144535_ok,t144536_ok,t144537_ok,t144538_ok]
  decide +kernel
def t105405 : CertTree := (.branch false t144531 [(2,t144532),(6,t144533),(8,t144534)])
theorem t105405_ok : checkTreeNode 12 85 11 [1,7,0,4,10,9,0,6,0,3,2] [] [] t105405 = true := by
  dsimp only [t105405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144531_ok,t144532_ok,t144533_ok,t144534_ok]
  decide +kernel
def t105404 : CertTree := (.branch false t144527 [(4,t144528),(6,t144529),(8,t144530)])
theorem t105404_ok : checkTreeNode 12 85 11 [1,7,10,4,0,9,0,6,0,3,2] [] [] t105404 = true := by
  dsimp only [t105404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144527_ok,t144528_ok,t144529_ok,t144530_ok]
  decide +kernel
def t105403 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105403_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,0,6,0,3,2] [10] [] t105403 = true := by
  decide +kernel
def t105402 : CertTree := (.conflictDup 3 5 8 10)
theorem t105402_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,0,6,10,3,2] [] [] t105402 = true := by
  decide +kernel
def t105401 : CertTree := (.branch false t144523 [(2,t144524),(5,t144525),(8,t144526)])
theorem t105401_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,10,6,0,3,2] [] [] t105401 = true := by
  dsimp only [t105401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144523_ok,t144524_ok,t144525_ok,t144526_ok]
  decide +kernel
def t105400 : CertTree := (.branch false t144519 [(2,t144520),(6,t144521),(8,t144522)])
theorem t105400_ok : checkTreeNode 12 85 11 [1,7,0,4,9,10,0,6,0,3,2] [] [] t105400 = true := by
  dsimp only [t105400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144519_ok,t144520_ok,t144521_ok,t144522_ok]
  decide +kernel
def t105399 : CertTree := (.branch false t144515 [(5,t144516),(6,t144517),(8,t144518)])
theorem t105399_ok : checkTreeNode 12 85 11 [1,7,10,4,9,0,0,6,0,3,2] [] [] t105399 = true := by
  dsimp only [t105399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144515_ok,t144516_ok,t144517_ok,t144518_ok]
  decide +kernel
def t105398 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105398_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,0,6,0,3,2] [10] [] t105398 = true := by
  decide +kernel
def t105397 : CertTree := (.conflictDup 2 4 8 10)
theorem t105397_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,0,6,10,3,2] [] [] t105397 = true := by
  decide +kernel
def t105396 : CertTree := (.conflictDup 1 3 6 8)
theorem t105396_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,10,6,0,3,2] [] [] t105396 = true := by
  decide +kernel
def t105395 : CertTree := (.branch false t144511 [(4,t144512),(6,t144513),(8,t144514)])
theorem t105395_ok : checkTreeNode 12 85 11 [1,7,9,4,0,10,0,6,0,3,2] [] [] t105395 = true := by
  dsimp only [t105395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144511_ok,t144512_ok,t144513_ok,t144514_ok]
  decide +kernel
def t105394 : CertTree := (.branch false t144507 [(5,t144508),(6,t144509),(8,t144510)])
theorem t105394_ok : checkTreeNode 12 85 11 [1,7,9,4,10,0,0,6,0,3,2] [] [] t105394 = true := by
  dsimp only [t105394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144507_ok,t144508_ok,t144509_ok,t144510_ok]
  decide +kernel
def t105393 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t105393_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,0,6,0,3,2] [10] [] t105393 = true := by
  decide +kernel
def t105392 : CertTree := (.branch false t144503 [(1,t144504),(4,t144505),(7,t144506)])
theorem t105392_ok : checkTreeNode 12 85 11 [1,0,9,4,0,8,6,0,7,3,2] [] [] t105392 = true := by
  dsimp only [t105392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144503_ok,t144504_ok,t144505_ok,t144506_ok]
  decide +kernel
def t105391 : CertTree := (.branch false t144498 [(2,t144499),(4,t144500),(5,t144501),(7,t144502)])
theorem t105391_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,6,0,7,3,2] [] [] t105391 = true := by
  dsimp only [t105391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144498_ok,t144499_ok,t144500_ok,t144501_ok,t144502_ok]
  decide +kernel
def t105390 : CertTree := (.branch false t144494 [(2,t144495),(4,t144496),(8,t144497)])
theorem t105390_ok : checkTreeNode 12 85 11 [1,9,0,4,0,8,6,7,0,3,2] [] [] t105390 = true := by
  dsimp only [t105390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144494_ok,t144495_ok,t144496_ok,t144497_ok]
  decide +kernel
def t105389 : CertTree := (.branch false t144490 [(2,t144491),(5,t144492),(8,t144493)])
theorem t105389_ok : checkTreeNode 12 85 11 [1,9,0,4,8,0,6,7,0,3,2] [] [] t105389 = true := by
  dsimp only [t105389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144490_ok,t144491_ok,t144492_ok,t144493_ok]
  decide +kernel
def t105388 : CertTree := (.conflictDup 5 7 8 11)
theorem t105388_ok : checkTreeNode 12 85 11 [1,0,8,4,0,9,6,7,10,3,2] [] [] t105388 = true := by
  decide +kernel
def t105387 : CertTree := (.conflictDup 2 5 5 8)
theorem t105387_ok : checkTreeNode 12 85 11 [1,0,8,4,10,9,6,7,0,3,2] [] [] t105387 = true := by
  decide +kernel
def t105386 : CertTree := (.conflictDup 1 4 5 8)
theorem t105386_ok : checkTreeNode 12 85 11 [1,10,8,4,0,9,6,7,0,3,2] [] [] t105386 = true := by
  decide +kernel
def t105385 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105385_ok : checkTreeNode 12 85 11 [1,0,8,4,0,9,6,7,0,3,2] [10] [] t105385 = true := by
  decide +kernel
def t105384 : CertTree := (.branch false t144486 [(4,t144487),(5,t144488),(8,t144489)])
theorem t105384_ok : checkTreeNode 12 85 11 [1,9,8,4,0,0,6,7,0,3,2] [] [] t105384 = true := by
  dsimp only [t105384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144486_ok,t144487_ok,t144488_ok,t144489_ok]
  decide +kernel
def t105383 : CertTree := (.conflictDup 6 8 8 10)
theorem t105383_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,6,7,10,3,2] [] [] t105383 = true := by
  decide +kernel
def t105382 : CertTree := (.branch false t144482 [(2,t144483),(4,t144484),(8,t144485)])
theorem t105382_ok : checkTreeNode 12 85 11 [1,8,0,4,0,10,6,7,0,3,2] [] [] t105382 = true := by
  dsimp only [t105382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144482_ok,t144483_ok,t144484_ok,t144485_ok]
  decide +kernel
def t105381 : CertTree := (.branch false t144478 [(2,t144479),(5,t144480),(8,t144481)])
theorem t105381_ok : checkTreeNode 12 85 11 [1,8,0,4,10,0,6,7,0,3,2] [] [] t105381 = true := by
  dsimp only [t105381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144478_ok,t144479_ok,t144480_ok,t144481_ok]
  decide +kernel
def t105380 : CertTree := (.branch false t144474 [(4,t144475),(5,t144476),(8,t144477)])
theorem t105380_ok : checkTreeNode 12 85 11 [1,8,10,4,0,0,6,7,0,3,2] [] [] t105380 = true := by
  dsimp only [t105380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144474_ok,t144475_ok,t144476_ok,t144477_ok]
  decide +kernel
def t105379 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105379_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,6,7,0,3,2] [10] [] t105379 = true := by
  decide +kernel
def t67605 : CertTree := (.conflictDup 6 8 8 11)
theorem t67605_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,8,6,9,3,2] [] [] t67605 = true := by
  decide +kernel
def t67604 : CertTree := (.branch false t105423 [(1,t105424),(4,t105425),(8,t105426)])
theorem t67604_ok : checkTreeNode 12 85 10 [1,0,7,4,0,9,8,6,0,3,2] [] [] t67604 = true := by
  dsimp only [t67604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105423_ok,t105424_ok,t105425_ok,t105426_ok]
  decide +kernel
def t67603 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e44831441881cc3162882),(926,p 0x5cb4a05a4e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t67603_ok : checkTreeNode 12 85 10 [1,0,7,4,9,0,8,6,0,3,2] [] [] t67603 = true := by
  decide +kernel
def t67602 : CertTree := (.advance 0 2 t105422)
theorem t67602_ok : checkTreeNode 12 85 10 [1,9,7,4,0,0,8,6,0,3,2] [] [] t67602 = true := by
  dsimp only [t67602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105422_ok]
  decide +kernel
def t67601 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67601_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,8,6,0,3,2] [9] [] t67601 = true := by
  decide +kernel
def t67600 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67600_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,0,6,9,3,2] [] [] t67600 = true := by
  decide +kernel
def t67599 : CertTree := (.branch false t105418 [(1,t105419),(4,t105420),(8,t105421)])
theorem t67599_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,9,6,0,3,2] [] [] t67599 = true := by
  dsimp only [t67599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105418_ok,t105419_ok,t105420_ok,t105421_ok]
  decide +kernel
def t67598 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67598_ok : checkTreeNode 12 85 10 [1,0,7,4,9,8,0,6,0,3,2] [] [] t67598 = true := by
  decide +kernel
def t67597 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t67597_ok : checkTreeNode 12 85 10 [1,9,7,4,0,8,0,6,0,3,2] [] [] t67597 = true := by
  decide +kernel
def t67596 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67596_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,0,6,0,3,2] [9] [] t67596 = true := by
  decide +kernel
def t67595 : CertTree := (.branch false t105413 [(2,t105414),(4,t105415),(5,t105416),(6,t105417)])
theorem t67595_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,0,6,9,3,2] [] [] t67595 = true := by
  dsimp only [t67595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105413_ok,t105414_ok,t105415_ok,t105416_ok,t105417_ok]
  decide +kernel
def t67594 : CertTree := (.branch false t105408 [(2,t105409),(4,t105410),(5,t105411),(8,t105412)])
theorem t67594_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,9,6,0,3,2] [] [] t67594 = true := by
  dsimp only [t67594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105408_ok,t105409_ok,t105410_ok,t105411_ok,t105412_ok]
  decide +kernel
def t67593 : CertTree := (.branch false t105403 [(2,t105404),(4,t105405),(6,t105406),(8,t105407)])
theorem t67593_ok : checkTreeNode 12 85 10 [1,7,0,4,0,9,0,6,0,3,2] [] [] t67593 = true := by
  dsimp only [t67593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105403_ok,t105404_ok,t105405_ok,t105406_ok,t105407_ok]
  decide +kernel
def t67592 : CertTree := (.branch false t105398 [(2,t105399),(5,t105400),(6,t105401),(8,t105402)])
theorem t67592_ok : checkTreeNode 12 85 10 [1,7,0,4,9,0,0,6,0,3,2] [] [] t67592 = true := by
  dsimp only [t67592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105398_ok,t105399_ok,t105400_ok,t105401_ok,t105402_ok]
  decide +kernel
def t67591 : CertTree := (.branch false t105393 [(4,t105394),(5,t105395),(6,t105396),(8,t105397)])
theorem t67591_ok : checkTreeNode 12 85 10 [1,7,9,4,0,0,0,6,0,3,2] [] [] t67591 = true := by
  dsimp only [t67591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105393_ok,t105394_ok,t105395_ok,t105396_ok,t105397_ok]
  decide +kernel
def t67590 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t67590_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,0,6,0,3,2] [9] [] t67590 = true := by
  decide +kernel
def t67589 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67589_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,6,9,7,3,2] [] [] t67589 = true := by
  decide +kernel
def t67588 : CertTree := (.dual 9998 [(714,p 0xb9683894186922082),(2143,p 0x842048a1082),(714,p 0x21080a1082)] [])
theorem t67588_ok : checkTreeNode 12 85 10 [1,0,0,4,9,8,6,0,7,3,2] [] [] t67588 = true := by
  decide +kernel
def t67587 : CertTree := (.advance 8 10 t105392)
theorem t67587_ok : checkTreeNode 12 85 10 [1,0,9,4,0,8,6,0,7,3,2] [] [] t67587 = true := by
  dsimp only [t67587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105392_ok]
  decide +kernel
def t67586 : CertTree := (.conflictDup 0 2 8 10)
theorem t67586_ok : checkTreeNode 12 85 10 [1,9,0,4,0,8,6,0,7,3,2] [] [] t67586 = true := by
  decide +kernel
def t67585 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t67585_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,6,0,7,3,2] [9] [] t67585 = true := by
  decide +kernel
def t67584 : CertTree := (.advance 8 10 t105391)
theorem t67584_ok : checkTreeNode 12 85 10 [1,8,0,4,0,0,6,0,7,3,2] [] [] t67584 = true := by
  dsimp only [t67584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105391_ok]
  decide +kernel
def t67583 : CertTree := (.conflictDup 5 7 8 11)
theorem t67583_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,6,7,9,3,2] [] [] t67583 = true := by
  decide +kernel
def t67582 : CertTree := (.conflictDup 3 5 6 8)
theorem t67582_ok : checkTreeNode 12 85 10 [1,0,0,4,9,8,6,7,0,3,2] [] [] t67582 = true := by
  decide +kernel
def t67581 : CertTree := (.conflictDup 2 4 6 8)
theorem t67581_ok : checkTreeNode 12 85 10 [1,0,9,4,0,8,6,7,0,3,2] [] [] t67581 = true := by
  decide +kernel
def t67580 : CertTree := (.advance 0 2 t105390)
theorem t67580_ok : checkTreeNode 12 85 10 [1,9,0,4,0,8,6,7,0,3,2] [] [] t67580 = true := by
  dsimp only [t67580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105390_ok]
  decide +kernel
def t67579 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t67579_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,6,7,0,3,2] [9] [] t67579 = true := by
  decide +kernel
def t67578 : CertTree := (.conflictDup 3 5 8 10)
theorem t67578_ok : checkTreeNode 12 85 10 [1,0,0,4,8,0,6,7,9,3,2] [] [] t67578 = true := by
  decide +kernel
def t67577 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67577_ok : checkTreeNode 12 85 10 [1,0,0,4,8,9,6,7,0,3,2] [] [] t67577 = true := by
  decide +kernel
def t67576 : CertTree := (.conflictDup 2 4 6 8)
theorem t67576_ok : checkTreeNode 12 85 10 [1,0,9,4,8,0,6,7,0,3,2] [] [] t67576 = true := by
  decide +kernel
def t67575 : CertTree := (.advance 0 2 t105389)
theorem t67575_ok : checkTreeNode 12 85 10 [1,9,0,4,8,0,6,7,0,3,2] [] [] t67575 = true := by
  dsimp only [t67575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105389_ok]
  decide +kernel
def t67574 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67574_ok : checkTreeNode 12 85 10 [1,0,0,4,8,0,6,7,0,3,2] [9] [] t67574 = true := by
  decide +kernel
def t67573 : CertTree := (.conflictDup 2 4 8 10)
theorem t67573_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,6,7,9,3,2] [] [] t67573 = true := by
  decide +kernel
def t67572 : CertTree := (.branch false t105385 [(1,t105386),(4,t105387),(8,t105388)])
theorem t67572_ok : checkTreeNode 12 85 10 [1,0,8,4,0,9,6,7,0,3,2] [] [] t67572 = true := by
  dsimp only [t67572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105385_ok,t105386_ok,t105387_ok,t105388_ok]
  decide +kernel
def t67571 : CertTree := (.conflictDup 3 5 6 8)
theorem t67571_ok : checkTreeNode 12 85 10 [1,0,8,4,9,0,6,7,0,3,2] [] [] t67571 = true := by
  decide +kernel
def t67570 : CertTree := (.advance 0 2 t105384)
theorem t67570_ok : checkTreeNode 12 85 10 [1,9,8,4,0,0,6,7,0,3,2] [] [] t67570 = true := by
  dsimp only [t67570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105384_ok]
  decide +kernel
def t67569 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67569_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,6,7,0,3,2] [9] [] t67569 = true := by
  decide +kernel
def t67568 : CertTree := (.branch false t105379 [(2,t105380),(4,t105381),(5,t105382),(8,t105383)])
theorem t67568_ok : checkTreeNode 12 85 10 [1,8,0,4,0,0,6,7,0,3,2] [] [] t67568 = true := by
  dsimp only [t67568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105379_ok,t105380_ok,t105381_ok,t105382_ok,t105383_ok]
  decide +kernel
def t36357 : CertTree := (.conflictDup 2 4 8 10)
theorem t36357_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,0,6,8,3,2] [] [] t36357 = true := by
  decide +kernel
def t36356 : CertTree := (.branch false t67601 [(1,t67602),(4,t67603),(5,t67604),(8,t67605)])
theorem t36356_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,8,6,0,3,2] [] [] t36356 = true := by
  dsimp only [t36356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67601_ok,t67602_ok,t67603_ok,t67604_ok,t67605_ok]
  decide +kernel
def t36355 : CertTree := (.branch false t67596 [(1,t67597),(4,t67598),(6,t67599),(8,t67600)])
theorem t36355_ok : checkTreeNode 12 85 9 [1,0,7,4,0,8,0,6,0,3,2] [] [] t36355 = true := by
  dsimp only [t36355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67596_ok,t67597_ok,t67598_ok,t67599_ok,t67600_ok]
  decide +kernel
def t36354 : CertTree := (.dual 10001 [(313,p 0xb969417448314398818c3162882),(312,p 0xb969417447314398818c3162882),(312,p 0xb969415447314398818c3162882),(1,p 0xb969411447314398818c3162882),(312,p 0xb969411447314318818c3162882)] [])
theorem t36354_ok : checkTreeNode 12 85 9 [1,0,7,4,8,0,0,6,0,3,2] [] [] t36354 = true := by
  decide +kernel
def t36353 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x79a294a),(1667,p 0x39ce)] [])
theorem t36353_ok : checkTreeNode 12 85 9 [1,8,7,4,0,0,0,6,0,3,2] [] [] t36353 = true := by
  decide +kernel
def t36352 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36352_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,0,6,0,3,2] [8] [] t36352 = true := by
  decide +kernel
def t36351 : CertTree := (.branch false t67590 [(2,t67591),(4,t67592),(5,t67593),(6,t67594),(8,t67595)])
theorem t36351_ok : checkTreeNode 12 85 9 [1,7,0,4,0,0,0,6,0,3,2] [] [] t36351 = true := by
  dsimp only [t36351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67590_ok,t67591_ok,t67592_ok,t67593_ok,t67594_ok,t67595_ok]
  decide +kernel
def t36350 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36350_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,8,7,3,2] [] [] t36350 = true := by
  decide +kernel
def t36349 : CertTree := (.branch false t67585 [(1,t67586),(2,t67587),(4,t67588),(7,t67589)])
theorem t36349_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,6,0,7,3,2] [] [] t36349 = true := by
  dsimp only [t36349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67585_ok,t67586_ok,t67587_ok,t67588_ok,t67589_ok]
  decide +kernel
def t36348 : CertTree := (.conflictDup 3 5 8 11)
theorem t36348_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,6,0,7,3,2] [] [] t36348 = true := by
  decide +kernel
def t36347 : CertTree := (.conflictDup 2 4 8 11)
theorem t36347_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,6,0,7,3,2] [] [] t36347 = true := by
  decide +kernel
def t36346 : CertTree := (.advance 0 2 t67584)
theorem t36346_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,6,0,7,3,2] [] [] t36346 = true := by
  dsimp only [t36346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67584_ok]
  decide +kernel
def t36345 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36345_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,0,7,3,2] [8] [] t36345 = true := by
  decide +kernel
def t36344 : CertTree := (.conflictDup 6 8 8 11)
theorem t36344_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,7,8,3,2] [] [] t36344 = true := by
  decide +kernel
def t36343 : CertTree := (.branch false t67579 [(1,t67580),(2,t67581),(4,t67582),(8,t67583)])
theorem t36343_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,6,7,0,3,2] [] [] t36343 = true := by
  dsimp only [t36343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67579_ok,t67580_ok,t67581_ok,t67582_ok,t67583_ok]
  decide +kernel
def t36342 : CertTree := (.branch false t67574 [(1,t67575),(2,t67576),(5,t67577),(8,t67578)])
theorem t36342_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,6,7,0,3,2] [] [] t36342 = true := by
  dsimp only [t36342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67574_ok,t67575_ok,t67576_ok,t67577_ok,t67578_ok]
  decide +kernel
def t36341 : CertTree := (.branch false t67569 [(1,t67570),(4,t67571),(5,t67572),(8,t67573)])
theorem t36341_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,6,7,0,3,2] [] [] t36341 = true := by
  dsimp only [t36341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67569_ok,t67570_ok,t67571_ok,t67572_ok,t67573_ok]
  decide +kernel
def t36340 : CertTree := (.advance 0 2 t67568)
theorem t36340_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,6,7,0,3,2] [] [] t36340 = true := by
  dsimp only [t36340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67568_ok]
  decide +kernel
def t36339 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36339_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,7,0,3,2] [8] [] t36339 = true := by
  decide +kernel
def t18439 : CertTree := (.branch false t36352 [(1,t36353),(4,t36354),(5,t36355),(6,t36356),(8,t36357)])
theorem t18439_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,0,6,0,3,2] [] [] t18439 = true := by
  dsimp only [t18439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36352_ok,t36353_ok,t36354_ok,t36355_ok,t36356_ok,t36357_ok]
  decide +kernel
def t18438 : CertTree := (.advance 0 2 t36351)
theorem t18438_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,0,6,0,3,2] [] [] t18438 = true := by
  dsimp only [t18438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36351_ok]
  decide +kernel
def t18437 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t18437_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,0,6,0,3,2] [7] [] t18437 = true := by
  decide +kernel
def t18436 : CertTree := (.branch false t36345 [(1,t36346),(2,t36347),(4,t36348),(5,t36349),(7,t36350)])
theorem t18436_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,6,0,7,3,2] [] [] t18436 = true := by
  dsimp only [t18436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36345_ok,t36346_ok,t36347_ok,t36348_ok,t36349_ok,t36350_ok]
  decide +kernel
def t18435 : CertTree := (.branch false t36339 [(1,t36340),(2,t36341),(4,t36342),(5,t36343),(8,t36344)])
theorem t18435_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,6,7,0,3,2] [] [] t18435 = true := by
  dsimp only [t18435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36339_ok,t36340_ok,t36341_ok,t36342_ok,t36343_ok,t36344_ok]
  decide +kernel
end Pure12L85
