import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207566 : CertTree := (.conflictDup 5 8 8 11)
theorem t207566_ok : checkTreeNode 12 85 15 [4,1,0,7,11,10,3,9,14,6,2] [] [] t207566 = true := by
  decide +kernel
def t207565 : CertTree := (.conflictDup 1 4 5 8)
theorem t207565_ok : checkTreeNode 12 85 15 [4,1,14,7,11,10,3,9,0,6,2] [] [] t207565 = true := by
  decide +kernel
def t207564 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207564_ok : checkTreeNode 12 85 15 [4,1,0,7,11,10,3,9,0,6,2] [14] [] t207564 = true := by
  decide +kernel
def t207563 : CertTree := (.conflictDup 5 8 8 11)
theorem t207563_ok : checkTreeNode 12 85 15 [4,1,0,7,11,9,3,10,14,6,2] [] [] t207563 = true := by
  decide +kernel
def t207562 : CertTree := (.conflictDup 1 4 5 8)
theorem t207562_ok : checkTreeNode 12 85 15 [4,1,14,7,11,9,3,10,0,6,2] [] [] t207562 = true := by
  decide +kernel
def t207561 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207561_ok : checkTreeNode 12 85 15 [4,1,0,7,11,9,3,10,0,6,2] [14] [] t207561 = true := by
  decide +kernel
def t207546 : CertTree := (.conflictDup 4 7 8 11)
theorem t207546_ok : checkTreeNode 12 85 15 [4,1,0,11,10,3,9,7,14,6,2] [] [] t207546 = true := by
  decide +kernel
def t207545 : CertTree := (.conflictDup 0 3 5 8)
theorem t207545_ok : checkTreeNode 12 85 15 [4,1,14,11,10,3,9,7,0,6,2] [] [] t207545 = true := by
  decide +kernel
def t207544 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207544_ok : checkTreeNode 12 85 15 [4,1,0,11,10,3,9,7,0,6,2] [14] [] t207544 = true := by
  decide +kernel
def t200639 : CertTree := (.branch false t207564 [(2,t207565),(8,t207566)])
theorem t200639_ok : checkTreeNode 12 85 14 [4,1,0,7,11,10,3,9,0,6,2] [] [] t200639 = true := by
  dsimp only [t200639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207564_ok,t207565_ok,t207566_ok]
  decide +kernel
def t200638 : CertTree := (.conflictDup 4 6 8 11)
theorem t200638_ok : checkTreeNode 12 85 14 [4,1,0,7,10,11,3,9,13,6,2] [] [] t200638 = true := by
  decide +kernel
def t200637 : CertTree := (.conflictDup 1 3 5 7)
theorem t200637_ok : checkTreeNode 12 85 14 [4,1,13,7,10,11,3,9,0,6,2] [] [] t200637 = true := by
  decide +kernel
def t200636 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200636_ok : checkTreeNode 12 85 14 [4,1,0,7,10,11,3,9,0,6,2] [13] [] t200636 = true := by
  decide +kernel
def t200635 : CertTree := (.branch false t207561 [(2,t207562),(8,t207563)])
theorem t200635_ok : checkTreeNode 12 85 14 [4,1,0,7,11,9,3,10,0,6,2] [] [] t200635 = true := by
  dsimp only [t200635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207561_ok,t207562_ok,t207563_ok]
  decide +kernel
def t200634 : CertTree := (.conflictDup 4 6 8 10)
theorem t200634_ok : checkTreeNode 12 85 14 [4,1,0,7,10,9,3,11,13,6,2] [] [] t200634 = true := by
  decide +kernel
def t200633 : CertTree := (.conflictDup 1 3 6 8)
theorem t200633_ok : checkTreeNode 12 85 14 [4,1,13,7,10,9,3,11,0,6,2] [] [] t200633 = true := by
  decide +kernel
def t200632 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200632_ok : checkTreeNode 12 85 14 [4,1,0,7,10,9,3,11,0,6,2] [13] [] t200632 = true := by
  decide +kernel
def t200603 : CertTree := (.branch false t207544 [(2,t207545),(8,t207546)])
theorem t200603_ok : checkTreeNode 12 85 14 [4,1,0,11,10,3,9,7,0,6,2] [] [] t200603 = true := by
  dsimp only [t200603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207544_ok,t207545_ok,t207546_ok]
  decide +kernel
def t200602 : CertTree := (.conflictDup 3 5 8 11)
theorem t200602_ok : checkTreeNode 12 85 14 [4,1,0,10,11,3,9,7,13,6,2] [] [] t200602 = true := by
  decide +kernel
def t200601 : CertTree := (.conflictDup 2 4 4 7)
theorem t200601_ok : checkTreeNode 12 85 14 [4,1,13,10,11,3,9,7,0,6,2] [] [] t200601 = true := by
  decide +kernel
def t200600 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200600_ok : checkTreeNode 12 85 14 [4,1,0,10,11,3,9,7,0,6,2] [13] [] t200600 = true := by
  decide +kernel
def t200599 : CertTree := (.conflictDup 5 8 8 11)
theorem t200599_ok : checkTreeNode 12 85 14 [4,1,0,10,9,3,11,7,13,6,2] [] [] t200599 = true := by
  decide +kernel
def t200598 : CertTree := (.conflictDup 0 3 6 8)
theorem t200598_ok : checkTreeNode 12 85 14 [4,1,13,10,9,3,11,7,0,6,2] [] [] t200598 = true := by
  decide +kernel
def t200597 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200597_ok : checkTreeNode 12 85 14 [4,1,0,10,9,3,11,7,0,6,2] [13] [] t200597 = true := by
  decide +kernel
def t200596 : CertTree := (.conflictDup 1 4 8 11)
theorem t200596_ok : checkTreeNode 12 85 14 [4,1,9,11,0,3,12,7,13,6,2] [] [] t200596 = true := by
  decide +kernel
def t200595 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t200595_ok : checkTreeNode 12 85 14 [4,1,9,11,13,3,12,7,0,6,2] [] [] t200595 = true := by
  decide +kernel
def t200594 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t200594_ok : checkTreeNode 12 85 14 [4,1,9,11,0,3,12,7,0,6,2] [13] [] t200594 = true := by
  decide +kernel
def t200593 : CertTree := (.conflictDup 1 4 8 11)
theorem t200593_ok : checkTreeNode 12 85 14 [4,1,9,11,12,3,0,7,13,6,2] [] [] t200593 = true := by
  decide +kernel
def t200592 : CertTree := (.conflictDup 2 4 6 8)
theorem t200592_ok : checkTreeNode 12 85 14 [4,1,9,11,12,3,13,7,0,6,2] [] [] t200592 = true := by
  decide +kernel
def t200591 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200591_ok : checkTreeNode 12 85 14 [4,1,9,11,12,3,0,7,0,6,2] [13] [] t200591 = true := by
  decide +kernel
def t184499 : CertTree := (.conflictDup 6 8 8 10)
theorem t184499_ok : checkTreeNode 12 85 13 [4,1,0,7,11,10,3,12,9,6,2] [] [] t184499 = true := by
  decide +kernel
def t184498 : CertTree := (.conflictDup 0 3 8 11)
theorem t184498_ok : checkTreeNode 12 85 13 [4,1,12,7,11,10,3,0,9,6,2] [] [] t184498 = true := by
  decide +kernel
def t184497 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184497_ok : checkTreeNode 12 85 13 [4,1,0,7,11,10,3,0,9,6,2] [12] [] t184497 = true := by
  decide +kernel
def t184496 : CertTree := (.advance 5 7 t200639)
theorem t184496_ok : checkTreeNode 12 85 13 [4,1,0,7,11,10,3,9,0,6,2] [] [] t184496 = true := by
  dsimp only [t184496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200639_ok]
  decide +kernel
def t184495 : CertTree := (.branch false t200636 [(2,t200637),(8,t200638)])
theorem t184495_ok : checkTreeNode 12 85 13 [4,1,0,7,10,11,3,9,0,6,2] [] [] t184495 = true := by
  dsimp only [t184495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200636_ok,t200637_ok,t200638_ok]
  decide +kernel
def t184494 : CertTree := (.advance 6 8 t200635)
theorem t184494_ok : checkTreeNode 12 85 13 [4,1,0,7,11,9,3,10,0,6,2] [] [] t184494 = true := by
  dsimp only [t184494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200635_ok]
  decide +kernel
def t184493 : CertTree := (.branch false t200632 [(2,t200633),(8,t200634)])
theorem t184493_ok : checkTreeNode 12 85 13 [4,1,0,7,10,9,3,11,0,6,2] [] [] t184493 = true := by
  dsimp only [t184493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200632_ok,t200633_ok,t200634_ok]
  decide +kernel
def t184492 : CertTree := (.conflictDup 4 6 8 11)
theorem t184492_ok : checkTreeNode 12 85 13 [4,1,0,7,9,11,3,10,12,6,2] [] [] t184492 = true := by
  decide +kernel
def t184491 : CertTree := (.conflictDup 1 3 6 8)
theorem t184491_ok : checkTreeNode 12 85 13 [4,1,12,7,9,11,3,10,0,6,2] [] [] t184491 = true := by
  decide +kernel
def t184490 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184490_ok : checkTreeNode 12 85 13 [4,1,0,7,9,11,3,10,0,6,2] [12] [] t184490 = true := by
  decide +kernel
def t184489 : CertTree := (.conflictDup 3 7 7 10)
theorem t184489_ok : checkTreeNode 12 85 13 [4,1,0,7,9,10,3,11,12,6,2] [] [] t184489 = true := by
  decide +kernel
def t184488 : CertTree := (.conflictDup 0 4 5 8)
theorem t184488_ok : checkTreeNode 12 85 13 [4,1,12,7,9,10,3,11,0,6,2] [] [] t184488 = true := by
  decide +kernel
def t184487 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184487_ok : checkTreeNode 12 85 13 [4,1,0,7,9,10,3,11,0,6,2] [12] [] t184487 = true := by
  decide +kernel
def t184413 : CertTree := (.advance 4 6 t200603)
theorem t184413_ok : checkTreeNode 12 85 13 [4,1,0,11,10,3,9,7,0,6,2] [] [] t184413 = true := by
  dsimp only [t184413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200603_ok]
  decide +kernel
def t184412 : CertTree := (.branch false t200600 [(2,t200601),(8,t200602)])
theorem t184412_ok : checkTreeNode 12 85 13 [4,1,0,10,11,3,9,7,0,6,2] [] [] t184412 = true := by
  dsimp only [t184412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200600_ok,t200601_ok,t200602_ok]
  decide +kernel
def t184411 : CertTree := (.branch false t200597 [(2,t200598),(8,t200599)])
theorem t184411_ok : checkTreeNode 12 85 13 [4,1,0,10,9,3,11,7,0,6,2] [] [] t184411 = true := by
  dsimp only [t184411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200597_ok,t200598_ok,t200599_ok]
  decide +kernel
def t184410 : CertTree := (.conflictDup 6 8 8 10)
theorem t184410_ok : checkTreeNode 12 85 13 [4,1,0,9,10,3,11,7,12,6,2] [] [] t184410 = true := by
  decide +kernel
def t184409 : CertTree := (.conflictDup 2 4 5 8)
theorem t184409_ok : checkTreeNode 12 85 13 [4,1,12,9,10,3,11,7,0,6,2] [] [] t184409 = true := by
  decide +kernel
def t184408 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184408_ok : checkTreeNode 12 85 13 [4,1,0,9,10,3,11,7,0,6,2] [12] [] t184408 = true := by
  decide +kernel
def t184407 : CertTree := (.conflictDup 2 4 8 11)
theorem t184407_ok : checkTreeNode 12 85 13 [4,1,9,11,0,3,0,7,12,6,2] [] [] t184407 = true := by
  decide +kernel
def t184406 : CertTree := (.branch false t200594 [(4,t200595),(8,t200596)])
theorem t184406_ok : checkTreeNode 12 85 13 [4,1,9,11,0,3,12,7,0,6,2] [] [] t184406 = true := by
  dsimp only [t184406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200594_ok,t200595_ok,t200596_ok]
  decide +kernel
def t184405 : CertTree := (.branch false t200591 [(6,t200592),(8,t200593)])
theorem t184405_ok : checkTreeNode 12 85 13 [4,1,9,11,12,3,0,7,0,6,2] [] [] t184405 = true := by
  dsimp only [t184405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200591_ok,t200592_ok,t200593_ok]
  decide +kernel
def t184404 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t184404_ok : checkTreeNode 12 85 13 [4,1,9,11,0,3,0,7,0,6,2] [12] [] t184404 = true := by
  decide +kernel
def t155040 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t155040_ok : checkTreeNode 12 85 12 [4,1,0,7,0,10,3,11,9,6,2] [] [] t155040 = true := by
  decide +kernel
def t155039 : CertTree := (.branch false t184497 [(2,t184498),(7,t184499)])
theorem t155039_ok : checkTreeNode 12 85 12 [4,1,0,7,11,10,3,0,9,6,2] [] [] t155039 = true := by
  dsimp only [t155039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184497_ok,t184498_ok,t184499_ok]
  decide +kernel
def t155038 : CertTree := (.dual 10000 [(3333,p 0x132107162948),(3334,p 0x294a)] [])
theorem t155038_ok : checkTreeNode 12 85 12 [4,1,11,7,0,10,3,0,9,6,2] [] [] t155038 = true := by
  decide +kernel
def t155037 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155037_ok : checkTreeNode 12 85 12 [4,1,0,7,0,10,3,0,9,6,2] [11] [] t155037 = true := by
  decide +kernel
def t155036 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t155036_ok : checkTreeNode 12 85 12 [4,1,0,7,0,10,3,9,11,6,2] [] [] t155036 = true := by
  decide +kernel
def t155035 : CertTree := (.advance 6 8 t184496)
theorem t155035_ok : checkTreeNode 12 85 12 [4,1,0,7,11,10,3,9,0,6,2] [] [] t155035 = true := by
  dsimp only [t155035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184496_ok]
  decide +kernel
def t155034 : CertTree := (.conflictDup 1 3 6 8)
theorem t155034_ok : checkTreeNode 12 85 12 [4,1,11,7,0,10,3,9,0,6,2] [] [] t155034 = true := by
  decide +kernel
def t155033 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155033_ok : checkTreeNode 12 85 12 [4,1,0,7,0,10,3,9,0,6,2] [11] [] t155033 = true := by
  decide +kernel
def t155032 : CertTree := (.conflictDup 3 5 8 10)
theorem t155032_ok : checkTreeNode 12 85 12 [4,1,0,7,10,0,3,9,11,6,2] [] [] t155032 = true := by
  decide +kernel
def t155031 : CertTree := (.advance 6 8 t184495)
theorem t155031_ok : checkTreeNode 12 85 12 [4,1,0,7,10,11,3,9,0,6,2] [] [] t155031 = true := by
  dsimp only [t155031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184495_ok]
  decide +kernel
def t155030 : CertTree := (.conflictDup 1 3 6 8)
theorem t155030_ok : checkTreeNode 12 85 12 [4,1,11,7,10,0,3,9,0,6,2] [] [] t155030 = true := by
  decide +kernel
def t155029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t155029_ok : checkTreeNode 12 85 12 [4,1,0,7,10,0,3,9,0,6,2] [11] [] t155029 = true := by
  decide +kernel
def t155028 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t155028_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,3,11,10,6,2] [] [] t155028 = true := by
  decide +kernel
def t155027 : CertTree := (.conflictDup 3 5 8 11)
theorem t155027_ok : checkTreeNode 12 85 12 [4,1,0,7,11,9,3,0,10,6,2] [] [] t155027 = true := by
  decide +kernel
def t155026 : CertTree := (.conflictDup 2 4 8 11)
theorem t155026_ok : checkTreeNode 12 85 12 [4,1,11,7,0,9,3,0,10,6,2] [] [] t155026 = true := by
  decide +kernel
def t155025 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155025_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,3,0,10,6,2] [11] [] t155025 = true := by
  decide +kernel
def t155024 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t155024_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,3,10,11,6,2] [] [] t155024 = true := by
  decide +kernel
def t155023 : CertTree := (.advance 5 7 t184494)
theorem t155023_ok : checkTreeNode 12 85 12 [4,1,0,7,11,9,3,10,0,6,2] [] [] t155023 = true := by
  dsimp only [t155023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184494_ok]
  decide +kernel
def t155022 : CertTree := (.conflictDup 1 3 5 7)
theorem t155022_ok : checkTreeNode 12 85 12 [4,1,11,7,0,9,3,10,0,6,2] [] [] t155022 = true := by
  decide +kernel
def t155021 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155021_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,3,10,0,6,2] [11] [] t155021 = true := by
  decide +kernel
def t155020 : CertTree := (.conflictDup 4 6 8 11)
theorem t155020_ok : checkTreeNode 12 85 12 [4,1,0,7,10,9,3,0,11,6,2] [] [] t155020 = true := by
  decide +kernel
def t155019 : CertTree := (.advance 5 7 t184493)
theorem t155019_ok : checkTreeNode 12 85 12 [4,1,0,7,10,9,3,11,0,6,2] [] [] t155019 = true := by
  dsimp only [t155019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184493_ok]
  decide +kernel
def t155018 : CertTree := (.conflictDup 1 3 5 7)
theorem t155018_ok : checkTreeNode 12 85 12 [4,1,11,7,10,9,3,0,0,6,2] [] [] t155018 = true := by
  decide +kernel
def t155017 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155017_ok : checkTreeNode 12 85 12 [4,1,0,7,10,9,3,0,0,6,2] [11] [] t155017 = true := by
  decide +kernel
def t155016 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155016_ok : checkTreeNode 12 85 12 [4,1,0,7,9,0,3,10,11,6,2] [] [] t155016 = true := by
  decide +kernel
def t155015 : CertTree := (.branch false t184490 [(2,t184491),(8,t184492)])
theorem t155015_ok : checkTreeNode 12 85 12 [4,1,0,7,9,11,3,10,0,6,2] [] [] t155015 = true := by
  dsimp only [t155015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184490_ok,t184491_ok,t184492_ok]
  decide +kernel
def t155014 : CertTree := (.conflictDup 0 3 3 5)
theorem t155014_ok : checkTreeNode 12 85 12 [4,1,11,7,9,0,3,10,0,6,2] [] [] t155014 = true := by
  decide +kernel
def t155013 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t155013_ok : checkTreeNode 12 85 12 [4,1,0,7,9,0,3,10,0,6,2] [11] [] t155013 = true := by
  decide +kernel
def t155012 : CertTree := (.conflictDup 4 6 8 11)
theorem t155012_ok : checkTreeNode 12 85 12 [4,1,0,7,9,10,3,0,11,6,2] [] [] t155012 = true := by
  decide +kernel
def t155011 : CertTree := (.branch false t184487 [(2,t184488),(8,t184489)])
theorem t155011_ok : checkTreeNode 12 85 12 [4,1,0,7,9,10,3,11,0,6,2] [] [] t155011 = true := by
  dsimp only [t155011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184487_ok,t184488_ok,t184489_ok]
  decide +kernel
def t155010 : CertTree := (.conflictDup 1 4 4 6)
theorem t155010_ok : checkTreeNode 12 85 12 [4,1,11,7,9,10,3,0,0,6,2] [] [] t155010 = true := by
  decide +kernel
def t155009 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155009_ok : checkTreeNode 12 85 12 [4,1,0,7,9,10,3,0,0,6,2] [11] [] t155009 = true := by
  decide +kernel
def t154914 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154914_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,11,9,7,6,2] [] [] t154914 = true := by
  decide +kernel
def t154913 : CertTree := (.conflictDup 3 6 7 11)
theorem t154913_ok : checkTreeNode 12 85 12 [4,1,0,10,11,3,0,9,7,6,2] [] [] t154913 = true := by
  decide +kernel
def t154912 : CertTree := (.conflictDup 1 4 7 10)
theorem t154912_ok : checkTreeNode 12 85 12 [4,1,11,10,0,3,0,9,7,6,2] [] [] t154912 = true := by
  decide +kernel
def t154911 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154911_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,0,9,7,6,2] [11] [] t154911 = true := by
  decide +kernel
def t154910 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t154910_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,9,11,7,6,2] [] [] t154910 = true := by
  decide +kernel
def t154909 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t154909_ok : checkTreeNode 12 85 12 [4,1,0,10,11,3,9,0,7,6,2] [] [] t154909 = true := by
  decide +kernel
def t154908 : CertTree := (.conflictDup 1 3 5 7)
theorem t154908_ok : checkTreeNode 12 85 12 [4,1,11,10,0,3,9,0,7,6,2] [] [] t154908 = true := by
  decide +kernel
def t154907 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154907_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,9,0,7,6,2] [11] [] t154907 = true := by
  decide +kernel
def t154906 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t154906_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,11,10,7,6,2] [] [] t154906 = true := by
  decide +kernel
def t154905 : CertTree := (.conflictDup 3 6 7 10)
theorem t154905_ok : checkTreeNode 12 85 12 [4,1,0,9,11,3,0,10,7,6,2] [] [] t154905 = true := by
  decide +kernel
def t154904 : CertTree := (.conflictDup 0 4 7 11)
theorem t154904_ok : checkTreeNode 12 85 12 [4,1,11,9,0,3,0,10,7,6,2] [] [] t154904 = true := by
  decide +kernel
def t154903 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154903_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,0,10,7,6,2] [11] [] t154903 = true := by
  decide +kernel
def t154902 : CertTree := (.conflictDup 4 7 7 11)
theorem t154902_ok : checkTreeNode 12 85 12 [4,1,0,0,10,3,11,7,9,6,2] [] [] t154902 = true := by
  decide +kernel
def t154901 : CertTree := (.conflictDup 3 6 7 11)
theorem t154901_ok : checkTreeNode 12 85 12 [4,1,0,11,10,3,0,7,9,6,2] [] [] t154901 = true := by
  decide +kernel
def t154900 : CertTree := (.conflictDup 0 3 7 9)
theorem t154900_ok : checkTreeNode 12 85 12 [4,1,11,0,10,3,0,7,9,6,2] [] [] t154900 = true := by
  decide +kernel
def t154899 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154899_ok : checkTreeNode 12 85 12 [4,1,0,0,10,3,0,7,9,6,2] [11] [] t154899 = true := by
  decide +kernel
def t154898 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154898_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,11,7,9,6,2] [] [] t154898 = true := by
  decide +kernel
def t154897 : CertTree := (.conflictDup 3 6 7 11)
theorem t154897_ok : checkTreeNode 12 85 12 [4,1,0,10,11,3,0,7,9,6,2] [] [] t154897 = true := by
  decide +kernel
def t154896 : CertTree := (.conflictDup 1 4 7 10)
theorem t154896_ok : checkTreeNode 12 85 12 [4,1,11,10,0,3,0,7,9,6,2] [] [] t154896 = true := by
  decide +kernel
def t154895 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154895_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,0,7,9,6,2] [11] [] t154895 = true := by
  decide +kernel
def t154894 : CertTree := (.conflictDup 5 8 8 11)
theorem t154894_ok : checkTreeNode 12 85 12 [4,1,0,0,10,3,9,7,11,6,2] [] [] t154894 = true := by
  decide +kernel
def t154893 : CertTree := (.advance 5 7 t184413)
theorem t154893_ok : checkTreeNode 12 85 12 [4,1,0,11,10,3,9,7,0,6,2] [] [] t154893 = true := by
  dsimp only [t154893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184413_ok]
  decide +kernel
def t154892 : CertTree := (.conflictDup 0 3 6 8)
theorem t154892_ok : checkTreeNode 12 85 12 [4,1,11,0,10,3,9,7,0,6,2] [] [] t154892 = true := by
  decide +kernel
def t154891 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154891_ok : checkTreeNode 12 85 12 [4,1,0,0,10,3,9,7,0,6,2] [11] [] t154891 = true := by
  decide +kernel
def t154890 : CertTree := (.conflictDup 5 8 8 11)
theorem t154890_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,9,7,11,6,2] [] [] t154890 = true := by
  decide +kernel
def t154889 : CertTree := (.advance 5 7 t184412)
theorem t154889_ok : checkTreeNode 12 85 12 [4,1,0,10,11,3,9,7,0,6,2] [] [] t154889 = true := by
  dsimp only [t154889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184412_ok]
  decide +kernel
def t154888 : CertTree := (.conflictDup 0 3 6 8)
theorem t154888_ok : checkTreeNode 12 85 12 [4,1,11,10,0,3,9,7,0,6,2] [] [] t154888 = true := by
  decide +kernel
def t154887 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154887_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,9,7,0,6,2] [11] [] t154887 = true := by
  decide +kernel
def t154886 : CertTree := (.conflictDup 6 8 8 11)
theorem t154886_ok : checkTreeNode 12 85 12 [4,1,0,0,9,3,11,7,10,6,2] [] [] t154886 = true := by
  decide +kernel
def t154885 : CertTree := (.conflictDup 3 6 7 10)
theorem t154885_ok : checkTreeNode 12 85 12 [4,1,0,11,9,3,0,7,10,6,2] [] [] t154885 = true := by
  decide +kernel
def t154884 : CertTree := (.conflictDup 0 3 8 10)
theorem t154884_ok : checkTreeNode 12 85 12 [4,1,11,0,9,3,0,7,10,6,2] [] [] t154884 = true := by
  decide +kernel
def t154883 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154883_ok : checkTreeNode 12 85 12 [4,1,0,0,9,3,0,7,10,6,2] [11] [] t154883 = true := by
  decide +kernel
def t154882 : CertTree := (.conflictDup 6 8 8 10)
theorem t154882_ok : checkTreeNode 12 85 12 [4,1,0,0,9,3,10,7,11,6,2] [] [] t154882 = true := by
  decide +kernel
def t154881 : CertTree := (.conflictDup 3 5 5 8)
theorem t154881_ok : checkTreeNode 12 85 12 [4,1,0,11,9,3,10,7,0,6,2] [] [] t154881 = true := by
  decide +kernel
def t154880 : CertTree := (.conflictDup 1 3 4 6)
theorem t154880_ok : checkTreeNode 12 85 12 [4,1,11,0,9,3,10,7,0,6,2] [] [] t154880 = true := by
  decide +kernel
def t154879 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154879_ok : checkTreeNode 12 85 12 [4,1,0,0,9,3,10,7,0,6,2] [11] [] t154879 = true := by
  decide +kernel
def t154878 : CertTree := (.conflictDup 3 5 8 11)
theorem t154878_ok : checkTreeNode 12 85 12 [4,1,0,10,9,3,0,7,11,6,2] [] [] t154878 = true := by
  decide +kernel
def t154877 : CertTree := (.advance 4 6 t184411)
theorem t154877_ok : checkTreeNode 12 85 12 [4,1,0,10,9,3,11,7,0,6,2] [] [] t154877 = true := by
  dsimp only [t154877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184411_ok]
  decide +kernel
def t154876 : CertTree := (.conflictDup 1 3 4 6)
theorem t154876_ok : checkTreeNode 12 85 12 [4,1,11,10,9,3,0,7,0,6,2] [] [] t154876 = true := by
  decide +kernel
def t154875 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154875_ok : checkTreeNode 12 85 12 [4,1,0,10,9,3,0,7,0,6,2] [11] [] t154875 = true := by
  decide +kernel
def t154874 : CertTree := (.conflictDup 6 8 8 11)
theorem t154874_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,11,7,10,6,2] [] [] t154874 = true := by
  decide +kernel
def t154873 : CertTree := (.conflictDup 3 6 7 10)
theorem t154873_ok : checkTreeNode 12 85 12 [4,1,0,9,11,3,0,7,10,6,2] [] [] t154873 = true := by
  decide +kernel
def t154872 : CertTree := (.conflictDup 0 3 8 10)
theorem t154872_ok : checkTreeNode 12 85 12 [4,1,11,9,0,3,0,7,10,6,2] [] [] t154872 = true := by
  decide +kernel
def t154871 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154871_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,0,7,10,6,2] [11] [] t154871 = true := by
  decide +kernel
def t154870 : CertTree := (.conflictDup 6 8 8 10)
theorem t154870_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,10,7,11,6,2] [] [] t154870 = true := by
  decide +kernel
def t154869 : CertTree := (.conflictDup 3 5 5 8)
theorem t154869_ok : checkTreeNode 12 85 12 [4,1,0,9,11,3,10,7,0,6,2] [] [] t154869 = true := by
  decide +kernel
def t154868 : CertTree := (.conflictDup 2 4 5 8)
theorem t154868_ok : checkTreeNode 12 85 12 [4,1,11,9,0,3,10,7,0,6,2] [] [] t154868 = true := by
  decide +kernel
def t154867 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154867_ok : checkTreeNode 12 85 12 [4,1,0,9,0,3,10,7,0,6,2] [11] [] t154867 = true := by
  decide +kernel
def t154866 : CertTree := (.conflictDup 3 5 8 11)
theorem t154866_ok : checkTreeNode 12 85 12 [4,1,0,9,10,3,0,7,11,6,2] [] [] t154866 = true := by
  decide +kernel
def t154865 : CertTree := (.branch false t184408 [(2,t184409),(8,t184410)])
theorem t154865_ok : checkTreeNode 12 85 12 [4,1,0,9,10,3,11,7,0,6,2] [] [] t154865 = true := by
  dsimp only [t154865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184408_ok,t184409_ok,t184410_ok]
  decide +kernel
def t154864 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t154864_ok : checkTreeNode 12 85 12 [4,1,11,9,10,3,0,7,0,6,2] [] [] t154864 = true := by
  decide +kernel
def t154863 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154863_ok : checkTreeNode 12 85 12 [4,1,0,9,10,3,0,7,0,6,2] [11] [] t154863 = true := by
  decide +kernel
def t154862 : CertTree := (.dual 5000 [(769,p 0x1120e61e68841842082102),(385,p 0x111ce61a2108)] [])
theorem t154862_ok : checkTreeNode 12 85 12 [4,1,9,0,0,3,0,7,11,6,2] [] [] t154862 = true := by
  decide +kernel
def t154861 : CertTree := (.conflictDup 0 3 5 7)
theorem t154861_ok : checkTreeNode 12 85 12 [4,1,9,0,0,3,11,7,0,6,2] [] [] t154861 = true := by
  decide +kernel
def t154860 : CertTree := (.conflictDup 0 3 4 6)
theorem t154860_ok : checkTreeNode 12 85 12 [4,1,9,0,11,3,0,7,0,6,2] [] [] t154860 = true := by
  decide +kernel
def t154859 : CertTree := (.branch false t184404 [(4,t184405),(6,t184406),(8,t184407)])
theorem t154859_ok : checkTreeNode 12 85 12 [4,1,9,11,0,3,0,7,0,6,2] [] [] t154859 = true := by
  dsimp only [t154859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184404_ok,t184405_ok,t184406_ok,t184407_ok]
  decide +kernel
def t154858 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t154858_ok : checkTreeNode 12 85 12 [4,1,9,0,0,3,0,7,0,6,2] [11] [] t154858 = true := by
  decide +kernel
def t115020 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t115020_ok : checkTreeNode 12 85 11 [4,1,0,7,0,0,3,10,9,6,2] [] [] t115020 = true := by
  decide +kernel
def t115019 : CertTree := (.branch false t155037 [(2,t155038),(4,t155039),(7,t155040)])
theorem t115019_ok : checkTreeNode 12 85 11 [4,1,0,7,0,10,3,0,9,6,2] [] [] t115019 = true := by
  dsimp only [t115019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155037_ok,t155038_ok,t155039_ok,t155040_ok]
  decide +kernel
def t115018 : CertTree := (.conflictDup 3 5 8 11)
theorem t115018_ok : checkTreeNode 12 85 11 [4,1,0,7,10,0,3,0,9,6,2] [] [] t115018 = true := by
  decide +kernel
def t115017 : CertTree := (.conflictDup 2 4 8 11)
theorem t115017_ok : checkTreeNode 12 85 11 [4,1,10,7,0,0,3,0,9,6,2] [] [] t115017 = true := by
  decide +kernel
def t115016 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t115016_ok : checkTreeNode 12 85 11 [4,1,0,7,0,0,3,0,9,6,2] [10] [] t115016 = true := by
  decide +kernel
def t115015 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t115015_ok : checkTreeNode 12 85 11 [4,1,0,7,0,0,3,9,10,6,2] [] [] t115015 = true := by
  decide +kernel
def t115014 : CertTree := (.branch false t155033 [(2,t155034),(4,t155035),(8,t155036)])
theorem t115014_ok : checkTreeNode 12 85 11 [4,1,0,7,0,10,3,9,0,6,2] [] [] t115014 = true := by
  dsimp only [t115014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155033_ok,t155034_ok,t155035_ok,t155036_ok]
  decide +kernel
def t115013 : CertTree := (.branch false t155029 [(2,t155030),(5,t155031),(8,t155032)])
theorem t115013_ok : checkTreeNode 12 85 11 [4,1,0,7,10,0,3,9,0,6,2] [] [] t115013 = true := by
  dsimp only [t115013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155029_ok,t155030_ok,t155031_ok,t155032_ok]
  decide +kernel
def t115012 : CertTree := (.dual 4 [(1,p 0x5c94a07962948),(2,p 0x1a294a)] [])
theorem t115012_ok : checkTreeNode 12 85 11 [4,1,10,7,0,0,3,9,0,6,2] [] [] t115012 = true := by
  decide +kernel
def t115011 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115011_ok : checkTreeNode 12 85 11 [4,1,0,7,0,0,3,9,0,6,2] [10] [] t115011 = true := by
  decide +kernel
def t115010 : CertTree := (.branch false t155025 [(2,t155026),(4,t155027),(7,t155028)])
theorem t115010_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,3,0,10,6,2] [] [] t115010 = true := by
  dsimp only [t115010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155025_ok,t155026_ok,t155027_ok,t155028_ok]
  decide +kernel
def t115009 : CertTree := (.branch false t155021 [(2,t155022),(4,t155023),(8,t155024)])
theorem t115009_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,3,10,0,6,2] [] [] t115009 = true := by
  dsimp only [t115009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155021_ok,t155022_ok,t155023_ok,t155024_ok]
  decide +kernel
def t115008 : CertTree := (.branch false t155017 [(2,t155018),(7,t155019),(8,t155020)])
theorem t115008_ok : checkTreeNode 12 85 11 [4,1,0,7,10,9,3,0,0,6,2] [] [] t115008 = true := by
  dsimp only [t115008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155017_ok,t155018_ok,t155019_ok,t155020_ok]
  decide +kernel
def t115007 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t115007_ok : checkTreeNode 12 85 11 [4,1,10,7,0,9,3,0,0,6,2] [] [] t115007 = true := by
  decide +kernel
def t115006 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115006_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,3,0,0,6,2] [10] [] t115006 = true := by
  decide +kernel
def t115005 : CertTree := (.conflictDup 3 5 8 10)
theorem t115005_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,3,0,10,6,2] [] [] t115005 = true := by
  decide +kernel
def t115004 : CertTree := (.branch false t155013 [(2,t155014),(5,t155015),(8,t155016)])
theorem t115004_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,3,10,0,6,2] [] [] t115004 = true := by
  dsimp only [t115004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155013_ok,t155014_ok,t155015_ok,t155016_ok]
  decide +kernel
def t115003 : CertTree := (.branch false t155009 [(2,t155010),(7,t155011),(8,t155012)])
theorem t115003_ok : checkTreeNode 12 85 11 [4,1,0,7,9,10,3,0,0,6,2] [] [] t115003 = true := by
  dsimp only [t115003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155009_ok,t155010_ok,t155011_ok,t155012_ok]
  decide +kernel
def t115002 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t115002_ok : checkTreeNode 12 85 11 [4,1,10,7,9,0,3,0,0,6,2] [] [] t115002 = true := by
  decide +kernel
def t115001 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115001_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,3,0,0,6,2] [10] [] t115001 = true := by
  decide +kernel
def t114879 : CertTree := (.conflictDup 5 7 8 10)
theorem t114879_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,10,9,7,6,2] [] [] t114879 = true := by
  decide +kernel
def t114878 : CertTree := (.conflictDup 4 6 8 10)
theorem t114878_ok : checkTreeNode 12 85 11 [4,1,0,0,10,3,0,9,7,6,2] [] [] t114878 = true := by
  decide +kernel
def t114877 : CertTree := (.branch false t154911 [(2,t154912),(4,t154913),(6,t154914)])
theorem t114877_ok : checkTreeNode 12 85 11 [4,1,0,10,0,3,0,9,7,6,2] [] [] t114877 = true := by
  dsimp only [t114877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154911_ok,t154912_ok,t154913_ok,t154914_ok]
  decide +kernel
def t114876 : CertTree := (.conflictDup 0 3 8 11)
theorem t114876_ok : checkTreeNode 12 85 11 [4,1,10,0,0,3,0,9,7,6,2] [] [] t114876 = true := by
  decide +kernel
def t114875 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t114875_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,0,9,7,6,2] [10] [] t114875 = true := by
  decide +kernel
def t114874 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t114874_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,9,10,7,6,2] [] [] t114874 = true := by
  decide +kernel
def t114873 : CertTree := (.conflictDup 4 6 8 10)
theorem t114873_ok : checkTreeNode 12 85 11 [4,1,0,0,10,3,9,0,7,6,2] [] [] t114873 = true := by
  decide +kernel
def t114872 : CertTree := (.branch false t154907 [(2,t154908),(4,t154909),(7,t154910)])
theorem t114872_ok : checkTreeNode 12 85 11 [4,1,0,10,0,3,9,0,7,6,2] [] [] t114872 = true := by
  dsimp only [t114872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154907_ok,t154908_ok,t154909_ok,t154910_ok]
  decide +kernel
def t114871 : CertTree := (.conflictDup 0 3 8 11)
theorem t114871_ok : checkTreeNode 12 85 11 [4,1,10,0,0,3,9,0,7,6,2] [] [] t114871 = true := by
  decide +kernel
def t114870 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t114870_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,9,0,7,6,2] [10] [] t114870 = true := by
  decide +kernel
def t114869 : CertTree := (.branch false t154903 [(2,t154904),(4,t154905),(6,t154906)])
theorem t114869_ok : checkTreeNode 12 85 11 [4,1,0,9,0,3,0,10,7,6,2] [] [] t114869 = true := by
  dsimp only [t114869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154903_ok,t154904_ok,t154905_ok,t154906_ok]
  decide +kernel
def t114868 : CertTree := (.conflictDup 5 7 8 10)
theorem t114868_ok : checkTreeNode 12 85 11 [4,1,0,9,0,3,10,0,7,6,2] [] [] t114868 = true := by
  decide +kernel
def t114867 : CertTree := (.conflictDup 4 6 8 10)
theorem t114867_ok : checkTreeNode 12 85 11 [4,1,0,9,10,3,0,0,7,6,2] [] [] t114867 = true := by
  decide +kernel
def t114866 : CertTree := (.conflictDup 0 3 8 11)
theorem t114866_ok : checkTreeNode 12 85 11 [4,1,10,9,0,3,0,0,7,6,2] [] [] t114866 = true := by
  decide +kernel
def t114865 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114865_ok : checkTreeNode 12 85 11 [4,1,0,9,0,3,0,0,7,6,2] [10] [] t114865 = true := by
  decide +kernel
def t114864 : CertTree := (.conflictDup 6 8 8 11)
theorem t114864_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,10,7,9,6,2] [] [] t114864 = true := by
  decide +kernel
def t114863 : CertTree := (.branch false t154899 [(2,t154900),(3,t154901),(6,t154902)])
theorem t114863_ok : checkTreeNode 12 85 11 [4,1,0,0,10,3,0,7,9,6,2] [] [] t114863 = true := by
  dsimp only [t114863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154899_ok,t154900_ok,t154901_ok,t154902_ok]
  decide +kernel
def t114862 : CertTree := (.branch false t154895 [(2,t154896),(4,t154897),(6,t154898)])
theorem t114862_ok : checkTreeNode 12 85 11 [4,1,0,10,0,3,0,7,9,6,2] [] [] t114862 = true := by
  dsimp only [t114862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154895_ok,t154896_ok,t154897_ok,t154898_ok]
  decide +kernel
def t114861 : CertTree := (.conflictDup 0 3 8 10)
theorem t114861_ok : checkTreeNode 12 85 11 [4,1,10,0,0,3,0,7,9,6,2] [] [] t114861 = true := by
  decide +kernel
def t114860 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t114860_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,0,7,9,6,2] [10] [] t114860 = true := by
  decide +kernel
def t114859 : CertTree := (.conflictDup 6 8 8 10)
theorem t114859_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,9,7,10,6,2] [] [] t114859 = true := by
  decide +kernel
def t114858 : CertTree := (.branch false t154891 [(2,t154892),(3,t154893),(8,t154894)])
theorem t114858_ok : checkTreeNode 12 85 11 [4,1,0,0,10,3,9,7,0,6,2] [] [] t114858 = true := by
  dsimp only [t114858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154891_ok,t154892_ok,t154893_ok,t154894_ok]
  decide +kernel
def t114857 : CertTree := (.branch false t154887 [(2,t154888),(4,t154889),(8,t154890)])
theorem t114857_ok : checkTreeNode 12 85 11 [4,1,0,10,0,3,9,7,0,6,2] [] [] t114857 = true := by
  dsimp only [t114857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154887_ok,t154888_ok,t154889_ok,t154890_ok]
  decide +kernel
def t114856 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t114856_ok : checkTreeNode 12 85 11 [4,1,10,0,0,3,9,7,0,6,2] [] [] t114856 = true := by
  decide +kernel
def t114855 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t114855_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,9,7,0,6,2] [10] [] t114855 = true := by
  decide +kernel
def t114854 : CertTree := (.branch false t154883 [(2,t154884),(3,t154885),(6,t154886)])
theorem t114854_ok : checkTreeNode 12 85 11 [4,1,0,0,9,3,0,7,10,6,2] [] [] t114854 = true := by
  dsimp only [t114854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154883_ok,t154884_ok,t154885_ok,t154886_ok]
  decide +kernel
def t114853 : CertTree := (.branch false t154879 [(2,t154880),(3,t154881),(8,t154882)])
theorem t114853_ok : checkTreeNode 12 85 11 [4,1,0,0,9,3,10,7,0,6,2] [] [] t114853 = true := by
  dsimp only [t114853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154879_ok,t154880_ok,t154881_ok,t154882_ok]
  decide +kernel
def t114852 : CertTree := (.branch false t154875 [(2,t154876),(6,t154877),(8,t154878)])
theorem t114852_ok : checkTreeNode 12 85 11 [4,1,0,10,9,3,0,7,0,6,2] [] [] t114852 = true := by
  dsimp only [t114852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154875_ok,t154876_ok,t154877_ok,t154878_ok]
  decide +kernel
def t114851 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t114851_ok : checkTreeNode 12 85 11 [4,1,10,0,9,3,0,7,0,6,2] [] [] t114851 = true := by
  decide +kernel
def t114850 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114850_ok : checkTreeNode 12 85 11 [4,1,0,0,9,3,0,7,0,6,2] [10] [] t114850 = true := by
  decide +kernel
def t114849 : CertTree := (.branch false t154871 [(2,t154872),(4,t154873),(6,t154874)])
theorem t114849_ok : checkTreeNode 12 85 11 [4,1,0,9,0,3,0,7,10,6,2] [] [] t114849 = true := by
  dsimp only [t114849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154871_ok,t154872_ok,t154873_ok,t154874_ok]
  decide +kernel
def t114848 : CertTree := (.branch false t154867 [(2,t154868),(4,t154869),(8,t154870)])
theorem t114848_ok : checkTreeNode 12 85 11 [4,1,0,9,0,3,10,7,0,6,2] [] [] t114848 = true := by
  dsimp only [t114848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154867_ok,t154868_ok,t154869_ok,t154870_ok]
  decide +kernel
def t114847 : CertTree := (.branch false t154863 [(2,t154864),(6,t154865),(8,t154866)])
theorem t114847_ok : checkTreeNode 12 85 11 [4,1,0,9,10,3,0,7,0,6,2] [] [] t114847 = true := by
  dsimp only [t114847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154863_ok,t154864_ok,t154865_ok,t154866_ok]
  decide +kernel
def t114846 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t114846_ok : checkTreeNode 12 85 11 [4,1,10,9,0,3,0,7,0,6,2] [] [] t114846 = true := by
  decide +kernel
def t114845 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114845_ok : checkTreeNode 12 85 11 [4,1,0,9,0,3,0,7,0,6,2] [10] [] t114845 = true := by
  decide +kernel
def t114844 : CertTree := (.branch false t154858 [(3,t154859),(4,t154860),(6,t154861),(8,t154862)])
theorem t114844_ok : checkTreeNode 12 85 11 [4,1,9,0,0,3,0,7,0,6,2] [] [] t114844 = true := by
  dsimp only [t114844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154858_ok,t154859_ok,t154860_ok,t154861_ok,t154862_ok]
  decide +kernel
def t75812 : CertTree := (.branch false t115016 [(2,t115017),(4,t115018),(5,t115019),(7,t115020)])
theorem t75812_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,3,0,9,6,2] [] [] t75812 = true := by
  dsimp only [t75812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115016_ok,t115017_ok,t115018_ok,t115019_ok,t115020_ok]
  decide +kernel
def t75811 : CertTree := (.branch false t115011 [(2,t115012),(4,t115013),(5,t115014),(8,t115015)])
theorem t75811_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,3,9,0,6,2] [] [] t75811 = true := by
  dsimp only [t75811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115011_ok,t115012_ok,t115013_ok,t115014_ok,t115015_ok]
  decide +kernel
def t75810 : CertTree := (.branch false t115006 [(2,t115007),(4,t115008),(7,t115009),(8,t115010)])
theorem t75810_ok : checkTreeNode 12 85 10 [4,1,0,7,0,9,3,0,0,6,2] [] [] t75810 = true := by
  dsimp only [t75810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115006_ok,t115007_ok,t115008_ok,t115009_ok,t115010_ok]
  decide +kernel
def t75809 : CertTree := (.branch false t115001 [(2,t115002),(5,t115003),(7,t115004),(8,t115005)])
theorem t75809_ok : checkTreeNode 12 85 10 [4,1,0,7,9,0,3,0,0,6,2] [] [] t75809 = true := by
  dsimp only [t75809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115001_ok,t115002_ok,t115003_ok,t115004_ok,t115005_ok]
  decide +kernel
def t75808 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t75808_ok : checkTreeNode 12 85 10 [4,1,9,7,0,0,3,0,0,6,2] [] [] t75808 = true := by
  decide +kernel
def t75807 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75807_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,3,0,0,6,2] [9] [] t75807 = true := by
  decide +kernel
def t75678 : CertTree := (.branch false t114875 [(2,t114876),(3,t114877),(4,t114878),(6,t114879)])
theorem t75678_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,0,9,7,6,2] [] [] t75678 = true := by
  dsimp only [t75678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114875_ok,t114876_ok,t114877_ok,t114878_ok,t114879_ok]
  decide +kernel
def t75677 : CertTree := (.branch false t114870 [(2,t114871),(3,t114872),(4,t114873),(7,t114874)])
theorem t75677_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,9,0,7,6,2] [] [] t75677 = true := by
  dsimp only [t75677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114870_ok,t114871_ok,t114872_ok,t114873_ok,t114874_ok]
  decide +kernel
def t75676 : CertTree := (.dual 2 [(1,p 0x133c739858e18c4)] [])
theorem t75676_ok : checkTreeNode 12 85 10 [4,1,0,0,9,3,0,0,7,6,2] [] [] t75676 = true := by
  decide +kernel
def t75675 : CertTree := (.branch false t114865 [(2,t114866),(4,t114867),(6,t114868),(7,t114869)])
theorem t75675_ok : checkTreeNode 12 85 10 [4,1,0,9,0,3,0,0,7,6,2] [] [] t75675 = true := by
  dsimp only [t75675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114865_ok,t114866_ok,t114867_ok,t114868_ok,t114869_ok]
  decide +kernel
def t75674 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t75674_ok : checkTreeNode 12 85 10 [4,1,9,0,0,3,0,0,7,6,2] [] [] t75674 = true := by
  decide +kernel
def t75673 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t75673_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,0,0,7,6,2] [9] [] t75673 = true := by
  decide +kernel
def t75672 : CertTree := (.branch false t114860 [(2,t114861),(3,t114862),(4,t114863),(6,t114864)])
theorem t75672_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,0,7,9,6,2] [] [] t75672 = true := by
  dsimp only [t75672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114860_ok,t114861_ok,t114862_ok,t114863_ok,t114864_ok]
  decide +kernel
def t75671 : CertTree := (.branch false t114855 [(2,t114856),(3,t114857),(4,t114858),(8,t114859)])
theorem t75671_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,9,7,0,6,2] [] [] t75671 = true := by
  dsimp only [t75671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114855_ok,t114856_ok,t114857_ok,t114858_ok,t114859_ok]
  decide +kernel
def t75670 : CertTree := (.branch false t114850 [(2,t114851),(3,t114852),(6,t114853),(8,t114854)])
theorem t75670_ok : checkTreeNode 12 85 10 [4,1,0,0,9,3,0,7,0,6,2] [] [] t75670 = true := by
  dsimp only [t75670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114850_ok,t114851_ok,t114852_ok,t114853_ok,t114854_ok]
  decide +kernel
def t75669 : CertTree := (.branch false t114845 [(2,t114846),(4,t114847),(6,t114848),(8,t114849)])
theorem t75669_ok : checkTreeNode 12 85 10 [4,1,0,9,0,3,0,7,0,6,2] [] [] t75669 = true := by
  dsimp only [t75669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114845_ok,t114846_ok,t114847_ok,t114848_ok,t114849_ok]
  decide +kernel
def t75668 : CertTree := (.advance 1 3 t114844)
theorem t75668_ok : checkTreeNode 12 85 10 [4,1,9,0,0,3,0,7,0,6,2] [] [] t75668 = true := by
  dsimp only [t75668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114844_ok]
  decide +kernel
def t75667 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t75667_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,0,7,0,6,2] [9] [] t75667 = true := by
  decide +kernel
def t40867 : CertTree := (.branch false t75807 [(2,t75808),(4,t75809),(5,t75810),(7,t75811),(8,t75812)])
theorem t40867_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,3,0,0,6,2] [] [] t40867 = true := by
  dsimp only [t40867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75807_ok,t75808_ok,t75809_ok,t75810_ok,t75811_ok,t75812_ok]
  decide +kernel
def t40751 : CertTree := (.branch false t75673 [(2,t75674),(3,t75675),(4,t75676),(6,t75677),(7,t75678)])
theorem t40751_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,0,7,6,2] [] [] t40751 = true := by
  dsimp only [t40751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75673_ok,t75674_ok,t75675_ok,t75676_ok,t75677_ok,t75678_ok]
  decide +kernel
def t40750 : CertTree := (.branch false t75667 [(2,t75668),(3,t75669),(4,t75670),(6,t75671),(8,t75672)])
theorem t40750_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,7,0,6,2] [] [] t40750 = true := by
  dsimp only [t40750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75667_ok,t75668_ok,t75669_ok,t75670_ok,t75671_ok,t75672_ok]
  decide +kernel
def t20071 : CertTree := (.advance 9 11 t40867)
theorem t20071_ok : checkTreeNode 12 85 8 [4,1,0,7,0,0,3,0,0,6,2] [] [] t20071 = true := by
  dsimp only [t20071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40867_ok]
  decide +kernel
def t20070 : CertTree := (.conflictDup 1 3 9 11)
theorem t20070_ok : checkTreeNode 12 85 8 [4,1,7,0,0,0,3,0,0,6,2] [] [] t20070 = true := by
  decide +kernel
def t20069 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t20069_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,3,0,0,6,2] [7] [] t20069 = true := by
  decide +kernel
def t20019 : CertTree := (.advance 9 11 t40751)
theorem t20019_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,0,7,6,2] [] [] t20019 = true := by
  dsimp only [t20019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40751_ok]
  decide +kernel
def t20018 : CertTree := (.advance 9 11 t40750)
theorem t20018_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,7,0,6,2] [] [] t20018 = true := by
  dsimp only [t20018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40750_ok]
  decide +kernel
end Pure12L85
