import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206294 : CertTree := (.conflictDup 3 5 7 9)
theorem t206294_ok : checkTreeNode 12 85 15 [1,5,0,13,4,11,8,14,3,7,2] [] [] t206294 = true := by
  decide +kernel
def t206293 : CertTree := (.conflictDup 1 3 5 7)
theorem t206293_ok : checkTreeNode 12 85 15 [1,5,14,13,4,11,8,0,3,7,2] [] [] t206293 = true := by
  decide +kernel
def t206292 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206292_ok : checkTreeNode 12 85 15 [1,5,0,13,4,11,8,0,3,7,2] [14] [] t206292 = true := by
  decide +kernel
def t206291 : CertTree := (.conflictDup 4 6 7 9)
theorem t206291_ok : checkTreeNode 12 85 15 [1,5,0,11,4,13,8,14,3,7,2] [] [] t206291 = true := by
  decide +kernel
def t206290 : CertTree := (.conflictDup 2 4 4 7)
theorem t206290_ok : checkTreeNode 12 85 15 [1,5,14,11,4,13,8,0,3,7,2] [] [] t206290 = true := by
  decide +kernel
def t206289 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206289_ok : checkTreeNode 12 85 15 [1,5,0,11,4,13,8,0,3,7,2] [14] [] t206289 = true := by
  decide +kernel
def t206288 : CertTree := (.conflictDup 2 4 7 10)
theorem t206288_ok : checkTreeNode 12 85 15 [1,5,13,11,4,0,8,14,3,7,2] [] [] t206288 = true := by
  decide +kernel
def t206287 : CertTree := (.conflictDup 1 3 4 6)
theorem t206287_ok : checkTreeNode 12 85 15 [1,5,13,11,4,14,8,0,3,7,2] [] [] t206287 = true := by
  decide +kernel
def t206286 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206286_ok : checkTreeNode 12 85 15 [1,5,13,11,4,0,8,0,3,7,2] [14] [] t206286 = true := by
  decide +kernel
def t196868 : CertTree := (.conflictDup 4 7 7 10)
theorem t196868_ok : checkTreeNode 12 85 14 [1,5,0,0,4,11,8,13,3,7,2] [] [] t196868 = true := by
  decide +kernel
def t196867 : CertTree := (.branch false t206292 [(2,t206293),(7,t206294)])
theorem t196867_ok : checkTreeNode 12 85 14 [1,5,0,13,4,11,8,0,3,7,2] [] [] t196867 = true := by
  dsimp only [t196867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206292_ok,t206293_ok,t206294_ok]
  decide +kernel
def t196866 : CertTree := (.conflictDup 0 3 5 7)
theorem t196866_ok : checkTreeNode 12 85 14 [1,5,13,0,4,11,8,0,3,7,2] [] [] t196866 = true := by
  decide +kernel
def t196865 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t196865_ok : checkTreeNode 12 85 14 [1,5,0,0,4,11,8,0,3,7,2] [13] [] t196865 = true := by
  decide +kernel
def t196864 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t196864_ok : checkTreeNode 12 85 14 [1,5,0,11,4,0,8,13,3,7,2] [] [] t196864 = true := by
  decide +kernel
def t196863 : CertTree := (.branch false t206289 [(2,t206290),(7,t206291)])
theorem t196863_ok : checkTreeNode 12 85 14 [1,5,0,11,4,13,8,0,3,7,2] [] [] t196863 = true := by
  dsimp only [t196863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206289_ok,t206290_ok,t206291_ok]
  decide +kernel
def t196862 : CertTree := (.branch false t206286 [(5,t206287),(7,t206288)])
theorem t196862_ok : checkTreeNode 12 85 14 [1,5,13,11,4,0,8,0,3,7,2] [] [] t196862 = true := by
  dsimp only [t196862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206286_ok,t206287_ok,t206288_ok]
  decide +kernel
def t196861 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196861_ok : checkTreeNode 12 85 14 [1,5,0,11,4,0,8,0,3,7,2] [13] [] t196861 = true := by
  decide +kernel
def t176856 : CertTree := (.conflictDup 4 7 7 10)
theorem t176856_ok : checkTreeNode 12 85 13 [1,0,5,0,4,10,7,12,3,6,2] [] [] t176856 = true := by
  decide +kernel
def t176855 : CertTree := (.conflictDup 2 4 5 7)
theorem t176855_ok : checkTreeNode 12 85 13 [1,0,5,12,4,10,7,0,3,6,2] [] [] t176855 = true := by
  decide +kernel
def t176854 : CertTree := (.conflictDup 1 3 5 7)
theorem t176854_ok : checkTreeNode 12 85 13 [1,12,5,0,4,10,7,0,3,6,2] [] [] t176854 = true := by
  decide +kernel
def t176853 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176853_ok : checkTreeNode 12 85 13 [1,0,5,0,4,10,7,0,3,6,2] [12] [] t176853 = true := by
  decide +kernel
def t176852 : CertTree := (.branch false t196865 [(2,t196866),(3,t196867),(7,t196868)])
theorem t176852_ok : checkTreeNode 12 85 13 [1,5,0,0,4,11,8,0,3,7,2] [] [] t176852 = true := by
  dsimp only [t176852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196865_ok,t196866_ok,t196867_ok,t196868_ok]
  decide +kernel
def t176851 : CertTree := (.branch false t196861 [(2,t196862),(5,t196863),(7,t196864)])
theorem t176851_ok : checkTreeNode 12 85 13 [1,5,0,11,4,0,8,0,3,7,2] [] [] t176851 = true := by
  dsimp only [t176851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196861_ok,t196862_ok,t196863_ok,t196864_ok]
  decide +kernel
def t143637 : CertTree := (.branch false t176853 [(1,t176854),(3,t176855),(7,t176856)])
theorem t143637_ok : checkTreeNode 12 85 12 [1,0,5,0,4,10,7,0,3,6,2] [] [] t143637 = true := by
  dsimp only [t143637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176853_ok,t176854_ok,t176855_ok,t176856_ok]
  decide +kernel
def t143636 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t143636_ok : checkTreeNode 12 85 12 [1,5,0,0,4,0,8,11,3,7,2] [] [] t143636 = true := by
  decide +kernel
def t143635 : CertTree := (.advance 8 11 t176852)
theorem t143635_ok : checkTreeNode 12 85 12 [1,5,0,0,4,11,8,0,3,7,2] [] [] t143635 = true := by
  dsimp only [t143635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176852_ok]
  decide +kernel
def t143634 : CertTree := (.advance 8 11 t176851)
theorem t143634_ok : checkTreeNode 12 85 12 [1,5,0,11,4,0,8,0,3,7,2] [] [] t143634 = true := by
  dsimp only [t143634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176851_ok]
  decide +kernel
def t143633 : CertTree := (.dual 4 [(1,p 0x4a103c63142908),(1,p 0x1284063182908)] [])
theorem t143633_ok : checkTreeNode 12 85 12 [1,5,11,0,4,0,8,0,3,7,2] [] [] t143633 = true := by
  decide +kernel
def t143632 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t143632_ok : checkTreeNode 12 85 12 [1,5,0,0,4,0,8,0,3,7,2] [11] [] t143632 = true := by
  decide +kernel
def t143631 : CertTree := (.conflictDup 3 5 9 11)
theorem t143631_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,0,7,3,11,2] [] [] t143631 = true := by
  decide +kernel
def t143630 : CertTree := (.conflictDup 3 6 6 9)
theorem t143630_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,11,7,3,0,2] [] [] t143630 = true := by
  decide +kernel
def t143629 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t143629_ok : checkTreeNode 12 85 12 [1,5,11,9,4,8,0,7,3,0,2] [] [] t143629 = true := by
  decide +kernel
def t143628 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143628_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,0,7,3,0,2] [11] [] t143628 = true := by
  decide +kernel
def t143627 : CertTree := (.conflictDup 1 3 8 10)
theorem t143627_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,0,7,3,11,2] [] [] t143627 = true := by
  decide +kernel
def t143626 : CertTree := (.dual 5000 [(357,p 0x172d4916a40b51c78c41852082902),(536,p 0x5cb5242908)] [])
theorem t143626_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,11,7,3,0,2] [] [] t143626 = true := by
  decide +kernel
def t143625 : CertTree := (.conflictDup 0 3 3 5)
theorem t143625_ok : checkTreeNode 12 85 12 [1,5,9,11,4,8,0,7,3,0,2] [] [] t143625 = true := by
  decide +kernel
def t143624 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143624_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,0,7,3,0,2] [11] [] t143624 = true := by
  decide +kernel
def t143623 : CertTree := (.conflictDup 4 6 9 11)
theorem t143623_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,0,7,3,11,2] [] [] t143623 = true := by
  decide +kernel
def t143622 : CertTree := (.conflictDup 3 6 6 9)
theorem t143622_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,11,7,3,0,2] [] [] t143622 = true := by
  decide +kernel
def t143621 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t143621_ok : checkTreeNode 12 85 12 [1,5,11,8,4,9,0,7,3,0,2] [] [] t143621 = true := by
  decide +kernel
def t143620 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143620_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,0,7,3,0,2] [11] [] t143620 = true := by
  decide +kernel
def t104523 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104523_ok : checkTreeNode 12 85 11 [1,0,5,0,4,0,7,10,3,6,2] [] [] t104523 = true := by
  decide +kernel
def t104522 : CertTree := (.advance 8 11 t143637)
theorem t104522_ok : checkTreeNode 12 85 11 [1,0,5,0,4,10,7,0,3,6,2] [] [] t104522 = true := by
  dsimp only [t104522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143637_ok]
  decide +kernel
def t104521 : CertTree := (.dual 10001 [(833,p 0x2e5a0e3c7314398818c3162882),(834,p 0x1521071e398a18c40e1882)] [])
theorem t104521_ok : checkTreeNode 12 85 11 [1,0,5,10,4,0,7,0,3,6,2] [] [] t104521 = true := by
  decide +kernel
def t104520 : CertTree := (.conflictDup 0 2 8 11)
theorem t104520_ok : checkTreeNode 12 85 11 [1,10,5,0,4,0,7,0,3,6,2] [] [] t104520 = true := by
  decide +kernel
def t104519 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t104519_ok : checkTreeNode 12 85 11 [1,0,5,0,4,0,7,0,3,6,2] [10] [] t104519 = true := by
  decide +kernel
def t104518 : CertTree := (.conflictDup 0 3 9 11)
theorem t104518_ok : checkTreeNode 12 85 11 [1,6,5,0,4,9,8,0,3,10,2] [] [] t104518 = true := by
  decide +kernel
def t104517 : CertTree := (.conflictDup 4 6 7 9)
theorem t104517_ok : checkTreeNode 12 85 11 [1,6,5,0,4,9,8,10,3,0,2] [] [] t104517 = true := by
  decide +kernel
def t104516 : CertTree := (.conflictDup 1 4 4 7)
theorem t104516_ok : checkTreeNode 12 85 11 [1,6,5,10,4,9,8,0,3,0,2] [] [] t104516 = true := by
  decide +kernel
def t104515 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104515_ok : checkTreeNode 12 85 11 [1,6,5,0,4,9,8,0,3,0,2] [10] [] t104515 = true := by
  decide +kernel
def t104514 : CertTree := (.branch false t143632 [(2,t143633),(3,t143634),(5,t143635),(7,t143636)])
theorem t104514_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,8,0,3,7,2] [] [] t104514 = true := by
  dsimp only [t104514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143632_ok,t143633_ok,t143634_ok,t143635_ok,t143636_ok]
  decide +kernel
def t104513 : CertTree := (.branch false t143628 [(2,t143629),(6,t143630),(9,t143631)])
theorem t104513_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,0,7,3,0,2] [] [] t104513 = true := by
  dsimp only [t104513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143628_ok,t143629_ok,t143630_ok,t143631_ok]
  decide +kernel
def t104512 : CertTree := (.branch false t143624 [(3,t143625),(6,t143626),(9,t143627)])
theorem t104512_ok : checkTreeNode 12 85 11 [1,5,9,0,4,8,0,7,3,0,2] [] [] t104512 = true := by
  dsimp only [t104512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143624_ok,t143625_ok,t143626_ok,t143627_ok]
  decide +kernel
def t104511 : CertTree := (.branch false t143620 [(2,t143621),(6,t143622),(9,t143623)])
theorem t104511_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,0,7,3,0,2] [] [] t104511 = true := by
  dsimp only [t104511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143620_ok,t143621_ok,t143622_ok,t143623_ok]
  decide +kernel
def t104510 : CertTree := (.conflictDup 4 6 9 11)
theorem t104510_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,7,0,3,10,2] [] [] t104510 = true := by
  decide +kernel
def t104509 : CertTree := (.conflictDup 3 5 7 9)
theorem t104509_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,7,10,3,0,2] [] [] t104509 = true := by
  decide +kernel
def t104508 : CertTree := (.conflictDup 1 3 5 7)
theorem t104508_ok : checkTreeNode 12 85 11 [1,5,10,9,4,8,7,0,3,0,2] [] [] t104508 = true := by
  decide +kernel
def t104507 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104507_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,7,0,3,0,2] [10] [] t104507 = true := by
  decide +kernel
def t104506 : CertTree := (.conflictDup 3 5 9 11)
theorem t104506_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,7,0,3,10,2] [] [] t104506 = true := by
  decide +kernel
def t104505 : CertTree := (.conflictDup 4 6 7 9)
theorem t104505_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,7,10,3,0,2] [] [] t104505 = true := by
  decide +kernel
def t104504 : CertTree := (.conflictDup 0 3 5 7)
theorem t104504_ok : checkTreeNode 12 85 11 [1,5,10,8,4,9,7,0,3,0,2] [] [] t104504 = true := by
  decide +kernel
def t104503 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104503_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,7,0,3,0,2] [10] [] t104503 = true := by
  decide +kernel
def t104502 : CertTree := (.conflictDup 5 7 8 11)
theorem t104502_ok : checkTreeNode 12 85 11 [1,5,0,9,4,7,8,0,3,10,2] [] [] t104502 = true := by
  decide +kernel
def t104501 : CertTree := (.conflictDup 3 5 7 9)
theorem t104501_ok : checkTreeNode 12 85 11 [1,5,0,9,4,7,8,10,3,0,2] [] [] t104501 = true := by
  decide +kernel
def t104500 : CertTree := (.conflictDup 1 3 5 7)
theorem t104500_ok : checkTreeNode 12 85 11 [1,5,10,9,4,7,8,0,3,0,2] [] [] t104500 = true := by
  decide +kernel
def t104499 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104499_ok : checkTreeNode 12 85 11 [1,5,0,9,4,7,8,0,3,0,2] [10] [] t104499 = true := by
  decide +kernel
def t104498 : CertTree := (.conflictDup 3 5 9 11)
theorem t104498_ok : checkTreeNode 12 85 11 [1,5,0,8,4,7,9,0,3,10,2] [] [] t104498 = true := by
  decide +kernel
def t104497 : CertTree := (.conflictDup 3 6 6 8)
theorem t104497_ok : checkTreeNode 12 85 11 [1,5,0,8,4,7,9,10,3,0,2] [] [] t104497 = true := by
  decide +kernel
def t104496 : CertTree := (.conflictDup 0 3 5 7)
theorem t104496_ok : checkTreeNode 12 85 11 [1,5,10,8,4,7,9,0,3,0,2] [] [] t104496 = true := by
  decide +kernel
def t104495 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104495_ok : checkTreeNode 12 85 11 [1,5,0,8,4,7,9,0,3,0,2] [10] [] t104495 = true := by
  decide +kernel
def t104494 : CertTree := (.conflictDup 7 9 9 11)
theorem t104494_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,0,9,3,10,2] [] [] t104494 = true := by
  decide +kernel
def t104493 : CertTree := (.dual 10002 [(654,p 0x172d4916a40b51c78c41852082902),(94,p 0x172d4916a40b51c78a41852082902),(934,p 0x5cb5242908),(94,p 0x2e5292)] [])
theorem t104493_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,10,9,3,0,2] [] [] t104493 = true := by
  decide +kernel
def t104492 : CertTree := (.conflictDup 0 3 3 5)
theorem t104492_ok : checkTreeNode 12 85 11 [1,5,8,10,4,7,0,9,3,0,2] [] [] t104492 = true := by
  decide +kernel
def t104491 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t104491_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,0,9,3,0,2] [10] [] t104491 = true := by
  decide +kernel
def t104490 : CertTree := (.conflictDup 1 3 8 10)
theorem t104490_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,9,0,3,10,2] [] [] t104490 = true := by
  decide +kernel
def t104489 : CertTree := (.conflictDup 1 3 7 9)
theorem t104489_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,9,10,3,0,2] [] [] t104489 = true := by
  decide +kernel
def t104488 : CertTree := (.conflictDup 0 3 3 5)
theorem t104488_ok : checkTreeNode 12 85 11 [1,5,8,10,4,7,9,0,3,0,2] [] [] t104488 = true := by
  decide +kernel
def t104487 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104487_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,9,0,3,0,2] [10] [] t104487 = true := by
  decide +kernel
def t104486 : CertTree := (.conflictDup 4 6 8 10)
theorem t104486_ok : checkTreeNode 12 85 11 [1,5,0,7,4,9,8,0,3,10,2] [] [] t104486 = true := by
  decide +kernel
def t104485 : CertTree := (.conflictDup 4 6 7 9)
theorem t104485_ok : checkTreeNode 12 85 11 [1,5,0,7,4,9,8,10,3,0,2] [] [] t104485 = true := by
  decide +kernel
def t104484 : CertTree := (.conflictDup 2 4 5 7)
theorem t104484_ok : checkTreeNode 12 85 11 [1,5,10,7,4,9,8,0,3,0,2] [] [] t104484 = true := by
  decide +kernel
def t104483 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104483_ok : checkTreeNode 12 85 11 [1,5,0,7,4,9,8,0,3,0,2] [10] [] t104483 = true := by
  decide +kernel
def t104482 : CertTree := (.conflictDup 4 6 9 11)
theorem t104482_ok : checkTreeNode 12 85 11 [1,5,0,7,4,8,9,0,3,10,2] [] [] t104482 = true := by
  decide +kernel
def t104481 : CertTree := (.conflictDup 3 6 6 8)
theorem t104481_ok : checkTreeNode 12 85 11 [1,5,0,7,4,8,9,10,3,0,2] [] [] t104481 = true := by
  decide +kernel
def t104480 : CertTree := (.conflictDup 2 4 5 7)
theorem t104480_ok : checkTreeNode 12 85 11 [1,5,10,7,4,8,9,0,3,0,2] [] [] t104480 = true := by
  decide +kernel
def t104479 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104479_ok : checkTreeNode 12 85 11 [1,5,0,7,4,8,9,0,3,0,2] [10] [] t104479 = true := by
  decide +kernel
def t66702 : CertTree := (.branch false t104519 [(1,t104520),(3,t104521),(5,t104522),(7,t104523)])
theorem t66702_ok : checkTreeNode 12 85 10 [1,0,5,0,4,0,7,0,3,6,2] [] [] t66702 = true := by
  dsimp only [t66702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104519_ok,t104520_ok,t104521_ok,t104522_ok,t104523_ok]
  decide +kernel
def t66701 : CertTree := (.conflictDup 1 3 8 10)
theorem t66701_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,6,0,3,9,2] [] [] t66701 = true := by
  decide +kernel
def t66700 : CertTree := (.conflictDup 1 3 7 9)
theorem t66700_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,6,9,3,0,2] [] [] t66700 = true := by
  decide +kernel
def t66699 : CertTree := (.conflictDup 0 3 4 6)
theorem t66699_ok : checkTreeNode 12 85 10 [1,7,5,0,4,9,6,0,3,0,2] [] [] t66699 = true := by
  decide +kernel
def t66698 : CertTree := (.conflictDup 0 3 3 5)
theorem t66698_ok : checkTreeNode 12 85 10 [1,7,5,9,4,0,6,0,3,0,2] [] [] t66698 = true := by
  decide +kernel
def t66697 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66697_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,6,0,3,0,2] [9] [] t66697 = true := by
  decide +kernel
def t66696 : CertTree := (.conflictDup 1 3 8 10)
theorem t66696_ok : checkTreeNode 12 85 10 [1,7,5,0,4,6,0,0,3,9,2] [] [] t66696 = true := by
  decide +kernel
def t66695 : CertTree := (.conflictDup 1 3 7 9)
theorem t66695_ok : checkTreeNode 12 85 10 [1,7,5,0,4,6,0,9,3,0,2] [] [] t66695 = true := by
  decide +kernel
def t66694 : CertTree := (.dual 16 [(1,p 0xb96a4972d0712830941478e41862083102),(2,p 0xb96a4894202108)] [])
theorem t66694_ok : checkTreeNode 12 85 10 [1,7,5,0,4,6,9,0,3,0,2] [] [] t66694 = true := by
  decide +kernel
def t66693 : CertTree := (.conflictDup 0 3 3 5)
theorem t66693_ok : checkTreeNode 12 85 10 [1,7,5,9,4,6,0,0,3,0,2] [] [] t66693 = true := by
  decide +kernel
def t66692 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66692_ok : checkTreeNode 12 85 10 [1,7,5,0,4,6,0,0,3,0,2] [9] [] t66692 = true := by
  decide +kernel
def t66691 : CertTree := (.conflictDup 1 3 9 11)
theorem t66691_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,8,0,3,9,2] [] [] t66691 = true := by
  decide +kernel
def t66690 : CertTree := (.conflictDup 0 3 7 9)
theorem t66690_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,8,9,3,0,2] [] [] t66690 = true := by
  decide +kernel
def t66689 : CertTree := (.branch false t104515 [(3,t104516),(7,t104517),(9,t104518)])
theorem t66689_ok : checkTreeNode 12 85 10 [1,6,5,0,4,9,8,0,3,0,2] [] [] t66689 = true := by
  dsimp only [t66689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104515_ok,t104516_ok,t104517_ok,t104518_ok]
  decide +kernel
def t66688 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66688_ok : checkTreeNode 12 85 10 [1,6,5,9,4,0,8,0,3,0,2] [] [] t66688 = true := by
  decide +kernel
def t66687 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66687_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,8,0,3,0,2] [9] [] t66687 = true := by
  decide +kernel
def t66686 : CertTree := (.advance 8 10 t104514)
theorem t66686_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,8,0,3,7,2] [] [] t66686 = true := by
  dsimp only [t66686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104514_ok]
  decide +kernel
def t66685 : CertTree := (.conflictDup 4 6 8 10)
theorem t66685_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,7,3,9,2] [] [] t66685 = true := by
  decide +kernel
def t66684 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66684_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,9,7,3,0,2] [] [] t66684 = true := by
  decide +kernel
def t66683 : CertTree := (.advance 7 9 t104513)
theorem t66683_ok : checkTreeNode 12 85 10 [1,5,0,9,4,8,0,7,3,0,2] [] [] t66683 = true := by
  dsimp only [t66683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104513_ok]
  decide +kernel
def t66682 : CertTree := (.advance 7 9 t104512)
theorem t66682_ok : checkTreeNode 12 85 10 [1,5,9,0,4,8,0,7,3,0,2] [] [] t66682 = true := by
  dsimp only [t66682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104512_ok]
  decide +kernel
def t66681 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t66681_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,7,3,0,2] [9] [] t66681 = true := by
  decide +kernel
def t66680 : CertTree := (.conflictDup 3 5 8 10)
theorem t66680_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,0,7,3,9,2] [] [] t66680 = true := by
  decide +kernel
def t66679 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66679_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,9,7,3,0,2] [] [] t66679 = true := by
  decide +kernel
def t66678 : CertTree := (.advance 7 9 t104511)
theorem t66678_ok : checkTreeNode 12 85 10 [1,5,0,8,4,9,0,7,3,0,2] [] [] t66678 = true := by
  dsimp only [t66678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104511_ok]
  decide +kernel
def t66677 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t66677_ok : checkTreeNode 12 85 10 [1,5,9,8,4,0,0,7,3,0,2] [] [] t66677 = true := by
  decide +kernel
def t66676 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t66676_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,0,7,3,0,2] [9] [] t66676 = true := by
  decide +kernel
def t66675 : CertTree := (.conflictDup 0 3 8 11)
theorem t66675_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,0,7,3,9,2] [] [] t66675 = true := by
  decide +kernel
def t66674 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t66674_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,9,7,3,0,2] [] [] t66674 = true := by
  decide +kernel
def t66673 : CertTree := (.conflictDup 1 3 4 6)
theorem t66673_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,0,7,3,0,2] [] [] t66673 = true := by
  decide +kernel
def t66672 : CertTree := (.conflictDup 1 3 3 5)
theorem t66672_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,0,7,3,0,2] [] [] t66672 = true := by
  decide +kernel
def t66671 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t66671_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,0,7,3,0,2] [9] [] t66671 = true := by
  decide +kernel
def t66670 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t66670_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,7,9,3,8,2] [] [] t66670 = true := by
  decide +kernel
def t66669 : CertTree := (.conflictDup 4 6 8 11)
theorem t66669_ok : checkTreeNode 12 85 10 [1,5,0,0,4,9,7,0,3,8,2] [] [] t66669 = true := by
  decide +kernel
def t66668 : CertTree := (.conflictDup 3 5 8 11)
theorem t66668_ok : checkTreeNode 12 85 10 [1,5,0,9,4,0,7,0,3,8,2] [] [] t66668 = true := by
  decide +kernel
def t66667 : CertTree := (.dual 2 [(1,p 0x4a103463142908)] [])
theorem t66667_ok : checkTreeNode 12 85 10 [1,5,9,0,4,0,7,0,3,8,2] [] [] t66667 = true := by
  decide +kernel
def t66666 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t66666_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,7,0,3,8,2] [9] [] t66666 = true := by
  decide +kernel
def t66665 : CertTree := (.conflictDup 4 6 8 10)
theorem t66665_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,7,0,3,9,2] [] [] t66665 = true := by
  decide +kernel
def t66664 : CertTree := (.conflictDup 4 6 7 9)
theorem t66664_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,7,9,3,0,2] [] [] t66664 = true := by
  decide +kernel
def t66663 : CertTree := (.branch false t104507 [(2,t104508),(7,t104509),(9,t104510)])
theorem t66663_ok : checkTreeNode 12 85 10 [1,5,0,9,4,8,7,0,3,0,2] [] [] t66663 = true := by
  dsimp only [t66663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104507_ok,t104508_ok,t104509_ok,t104510_ok]
  decide +kernel
def t66662 : CertTree := (.conflictDup 0 3 5 7)
theorem t66662_ok : checkTreeNode 12 85 10 [1,5,9,0,4,8,7,0,3,0,2] [] [] t66662 = true := by
  decide +kernel
def t66661 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66661_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,7,0,3,0,2] [9] [] t66661 = true := by
  decide +kernel
def t66660 : CertTree := (.conflictDup 3 5 8 10)
theorem t66660_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,7,0,3,9,2] [] [] t66660 = true := by
  decide +kernel
def t66659 : CertTree := (.conflictDup 3 5 7 9)
theorem t66659_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,7,9,3,0,2] [] [] t66659 = true := by
  decide +kernel
def t66658 : CertTree := (.branch false t104503 [(2,t104504),(7,t104505),(9,t104506)])
theorem t66658_ok : checkTreeNode 12 85 10 [1,5,0,8,4,9,7,0,3,0,2] [] [] t66658 = true := by
  dsimp only [t66658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104503_ok,t104504_ok,t104505_ok,t104506_ok]
  decide +kernel
def t66657 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66657_ok : checkTreeNode 12 85 10 [1,5,9,8,4,0,7,0,3,0,2] [] [] t66657 = true := by
  decide +kernel
def t66656 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66656_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,7,0,3,0,2] [9] [] t66656 = true := by
  decide +kernel
def t66655 : CertTree := (.conflictDup 0 3 8 11)
theorem t66655_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,0,3,9,2] [] [] t66655 = true := by
  decide +kernel
def t66654 : CertTree := (.dual 10002 [(909,p 0xb96a48b5205a8e4c931468a41852082902),(455,p 0x172d4916a40f1cc5162906)] [])
theorem t66654_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,9,3,0,2] [] [] t66654 = true := by
  decide +kernel
def t66653 : CertTree := (.conflictDup 1 3 4 6)
theorem t66653_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,7,0,3,0,2] [] [] t66653 = true := by
  decide +kernel
def t66652 : CertTree := (.conflictDup 1 3 3 5)
theorem t66652_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,7,0,3,0,2] [] [] t66652 = true := by
  decide +kernel
def t66651 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66651_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,0,3,0,2] [9] [] t66651 = true := by
  decide +kernel
def t66650 : CertTree := (.conflictDup 4 6 9 11)
theorem t66650_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,8,0,3,9,2] [] [] t66650 = true := by
  decide +kernel
def t66649 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66649_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,8,9,3,0,2] [] [] t66649 = true := by
  decide +kernel
def t66648 : CertTree := (.branch false t104499 [(2,t104500),(7,t104501),(9,t104502)])
theorem t66648_ok : checkTreeNode 12 85 10 [1,5,0,9,4,7,8,0,3,0,2] [] [] t66648 = true := by
  dsimp only [t66648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104499_ok,t104500_ok,t104501_ok,t104502_ok]
  decide +kernel
def t66647 : CertTree := (.conflictDup 0 3 5 7)
theorem t66647_ok : checkTreeNode 12 85 10 [1,5,9,0,4,7,8,0,3,0,2] [] [] t66647 = true := by
  decide +kernel
def t66646 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66646_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,8,0,3,0,2] [9] [] t66646 = true := by
  decide +kernel
def t66645 : CertTree := (.conflictDup 4 6 9 11)
theorem t66645_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,0,3,9,2] [] [] t66645 = true := by
  decide +kernel
def t66644 : CertTree := (.conflictDup 3 5 7 9)
theorem t66644_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,9,3,0,2] [] [] t66644 = true := by
  decide +kernel
def t66643 : CertTree := (.branch false t104495 [(2,t104496),(7,t104497),(9,t104498)])
theorem t66643_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,9,0,3,0,2] [] [] t66643 = true := by
  dsimp only [t66643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104495_ok,t104496_ok,t104497_ok,t104498_ok]
  decide +kernel
def t66642 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t66642_ok : checkTreeNode 12 85 10 [1,5,9,8,4,7,0,0,3,0,2] [] [] t66642 = true := by
  decide +kernel
def t66641 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66641_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,0,3,0,2] [9] [] t66641 = true := by
  decide +kernel
def t66640 : CertTree := (.conflictDup 4 6 9 11)
theorem t66640_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,0,3,9,2] [] [] t66640 = true := by
  decide +kernel
def t66639 : CertTree := (.branch false t104491 [(3,t104492),(6,t104493),(9,t104494)])
theorem t66639_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,9,3,0,2] [] [] t66639 = true := by
  dsimp only [t66639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104491_ok,t104492_ok,t104493_ok,t104494_ok]
  decide +kernel
def t66638 : CertTree := (.branch false t104487 [(3,t104488),(7,t104489),(9,t104490)])
theorem t66638_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,9,0,3,0,2] [] [] t66638 = true := by
  dsimp only [t66638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104487_ok,t104488_ok,t104489_ok,t104490_ok]
  decide +kernel
def t66637 : CertTree := (.conflictDup 1 3 3 5)
theorem t66637_ok : checkTreeNode 12 85 10 [1,5,8,9,4,7,0,0,3,0,2] [] [] t66637 = true := by
  decide +kernel
def t66636 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66636_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,0,3,0,2] [9] [] t66636 = true := by
  decide +kernel
def t66635 : CertTree := (.conflictDup 3 5 9 11)
theorem t66635_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,8,0,3,9,2] [] [] t66635 = true := by
  decide +kernel
def t66634 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66634_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,8,9,3,0,2] [] [] t66634 = true := by
  decide +kernel
def t66633 : CertTree := (.branch false t104483 [(2,t104484),(7,t104485),(9,t104486)])
theorem t66633_ok : checkTreeNode 12 85 10 [1,5,0,7,4,9,8,0,3,0,2] [] [] t66633 = true := by
  dsimp only [t66633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104483_ok,t104484_ok,t104485_ok,t104486_ok]
  decide +kernel
def t66632 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66632_ok : checkTreeNode 12 85 10 [1,5,9,7,4,0,8,0,3,0,2] [] [] t66632 = true := by
  decide +kernel
def t66631 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66631_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,8,0,3,0,2] [9] [] t66631 = true := by
  decide +kernel
def t66630 : CertTree := (.conflictDup 3 5 9 11)
theorem t66630_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,0,3,9,2] [] [] t66630 = true := by
  decide +kernel
def t66629 : CertTree := (.conflictDup 4 6 7 9)
theorem t66629_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,9,3,0,2] [] [] t66629 = true := by
  decide +kernel
def t66628 : CertTree := (.branch false t104479 [(2,t104480),(7,t104481),(9,t104482)])
theorem t66628_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,9,0,3,0,2] [] [] t66628 = true := by
  dsimp only [t66628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104479_ok,t104480_ok,t104481_ok,t104482_ok]
  decide +kernel
def t66627 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t66627_ok : checkTreeNode 12 85 10 [1,5,9,7,4,8,0,0,3,0,2] [] [] t66627 = true := by
  decide +kernel
def t66626 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66626_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,0,3,0,2] [9] [] t66626 = true := by
  decide +kernel
def t66625 : CertTree := (.conflictDup 7 9 9 11)
theorem t66625_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,0,8,3,9,2] [] [] t66625 = true := by
  decide +kernel
def t66624 : CertTree := (.dual 10002 [(909,p 0xb96a48b5205a8e4c931468a41852082902),(455,p 0x172d4916a40f1cc5162906)] [])
theorem t66624_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,9,8,3,0,2] [] [] t66624 = true := by
  decide +kernel
def t66623 : CertTree := (.conflictDup 0 3 4 6)
theorem t66623_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,0,8,3,0,2] [] [] t66623 = true := by
  decide +kernel
def t66622 : CertTree := (.conflictDup 0 3 3 5)
theorem t66622_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,0,8,3,0,2] [] [] t66622 = true := by
  decide +kernel
def t66621 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t66621_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,0,8,3,0,2] [9] [] t66621 = true := by
  decide +kernel
def t66620 : CertTree := (.conflictDup 1 3 8 10)
theorem t66620_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,0,3,9,2] [] [] t66620 = true := by
  decide +kernel
def t66619 : CertTree := (.conflictDup 1 3 7 9)
theorem t66619_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,9,3,0,2] [] [] t66619 = true := by
  decide +kernel
def t66618 : CertTree := (.conflictDup 0 3 4 6)
theorem t66618_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,8,0,3,0,2] [] [] t66618 = true := by
  decide +kernel
def t66617 : CertTree := (.conflictDup 0 3 3 5)
theorem t66617_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,8,0,3,0,2] [] [] t66617 = true := by
  decide +kernel
def t66616 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66616_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,0,3,0,2] [9] [] t66616 = true := by
  decide +kernel
def t35857 : CertTree := (.advance 8 10 t66702)
theorem t35857_ok : checkTreeNode 12 85 9 [1,0,5,0,4,0,7,0,3,6,2] [] [] t35857 = true := by
  dsimp only [t35857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66702_ok]
  decide +kernel
def t35856 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t35856_ok : checkTreeNode 12 85 9 [1,0,5,0,4,0,6,8,3,7,2] [] [] t35856 = true := by
  decide +kernel
def t35855 : CertTree := (.conflictDup 4 6 8 11)
theorem t35855_ok : checkTreeNode 12 85 9 [1,0,5,0,4,8,6,0,3,7,2] [] [] t35855 = true := by
  decide +kernel
def t35854 : CertTree := (.conflictDup 3 5 8 11)
theorem t35854_ok : checkTreeNode 12 85 9 [1,0,5,8,4,0,6,0,3,7,2] [] [] t35854 = true := by
  decide +kernel
def t35853 : CertTree := (.conflictDup 0 2 9 11)
theorem t35853_ok : checkTreeNode 12 85 9 [1,8,5,0,4,0,6,0,3,7,2] [] [] t35853 = true := by
  decide +kernel
def t35852 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t35852_ok : checkTreeNode 12 85 9 [1,0,5,0,4,0,6,0,3,7,2] [8] [] t35852 = true := by
  decide +kernel
def t35851 : CertTree := (.branch false t66697 [(3,t66698),(5,t66699),(7,t66700),(9,t66701)])
theorem t35851_ok : checkTreeNode 12 85 9 [1,7,5,0,4,0,6,0,3,0,2] [] [] t35851 = true := by
  dsimp only [t35851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66697_ok,t66698_ok,t66699_ok,t66700_ok,t66701_ok]
  decide +kernel
def t35850 : CertTree := (.branch false t66692 [(3,t66693),(6,t66694),(7,t66695),(9,t66696)])
theorem t35850_ok : checkTreeNode 12 85 9 [1,7,5,0,4,6,0,0,3,0,2] [] [] t35850 = true := by
  dsimp only [t35850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66692_ok,t66693_ok,t66694_ok,t66695_ok,t66696_ok]
  decide +kernel
def t35849 : CertTree := (.conflictDup 1 3 8 10)
theorem t35849_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,0,3,8,2] [] [] t35849 = true := by
  decide +kernel
def t35848 : CertTree := (.conflictDup 1 3 7 9)
theorem t35848_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,8,3,0,2] [] [] t35848 = true := by
  decide +kernel
def t35847 : CertTree := (.branch false t66687 [(3,t66688),(5,t66689),(7,t66690),(9,t66691)])
theorem t35847_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,8,0,3,0,2] [] [] t35847 = true := by
  dsimp only [t35847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66687_ok,t66688_ok,t66689_ok,t66690_ok,t66691_ok]
  decide +kernel
def t35846 : CertTree := (.conflictDup 0 3 4 6)
theorem t35846_ok : checkTreeNode 12 85 9 [1,6,5,0,4,8,0,0,3,0,2] [] [] t35846 = true := by
  decide +kernel
def t35845 : CertTree := (.conflictDup 0 3 3 5)
theorem t35845_ok : checkTreeNode 12 85 9 [1,6,5,8,4,0,0,0,3,0,2] [] [] t35845 = true := by
  decide +kernel
def t35844 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t35844_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,0,3,0,2] [8] [] t35844 = true := by
  decide +kernel
def t35843 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t35843_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,8,3,7,2] [] [] t35843 = true := by
  decide +kernel
def t35842 : CertTree := (.advance 9 11 t66686)
theorem t35842_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,8,0,3,7,2] [] [] t35842 = true := by
  dsimp only [t35842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66686_ok]
  decide +kernel
def t35841 : CertTree := (.conflictDup 4 6 8 11)
theorem t35841_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,0,0,3,7,2] [] [] t35841 = true := by
  decide +kernel
def t35840 : CertTree := (.conflictDup 3 5 8 11)
theorem t35840_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,0,0,3,7,2] [] [] t35840 = true := by
  decide +kernel
def t35839 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t35839_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,0,0,3,7,2] [] [] t35839 = true := by
  decide +kernel
def t35838 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t35838_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,0,3,7,2] [8] [] t35838 = true := by
  decide +kernel
def t35837 : CertTree := (.conflictDup 7 9 9 11)
theorem t35837_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,7,3,8,2] [] [] t35837 = true := by
  decide +kernel
def t35836 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35836_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,8,7,3,0,2] [] [] t35836 = true := by
  decide +kernel
def t35835 : CertTree := (.branch false t66681 [(2,t66682),(3,t66683),(6,t66684),(9,t66685)])
theorem t35835_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,0,7,3,0,2] [] [] t35835 = true := by
  dsimp only [t35835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66681_ok,t66682_ok,t66683_ok,t66684_ok,t66685_ok]
  decide +kernel
def t35834 : CertTree := (.branch false t66676 [(2,t66677),(5,t66678),(6,t66679),(9,t66680)])
theorem t35834_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,0,7,3,0,2] [] [] t35834 = true := by
  dsimp only [t35834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66676_ok,t66677_ok,t66678_ok,t66679_ok,t66680_ok]
  decide +kernel
def t35833 : CertTree := (.branch false t66671 [(3,t66672),(5,t66673),(6,t66674),(9,t66675)])
theorem t35833_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,0,7,3,0,2] [] [] t35833 = true := by
  dsimp only [t35833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66671_ok,t66672_ok,t66673_ok,t66674_ok,t66675_ok]
  decide +kernel
def t35832 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t35832_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,7,3,0,2] [8] [] t35832 = true := by
  decide +kernel
def t35831 : CertTree := (.branch false t66666 [(2,t66667),(3,t66668),(5,t66669),(7,t66670)])
theorem t35831_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,0,3,8,2] [] [] t35831 = true := by
  dsimp only [t35831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66666_ok,t66667_ok,t66668_ok,t66669_ok,t66670_ok]
  decide +kernel
def t35830 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35830_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,8,3,0,2] [] [] t35830 = true := by
  decide +kernel
def t35829 : CertTree := (.branch false t66661 [(2,t66662),(3,t66663),(7,t66664),(9,t66665)])
theorem t35829_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,7,0,3,0,2] [] [] t35829 = true := by
  dsimp only [t35829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66661_ok,t66662_ok,t66663_ok,t66664_ok,t66665_ok]
  decide +kernel
def t35828 : CertTree := (.branch false t66656 [(2,t66657),(5,t66658),(7,t66659),(9,t66660)])
theorem t35828_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,7,0,3,0,2] [] [] t35828 = true := by
  dsimp only [t35828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66656_ok,t66657_ok,t66658_ok,t66659_ok,t66660_ok]
  decide +kernel
def t35827 : CertTree := (.branch false t66651 [(3,t66652),(5,t66653),(7,t66654),(9,t66655)])
theorem t35827_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,7,0,3,0,2] [] [] t35827 = true := by
  dsimp only [t35827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66651_ok,t66652_ok,t66653_ok,t66654_ok,t66655_ok]
  decide +kernel
def t35826 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t35826_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,0,3,0,2] [8] [] t35826 = true := by
  decide +kernel
def t35825 : CertTree := (.conflictDup 4 6 8 10)
theorem t35825_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,0,3,8,2] [] [] t35825 = true := by
  decide +kernel
def t35824 : CertTree := (.conflictDup 4 6 7 9)
theorem t35824_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,8,3,0,2] [] [] t35824 = true := by
  decide +kernel
def t35823 : CertTree := (.branch false t66646 [(2,t66647),(3,t66648),(7,t66649),(9,t66650)])
theorem t35823_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,8,0,3,0,2] [] [] t35823 = true := by
  dsimp only [t35823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66646_ok,t66647_ok,t66648_ok,t66649_ok,t66650_ok]
  decide +kernel
def t35822 : CertTree := (.branch false t66641 [(2,t66642),(6,t66643),(7,t66644),(9,t66645)])
theorem t35822_ok : checkTreeNode 12 85 9 [1,5,0,8,4,7,0,0,3,0,2] [] [] t35822 = true := by
  dsimp only [t35822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66641_ok,t66642_ok,t66643_ok,t66644_ok,t66645_ok]
  decide +kernel
def t35821 : CertTree := (.branch false t66636 [(3,t66637),(6,t66638),(7,t66639),(9,t66640)])
theorem t35821_ok : checkTreeNode 12 85 9 [1,5,8,0,4,7,0,0,3,0,2] [] [] t35821 = true := by
  dsimp only [t35821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66636_ok,t66637_ok,t66638_ok,t66639_ok,t66640_ok]
  decide +kernel
def t35820 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t35820_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,0,3,0,2] [8] [] t35820 = true := by
  decide +kernel
def t35819 : CertTree := (.conflictDup 3 5 8 10)
theorem t35819_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,0,3,8,2] [] [] t35819 = true := by
  decide +kernel
def t35818 : CertTree := (.conflictDup 3 5 7 9)
theorem t35818_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,8,3,0,2] [] [] t35818 = true := by
  decide +kernel
def t35817 : CertTree := (.branch false t66631 [(2,t66632),(5,t66633),(7,t66634),(9,t66635)])
theorem t35817_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,8,0,3,0,2] [] [] t35817 = true := by
  dsimp only [t35817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66631_ok,t66632_ok,t66633_ok,t66634_ok,t66635_ok]
  decide +kernel
def t35816 : CertTree := (.branch false t66626 [(2,t66627),(6,t66628),(7,t66629),(9,t66630)])
theorem t35816_ok : checkTreeNode 12 85 9 [1,5,0,7,4,8,0,0,3,0,2] [] [] t35816 = true := by
  dsimp only [t35816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66626_ok,t66627_ok,t66628_ok,t66629_ok,t66630_ok]
  decide +kernel
def t35815 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t35815_ok : checkTreeNode 12 85 9 [1,5,8,7,4,0,0,0,3,0,2] [] [] t35815 = true := by
  decide +kernel
def t35814 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t35814_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,0,3,0,2] [8] [] t35814 = true := by
  decide +kernel
def t35813 : CertTree := (.conflictDup 0 3 8 11)
theorem t35813_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,0,3,8,2] [] [] t35813 = true := by
  decide +kernel
def t35812 : CertTree := (.branch false t66621 [(3,t66622),(5,t66623),(6,t66624),(9,t66625)])
theorem t35812_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,8,3,0,2] [] [] t35812 = true := by
  dsimp only [t35812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66621_ok,t66622_ok,t66623_ok,t66624_ok,t66625_ok]
  decide +kernel
def t35811 : CertTree := (.branch false t66616 [(3,t66617),(5,t66618),(7,t66619),(9,t66620)])
theorem t35811_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,8,0,3,0,2] [] [] t35811 = true := by
  dsimp only [t35811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66616_ok,t66617_ok,t66618_ok,t66619_ok,t66620_ok]
  decide +kernel
def t35810 : CertTree := (.conflictDup 1 3 4 6)
theorem t35810_ok : checkTreeNode 12 85 9 [1,5,7,0,4,8,0,0,3,0,2] [] [] t35810 = true := by
  decide +kernel
def t35809 : CertTree := (.conflictDup 1 3 3 5)
theorem t35809_ok : checkTreeNode 12 85 9 [1,5,7,8,4,0,0,0,3,0,2] [] [] t35809 = true := by
  decide +kernel
def t35808 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t35808_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,0,3,0,2] [8] [] t35808 = true := by
  decide +kernel
def t18153 : CertTree := (.dual 2 [(1,p 0x89a318a14840a1082)] [])
theorem t18153_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,0,7,3,6,2] [] [] t18153 = true := by
  decide +kernel
def t18152 : CertTree := (.advance 9 11 t35857)
theorem t18152_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,7,0,3,6,2] [] [] t18152 = true := by
  dsimp only [t18152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35857_ok]
  decide +kernel
def t18151 : CertTree := (.conflictDup 4 6 8 11)
theorem t18151_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,0,0,3,6,2] [] [] t18151 = true := by
  decide +kernel
def t18150 : CertTree := (.conflictDup 3 5 8 11)
theorem t18150_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,0,0,3,6,2] [] [] t18150 = true := by
  decide +kernel
def t18149 : CertTree := (.conflictDup 0 2 9 11)
theorem t18149_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,0,0,3,6,2] [] [] t18149 = true := by
  decide +kernel
def t18148 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t18148_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,0,0,3,6,2] [7] [] t18148 = true := by
  decide +kernel
def t18147 : CertTree := (.branch false t35852 [(1,t35853),(3,t35854),(5,t35855),(7,t35856)])
theorem t18147_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,6,0,3,7,2] [] [] t18147 = true := by
  dsimp only [t18147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35852_ok,t35853_ok,t35854_ok,t35855_ok,t35856_ok]
  decide +kernel
def t18146 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t18146_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,6,7,3,0,2] [] [] t18146 = true := by
  decide +kernel
def t18145 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18145_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,6,0,3,0,2] [] [] t18145 = true := by
  decide +kernel
def t18144 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18144_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,6,0,3,0,2] [] [] t18144 = true := by
  decide +kernel
def t18143 : CertTree := (.advance 0 2 t35851)
theorem t18143_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,6,0,3,0,2] [] [] t18143 = true := by
  dsimp only [t18143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35851_ok]
  decide +kernel
def t18142 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t18142_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,6,0,3,0,2] [7] [] t18142 = true := by
  decide +kernel
def t18141 : CertTree := (.conflictDup 4 6 8 10)
theorem t18141_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,0,3,7,2] [] [] t18141 = true := by
  decide +kernel
def t18140 : CertTree := (.conflictDup 4 6 7 9)
theorem t18140_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,7,3,0,2] [] [] t18140 = true := by
  decide +kernel
def t18139 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18139_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,7,0,3,0,2] [] [] t18139 = true := by
  decide +kernel
def t18138 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t18138_ok : checkTreeNode 12 85 8 [1,0,5,7,4,6,0,0,3,0,2] [] [] t18138 = true := by
  decide +kernel
def t18137 : CertTree := (.advance 0 2 t35850)
theorem t18137_ok : checkTreeNode 12 85 8 [1,7,5,0,4,6,0,0,3,0,2] [] [] t18137 = true := by
  dsimp only [t18137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35850_ok]
  decide +kernel
def t18136 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t18136_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,0,3,0,2] [7] [] t18136 = true := by
  decide +kernel
def t18135 : CertTree := (.branch false t35844 [(3,t35845),(5,t35846),(6,t35847),(7,t35848),(9,t35849)])
theorem t18135_ok : checkTreeNode 12 85 8 [1,6,5,0,4,0,0,0,3,0,2] [] [] t18135 = true := by
  dsimp only [t18135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35844_ok,t35845_ok,t35846_ok,t35847_ok,t35848_ok,t35849_ok]
  decide +kernel
def t18134 : CertTree := (.branch false t35838 [(2,t35839),(3,t35840),(5,t35841),(6,t35842),(7,t35843)])
theorem t18134_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,0,3,7,2] [] [] t18134 = true := by
  dsimp only [t18134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35838_ok,t35839_ok,t35840_ok,t35841_ok,t35842_ok,t35843_ok]
  decide +kernel
def t18133 : CertTree := (.branch false t35832 [(2,t35833),(3,t35834),(5,t35835),(6,t35836),(9,t35837)])
theorem t18133_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,7,3,0,2] [] [] t18133 = true := by
  dsimp only [t18133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35832_ok,t35833_ok,t35834_ok,t35835_ok,t35836_ok,t35837_ok]
  decide +kernel
def t18132 : CertTree := (.branch false t35826 [(2,t35827),(3,t35828),(5,t35829),(7,t35830),(9,t35831)])
theorem t18132_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,7,0,3,0,2] [] [] t18132 = true := by
  dsimp only [t18132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35826_ok,t35827_ok,t35828_ok,t35829_ok,t35830_ok,t35831_ok]
  decide +kernel
def t18131 : CertTree := (.branch false t35820 [(2,t35821),(3,t35822),(6,t35823),(7,t35824),(9,t35825)])
theorem t18131_ok : checkTreeNode 12 85 8 [1,5,0,0,4,7,0,0,3,0,2] [] [] t18131 = true := by
  dsimp only [t18131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35820_ok,t35821_ok,t35822_ok,t35823_ok,t35824_ok,t35825_ok]
  decide +kernel
def t18130 : CertTree := (.branch false t35814 [(2,t35815),(5,t35816),(6,t35817),(7,t35818),(9,t35819)])
theorem t18130_ok : checkTreeNode 12 85 8 [1,5,0,7,4,0,0,0,3,0,2] [] [] t18130 = true := by
  dsimp only [t18130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35814_ok,t35815_ok,t35816_ok,t35817_ok,t35818_ok,t35819_ok]
  decide +kernel
def t18129 : CertTree := (.branch false t35808 [(3,t35809),(5,t35810),(6,t35811),(7,t35812),(9,t35813)])
theorem t18129_ok : checkTreeNode 12 85 8 [1,5,7,0,4,0,0,0,3,0,2] [] [] t18129 = true := by
  dsimp only [t18129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35808_ok,t35809_ok,t35810_ok,t35811_ok,t35812_ok,t35813_ok]
  decide +kernel
def t18128 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t18128_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,0,3,0,2] [7] [] t18128 = true := by
  decide +kernel
def t8489 : CertTree := (.branch false t18148 [(1,t18149),(3,t18150),(5,t18151),(6,t18152),(7,t18153)])
theorem t8489_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,0,3,6,2] [] [] t8489 = true := by
  dsimp only [t8489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18148_ok,t18149_ok,t18150_ok,t18151_ok,t18152_ok,t18153_ok]
  decide +kernel
def t8488 : CertTree := (.dual 10002 [(556,p 0x2e5a922d482e992628d1883162882),(277,p 0x2e5a922d4826990628d1883162882),(278,p 0x2e5a922d482678c628b14830e1882),(556,p 0x5cb52479a318a10840e1882)] [])
theorem t8488_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,6,3,0,2] [] [] t8488 = true := by
  decide +kernel
def t8487 : CertTree := (.branch false t18142 [(1,t18143),(3,t18144),(5,t18145),(7,t18146),(9,t18147)])
theorem t8487_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,6,0,3,0,2] [] [] t8487 = true := by
  dsimp only [t8487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18142_ok,t18143_ok,t18144_ok,t18145_ok,t18146_ok,t18147_ok]
  decide +kernel
def t8486 : CertTree := (.branch false t18136 [(1,t18137),(3,t18138),(6,t18139),(7,t18140),(9,t18141)])
theorem t8486_ok : checkTreeNode 12 85 7 [1,0,5,0,4,6,0,0,3,0,2] [] [] t8486 = true := by
  dsimp only [t8486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18136_ok,t18137_ok,t18138_ok,t18139_ok,t18140_ok,t18141_ok]
  decide +kernel
def t8485 : CertTree := (.dual 10002 [(531,p 0x2e5a925d74c8314398818c3162882),(439,p 0x2e5a925d3447314398818c3162882),(151,p 0x172d492a79a318a18c40a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t8485_ok : checkTreeNode 12 85 7 [1,0,5,6,4,0,0,0,3,0,2] [] [] t8485 = true := by
  decide +kernel
def t8484 : CertTree := (.advance 0 2 t18135)
theorem t8484_ok : checkTreeNode 12 85 7 [1,6,5,0,4,0,0,0,3,0,2] [] [] t8484 = true := by
  dsimp only [t8484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18135_ok]
  decide +kernel
def t8483 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t8483_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,0,3,0,2] [6] [] t8483 = true := by
  decide +kernel
def t8482 : CertTree := (.branch false t18128 [(2,t18129),(3,t18130),(5,t18131),(6,t18132),(7,t18133),(9,t18134)])
theorem t8482_ok : checkTreeNode 12 85 7 [1,5,0,0,4,0,0,0,3,0,2] [] [] t8482 = true := by
  dsimp only [t8482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18128_ok,t18129_ok,t18130_ok,t18131_ok,t18132_ok,t18133_ok,t18134_ok]
  decide +kernel
def t3200 : CertTree := (.branch false t8483 [(1,t8484),(3,t8485),(5,t8486),(6,t8487),(7,t8488),(9,t8489)])
theorem t3200_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,0,0,3,0,2] [] [] t3200 = true := by
  dsimp only [t3200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8483_ok,t8484_ok,t8485_ok,t8486_ok,t8487_ok,t8488_ok,t8489_ok]
  decide +kernel
def t3199 : CertTree := (.advance 0 2 t8482)
theorem t3199_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,0,0,3,0,2] [] [] t3199 = true := by
  dsimp only [t3199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8482_ok]
  decide +kernel
end Pure12L85
