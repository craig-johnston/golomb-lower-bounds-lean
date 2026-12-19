import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208354 : CertTree := (.conflictDup 0 3 7 11)
theorem t208354_ok : checkTreeNode 12 85 16 [1,9,15,2,14,6,11,13,5,3,4] [] [] t208354 = true := by
  decide +kernel
def t208353 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208353_ok : checkTreeNode 12 85 16 [1,9,0,2,14,6,11,13,5,3,4] [15] [] t208353 = true := by
  decide +kernel
def t208352 : CertTree := (.conflictDup 3 7 7 9)
theorem t208352_ok : checkTreeNode 12 85 16 [1,8,0,2,12,6,5,15,10,3,4] [] [] t208352 = true := by
  decide +kernel
def t208351 : CertTree := (.conflictDup 2 4 8 11)
theorem t208351_ok : checkTreeNode 12 85 16 [1,8,15,2,12,6,5,0,10,3,4] [] [] t208351 = true := by
  decide +kernel
def t208350 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208350_ok : checkTreeNode 12 85 16 [1,8,0,2,12,6,5,0,10,3,4] [15] [] t208350 = true := by
  decide +kernel
def t208349 : CertTree := (.conflictDup 1 3 6 8)
theorem t208349_ok : checkTreeNode 12 85 16 [1,8,12,2,0,6,5,15,10,3,4] [] [] t208349 = true := by
  decide +kernel
def t208348 : CertTree := (.conflictDup 3 5 8 11)
theorem t208348_ok : checkTreeNode 12 85 16 [1,8,12,2,15,6,5,0,10,3,4] [] [] t208348 = true := by
  decide +kernel
def t208347 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208347_ok : checkTreeNode 12 85 16 [1,8,12,2,0,6,5,0,10,3,4] [15] [] t208347 = true := by
  decide +kernel
def t201990 : CertTree := (.branch false t208353 [(2,t208354)])
theorem t201990_ok : checkTreeNode 12 85 15 [1,9,0,2,14,6,11,13,5,3,4] [] [] t201990 = true := by
  dsimp only [t201990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208353_ok,t208354_ok]
  decide +kernel
def t201989 : CertTree := (.conflictDup 1 4 7 11)
theorem t201989_ok : checkTreeNode 12 85 15 [1,9,14,2,0,6,11,13,5,3,4] [] [] t201989 = true := by
  decide +kernel
def t201988 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201988_ok : checkTreeNode 12 85 15 [1,9,0,2,0,6,11,13,5,3,4] [14] [] t201988 = true := by
  decide +kernel
def t201987 : CertTree := (.branch false t208350 [(2,t208351),(7,t208352)])
theorem t201987_ok : checkTreeNode 12 85 15 [1,8,0,2,12,6,5,0,10,3,4] [] [] t201987 = true := by
  dsimp only [t201987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208350_ok,t208351_ok,t208352_ok]
  decide +kernel
def t201986 : CertTree := (.branch false t208347 [(4,t208348),(7,t208349)])
theorem t201986_ok : checkTreeNode 12 85 15 [1,8,12,2,0,6,5,0,10,3,4] [] [] t201986 = true := by
  dsimp only [t201986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208347_ok,t208348_ok,t208349_ok]
  decide +kernel
def t187594 : CertTree := (.branch false t201988 [(2,t201989),(4,t201990)])
theorem t187594_ok : checkTreeNode 12 85 14 [1,9,0,2,0,6,11,13,5,3,4] [] [] t187594 = true := by
  dsimp only [t187594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201988_ok,t201989_ok,t201990_ok]
  decide +kernel
def t187593 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t187593_ok : checkTreeNode 12 85 14 [1,9,0,2,13,6,11,0,5,3,4] [] [] t187593 = true := by
  decide +kernel
def t187592 : CertTree := (.dual 10001 [(1667,p 0x1721071a3148),(1666,p 0x2108162948)] [])
theorem t187592_ok : checkTreeNode 12 85 14 [1,9,13,2,0,6,11,0,5,3,4] [] [] t187592 = true := by
  decide +kernel
def t187591 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t187591_ok : checkTreeNode 12 85 14 [1,9,0,2,0,6,11,0,5,3,4] [13] [] t187591 = true := by
  decide +kernel
def t187590 : CertTree := (.advance 3 5 t201987)
theorem t187590_ok : checkTreeNode 12 85 14 [1,8,0,2,12,6,5,0,10,3,4] [] [] t187590 = true := by
  dsimp only [t187590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201987_ok]
  decide +kernel
def t187589 : CertTree := (.advance 2 4 t201986)
theorem t187589_ok : checkTreeNode 12 85 14 [1,8,12,2,0,6,5,0,10,3,4] [] [] t187589 = true := by
  dsimp only [t187589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201986_ok]
  decide +kernel
def t187588 : CertTree := (.conflictDup 1 4 8 11)
theorem t187588_ok : checkTreeNode 12 85 14 [1,8,10,2,0,6,5,0,13,3,4] [] [] t187588 = true := by
  decide +kernel
def t187587 : CertTree := (.conflictDup 1 3 6 8)
theorem t187587_ok : checkTreeNode 12 85 14 [1,8,10,2,0,6,5,13,0,3,4] [] [] t187587 = true := by
  decide +kernel
def t187586 : CertTree := (.conflictDup 0 3 4 6)
theorem t187586_ok : checkTreeNode 12 85 14 [1,8,10,2,13,6,5,0,0,3,4] [] [] t187586 = true := by
  decide +kernel
def t187585 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t187585_ok : checkTreeNode 12 85 14 [1,8,10,2,0,6,5,0,0,3,4] [13] [] t187585 = true := by
  decide +kernel
def t160062 : CertTree := (.branch false t187591 [(2,t187592),(4,t187593),(7,t187594)])
theorem t160062_ok : checkTreeNode 12 85 13 [1,9,0,2,0,6,11,0,5,3,4] [] [] t160062 = true := by
  dsimp only [t160062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187591_ok,t187592_ok,t187593_ok,t187594_ok]
  decide +kernel
def t160061 : CertTree := (.conflictDup 6 8 8 11)
theorem t160061_ok : checkTreeNode 12 85 13 [1,8,0,2,0,6,5,12,10,3,4] [] [] t160061 = true := by
  decide +kernel
def t160060 : CertTree := (.advance 8 10 t187590)
theorem t160060_ok : checkTreeNode 12 85 13 [1,8,0,2,12,6,5,0,10,3,4] [] [] t160060 = true := by
  dsimp only [t160060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187590_ok]
  decide +kernel
def t160059 : CertTree := (.advance 8 10 t187589)
theorem t160059_ok : checkTreeNode 12 85 13 [1,8,12,2,0,6,5,0,10,3,4] [] [] t160059 = true := by
  dsimp only [t160059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187589_ok]
  decide +kernel
def t160058 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160058_ok : checkTreeNode 12 85 13 [1,8,0,2,0,6,5,0,10,3,4] [12] [] t160058 = true := by
  decide +kernel
def t160057 : CertTree := (.conflictDup 6 8 8 10)
theorem t160057_ok : checkTreeNode 12 85 13 [1,8,0,2,0,6,5,10,12,3,4] [] [] t160057 = true := by
  decide +kernel
def t160056 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t160056_ok : checkTreeNode 12 85 13 [1,8,0,2,12,6,5,10,0,3,4] [] [] t160056 = true := by
  decide +kernel
def t160055 : CertTree := (.conflictDup 0 3 5 8)
theorem t160055_ok : checkTreeNode 12 85 13 [1,8,12,2,0,6,5,10,0,3,4] [] [] t160055 = true := by
  decide +kernel
def t160054 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160054_ok : checkTreeNode 12 85 13 [1,8,0,2,0,6,5,10,0,3,4] [12] [] t160054 = true := by
  decide +kernel
def t160053 : CertTree := (.branch false t187585 [(4,t187586),(7,t187587),(8,t187588)])
theorem t160053_ok : checkTreeNode 12 85 13 [1,8,10,2,0,6,5,0,0,3,4] [] [] t160053 = true := by
  dsimp only [t160053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187585_ok,t187586_ok,t187587_ok,t187588_ok]
  decide +kernel
def t121499 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t121499_ok : checkTreeNode 12 85 12 [1,9,0,2,0,6,0,11,5,3,4] [] [] t121499 = true := by
  decide +kernel
def t121498 : CertTree := (.advance 8 11 t160062)
theorem t121498_ok : checkTreeNode 12 85 12 [1,9,0,2,0,6,11,0,5,3,4] [] [] t121498 = true := by
  dsimp only [t121498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160062_ok]
  decide +kernel
def t121497 : CertTree := (.dual 2 [(1,p 0x113c739820c6)] [])
theorem t121497_ok : checkTreeNode 12 85 12 [1,9,0,2,11,6,0,0,5,3,4] [] [] t121497 = true := by
  decide +kernel
def t121496 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t121496_ok : checkTreeNode 12 85 12 [1,9,11,2,0,6,0,0,5,3,4] [] [] t121496 = true := by
  decide +kernel
def t121495 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t121495_ok : checkTreeNode 12 85 12 [1,9,0,2,0,6,0,0,5,3,4] [11] [] t121495 = true := by
  decide +kernel
def t121494 : CertTree := (.conflictDup 5 7 7 9)
theorem t121494_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,10,5,11,3,4] [] [] t121494 = true := by
  decide +kernel
def t121493 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e34518828c2),(370,p 0x5cb4a05a4e2c418820c2)] [])
theorem t121493_ok : checkTreeNode 12 85 12 [1,8,0,2,11,6,10,5,0,3,4] [] [] t121493 = true := by
  decide +kernel
def t121492 : CertTree := (.conflictDup 1 4 5 8)
theorem t121492_ok : checkTreeNode 12 85 12 [1,8,11,2,0,6,10,5,0,3,4] [] [] t121492 = true := by
  decide +kernel
def t121491 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121491_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,10,5,0,3,4] [11] [] t121491 = true := by
  decide +kernel
def t121490 : CertTree := (.conflictDup 3 6 8 11)
theorem t121490_ok : checkTreeNode 12 85 12 [1,8,0,2,10,6,0,5,11,3,4] [] [] t121490 = true := by
  decide +kernel
def t121489 : CertTree := (.conflictDup 4 6 6 8)
theorem t121489_ok : checkTreeNode 12 85 12 [1,8,0,2,10,6,11,5,0,3,4] [] [] t121489 = true := by
  decide +kernel
def t121488 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t121488_ok : checkTreeNode 12 85 12 [1,8,11,2,10,6,0,5,0,3,4] [] [] t121488 = true := by
  decide +kernel
def t121487 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121487_ok : checkTreeNode 12 85 12 [1,8,0,2,10,6,0,5,0,3,4] [11] [] t121487 = true := by
  decide +kernel
def t121486 : CertTree := (.branch false t160058 [(2,t160059),(4,t160060),(7,t160061)])
theorem t121486_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,5,0,10,3,4] [] [] t121486 = true := by
  dsimp only [t121486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160058_ok,t160059_ok,t160060_ok,t160061_ok]
  decide +kernel
def t121485 : CertTree := (.branch false t160054 [(2,t160055),(4,t160056),(8,t160057)])
theorem t121485_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,5,10,0,3,4] [] [] t121485 = true := by
  dsimp only [t121485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160054_ok,t160055_ok,t160056_ok,t160057_ok]
  decide +kernel
def t121484 : CertTree := (.advance 2 4 t160053)
theorem t121484_ok : checkTreeNode 12 85 12 [1,8,10,2,0,6,5,0,0,3,4] [] [] t121484 = true := by
  dsimp only [t121484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160053_ok]
  decide +kernel
def t84485 : CertTree := (.branch false t121495 [(2,t121496),(4,t121497),(6,t121498),(7,t121499)])
theorem t84485_ok : checkTreeNode 12 85 11 [1,9,0,2,0,6,0,0,5,3,4] [] [] t84485 = true := by
  dsimp only [t84485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121495_ok,t121496_ok,t121497_ok,t121498_ok,t121499_ok]
  decide +kernel
def t84484 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84484_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,6,5,10,3,4] [] [] t84484 = true := by
  decide +kernel
def t84483 : CertTree := (.dual 10002 [(645,p 0x5cb4a05a4e292622414834518828c2),(323,p 0x2e5a502d271e39482c418820c2),(1290,p 0x18c6)] [])
theorem t84483_ok : checkTreeNode 12 85 11 [1,8,0,2,0,10,6,5,0,3,4] [] [] t84483 = true := by
  decide +kernel
def t84482 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t84482_ok : checkTreeNode 12 85 11 [1,8,0,2,10,0,6,5,0,3,4] [] [] t84482 = true := by
  decide +kernel
def t84481 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44f1ca40a51852882942),(2,p 0x318c)] [])
theorem t84481_ok : checkTreeNode 12 85 11 [1,8,10,2,0,0,6,5,0,3,4] [] [] t84481 = true := by
  decide +kernel
def t84480 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84480_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,6,5,0,3,4] [10] [] t84480 = true := by
  decide +kernel
def t84479 : CertTree := (.dual 8 [(1,p 0x1120e61a314824418820c2),(1,p 0x2241cc34629020c6)] [])
theorem t84479_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,0,5,10,3,4] [] [] t84479 = true := by
  decide +kernel
def t84478 : CertTree := (.branch false t121491 [(2,t121492),(4,t121493),(8,t121494)])
theorem t84478_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,10,5,0,3,4] [] [] t84478 = true := by
  dsimp only [t84478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121491_ok,t121492_ok,t121493_ok,t121494_ok]
  decide +kernel
def t84477 : CertTree := (.branch false t121487 [(2,t121488),(6,t121489),(8,t121490)])
theorem t84477_ok : checkTreeNode 12 85 11 [1,8,0,2,10,6,0,5,0,3,4] [] [] t84477 = true := by
  dsimp only [t84477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121487_ok,t121488_ok,t121489_ok,t121490_ok]
  decide +kernel
def t84476 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t84476_ok : checkTreeNode 12 85 11 [1,8,10,2,0,6,0,5,0,3,4] [] [] t84476 = true := by
  decide +kernel
def t84475 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84475_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,0,5,0,3,4] [10] [] t84475 = true := by
  decide +kernel
def t84474 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84474_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,5,6,10,3,4] [] [] t84474 = true := by
  decide +kernel
def t84473 : CertTree := (.dual 10002 [(645,p 0x5cb4a05a4e292622414834518828c2),(323,p 0x2e5a502d271e39482c418820c2),(1290,p 0x18c6)] [])
theorem t84473_ok : checkTreeNode 12 85 11 [1,8,0,2,0,10,5,6,0,3,4] [] [] t84473 = true := by
  decide +kernel
def t84472 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t84472_ok : checkTreeNode 12 85 11 [1,8,0,2,10,0,5,6,0,3,4] [] [] t84472 = true := by
  decide +kernel
def t84471 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44f1ca40a51852882942),(2,p 0x318c)] [])
theorem t84471_ok : checkTreeNode 12 85 11 [1,8,10,2,0,0,5,6,0,3,4] [] [] t84471 = true := by
  decide +kernel
def t84470 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84470_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,5,6,0,3,4] [10] [] t84470 = true := by
  decide +kernel
def t84469 : CertTree := (.advance 5 7 t121486)
theorem t84469_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,5,0,10,3,4] [] [] t84469 = true := by
  dsimp only [t84469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121486_ok]
  decide +kernel
def t84468 : CertTree := (.advance 5 7 t121485)
theorem t84468_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,5,10,0,3,4] [] [] t84468 = true := by
  dsimp only [t84468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121485_ok]
  decide +kernel
def t84467 : CertTree := (.dual 9998 [(769,p 0x5d72d0714830841442083c618830c2),(1539,p 0x4a52)] [])
theorem t84467_ok : checkTreeNode 12 85 11 [1,8,0,2,10,6,5,0,0,3,4] [] [] t84467 = true := by
  decide +kernel
def t84466 : CertTree := (.advance 5 7 t121484)
theorem t84466_ok : checkTreeNode 12 85 11 [1,8,10,2,0,6,5,0,0,3,4] [] [] t84466 = true := by
  dsimp only [t84466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121484_ok]
  decide +kernel
def t84465 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84465_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,5,0,0,3,4] [10] [] t84465 = true := by
  decide +kernel
def t48479 : CertTree := (.dual 10003 [(179,p 0x2e51cc3c72906922082),(1071,p 0x2641cc3c62905922082),(536,p 0x2239cc34629048a1082)] [])
theorem t48479_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,0,9,5,3,4] [] [] t48479 = true := by
  decide +kernel
def t48478 : CertTree := (.dual 9998 [(714,p 0x5cb41c520c3c72906922082),(2143,p 0x42102c529048a1082)] [])
theorem t48478_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,9,0,5,3,4] [] [] t48478 = true := by
  decide +kernel
def t48477 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t48477_ok : checkTreeNode 12 85 10 [1,0,0,2,9,6,0,0,5,3,4] [] [] t48477 = true := by
  decide +kernel
def t48476 : CertTree := (.dual 10002 [(294,p 0x5d320e61e394818a3122082),(882,p 0x5d320e61e314814a3122082),(295,p 0x5511ce61e314814a3122082),(588,p 0x2239ce14a50a1082)] [])
theorem t48476_ok : checkTreeNode 12 85 10 [1,0,9,2,0,6,0,0,5,3,4] [] [] t48476 = true := by
  decide +kernel
def t48475 : CertTree := (.advance 0 2 t84485)
theorem t48475_ok : checkTreeNode 12 85 10 [1,9,0,2,0,6,0,0,5,3,4] [] [] t48475 = true := by
  dsimp only [t48475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84485_ok]
  decide +kernel
def t48474 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t48474_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,0,0,5,3,4] [9] [] t48474 = true := by
  decide +kernel
def t48473 : CertTree := (.branch false t84480 [(2,t84481),(4,t84482),(5,t84483),(8,t84484)])
theorem t48473_ok : checkTreeNode 12 85 10 [1,8,0,2,0,0,6,5,0,3,4] [] [] t48473 = true := by
  dsimp only [t48473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84480_ok,t84481_ok,t84482_ok,t84483_ok,t84484_ok]
  decide +kernel
def t48472 : CertTree := (.branch false t84475 [(2,t84476),(4,t84477),(6,t84478),(8,t84479)])
theorem t48472_ok : checkTreeNode 12 85 10 [1,8,0,2,0,6,0,5,0,3,4] [] [] t48472 = true := by
  dsimp only [t48472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84475_ok,t84476_ok,t84477_ok,t84478_ok,t84479_ok]
  decide +kernel
def t48471 : CertTree := (.branch false t84470 [(2,t84471),(4,t84472),(5,t84473),(8,t84474)])
theorem t48471_ok : checkTreeNode 12 85 10 [1,8,0,2,0,0,5,6,0,3,4] [] [] t48471 = true := by
  dsimp only [t48471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84470_ok,t84471_ok,t84472_ok,t84473_ok,t84474_ok]
  decide +kernel
def t48470 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t48470_ok : checkTreeNode 12 85 10 [1,0,8,2,0,6,5,0,9,3,4] [] [] t48470 = true := by
  decide +kernel
def t48469 : CertTree := (.dual 10000 [(303,p 0x5cb4a05a4e2d262241481ca31a3082),(909,p 0x2e5a5025271e314814a3122082),(758,p 0xa1082)] [])
theorem t48469_ok : checkTreeNode 12 85 10 [1,0,8,2,0,6,5,9,0,3,4] [] [] t48469 = true := by
  decide +kernel
def t48468 : CertTree := (.conflictDup 3 5 5 7)
theorem t48468_ok : checkTreeNode 12 85 10 [1,0,8,2,9,6,5,0,0,3,4] [] [] t48468 = true := by
  decide +kernel
def t48467 : CertTree := (.conflictDup 0 2 2 4)
theorem t48467_ok : checkTreeNode 12 85 10 [1,9,8,2,0,6,5,0,0,3,4] [] [] t48467 = true := by
  decide +kernel
def t48466 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t48466_ok : checkTreeNode 12 85 10 [1,0,8,2,0,6,5,0,0,3,4] [9] [] t48466 = true := by
  decide +kernel
def t48465 : CertTree := (.branch false t84465 [(2,t84466),(4,t84467),(7,t84468),(8,t84469)])
theorem t48465_ok : checkTreeNode 12 85 10 [1,8,0,2,0,6,5,0,0,3,4] [] [] t48465 = true := by
  dsimp only [t48465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84465_ok,t84466_ok,t84467_ok,t84468_ok,t84469_ok]
  decide +kernel
def t24905 : CertTree := (.branch false t48474 [(1,t48475),(2,t48476),(4,t48477),(6,t48478),(7,t48479)])
theorem t24905_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,0,0,5,3,4] [] [] t24905 = true := by
  dsimp only [t24905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48474_ok,t48475_ok,t48476_ok,t48477_ok,t48478_ok,t48479_ok]
  decide +kernel
def t24904 : CertTree := (.conflictDup 6 8 8 10)
theorem t24904_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,6,5,8,3,4] [] [] t24904 = true := by
  decide +kernel
def t24903 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(4,p 0x38a1082)] [])
theorem t24903_ok : checkTreeNode 12 85 9 [1,0,0,2,0,8,6,5,0,3,4] [] [] t24903 = true := by
  decide +kernel
def t24902 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t24902_ok : checkTreeNode 12 85 9 [1,0,0,2,8,0,6,5,0,3,4] [] [] t24902 = true := by
  decide +kernel
def t24901 : CertTree := (.dual 10002 [(556,p 0xb96940b49c9a2394818a3162882),(555,p 0xb96940a49c89e314814a3122082),(556,p 0xd14a50a1082),(555,p 0x18c60a1082)] [])
theorem t24901_ok : checkTreeNode 12 85 9 [1,0,8,2,0,0,6,5,0,3,4] [] [] t24901 = true := by
  decide +kernel
def t24900 : CertTree := (.advance 0 2 t48473)
theorem t24900_ok : checkTreeNode 12 85 9 [1,8,0,2,0,0,6,5,0,3,4] [] [] t24900 = true := by
  dsimp only [t24900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48473_ok]
  decide +kernel
def t24899 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t24899_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,6,5,0,3,4] [8] [] t24899 = true := by
  decide +kernel
def t24898 : CertTree := (.dual 9999 [(435,p 0x2a41cc3c72905922082),(869,p 0x2641cc3c62905922082),(435,p 0x2239cc34629048a1082)] [])
theorem t24898_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,0,5,8,3,4] [] [] t24898 = true := by
  decide +kernel
def t24897 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t24897_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,8,5,0,3,4] [] [] t24897 = true := by
  decide +kernel
def t24896 : CertTree := (.dual 9998 [(636,p 0xb96941728e610728839069a3082),(273,p 0xb96941120e60e72873906922082),(91,p 0xb94940739c48a1082),(909,p 0x25290a1082)] [])
theorem t24896_ok : checkTreeNode 12 85 9 [1,0,0,2,8,6,0,5,0,3,4] [] [] t24896 = true := by
  decide +kernel
def t24895 : CertTree := (.dual 50 [(1,p 0xb96941728e62241481ca31a3082),(5,p 0xb96941320e61e314814a3122082),(1,p 0xb92941120e61a314814a3122082),(2,p 0x1ce70a1082)] [])
theorem t24895_ok : checkTreeNode 12 85 9 [1,0,8,2,0,6,0,5,0,3,4] [] [] t24895 = true := by
  decide +kernel
def t24894 : CertTree := (.advance 0 2 t48472)
theorem t24894_ok : checkTreeNode 12 85 9 [1,8,0,2,0,6,0,5,0,3,4] [] [] t24894 = true := by
  dsimp only [t24894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48472_ok]
  decide +kernel
def t24893 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t24893_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,0,5,0,3,4] [8] [] t24893 = true := by
  decide +kernel
def t24892 : CertTree := (.conflictDup 6 8 8 10)
theorem t24892_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,5,6,8,3,4] [] [] t24892 = true := by
  decide +kernel
def t24891 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(4,p 0x38a1082)] [])
theorem t24891_ok : checkTreeNode 12 85 9 [1,0,0,2,0,8,5,6,0,3,4] [] [] t24891 = true := by
  decide +kernel
def t24890 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t24890_ok : checkTreeNode 12 85 9 [1,0,0,2,8,0,5,6,0,3,4] [] [] t24890 = true := by
  decide +kernel
def t24889 : CertTree := (.dual 10002 [(556,p 0xb96940b49c9a2394818a3162882),(555,p 0xb96940a49c89e314814a3122082),(556,p 0xd14a50a1082),(555,p 0x18c60a1082)] [])
theorem t24889_ok : checkTreeNode 12 85 9 [1,0,8,2,0,0,5,6,0,3,4] [] [] t24889 = true := by
  decide +kernel
def t24888 : CertTree := (.advance 0 2 t48471)
theorem t24888_ok : checkTreeNode 12 85 9 [1,8,0,2,0,0,5,6,0,3,4] [] [] t24888 = true := by
  dsimp only [t24888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48471_ok]
  decide +kernel
def t24887 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t24887_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,5,6,0,3,4] [8] [] t24887 = true := by
  decide +kernel
def t24886 : CertTree := (.conflictDup 5 7 8 10)
theorem t24886_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,5,0,8,3,4] [] [] t24886 = true := by
  decide +kernel
def t24885 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(4,p 0x38a1082)] [])
theorem t24885_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,5,8,0,3,4] [] [] t24885 = true := by
  decide +kernel
def t24884 : CertTree := (.dual 4998 [(104,p 0xbae5a0e2d0616828b41079e3882),(1042,p 0x1744841c48a1082),(677,p 0x842048a1082),(156,p 0x21080a1082)] [])
theorem t24884_ok : checkTreeNode 12 85 9 [1,0,0,2,8,6,5,0,0,3,4] [] [] t24884 = true := by
  decide +kernel
def t24883 : CertTree := (.branch false t48466 [(1,t48467),(4,t48468),(7,t48469),(8,t48470)])
theorem t24883_ok : checkTreeNode 12 85 9 [1,0,8,2,0,6,5,0,0,3,4] [] [] t24883 = true := by
  dsimp only [t24883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48466_ok,t48467_ok,t48468_ok,t48469_ok,t48470_ok]
  decide +kernel
def t24882 : CertTree := (.advance 0 2 t48465)
theorem t24882_ok : checkTreeNode 12 85 9 [1,8,0,2,0,6,5,0,0,3,4] [] [] t24882 = true := by
  dsimp only [t24882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48465_ok]
  decide +kernel
def t24881 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t24881_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,5,0,0,3,4] [8] [] t24881 = true := by
  decide +kernel
def t12125 : CertTree := (.advance 8 10 t24905)
theorem t12125_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,0,5,3,4] [] [] t12125 = true := by
  dsimp only [t12125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24905_ok]
  decide +kernel
def t12124 : CertTree := (.branch false t24899 [(1,t24900),(2,t24901),(4,t24902),(5,t24903),(8,t24904)])
theorem t12124_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,6,5,0,3,4] [] [] t12124 = true := by
  dsimp only [t12124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24899_ok,t24900_ok,t24901_ok,t24902_ok,t24903_ok,t24904_ok]
  decide +kernel
def t12123 : CertTree := (.branch false t24893 [(1,t24894),(2,t24895),(4,t24896),(6,t24897),(8,t24898)])
theorem t12123_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,5,0,3,4] [] [] t12123 = true := by
  dsimp only [t12123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24893_ok,t24894_ok,t24895_ok,t24896_ok,t24897_ok,t24898_ok]
  decide +kernel
def t12122 : CertTree := (.branch false t24887 [(1,t24888),(2,t24889),(4,t24890),(5,t24891),(8,t24892)])
theorem t12122_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,5,6,0,3,4] [] [] t12122 = true := by
  dsimp only [t12122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24887_ok,t24888_ok,t24889_ok,t24890_ok,t24891_ok,t24892_ok]
  decide +kernel
def t12121 : CertTree := (.branch false t24881 [(1,t24882),(2,t24883),(4,t24884),(7,t24885),(8,t24886)])
theorem t12121_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,5,0,0,3,4] [] [] t12121 = true := by
  dsimp only [t12121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24881_ok,t24882_ok,t24883_ok,t24884_ok,t24885_ok,t24886_ok]
  decide +kernel
def t5100 : CertTree := (.dual 10000 [(278,p 0x5513c72905922082),(833,p 0x4d13c62905922082),(139,p 0x3cf34629048a1082),(972,p 0x3cf2c529048a1082),(556,p 0x3cd14a50a1082)] [])
theorem t5100_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,6,5,3,4] [] [] t5100 = true := by
  decide +kernel
def t5099 : CertTree := (.dual 10000 [(909,p 0xb9683913c72905922082),(1818,p 0x10840f2c529048a1082),(455,p 0xa1082)] [])
theorem t5099_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,6,0,5,3,4] [] [] t5099 = true := by
  decide +kernel
def t5098 : CertTree := (.advance 9 11 t12125)
theorem t5098_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,0,0,5,3,4] [] [] t5098 = true := by
  dsimp only [t5098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12125_ok]
  decide +kernel
def t5097 : CertTree := (.conflictDup 3 5 8 10)
theorem t5097_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,0,0,5,3,4] [] [] t5097 = true := by
  decide +kernel
def t5096 : CertTree := (.conflictDup 2 4 8 10)
theorem t5096_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,0,0,5,3,4] [] [] t5096 = true := by
  decide +kernel
def t5095 : CertTree := (.conflictDup 0 2 9 11)
theorem t5095_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,0,0,5,3,4] [] [] t5095 = true := by
  decide +kernel
def t5094 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t5094_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,0,5,3,4] [6] [] t5094 = true := by
  decide +kernel
def t5093 : CertTree := (.dual 10000 [(278,p 0x5513c72905922082),(833,p 0x4d13c62905922082),(139,p 0x3cf34629048a1082),(972,p 0x3cf2c529048a1082),(556,p 0x3cd14a50a1082)] [])
theorem t5093_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,5,6,3,4] [] [] t5093 = true := by
  decide +kernel
def t5092 : CertTree := (.advance 9 11 t12124)
theorem t5092_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,6,5,0,3,4] [] [] t5092 = true := by
  dsimp only [t5092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12124_ok]
  decide +kernel
def t5091 : CertTree := (.advance 9 11 t12123)
theorem t5091_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,0,5,0,3,4] [] [] t5091 = true := by
  dsimp only [t5091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12123_ok]
  decide +kernel
def t5090 : CertTree := (.dual 10002 [(175,p 0x172d282e99062883106962882),(527,p 0x172d282e99062873106962882),(175,p 0x172d282a89062873106962882),(176,p 0x172d282278c62863105922082),(526,p 0x4a5218c60a1082),(439,p 0xa1082)] [])
theorem t5090_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,0,5,0,3,4] [] [] t5090 = true := by
  decide +kernel
def t5089 : CertTree := (.dual 40 [(2,p 0x172d282689e314818a3162882),(3,p 0x172d282689e314814a3122082),(1,p 0x1729282289a294814a3122082),(4,p 0x1e318c),(2,p 0x39ce)] [])
theorem t5089_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,0,5,0,3,4] [] [] t5089 = true := by
  decide +kernel
def t5088 : CertTree := (.conflictDup 0 2 9 11)
theorem t5088_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,0,5,0,3,4] [] [] t5088 = true := by
  decide +kernel
def t5087 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t5087_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,5,0,3,4] [6] [] t5087 = true := by
  decide +kernel
def t5086 : CertTree := (.dual 10000 [(909,p 0xb9683913c72905922082),(1818,p 0x10840f2c529048a1082),(455,p 0xa1082)] [])
theorem t5086_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,0,6,3,4] [] [] t5086 = true := by
  decide +kernel
def t5085 : CertTree := (.advance 9 11 t12122)
theorem t5085_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,6,0,3,4] [] [] t5085 = true := by
  dsimp only [t5085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12122_ok]
  decide +kernel
def t5084 : CertTree := (.advance 9 11 t12121)
theorem t5084_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,5,0,0,3,4] [] [] t5084 = true := by
  dsimp only [t5084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12121_ok]
  decide +kernel
def t5083 : CertTree := (.dual 10001 [(667,p 0x175cb41c89062883106962882),(333,p 0x175ca41c88e62873106962882),(667,p 0x525218c60a1082),(333,p 0xa1082)] [])
theorem t5083_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,5,0,0,3,4] [] [] t5083 = true := by
  decide +kernel
def t5082 : CertTree := (.dual 10000 [(263,p 0x175cb41c89e39481ca3162882),(921,p 0x175c941c89e314814a3122082),(395,p 0x1744841c89a294814a3122082),(526,p 0x318c)] [])
theorem t5082_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,5,0,0,3,4] [] [] t5082 = true := by
  decide +kernel
def t5081 : CertTree := (.conflictDup 0 2 9 11)
theorem t5081_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,5,0,0,3,4] [] [] t5081 = true := by
  decide +kernel
def t5080 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t5080_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,0,0,3,4] [6] [] t5080 = true := by
  decide +kernel
def t1809 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t1809_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,0,0,0,0,3] [5] [] t1809 = true := by
  decide +kernel
def t1807 : CertTree := (.branch false t5094 [(1,t5095),(2,t5096),(4,t5097),(5,t5098),(6,t5099),(7,t5100)])
theorem t1807_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,0,5,3,4] [] [] t1807 = true := by
  dsimp only [t1807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5094_ok,t5095_ok,t5096_ok,t5097_ok,t5098_ok,t5099_ok,t5100_ok]
  decide +kernel
def t1806 : CertTree := (.branch false t5087 [(1,t5088),(2,t5089),(4,t5090),(5,t5091),(6,t5092),(8,t5093)])
theorem t1806_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,5,0,3,4] [] [] t1806 = true := by
  dsimp only [t1806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5087_ok,t5088_ok,t5089_ok,t5090_ok,t5091_ok,t5092_ok,t5093_ok]
  decide +kernel
def t1805 : CertTree := (.branch false t5080 [(1,t5081),(2,t5082),(4,t5083),(5,t5084),(7,t5085),(8,t5086)])
theorem t1805_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,5,0,0,3,4] [] [] t1805 = true := by
  dsimp only [t1805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5080_ok,t5081_ok,t5082_ok,t5083_ok,t5084_ok,t5085_ok,t5086_ok]
  decide +kernel
end Pure12L85
