import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201560 : CertTree := (.conflictDup 1 4 7 10)
theorem t201560_ok : checkTreeNode 12 85 14 [2,6,12,11,0,1,4,13,9,7,3] [] [] t201560 = true := by
  decide +kernel
def t201559 : CertTree := (.conflictDup 1 3 4 7)
theorem t201559_ok : checkTreeNode 12 85 14 [2,6,12,11,13,1,4,0,9,7,3] [] [] t201559 = true := by
  decide +kernel
def t201558 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t201558_ok : checkTreeNode 12 85 14 [2,6,12,11,0,1,4,0,9,7,3] [13] [] t201558 = true := by
  decide +kernel
def t201557 : CertTree := (.conflictDup 5 7 8 10)
theorem t201557_ok : checkTreeNode 12 85 14 [2,5,0,4,11,1,13,10,8,6,3] [] [] t201557 = true := by
  decide +kernel
def t201556 : CertTree := (.conflictDup 2 4 8 11)
theorem t201556_ok : checkTreeNode 12 85 14 [2,5,13,4,11,1,0,10,8,6,3] [] [] t201556 = true := by
  decide +kernel
def t201555 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201555_ok : checkTreeNode 12 85 14 [2,5,0,4,11,1,0,10,8,6,3] [13] [] t201555 = true := by
  decide +kernel
def t186398 : CertTree := (.conflictDup 6 8 8 10)
theorem t186398_ok : checkTreeNode 12 85 13 [2,6,0,11,0,1,4,12,9,7,3] [] [] t186398 = true := by
  decide +kernel
def t186397 : CertTree := (.dual 4 [(1,p 0x4c841c420c24318818c2)] [])
theorem t186397_ok : checkTreeNode 12 85 13 [2,6,0,11,12,1,4,0,9,7,3] [] [] t186397 = true := by
  decide +kernel
def t186396 : CertTree := (.branch false t201558 [(4,t201559),(7,t201560)])
theorem t186396_ok : checkTreeNode 12 85 13 [2,6,12,11,0,1,4,0,9,7,3] [] [] t186396 = true := by
  dsimp only [t186396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201558_ok,t201559_ok,t201560_ok]
  decide +kernel
def t186395 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186395_ok : checkTreeNode 12 85 13 [2,6,0,11,0,1,4,0,9,7,3] [12] [] t186395 = true := by
  decide +kernel
def t186394 : CertTree := (.conflictDup 5 8 8 10)
theorem t186394_ok : checkTreeNode 12 85 13 [2,7,0,4,0,1,10,6,12,5,3] [] [] t186394 = true := by
  decide +kernel
def t186393 : CertTree := (.conflictDup 3 5 6 8)
theorem t186393_ok : checkTreeNode 12 85 13 [2,7,0,4,12,1,10,6,0,5,3] [] [] t186393 = true := by
  decide +kernel
def t186392 : CertTree := (.conflictDup 2 4 6 8)
theorem t186392_ok : checkTreeNode 12 85 13 [2,7,12,4,0,1,10,6,0,5,3] [] [] t186392 = true := by
  decide +kernel
def t186391 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186391_ok : checkTreeNode 12 85 13 [2,7,0,4,0,1,10,6,0,5,3] [12] [] t186391 = true := by
  decide +kernel
def t186390 : CertTree := (.branch false t201555 [(2,t201556),(6,t201557)])
theorem t186390_ok : checkTreeNode 12 85 13 [2,5,0,4,11,1,0,10,8,6,3] [] [] t186390 = true := by
  dsimp only [t186390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201555_ok,t201556_ok,t201557_ok]
  decide +kernel
def t186389 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t186389_ok : checkTreeNode 12 85 13 [2,5,0,4,0,1,10,12,8,6,3] [] [] t186389 = true := by
  decide +kernel
def t186388 : CertTree := (.conflictDup 3 6 8 11)
theorem t186388_ok : checkTreeNode 12 85 13 [2,5,0,4,12,1,10,0,8,6,3] [] [] t186388 = true := by
  decide +kernel
def t186387 : CertTree := (.conflictDup 1 3 8 11)
theorem t186387_ok : checkTreeNode 12 85 13 [2,5,12,4,0,1,10,0,8,6,3] [] [] t186387 = true := by
  decide +kernel
def t186386 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186386_ok : checkTreeNode 12 85 13 [2,5,0,4,0,1,10,0,8,6,3] [12] [] t186386 = true := by
  decide +kernel
def t186385 : CertTree := (.conflictDup 6 8 8 10)
theorem t186385_ok : checkTreeNode 12 85 13 [2,5,0,4,0,1,10,8,12,6,3] [] [] t186385 = true := by
  decide +kernel
def t186384 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186384_ok : checkTreeNode 12 85 13 [2,5,0,4,12,1,10,8,0,6,3] [] [] t186384 = true := by
  decide +kernel
def t186383 : CertTree := (.conflictDup 0 3 5 8)
theorem t186383_ok : checkTreeNode 12 85 13 [2,5,12,4,0,1,10,8,0,6,3] [] [] t186383 = true := by
  decide +kernel
def t186382 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186382_ok : checkTreeNode 12 85 13 [2,5,0,4,0,1,10,8,0,6,3] [12] [] t186382 = true := by
  decide +kernel
def t186381 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t186381_ok : checkTreeNode 12 85 13 [2,5,0,4,0,1,9,12,6,8,3] [] [] t186381 = true := by
  decide +kernel
def t186380 : CertTree := (.conflictDup 3 6 8 11)
theorem t186380_ok : checkTreeNode 12 85 13 [2,5,0,4,12,1,9,0,6,8,3] [] [] t186380 = true := by
  decide +kernel
def t186379 : CertTree := (.conflictDup 1 3 8 11)
theorem t186379_ok : checkTreeNode 12 85 13 [2,5,12,4,0,1,9,0,6,8,3] [] [] t186379 = true := by
  decide +kernel
def t186378 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186378_ok : checkTreeNode 12 85 13 [2,5,0,4,0,1,9,0,6,8,3] [12] [] t186378 = true := by
  decide +kernel
def t157537 : CertTree := (.conflictDup 5 8 8 10)
theorem t157537_ok : checkTreeNode 12 85 12 [2,6,0,0,0,1,4,11,9,7,3] [] [] t157537 = true := by
  decide +kernel
def t157536 : CertTree := (.conflictDup 4 7 8 10)
theorem t157536_ok : checkTreeNode 12 85 12 [2,6,0,0,11,1,4,0,9,7,3] [] [] t157536 = true := by
  decide +kernel
def t157535 : CertTree := (.branch false t186395 [(2,t186396),(4,t186397),(7,t186398)])
theorem t157535_ok : checkTreeNode 12 85 12 [2,6,0,11,0,1,4,0,9,7,3] [] [] t157535 = true := by
  dsimp only [t157535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186395_ok,t186396_ok,t186397_ok,t186398_ok]
  decide +kernel
def t157534 : CertTree := (.conflictDup 0 3 8 11)
theorem t157534_ok : checkTreeNode 12 85 12 [2,6,11,0,0,1,4,0,9,7,3] [] [] t157534 = true := by
  decide +kernel
def t157533 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t157533_ok : checkTreeNode 12 85 12 [2,6,0,0,0,1,4,0,9,7,3] [11] [] t157533 = true := by
  decide +kernel
def t157532 : CertTree := (.branch false t186391 [(2,t186392),(4,t186393),(8,t186394)])
theorem t157532_ok : checkTreeNode 12 85 12 [2,7,0,4,0,1,10,6,0,5,3] [] [] t157532 = true := by
  dsimp only [t157532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186391_ok,t186392_ok,t186393_ok,t186394_ok]
  decide +kernel
def t157531 : CertTree := (.dual 20 [(1,p 0x22414834418820c2),(2,p 0x1e314824418820c2)] [])
theorem t157531_ok : checkTreeNode 12 85 12 [2,5,0,4,0,1,11,10,8,6,3] [] [] t157531 = true := by
  decide +kernel
def t157530 : CertTree := (.advance 4 6 t186390)
theorem t157530_ok : checkTreeNode 12 85 12 [2,5,0,4,11,1,0,10,8,6,3] [] [] t157530 = true := by
  dsimp only [t157530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186390_ok]
  decide +kernel
def t157529 : CertTree := (.conflictDup 0 3 7 9)
theorem t157529_ok : checkTreeNode 12 85 12 [2,5,11,4,0,1,0,10,8,6,3] [] [] t157529 = true := by
  decide +kernel
def t157528 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157528_ok : checkTreeNode 12 85 12 [2,5,0,4,0,1,0,10,8,6,3] [11] [] t157528 = true := by
  decide +kernel
def t157527 : CertTree := (.branch false t186386 [(2,t186387),(4,t186388),(7,t186389)])
theorem t157527_ok : checkTreeNode 12 85 12 [2,5,0,4,0,1,10,0,8,6,3] [] [] t157527 = true := by
  dsimp only [t157527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186386_ok,t186387_ok,t186388_ok,t186389_ok]
  decide +kernel
def t157526 : CertTree := (.conflictDup 6 8 8 11)
theorem t157526_ok : checkTreeNode 12 85 12 [2,5,0,4,0,1,11,8,10,6,3] [] [] t157526 = true := by
  decide +kernel
def t157525 : CertTree := (.conflictDup 3 6 8 10)
theorem t157525_ok : checkTreeNode 12 85 12 [2,5,0,4,11,1,0,8,10,6,3] [] [] t157525 = true := by
  decide +kernel
def t157524 : CertTree := (.conflictDup 1 3 8 10)
theorem t157524_ok : checkTreeNode 12 85 12 [2,5,11,4,0,1,0,8,10,6,3] [] [] t157524 = true := by
  decide +kernel
def t157523 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157523_ok : checkTreeNode 12 85 12 [2,5,0,4,0,1,0,8,10,6,3] [11] [] t157523 = true := by
  decide +kernel
def t157522 : CertTree := (.branch false t186382 [(2,t186383),(4,t186384),(8,t186385)])
theorem t157522_ok : checkTreeNode 12 85 12 [2,5,0,4,0,1,10,8,0,6,3] [] [] t157522 = true := by
  dsimp only [t157522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186382_ok,t186383_ok,t186384_ok,t186385_ok]
  decide +kernel
def t157521 : CertTree := (.branch false t186378 [(2,t186379),(4,t186380),(7,t186381)])
theorem t157521_ok : checkTreeNode 12 85 12 [2,5,0,4,0,1,9,0,6,8,3] [] [] t157521 = true := by
  dsimp only [t157521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186378_ok,t186379_ok,t186380_ok,t186381_ok]
  decide +kernel
def t117615 : CertTree := (.branch false t157533 [(2,t157534),(3,t157535),(4,t157536),(7,t157537)])
theorem t117615_ok : checkTreeNode 12 85 11 [2,6,0,0,0,1,4,0,9,7,3] [] [] t117615 = true := by
  dsimp only [t117615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157533_ok,t157534_ok,t157535_ok,t157536_ok,t157537_ok]
  decide +kernel
def t117614 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t117614_ok : checkTreeNode 12 85 11 [2,7,0,4,0,1,0,10,6,5,3] [] [] t117614 = true := by
  decide +kernel
def t117613 : CertTree := (.conflictDup 5 7 8 10)
theorem t117613_ok : checkTreeNode 12 85 11 [2,7,0,4,0,1,10,0,6,5,3] [] [] t117613 = true := by
  decide +kernel
def t117612 : CertTree := (.conflictDup 3 5 8 11)
theorem t117612_ok : checkTreeNode 12 85 11 [2,7,0,4,10,1,0,0,6,5,3] [] [] t117612 = true := by
  decide +kernel
def t117611 : CertTree := (.conflictDup 2 4 8 11)
theorem t117611_ok : checkTreeNode 12 85 11 [2,7,10,4,0,1,0,0,6,5,3] [] [] t117611 = true := by
  decide +kernel
def t117610 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117610_ok : checkTreeNode 12 85 11 [2,7,0,4,0,1,0,0,6,5,3] [10] [] t117610 = true := by
  decide +kernel
def t117609 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t117609_ok : checkTreeNode 12 85 11 [2,7,0,4,0,1,0,6,10,5,3] [] [] t117609 = true := by
  decide +kernel
def t117608 : CertTree := (.advance 5 7 t157532)
theorem t117608_ok : checkTreeNode 12 85 11 [2,7,0,4,0,1,10,6,0,5,3] [] [] t117608 = true := by
  dsimp only [t117608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157532_ok]
  decide +kernel
def t117607 : CertTree := (.dual 9996 [(333,p 0x5cb4a0b96730939441c834618830c2),(500,p 0x5cb4a0992730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t117607_ok : checkTreeNode 12 85 11 [2,7,0,4,10,1,0,6,0,5,3] [] [] t117607 = true := by
  decide +kernel
def t117606 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117606_ok : checkTreeNode 12 85 11 [2,7,10,4,0,1,0,6,0,5,3] [] [] t117606 = true := by
  decide +kernel
def t117605 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117605_ok : checkTreeNode 12 85 11 [2,7,0,4,0,1,0,6,0,5,3] [10] [] t117605 = true := by
  decide +kernel
def t117604 : CertTree := (.branch false t157528 [(2,t157529),(4,t157530),(6,t157531)])
theorem t117604_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,0,10,8,6,3] [] [] t117604 = true := by
  dsimp only [t117604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157528_ok,t157529_ok,t157530_ok,t157531_ok]
  decide +kernel
def t117603 : CertTree := (.advance 5 7 t157527)
theorem t117603_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,10,0,8,6,3] [] [] t117603 = true := by
  dsimp only [t117603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157527_ok]
  decide +kernel
def t117602 : CertTree := (.conflictDup 3 5 8 10)
theorem t117602_ok : checkTreeNode 12 85 11 [2,5,0,4,10,1,0,0,8,6,3] [] [] t117602 = true := by
  decide +kernel
def t117601 : CertTree := (.conflictDup 0 3 8 11)
theorem t117601_ok : checkTreeNode 12 85 11 [2,5,10,4,0,1,0,0,8,6,3] [] [] t117601 = true := by
  decide +kernel
def t117600 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117600_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,0,0,8,6,3] [10] [] t117600 = true := by
  decide +kernel
def t117599 : CertTree := (.branch false t157523 [(2,t157524),(4,t157525),(6,t157526)])
theorem t117599_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,0,8,10,6,3] [] [] t117599 = true := by
  dsimp only [t117599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157523_ok,t157524_ok,t157525_ok,t157526_ok]
  decide +kernel
def t117598 : CertTree := (.advance 5 7 t157522)
theorem t117598_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,10,8,0,6,3] [] [] t117598 = true := by
  dsimp only [t117598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157522_ok]
  decide +kernel
def t117597 : CertTree := (.dual 9996 [(333,p 0x5cb4a0b96730939441c834618830c2),(500,p 0x5cb4a0992730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t117597_ok : checkTreeNode 12 85 11 [2,5,0,4,10,1,0,8,0,6,3] [] [] t117597 = true := by
  decide +kernel
def t117596 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117596_ok : checkTreeNode 12 85 11 [2,5,10,4,0,1,0,8,0,6,3] [] [] t117596 = true := by
  decide +kernel
def t117595 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117595_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,0,8,0,6,3] [10] [] t117595 = true := by
  decide +kernel
def t117594 : CertTree := (.conflictDup 5 7 9 11)
theorem t117594_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,10,9,6,8,3] [] [] t117594 = true := by
  decide +kernel
def t117593 : CertTree := (.conflictDup 4 6 9 11)
theorem t117593_ok : checkTreeNode 12 85 11 [2,5,0,4,10,1,0,9,6,8,3] [] [] t117593 = true := by
  decide +kernel
def t117592 : CertTree := (.conflictDup 0 3 8 11)
theorem t117592_ok : checkTreeNode 12 85 11 [2,5,10,4,0,1,0,9,6,8,3] [] [] t117592 = true := by
  decide +kernel
def t117591 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117591_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,0,9,6,8,3] [10] [] t117591 = true := by
  decide +kernel
def t117590 : CertTree := (.advance 9 11 t157521)
theorem t117590_ok : checkTreeNode 12 85 11 [2,5,0,4,0,1,9,0,6,8,3] [] [] t117590 = true := by
  dsimp only [t117590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157521_ok]
  decide +kernel
def t78725 : CertTree := (.advance 9 11 t117615)
theorem t78725_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,4,0,9,7,3] [] [] t78725 = true := by
  dsimp only [t78725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117615_ok]
  decide +kernel
def t78724 : CertTree := (.dual 9998 [(714,p 0xb96940b49c5a4c45134418820c2),(1429,p 0x25291a48e18c4),(1428,p 0x1218c6)] [])
theorem t78724_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,4,9,0,7,3] [] [] t78724 = true := by
  decide +kernel
def t78723 : CertTree := (.conflictDup 4 6 9 11)
theorem t78723_ok : checkTreeNode 12 85 10 [2,6,0,0,9,1,4,0,0,7,3] [] [] t78723 = true := by
  decide +kernel
def t78722 : CertTree := (.dual 10003 [(444,p 0xbae5a0e2d062641483c718838c2),(223,p 0xbae5a0e2d0622394834418820c2),(444,p 0x4c842018c6),(1111,p 0x94a418c6)] [])
theorem t78722_ok : checkTreeNode 12 85 10 [2,6,0,9,0,1,4,0,0,7,3] [] [] t78722 = true := by
  decide +kernel
def t78721 : CertTree := (.dual 3 [(1,p 0x2e89083884187922106)] [])
theorem t78721_ok : checkTreeNode 12 85 10 [2,6,9,0,0,1,4,0,0,7,3] [] [] t78721 = true := by
  decide +kernel
def t78720 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t78720_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,4,0,0,7,3] [9] [] t78720 = true := by
  decide +kernel
def t78719 : CertTree := (.branch false t117610 [(2,t117611),(4,t117612),(6,t117613),(7,t117614)])
theorem t78719_ok : checkTreeNode 12 85 10 [2,7,0,4,0,1,0,0,6,5,3] [] [] t78719 = true := by
  dsimp only [t78719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117610_ok,t117611_ok,t117612_ok,t117613_ok,t117614_ok]
  decide +kernel
def t78718 : CertTree := (.branch false t117605 [(2,t117606),(4,t117607),(6,t117608),(8,t117609)])
theorem t78718_ok : checkTreeNode 12 85 10 [2,7,0,4,0,1,0,6,0,5,3] [] [] t78718 = true := by
  dsimp only [t78718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117605_ok,t117606_ok,t117607_ok,t117608_ok,t117609_ok]
  decide +kernel
def t78717 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t78717_ok : checkTreeNode 12 85 10 [2,6,0,4,0,1,0,9,5,7,3] [] [] t78717 = true := by
  decide +kernel
def t78716 : CertTree := (.conflictDup 5 7 9 11)
theorem t78716_ok : checkTreeNode 12 85 10 [2,6,0,4,0,1,9,0,5,7,3] [] [] t78716 = true := by
  decide +kernel
def t78715 : CertTree := (.conflictDup 4 6 9 11)
theorem t78715_ok : checkTreeNode 12 85 10 [2,6,0,4,9,1,0,0,5,7,3] [] [] t78715 = true := by
  decide +kernel
def t78714 : CertTree := (.conflictDup 1 3 8 11)
theorem t78714_ok : checkTreeNode 12 85 10 [2,6,9,4,0,1,0,0,5,7,3] [] [] t78714 = true := by
  decide +kernel
def t78713 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78713_ok : checkTreeNode 12 85 10 [2,6,0,4,0,1,0,0,5,7,3] [9] [] t78713 = true := by
  decide +kernel
def t78712 : CertTree := (.branch false t117600 [(2,t117601),(4,t117602),(6,t117603),(7,t117604)])
theorem t78712_ok : checkTreeNode 12 85 10 [2,5,0,4,0,1,0,0,8,6,3] [] [] t78712 = true := by
  dsimp only [t78712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117600_ok,t117601_ok,t117602_ok,t117603_ok,t117604_ok]
  decide +kernel
def t78711 : CertTree := (.branch false t117595 [(2,t117596),(4,t117597),(6,t117598),(8,t117599)])
theorem t78711_ok : checkTreeNode 12 85 10 [2,5,0,4,0,1,0,8,0,6,3] [] [] t78711 = true := by
  dsimp only [t78711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117595_ok,t117596_ok,t117597_ok,t117598_ok,t117599_ok]
  decide +kernel
def t78710 : CertTree := (.branch false t117591 [(2,t117592),(4,t117593),(6,t117594)])
theorem t78710_ok : checkTreeNode 12 85 10 [2,5,0,4,0,1,0,9,6,8,3] [] [] t78710 = true := by
  dsimp only [t78710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117591_ok,t117592_ok,t117593_ok,t117594_ok]
  decide +kernel
def t78709 : CertTree := (.advance 5 7 t117590)
theorem t78709_ok : checkTreeNode 12 85 10 [2,5,0,4,0,1,9,0,6,8,3] [] [] t78709 = true := by
  dsimp only [t78709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117590_ok]
  decide +kernel
def t78708 : CertTree := (.conflictDup 3 6 8 10)
theorem t78708_ok : checkTreeNode 12 85 10 [2,5,0,4,9,1,0,0,6,8,3] [] [] t78708 = true := by
  decide +kernel
def t78707 : CertTree := (.conflictDup 1 3 8 10)
theorem t78707_ok : checkTreeNode 12 85 10 [2,5,9,4,0,1,0,0,6,8,3] [] [] t78707 = true := by
  decide +kernel
def t78706 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78706_ok : checkTreeNode 12 85 10 [2,5,0,4,0,1,0,0,6,8,3] [9] [] t78706 = true := by
  decide +kernel
def t42850 : CertTree := (.branch false t78720 [(2,t78721),(3,t78722),(4,t78723),(7,t78724),(8,t78725)])
theorem t42850_ok : checkTreeNode 12 85 9 [2,6,0,0,0,1,4,0,0,7,3] [] [] t42850 = true := by
  dsimp only [t42850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78720_ok,t78721_ok,t78722_ok,t78723_ok,t78724_ok,t78725_ok]
  decide +kernel
def t42849 : CertTree := (.advance 0 2 t78719)
theorem t42849_ok : checkTreeNode 12 85 9 [2,7,0,4,0,1,0,0,6,5,3] [] [] t42849 = true := by
  dsimp only [t42849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78719_ok]
  decide +kernel
def t42848 : CertTree := (.advance 0 2 t78718)
theorem t42848_ok : checkTreeNode 12 85 9 [2,7,0,4,0,1,0,6,0,5,3] [] [] t42848 = true := by
  dsimp only [t42848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78718_ok]
  decide +kernel
def t42847 : CertTree := (.branch false t78713 [(2,t78714),(4,t78715),(6,t78716),(7,t78717)])
theorem t42847_ok : checkTreeNode 12 85 9 [2,6,0,4,0,1,0,0,5,7,3] [] [] t42847 = true := by
  dsimp only [t42847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78713_ok,t78714_ok,t78715_ok,t78716_ok,t78717_ok]
  decide +kernel
def t42846 : CertTree := (.advance 9 11 t78712)
theorem t42846_ok : checkTreeNode 12 85 9 [2,5,0,4,0,1,0,0,8,6,3] [] [] t42846 = true := by
  dsimp only [t42846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78712_ok]
  decide +kernel
def t42845 : CertTree := (.advance 9 11 t78711)
theorem t42845_ok : checkTreeNode 12 85 9 [2,5,0,4,0,1,0,8,0,6,3] [] [] t42845 = true := by
  dsimp only [t42845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78711_ok]
  decide +kernel
def t42844 : CertTree := (.conflictDup 5 7 9 11)
theorem t42844_ok : checkTreeNode 12 85 9 [2,5,0,4,0,1,8,0,0,6,3] [] [] t42844 = true := by
  decide +kernel
def t42843 : CertTree := (.conflictDup 4 6 9 11)
theorem t42843_ok : checkTreeNode 12 85 9 [2,5,0,4,8,1,0,0,0,6,3] [] [] t42843 = true := by
  decide +kernel
def t42842 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t42842_ok : checkTreeNode 12 85 9 [2,5,8,4,0,1,0,0,0,6,3] [] [] t42842 = true := by
  decide +kernel
def t42841 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42841_ok : checkTreeNode 12 85 9 [2,5,0,4,0,1,0,0,0,6,3] [8] [] t42841 = true := by
  decide +kernel
def t42840 : CertTree := (.branch false t78706 [(2,t78707),(4,t78708),(6,t78709),(7,t78710)])
theorem t42840_ok : checkTreeNode 12 85 9 [2,5,0,4,0,1,0,0,6,8,3] [] [] t42840 = true := by
  dsimp only [t42840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78706_ok,t78707_ok,t78708_ok,t78709_ok,t78710_ok]
  decide +kernel
def t42839 : CertTree := (.dual 9996 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t42839_ok : checkTreeNode 12 85 9 [2,5,0,4,0,1,0,8,6,0,3] [] [] t42839 = true := by
  decide +kernel
def t42838 : CertTree := (.dual 10002 [(1111,p 0x172d492a4a0e25061e394824418820c2),(556,p 0x172d4926420e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t42838_ok : checkTreeNode 12 85 9 [2,5,0,4,0,1,8,0,6,0,3] [] [] t42838 = true := by
  decide +kernel
def t42837 : CertTree := (.dual 10000 [(128,p 0x172d492eb96730939449c834618830c2),(598,p 0x172d492e992730839439c834618830c2),(1283,p 0xb96a4933c739818c6)] [])
theorem t42837_ok : checkTreeNode 12 85 9 [2,5,0,4,8,1,0,0,6,0,3] [] [] t42837 = true := by
  decide +kernel
def t42836 : CertTree := (.dual 10000 [(833,p 0x5cb524ba641cc3c62902946),(834,p 0x2e5a924d120e61e3148),(416,p 0xb96a4933c7398314a)] [])
theorem t42836_ok : checkTreeNode 12 85 9 [2,5,8,4,0,1,0,0,6,0,3] [] [] t42836 = true := by
  decide +kernel
def t42835 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t42835_ok : checkTreeNode 12 85 9 [2,5,0,4,0,1,0,0,6,0,3] [8] [] t42835 = true := by
  decide +kernel
def t21516 : CertTree := (.advance 0 2 t42850)
theorem t21516_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,4,0,0,7,3] [] [] t21516 = true := by
  dsimp only [t21516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42850_ok]
  decide +kernel
def t21515 : CertTree := (.dual 10005 [(390,p 0x2e5a925cb41c5a0c4d13c718838c2),(173,p 0x2e5a925cb41c5a0c44f34418820c2),(476,p 0x2e5a924c841c420c3c924318818c2),(866,p 0x2d4a1218c6)] [])
theorem t21515_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,4,0,7,0,3] [] [] t21515 = true := by
  decide +kernel
def t21514 : CertTree := (.dual 9998 [(526,p 0x2eb96940b49c5a4c45134618828c2),(263,p 0x2eb96940949c4a4c44d24418820c2),(702,p 0xba64a503491c318818c2),(176,p 0x2e4a522c91c318818c2),(701,p 0xb5282108)] [])
theorem t21514_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,4,7,0,0,3] [] [] t21514 = true := by
  decide +kernel
def t21513 : CertTree := (.conflictDup 0 2 4 6)
theorem t21513_ok : checkTreeNode 12 85 8 [2,6,0,0,7,1,4,0,0,0,3] [] [] t21513 = true := by
  decide +kernel
def t21512 : CertTree := (.dual 10002 [(238,p 0x2ebae5a0e2d062641483c718838c2),(357,p 0x2ebaa4a0e25061e394824418820c2),(357,p 0x2ebaa4a0e25061e314824418820c2),(358,p 0x2eba6420e21061e314824418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t21512_ok : checkTreeNode 12 85 8 [2,6,0,7,0,1,4,0,0,0,3] [] [] t21512 = true := by
  decide +kernel
def t21511 : CertTree := (.dual 20 [(1,p 0x2ebae5a0e2d062688e41872083902),(1,p 0xbae99083884186922106),(1,p 0x174c84202108),(2,p 0x2a4a52)] [])
theorem t21511_ok : checkTreeNode 12 85 8 [2,6,7,0,0,1,4,0,0,0,3] [] [] t21511 = true := by
  decide +kernel
def t21510 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t21510_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,4,0,0,0,3] [7] [] t21510 = true := by
  decide +kernel
def t21509 : CertTree := (.dual 10000 [(345,p 0x2649cc3c62905922082),(345,p 0x2641cc3c62904922082),(689,p 0x2241cc3c62904922082),(345,p 0x2241cc34629048e1082),(345,p 0x1e39cc34629038a1082)] [])
theorem t21509_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,0,7,6,5,3] [] [] t21509 = true := by
  decide +kernel
def t21508 : CertTree := (.conflictDup 5 7 9 11)
theorem t21508_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,7,0,6,5,3] [] [] t21508 = true := by
  decide +kernel
def t21507 : CertTree := (.conflictDup 4 6 9 11)
theorem t21507_ok : checkTreeNode 12 85 8 [2,0,0,4,7,1,0,0,6,5,3] [] [] t21507 = true := by
  decide +kernel
def t21506 : CertTree := (.conflictDup 2 4 8 10)
theorem t21506_ok : checkTreeNode 12 85 8 [2,0,7,4,0,1,0,0,6,5,3] [] [] t21506 = true := by
  decide +kernel
def t21505 : CertTree := (.advance 9 11 t42849)
theorem t21505_ok : checkTreeNode 12 85 8 [2,7,0,4,0,1,0,0,6,5,3] [] [] t21505 = true := by
  dsimp only [t21505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42849_ok]
  decide +kernel
def t21504 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t21504_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,0,0,6,5,3] [7] [] t21504 = true := by
  decide +kernel
def t21503 : CertTree := (.dual 9996 [(185,p 0x2e59cc5ca29069a3082),(1296,p 0x2241cc3c62904922082)] [])
theorem t21503_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,0,6,7,5,3] [] [] t21503 = true := by
  decide +kernel
def t21502 : CertTree := (.conflictDup 5 7 9 11)
theorem t21502_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,7,6,0,5,3] [] [] t21502 = true := by
  decide +kernel
def t21501 : CertTree := (.conflictDup 4 6 9 11)
theorem t21501_ok : checkTreeNode 12 85 8 [2,0,0,4,7,1,0,6,0,5,3] [] [] t21501 = true := by
  decide +kernel
def t21500 : CertTree := (.dual 10000 [(172,p 0xb9694172ce622414820a31a3082),(345,p 0xb96941320e61e314818a3122082),(345,p 0xb96941320e61e314814a3122082),(345,p 0xb96941120e61e314814a3122082),(345,p 0x1525282241cc18a5122082)] [])
theorem t21500_ok : checkTreeNode 12 85 8 [2,0,7,4,0,1,0,6,0,5,3] [] [] t21500 = true := by
  decide +kernel
def t21499 : CertTree := (.advance 9 11 t42848)
theorem t21499_ok : checkTreeNode 12 85 8 [2,7,0,4,0,1,0,6,0,5,3] [] [] t21499 = true := by
  dsimp only [t21499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42848_ok]
  decide +kernel
def t21498 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21498_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,0,6,0,5,3] [7] [] t21498 = true := by
  decide +kernel
def t21497 : CertTree := (.dual 40 [(1,p 0x2e59cc4c929069a3082),(4,p 0x2641cc3c62905922082)] [])
theorem t21497_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,0,7,5,6,3] [] [] t21497 = true := by
  decide +kernel
def t21496 : CertTree := (.dual 10 [(1,p 0x5ca41c4a0c3c72906922082),(1,p 0x42102c529048a1082),(1,p 0xa1082)] [])
theorem t21496_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,7,0,5,6,3] [] [] t21496 = true := by
  decide +kernel
def t21495 : CertTree := (.conflictDup 3 5 8 10)
theorem t21495_ok : checkTreeNode 12 85 8 [2,0,0,4,7,1,0,0,5,6,3] [] [] t21495 = true := by
  decide +kernel
def t21494 : CertTree := (.conflictDup 2 4 8 10)
theorem t21494_ok : checkTreeNode 12 85 8 [2,0,7,4,0,1,0,0,5,6,3] [] [] t21494 = true := by
  decide +kernel
def t21493 : CertTree := (.conflictDup 0 2 9 11)
theorem t21493_ok : checkTreeNode 12 85 8 [2,7,0,4,0,1,0,0,5,6,3] [] [] t21493 = true := by
  decide +kernel
def t21492 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t21492_ok : checkTreeNode 12 85 8 [2,0,0,4,0,1,0,0,5,6,3] [7] [] t21492 = true := by
  decide +kernel
def t21491 : CertTree := (.advance 0 2 t42847)
theorem t21491_ok : checkTreeNode 12 85 8 [2,6,0,4,0,1,0,0,5,7,3] [] [] t21491 = true := by
  dsimp only [t21491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42847_ok]
  decide +kernel
def t21490 : CertTree := (.dual 10003 [(417,p 0x172d4916a4172ce622414834618830c2),(833,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t21490_ok : checkTreeNode 12 85 8 [2,6,0,4,0,1,0,7,5,0,3] [] [] t21490 = true := by
  decide +kernel
def t21489 : CertTree := (.conflictDup 0 2 5 7)
theorem t21489_ok : checkTreeNode 12 85 8 [2,6,0,4,0,1,7,0,5,0,3] [] [] t21489 = true := by
  decide +kernel
def t21488 : CertTree := (.conflictDup 0 2 4 6)
theorem t21488_ok : checkTreeNode 12 85 8 [2,6,0,4,7,1,0,0,5,0,3] [] [] t21488 = true := by
  decide +kernel
def t21487 : CertTree := (.dual 10001 [(909,p 0x5cb524ba641cc3c62902946),(455,p 0x2e5a924d120e61a3148),(454,p 0x2e5a924511ce61a2948),(455,p 0x5a944511ce61a2948)] [])
theorem t21487_ok : checkTreeNode 12 85 8 [2,6,7,4,0,1,0,0,5,0,3] [] [] t21487 = true := by
  decide +kernel
def t21486 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t21486_ok : checkTreeNode 12 85 8 [2,6,0,4,0,1,0,0,5,0,3] [7] [] t21486 = true := by
  decide +kernel
def t21485 : CertTree := (.branch false t42841 [(2,t42842),(4,t42843),(6,t42844),(7,t42845),(8,t42846)])
theorem t21485_ok : checkTreeNode 12 85 8 [2,5,0,4,0,1,0,0,0,6,3] [] [] t21485 = true := by
  dsimp only [t21485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42841_ok,t42842_ok,t42843_ok,t42844_ok,t42845_ok,t42846_ok]
  decide +kernel
def t21484 : CertTree := (.branch false t42835 [(2,t42836),(4,t42837),(6,t42838),(7,t42839),(9,t42840)])
theorem t21484_ok : checkTreeNode 12 85 8 [2,5,0,4,0,1,0,0,6,0,3] [] [] t21484 = true := by
  dsimp only [t21484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42835_ok,t42836_ok,t42837_ok,t42838_ok,t42839_ok,t42840_ok]
  decide +kernel
def t10363 : CertTree := (.dual 10004 [(365,p 0x2eb96838b4189a279e3082),(208,p 0x2eb96838b41889e6922082),(104,p 0x2e990838841879a48e1882),(469,p 0x2e890838841879248e1882),(937,p 0x25291238a1082)] [])
theorem t10363_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,4,0,0,6,3] [] [] t10363 = true := by
  decide +kernel
def t10362 : CertTree := (.dual 10001 [(551,p 0x5cb524b96838b41899e79a3082),(79,p 0x5cb524b96838b41889e7922082),(315,p 0x5cb524990838841879248e1882),(866,p 0x2d4a1238a1082),(709,p 0xa5281084)] [])
theorem t10362_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,4,0,6,0,3] [] [] t10362 = true := by
  decide +kernel
def t10361 : CertTree := (.dual 9998 [(833,p 0x5d72d2816938b4988a27922082),(834,p 0x16a50b10840a1082)] [])
theorem t10361_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,4,6,0,0,3] [] [] t10361 = true := by
  decide +kernel
def t10360 : CertTree := (.dual 9998 [(294,p 0x5d75cb41c520c29052279a3082),(294,p 0x5d75ca41c4a0c25051e69a3082),(294,p 0x175d321071a38e1882),(294,p 0x5d725081a38e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t10360_ok : checkTreeNode 12 85 7 [2,0,0,0,6,1,4,0,0,0,3] [] [] t10360 = true := by
  decide +kernel
def t10359 : CertTree := (.dual 9997 [(130,p 0x5d75cb41c5a0c4c829079a3082),(389,p 0x5d75cb41c5a0c44829079a3082),(130,p 0x5d75cb41c5a0c4482907922082),(130,p 0x5d74c941c4a0c3c62904922082),(1299,p 0x5c94a438a1082)] [])
theorem t10359_ok : checkTreeNode 12 85 7 [2,0,0,6,0,1,4,0,0,0,3] [] [] t10359 = true := by
  decide +kernel
def t10358 : CertTree := (.dual 10000 [(346,p 0x5d75cb41c5a0c4d11c831e3082),(148,p 0x5d75cb41c5a0c44f1c83122082),(83,p 0x5d754941c4a0c3cd1083122082),(82,p 0x5d74c841c420c3c91083122082),(659,p 0x5d744841c420c3c910830e1882),(840,p 0x2e4a5210840a1082)] [])
theorem t10358_ok : checkTreeNode 12 85 7 [2,0,6,0,0,1,4,0,0,0,3] [] [] t10358 = true := by
  decide +kernel
def t10357 : CertTree := (.branch false t21510 [(2,t21511),(3,t21512),(4,t21513),(7,t21514),(8,t21515),(9,t21516)])
theorem t10357_ok : checkTreeNode 12 85 7 [2,6,0,0,0,1,4,0,0,0,3] [] [] t10357 = true := by
  dsimp only [t10357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21510_ok,t21511_ok,t21512_ok,t21513_ok,t21514_ok,t21515_ok,t21516_ok]
  decide +kernel
def t10356 : CertTree := (.dual 48 [(2,p 0xbaeb96838941889e6962882),(1,p 0xbaeb92838841879a5922082),(2,p 0xbaeb90838841879a4922082),(3,p 0x5d744841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t10356_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,4,0,0,0,3] [6] [] t10356 = true := by
  decide +kernel
def t10355 : CertTree := (.branch false t21504 [(1,t21505),(2,t21506),(4,t21507),(6,t21508),(7,t21509)])
theorem t10355_ok : checkTreeNode 12 85 7 [2,0,0,4,0,1,0,0,6,5,3] [] [] t10355 = true := by
  dsimp only [t10355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21504_ok,t21505_ok,t21506_ok,t21507_ok,t21508_ok,t21509_ok]
  decide +kernel
def t10354 : CertTree := (.branch false t21498 [(1,t21499),(2,t21500),(4,t21501),(6,t21502),(8,t21503)])
theorem t10354_ok : checkTreeNode 12 85 7 [2,0,0,4,0,1,0,6,0,5,3] [] [] t10354 = true := by
  dsimp only [t10354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21498_ok,t21499_ok,t21500_ok,t21501_ok,t21502_ok,t21503_ok]
  decide +kernel
def t10353 : CertTree := (.dual 9998 [(612,p 0x175cb41c5a0c44829079a3082),(102,p 0x175ca41c520c3c72906922082),(408,p 0x4c842048a1082),(409,p 0x94a438a1082),(816,p 0x25290a1082)] [])
theorem t10353_ok : checkTreeNode 12 85 7 [2,0,0,4,0,1,6,0,0,5,3] [] [] t10353 = true := by
  decide +kernel
def t10352 : CertTree := (.dual 9998 [(294,p 0x175d728e614728839079a3082),(294,p 0x175d524e612728739069a3082),(294,p 0xba688e730739438e1882),(294,p 0xba678e730739438e1882),(883,p 0x4c842038a1082)] [])
theorem t10352_ok : checkTreeNode 12 85 7 [2,0,0,4,6,1,0,0,0,5,3] [] [] t10352 = true := by
  decide +kernel
def t10351 : CertTree := (.dual 10003 [(323,p 0x175d72ce62239481ca31a3082),(322,p 0x175d120e61e314818a3122082),(323,p 0xbae890730f18a4122082),(322,p 0xbaa890730f18a4122082),(323,p 0x1544f1ce60e1082)] [])
theorem t10351_ok : checkTreeNode 12 85 7 [2,0,6,4,0,1,0,0,0,5,3] [] [] t10351 = true := by
  decide +kernel
def t10350 : CertTree := (.conflictDup 0 2 9 11)
theorem t10350_ok : checkTreeNode 12 85 7 [2,6,0,4,0,1,0,0,0,5,3] [] [] t10350 = true := by
  decide +kernel
def t10349 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t10349_ok : checkTreeNode 12 85 7 [2,0,0,4,0,1,0,0,0,5,3] [6] [] t10349 = true := by
  decide +kernel
def t10348 : CertTree := (.branch false t21492 [(1,t21493),(2,t21494),(4,t21495),(6,t21496),(7,t21497)])
theorem t10348_ok : checkTreeNode 12 85 7 [2,0,0,4,0,1,0,0,5,6,3] [] [] t10348 = true := by
  dsimp only [t10348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21492_ok,t21493_ok,t21494_ok,t21495_ok,t21496_ok,t21497_ok]
  decide +kernel
def t10347 : CertTree := (.dual 9999 [(164,p 0x2e5a922d482e59cc5ca29069a3082),(82,p 0x2e5a922d482649cc4472906922082),(1229,p 0x2e5a922d482241cc3c62904922082)] [])
theorem t10347_ok : checkTreeNode 12 85 7 [2,0,0,4,0,1,0,6,5,0,3] [] [] t10347 = true := by
  decide +kernel
def t10346 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t10346_ok : checkTreeNode 12 85 7 [2,0,0,4,0,1,6,0,5,0,3] [] [] t10346 = true := by
  decide +kernel
def t10345 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t10345_ok : checkTreeNode 12 85 7 [2,0,0,4,6,1,0,0,5,0,3] [] [] t10345 = true := by
  decide +kernel
def t10344 : CertTree := (.dual 10004 [(313,p 0x2e5a925d320e61e394818a3122082),(937,p 0x2e5a925d320e61e314814a3122082),(313,p 0x2e5a924d120e61e314814a3122082),(312,p 0xb94a48f1ce60a1082)] [])
theorem t10344_ok : checkTreeNode 12 85 7 [2,0,6,4,0,1,0,0,5,0,3] [] [] t10344 = true := by
  decide +kernel
def t10343 : CertTree := (.branch false t21486 [(2,t21487),(4,t21488),(6,t21489),(7,t21490),(9,t21491)])
theorem t10343_ok : checkTreeNode 12 85 7 [2,6,0,4,0,1,0,0,5,0,3] [] [] t10343 = true := by
  dsimp only [t10343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21486_ok,t21487_ok,t21488_ok,t21489_ok,t21490_ok,t21491_ok]
  decide +kernel
def t10342 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t10342_ok : checkTreeNode 12 85 7 [2,0,0,4,0,1,0,0,5,0,3] [6] [] t10342 = true := by
  decide +kernel
def t10341 : CertTree := (.advance 0 2 t21485)
theorem t10341_ok : checkTreeNode 12 85 7 [2,5,0,4,0,1,0,0,0,6,3] [] [] t10341 = true := by
  dsimp only [t10341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21485_ok]
  decide +kernel
def t10340 : CertTree := (.advance 0 2 t21484)
theorem t10340_ok : checkTreeNode 12 85 7 [2,5,0,4,0,1,0,0,6,0,3] [] [] t10340 = true := by
  dsimp only [t10340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21484_ok]
  decide +kernel
def t10339 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2),(833,p 0x5294)] [])
theorem t10339_ok : checkTreeNode 12 85 7 [2,5,0,4,0,1,0,6,0,0,3] [] [] t10339 = true := by
  decide +kernel
def t10338 : CertTree := (.conflictDup 0 2 5 7)
theorem t10338_ok : checkTreeNode 12 85 7 [2,5,0,4,0,1,6,0,0,0,3] [] [] t10338 = true := by
  decide +kernel
def t10337 : CertTree := (.conflictDup 0 2 4 6)
theorem t10337_ok : checkTreeNode 12 85 7 [2,5,0,4,6,1,0,0,0,0,3] [] [] t10337 = true := by
  decide +kernel
def t10336 : CertTree := (.dual 40 [(1,p 0x2ebae990730f18a40c51862882942),(4,p 0x5d74d120e61a2948),(8,p 0x174d33c7398314a),(1,p 0x174d13c7398314a)] [])
theorem t10336_ok : checkTreeNode 12 85 7 [2,5,6,4,0,1,0,0,0,0,3] [] [] t10336 = true := by
  decide +kernel
def t10335 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t10335_ok : checkTreeNode 12 85 7 [2,5,0,4,0,1,0,0,0,0,3] [6] [] t10335 = true := by
  decide +kernel
def t4218 : CertTree := (.branch false t10356 [(1,t10357),(2,t10358),(3,t10359),(4,t10360),(7,t10361),(8,t10362),(9,t10363)])
theorem t4218_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,4,0,0,0,3] [] [] t4218 = true := by
  dsimp only [t4218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10356_ok,t10357_ok,t10358_ok,t10359_ok,t10360_ok,t10361_ok,t10362_ok,t10363_ok]
  decide +kernel
def t4217 : CertTree := (.branch false t10349 [(1,t10350),(2,t10351),(4,t10352),(6,t10353),(7,t10354),(8,t10355)])
theorem t4217_ok : checkTreeNode 12 85 6 [2,0,0,4,0,1,0,0,0,5,3] [] [] t4217 = true := by
  dsimp only [t4217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10349_ok,t10350_ok,t10351_ok,t10352_ok,t10353_ok,t10354_ok,t10355_ok]
  decide +kernel
def t4216 : CertTree := (.branch false t10342 [(1,t10343),(2,t10344),(4,t10345),(6,t10346),(7,t10347),(9,t10348)])
theorem t4216_ok : checkTreeNode 12 85 6 [2,0,0,4,0,1,0,0,5,0,3] [] [] t4216 = true := by
  dsimp only [t4216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10342_ok,t10343_ok,t10344_ok,t10345_ok,t10346_ok,t10347_ok,t10348_ok]
  decide +kernel
def t4215 : CertTree := (.dual 10004 [(556,p 0x5d72d282e59cc44829069a3082),(555,p 0x5d72d282241cc3462904922082),(1111,p 0xa5281084)] [])
theorem t4215_ok : checkTreeNode 12 85 6 [2,0,0,4,0,1,0,5,0,0,3] [] [] t4215 = true := by
  decide +kernel
def t4214 : CertTree := (.dual 10003 [(714,p 0x5d75c941c4a0c3c72905922082),(715,p 0x5d754941c420c3c72905922082),(1428,p 0xa5281084)] [])
theorem t4214_ok : checkTreeNode 12 85 6 [2,0,0,4,0,1,5,0,0,0,3] [] [] t4214 = true := by
  decide +kernel
def t4213 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t4213_ok : checkTreeNode 12 85 6 [2,0,0,4,5,1,0,0,0,0,3] [] [] t4213 = true := by
  decide +kernel
def t4212 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t4212_ok : checkTreeNode 12 85 6 [2,0,5,4,0,1,0,0,0,0,3] [] [] t4212 = true := by
  decide +kernel
def t4211 : CertTree := (.branch false t10335 [(2,t10336),(4,t10337),(6,t10338),(7,t10339),(8,t10340),(9,t10341)])
theorem t4211_ok : checkTreeNode 12 85 6 [2,5,0,4,0,1,0,0,0,0,3] [] [] t4211 = true := by
  dsimp only [t4211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10335_ok,t10336_ok,t10337_ok,t10338_ok,t10339_ok,t10340_ok,t10341_ok]
  decide +kernel
def t4210 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t4210_ok : checkTreeNode 12 85 6 [2,0,0,4,0,1,0,0,0,0,3] [5] [] t4210 = true := by
  decide +kernel
def t1480 : CertTree := (.advance 5 7 t4218)
theorem t1480_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,4,0,0,0,3] [] [] t1480 = true := by
  dsimp only [t1480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4218_ok]
  decide +kernel
def t1479 : CertTree := (.dual 10004 [(365,p 0xbaebae59cc28e52279a3082),(208,p 0xbaeba649cc20e51e69a3082),(104,p 0xbae9a241cc1ce51a48e1882),(469,p 0xbae99e39cc1ce51a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t1479_ok : checkTreeNode 12 85 5 [2,0,0,0,4,1,0,0,0,0,3] [] [] t1479 = true := by
  decide +kernel
def t1478 : CertTree := (.branch false t4210 [(1,t4211),(2,t4212),(4,t4213),(6,t4214),(7,t4215),(8,t4216),(9,t4217)])
theorem t1478_ok : checkTreeNode 12 85 5 [2,0,0,4,0,1,0,0,0,0,3] [] [] t1478 = true := by
  dsimp only [t1478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4210_ok,t4211_ok,t4212_ok,t4213_ok,t4214_ok,t4215_ok,t4216_ok,t4217_ok]
  decide +kernel
end Pure12L85
