import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t157860 : CertTree := (.conflictDup 3 6 7 10)
theorem t157860_ok : checkTreeNode 12 85 13 [1,2,0,8,10,5,9,12,4,7,6] [] [] t157860 = true := by
  decide +kernel
def t157859 : CertTree := (.conflictDup 1 3 5 7)
theorem t157859_ok : checkTreeNode 12 85 13 [1,2,12,8,10,5,9,0,4,7,6] [] [] t157859 = true := by
  decide +kernel
def t157858 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157858_ok : checkTreeNode 12 85 13 [1,2,0,8,10,5,9,0,4,7,6] [12] [] t157858 = true := by
  decide +kernel
def t157857 : CertTree := (.conflictDup 4 7 7 10)
theorem t157857_ok : checkTreeNode 12 85 13 [1,2,0,9,5,10,8,12,4,7,6] [] [] t157857 = true := by
  decide +kernel
def t157856 : CertTree := (.conflictDup 1 4 4 7)
theorem t157856_ok : checkTreeNode 12 85 13 [1,2,12,9,5,10,8,0,4,7,6] [] [] t157856 = true := by
  decide +kernel
def t157855 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157855_ok : checkTreeNode 12 85 13 [1,2,0,9,5,10,8,0,4,7,6] [12] [] t157855 = true := by
  decide +kernel
def t118023 : CertTree := (.branch false t157858 [(2,t157859),(7,t157860)])
theorem t118023_ok : checkTreeNode 12 85 12 [1,2,0,8,10,5,9,0,4,7,6] [] [] t118023 = true := by
  dsimp only [t118023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157858_ok,t157859_ok,t157860_ok]
  decide +kernel
def t118022 : CertTree := (.branch false t157855 [(2,t157856),(7,t157857)])
theorem t118022_ok : checkTreeNode 12 85 12 [1,2,0,9,5,10,8,0,4,7,6] [] [] t118022 = true := by
  dsimp only [t118022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157855_ok,t157856_ok,t157857_ok]
  decide +kernel
def t80342 : CertTree := (.conflictDup 5 7 7 9)
theorem t80342_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,10,4,7,6] [] [] t80342 = true := by
  decide +kernel
def t80341 : CertTree := (.advance 8 10 t118023)
theorem t80341_ok : checkTreeNode 12 85 11 [1,2,0,8,10,5,9,0,4,7,6] [] [] t80341 = true := by
  dsimp only [t80341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118023_ok]
  decide +kernel
def t80340 : CertTree := (.conflictDup 0 3 9 11)
theorem t80340_ok : checkTreeNode 12 85 11 [1,2,10,8,0,5,9,0,4,7,6] [] [] t80340 = true := by
  decide +kernel
def t80339 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80339_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,0,4,7,6] [10] [] t80339 = true := by
  decide +kernel
def t80338 : CertTree := (.conflictDup 3 5 7 9)
theorem t80338_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,8,10,4,7,6] [] [] t80338 = true := by
  decide +kernel
def t80337 : CertTree := (.advance 8 10 t118022)
theorem t80337_ok : checkTreeNode 12 85 11 [1,2,0,9,5,10,8,0,4,7,6] [] [] t80337 = true := by
  dsimp only [t80337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118022_ok]
  decide +kernel
def t80336 : CertTree := (.conflictDup 0 3 9 11)
theorem t80336_ok : checkTreeNode 12 85 11 [1,2,10,9,5,0,8,0,4,7,6] [] [] t80336 = true := by
  decide +kernel
def t80335 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80335_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,8,0,4,7,6] [10] [] t80335 = true := by
  decide +kernel
def t44521 : CertTree := (.conflictDup 7 9 9 11)
theorem t44521_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,9,4,7,6] [] [] t44521 = true := by
  decide +kernel
def t44520 : CertTree := (.branch false t80339 [(2,t80340),(4,t80341),(7,t80342)])
theorem t44520_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,0,4,7,6] [] [] t44520 = true := by
  dsimp only [t44520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80339_ok,t80340_ok,t80341_ok,t80342_ok]
  decide +kernel
def t44519 : CertTree := (.conflictDup 3 5 8 11)
theorem t44519_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,0,4,7,6] [] [] t44519 = true := by
  decide +kernel
def t44518 : CertTree := (.conflictDup 2 4 8 11)
theorem t44518_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,0,4,7,6] [] [] t44518 = true := by
  decide +kernel
def t44517 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44517_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,0,4,7,6] [9] [] t44517 = true := by
  decide +kernel
def t44516 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44516_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,9,4,8,6] [] [] t44516 = true := by
  decide +kernel
def t44515 : CertTree := (.conflictDup 5 7 9 11)
theorem t44515_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,0,4,8,6] [] [] t44515 = true := by
  decide +kernel
def t44514 : CertTree := (.conflictDup 4 6 9 11)
theorem t44514_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,0,4,8,6] [] [] t44514 = true := by
  decide +kernel
def t44513 : CertTree := (.conflictDup 1 4 8 11)
theorem t44513_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,0,4,8,6] [] [] t44513 = true := by
  decide +kernel
def t44512 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44512_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,0,4,8,6] [9] [] t44512 = true := by
  decide +kernel
def t44511 : CertTree := (.conflictDup 7 9 9 11)
theorem t44511_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,9,4,6,7] [] [] t44511 = true := by
  decide +kernel
def t44510 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t44510_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,0,4,6,7] [] [] t44510 = true := by
  decide +kernel
def t44509 : CertTree := (.conflictDup 3 5 8 11)
theorem t44509_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,0,4,6,7] [] [] t44509 = true := by
  decide +kernel
def t44508 : CertTree := (.conflictDup 2 4 8 11)
theorem t44508_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,0,4,6,7] [] [] t44508 = true := by
  decide +kernel
def t44507 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44507_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,0,4,6,7] [9] [] t44507 = true := by
  decide +kernel
def t44506 : CertTree := (.conflictDup 7 9 9 11)
theorem t44506_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,9,4,7,6] [] [] t44506 = true := by
  decide +kernel
def t44505 : CertTree := (.conflictDup 5 7 8 11)
theorem t44505_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,0,4,7,6] [] [] t44505 = true := by
  decide +kernel
def t44504 : CertTree := (.branch false t80335 [(2,t80336),(5,t80337),(7,t80338)])
theorem t44504_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,0,4,7,6] [] [] t44504 = true := by
  dsimp only [t44504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80335_ok,t80336_ok,t80337_ok,t80338_ok]
  decide +kernel
def t44503 : CertTree := (.conflictDup 1 3 8 10)
theorem t44503_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,0,4,7,6] [] [] t44503 = true := by
  decide +kernel
def t44502 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44502_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,0,4,7,6] [9] [] t44502 = true := by
  decide +kernel
def t44501 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44501_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,9,4,8,6] [] [] t44501 = true := by
  decide +kernel
def t44500 : CertTree := (.conflictDup 4 6 9 11)
theorem t44500_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,7,0,4,8,6] [] [] t44500 = true := by
  decide +kernel
def t44499 : CertTree := (.conflictDup 3 5 9 11)
theorem t44499_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,7,0,4,8,6] [] [] t44499 = true := by
  decide +kernel
def t44498 : CertTree := (.conflictDup 0 3 8 10)
theorem t44498_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,7,0,4,8,6] [] [] t44498 = true := by
  decide +kernel
def t44497 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44497_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,0,4,8,6] [9] [] t44497 = true := by
  decide +kernel
def t44496 : CertTree := (.conflictDup 7 9 9 11)
theorem t44496_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,9,4,6,7] [] [] t44496 = true := by
  decide +kernel
def t44495 : CertTree := (.conflictDup 5 7 8 11)
theorem t44495_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,0,4,6,7] [] [] t44495 = true := by
  decide +kernel
def t44494 : CertTree := (.dual 9 [(1,p 0x2e520e4c731439882c518828c2)] [])
theorem t44494_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,0,4,6,7] [] [] t44494 = true := by
  decide +kernel
def t44493 : CertTree := (.dual 16 [(1,p 0x2e5a0e44831478a41852082902),(1,p 0x2a420e3c73142908),(2,p 0x42103463142908)] [])
theorem t44493_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,0,4,6,7] [] [] t44493 = true := by
  decide +kernel
def t44492 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44492_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,0,4,6,7] [9] [] t44492 = true := by
  decide +kernel
def t22568 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22568_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,8,4,7,6] [] [] t22568 = true := by
  decide +kernel
def t22567 : CertTree := (.conflictDup 5 7 9 11)
theorem t22567_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,0,4,7,6] [] [] t22567 = true := by
  decide +kernel
def t22566 : CertTree := (.conflictDup 4 6 9 11)
theorem t22566_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,0,4,7,6] [] [] t22566 = true := by
  decide +kernel
def t22565 : CertTree := (.branch false t44517 [(2,t44518),(4,t44519),(6,t44520),(7,t44521)])
theorem t22565_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,0,4,7,6] [] [] t22565 = true := by
  dsimp only [t22565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44517_ok,t44518_ok,t44519_ok,t44520_ok,t44521_ok]
  decide +kernel
def t22564 : CertTree := (.conflictDup 0 3 8 10)
theorem t22564_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,0,4,7,6] [] [] t22564 = true := by
  decide +kernel
def t22563 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22563_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,0,4,7,6] [8] [] t22563 = true := by
  decide +kernel
def t22562 : CertTree := (.conflictDup 5 7 8 10)
theorem t22562_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,0,4,8,6] [] [] t22562 = true := by
  decide +kernel
def t22561 : CertTree := (.conflictDup 5 7 7 9)
theorem t22561_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,8,4,0,6] [] [] t22561 = true := by
  decide +kernel
def t22560 : CertTree := (.dual 10003 [(667,p 0x172d492e5a0e290612828f34618830c2),(666,p 0x172d4912840b1c318818c2)] [])
theorem t22560_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,7,0,4,0,6] [] [] t22560 = true := by
  decide +kernel
def t22559 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22559_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,7,0,4,0,6] [] [] t22559 = true := by
  decide +kernel
def t22558 : CertTree := (.dual 101 [(1,p 0x172d492e520e29062678c41862083102),(1,p 0x172d492e4a0e25061e68a41842082102),(4,p 0x172d492e4a0e21061e68a41842082102),(1,p 0x172d492e4a0e21061e68841842082102),(6,p 0x172d4926420e21061e68841842082102),(11,p 0x2e529225081a2108)] [])
theorem t22558_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,7,0,4,0,6] [] [] t22558 = true := by
  decide +kernel
def t22557 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22557_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,0,4,0,6] [8] [] t22557 = true := by
  decide +kernel
def t22556 : CertTree := (.conflictDup 4 6 8 10)
theorem t22556_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,0,4,8,6] [] [] t22556 = true := by
  decide +kernel
def t22555 : CertTree := (.conflictDup 4 6 7 9)
theorem t22555_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,8,4,0,6] [] [] t22555 = true := by
  decide +kernel
def t22554 : CertTree := (.dual 10003 [(208,p 0x172d492e5a0e290612828f34618830c2),(209,p 0x172d492e520e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t22554_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,8,0,4,0,6] [] [] t22554 = true := by
  decide +kernel
def t22553 : CertTree := (.dual 9997 [(278,p 0x172d492eb94730939441c834618830c2),(555,p 0x172d492ea92730939439c834618830c2)] [])
theorem t22553_ok : checkTreeNode 12 85 9 [1,2,0,8,7,5,0,0,4,0,6] [] [] t22553 = true := by
  decide +kernel
def t22552 : CertTree := (.dual 10000 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0xb96a4933c73982908),(1176,p 0xa52839ce)] [])
theorem t22552_ok : checkTreeNode 12 85 9 [1,2,8,0,7,5,0,0,4,0,6] [] [] t22552 = true := by
  decide +kernel
def t22551 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t22551_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,0,4,0,6] [8] [] t22551 = true := by
  decide +kernel
def t22550 : CertTree := (.branch false t44512 [(2,t44513),(4,t44514),(6,t44515),(7,t44516)])
theorem t22550_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,0,4,8,6] [] [] t22550 = true := by
  dsimp only [t22550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44512_ok,t44513_ok,t44514_ok,t44515_ok,t44516_ok]
  decide +kernel
def t22549 : CertTree := (.dual 4999 [(52,p 0x172d4916a41728e626414834618830c2),(52,p 0x172d4916a41524e622394834618830c2),(625,p 0x172d4916a41320e61e314824418820c2),(417,p 0xa528294a)] [])
theorem t22549_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,8,4,0,6] [] [] t22549 = true := by
  decide +kernel
def t22548 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22548_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,8,0,4,0,6] [] [] t22548 = true := by
  decide +kernel
def t22547 : CertTree := (.dual 9997 [(278,p 0x172d492eb94730939441c834618830c2),(555,p 0x172d492ea92730939439c834618830c2)] [])
theorem t22547_ok : checkTreeNode 12 85 9 [1,2,0,7,8,5,0,0,4,0,6] [] [] t22547 = true := by
  decide +kernel
def t22546 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t22546_ok : checkTreeNode 12 85 9 [1,2,8,7,0,5,0,0,4,0,6] [] [] t22546 = true := by
  decide +kernel
def t22545 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t22545_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,0,4,0,6] [8] [] t22545 = true := by
  decide +kernel
def t22544 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22544_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,8,4,6,7] [] [] t22544 = true := by
  decide +kernel
def t22543 : CertTree := (.conflictDup 5 7 9 11)
theorem t22543_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,0,4,6,7] [] [] t22543 = true := by
  decide +kernel
def t22542 : CertTree := (.conflictDup 4 6 9 11)
theorem t22542_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,0,4,6,7] [] [] t22542 = true := by
  decide +kernel
def t22541 : CertTree := (.branch false t44507 [(2,t44508),(4,t44509),(6,t44510),(7,t44511)])
theorem t22541_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,0,4,6,7] [] [] t22541 = true := by
  dsimp only [t22541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44507_ok,t44508_ok,t44509_ok,t44510_ok,t44511_ok]
  decide +kernel
def t22540 : CertTree := (.conflictDup 1 3 8 10)
theorem t22540_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,0,4,6,7] [] [] t22540 = true := by
  decide +kernel
def t22539 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22539_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,0,4,6,7] [8] [] t22539 = true := by
  decide +kernel
def t22538 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t22538_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,8,4,7,6] [] [] t22538 = true := by
  decide +kernel
def t22537 : CertTree := (.branch false t44502 [(2,t44503),(3,t44504),(5,t44505),(7,t44506)])
theorem t22537_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,0,4,7,6] [] [] t22537 = true := by
  dsimp only [t22537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44502_ok,t44503_ok,t44504_ok,t44505_ok,t44506_ok]
  decide +kernel
def t22536 : CertTree := (.conflictDup 4 6 9 11)
theorem t22536_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,0,4,7,6] [] [] t22536 = true := by
  decide +kernel
def t22535 : CertTree := (.conflictDup 3 5 9 11)
theorem t22535_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,0,4,7,6] [] [] t22535 = true := by
  decide +kernel
def t22534 : CertTree := (.conflictDup 0 3 8 10)
theorem t22534_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,0,4,7,6] [] [] t22534 = true := by
  decide +kernel
def t22533 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22533_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,0,4,7,6] [8] [] t22533 = true := by
  decide +kernel
def t22532 : CertTree := (.branch false t44497 [(2,t44498),(3,t44499),(5,t44500),(7,t44501)])
theorem t22532_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,0,4,8,6] [] [] t22532 = true := by
  dsimp only [t22532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44497_ok,t44498_ok,t44499_ok,t44500_ok,t44501_ok]
  decide +kernel
def t22531 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t22531_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,8,4,0,6] [] [] t22531 = true := by
  decide +kernel
def t22530 : CertTree := (.dual 10003 [(208,p 0x172d492e5a0e290612828f34618830c2),(209,p 0x172d492e520e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t22530_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,7,0,4,0,6] [] [] t22530 = true := by
  decide +kernel
def t22529 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t22529_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,7,0,4,0,6] [] [] t22529 = true := by
  decide +kernel
def t22528 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t22528_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,7,0,4,0,6] [] [] t22528 = true := by
  decide +kernel
def t22527 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t22527_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,0,4,0,6] [8] [] t22527 = true := by
  decide +kernel
def t22526 : CertTree := (.conflictDup 4 6 8 10)
theorem t22526_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,0,4,8,6] [] [] t22526 = true := by
  decide +kernel
def t22525 : CertTree := (.conflictDup 4 6 7 9)
theorem t22525_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,8,4,0,6] [] [] t22525 = true := by
  decide +kernel
def t22524 : CertTree := (.dual 10003 [(208,p 0x172d492e5a0e290612828f34618830c2),(209,p 0x172d492e520e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t22524_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,8,0,4,0,6] [] [] t22524 = true := by
  decide +kernel
def t22523 : CertTree := (.dual 9997 [(278,p 0x172d492eb94730939441c834618830c2),(555,p 0x172d492ea92730939439c834618830c2)] [])
theorem t22523_ok : checkTreeNode 12 85 9 [1,2,0,8,5,7,0,0,4,0,6] [] [] t22523 = true := by
  decide +kernel
def t22522 : CertTree := (.dual 10000 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0xb96a4933c73982908),(1176,p 0xa52839ce)] [])
theorem t22522_ok : checkTreeNode 12 85 9 [1,2,8,0,5,7,0,0,4,0,6] [] [] t22522 = true := by
  decide +kernel
def t22521 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t22521_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,0,4,0,6] [8] [] t22521 = true := by
  decide +kernel
def t22520 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22520_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,8,4,6,7] [] [] t22520 = true := by
  decide +kernel
def t22519 : CertTree := (.branch false t44492 [(2,t44493),(3,t44494),(5,t44495),(7,t44496)])
theorem t22519_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,0,4,6,7] [] [] t22519 = true := by
  dsimp only [t22519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44492_ok,t44493_ok,t44494_ok,t44495_ok,t44496_ok]
  decide +kernel
def t22518 : CertTree := (.conflictDup 4 6 9 11)
theorem t22518_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,0,4,6,7] [] [] t22518 = true := by
  decide +kernel
def t22517 : CertTree := (.conflictDup 3 5 9 11)
theorem t22517_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,0,4,6,7] [] [] t22517 = true := by
  decide +kernel
def t22516 : CertTree := (.conflictDup 1 3 8 10)
theorem t22516_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,0,4,6,7] [] [] t22516 = true := by
  decide +kernel
def t22515 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22515_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,0,4,6,7] [8] [] t22515 = true := by
  decide +kernel
def t10916 : CertTree := (.branch false t22563 [(2,t22564),(3,t22565),(4,t22566),(6,t22567),(7,t22568)])
theorem t10916_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,4,7,6] [] [] t10916 = true := by
  dsimp only [t10916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22563_ok,t22564_ok,t22565_ok,t22566_ok,t22567_ok,t22568_ok]
  decide +kernel
def t10915 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3cd24418820c2)] [])
theorem t10915_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,7,4,0,6] [] [] t10915 = true := by
  decide +kernel
def t10914 : CertTree := (.branch false t22557 [(2,t22558),(3,t22559),(4,t22560),(7,t22561),(9,t22562)])
theorem t10914_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,0,4,0,6] [] [] t10914 = true := by
  dsimp only [t10914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22557_ok,t22558_ok,t22559_ok,t22560_ok,t22561_ok,t22562_ok]
  decide +kernel
def t10913 : CertTree := (.branch false t22551 [(2,t22552),(3,t22553),(6,t22554),(7,t22555),(9,t22556)])
theorem t10913_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,0,4,0,6] [] [] t10913 = true := by
  dsimp only [t10913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22551_ok,t22552_ok,t22553_ok,t22554_ok,t22555_ok,t22556_ok]
  decide +kernel
def t10912 : CertTree := (.branch false t22545 [(2,t22546),(4,t22547),(6,t22548),(7,t22549),(9,t22550)])
theorem t10912_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,0,4,0,6] [] [] t10912 = true := by
  dsimp only [t10912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22545_ok,t22546_ok,t22547_ok,t22548_ok,t22549_ok,t22550_ok]
  decide +kernel
def t10911 : CertTree := (.dual 10003 [(244,p 0x2e5a925d524e62278c41862083102),(732,p 0x2e5a9255320e61e68841842082102),(244,p 0x2e5a924d11ce61a58841842082102),(1219,p 0x2e52924cf1ce61a2108)] [])
theorem t10911_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,0,4,0,6] [] [] t10911 = true := by
  decide +kernel
def t10910 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t10910_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,4,0,6] [7] [] t10910 = true := by
  decide +kernel
def t10909 : CertTree := (.branch false t22539 [(2,t22540),(3,t22541),(4,t22542),(6,t22543),(7,t22544)])
theorem t10909_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,4,6,7] [] [] t10909 = true := by
  dsimp only [t10909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22539_ok,t22540_ok,t22541_ok,t22542_ok,t22543_ok,t22544_ok]
  decide +kernel
def t10908 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t10908_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,7,4,6,0] [] [] t10908 = true := by
  decide +kernel
def t10907 : CertTree := (.dual 10006 [(426,p 0x5cb5a85ad25cb41c5a0c4cf3c618830c2),(638,p 0x5cb5a85ad254941c420c3cd24418820c2),(213,p 0x5cb5a842103491c318818c2)] [])
theorem t10907_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,0,4,6,0] [] [] t10907 = true := by
  decide +kernel
def t10906 : CertTree := (.dual 10003 [(435,p 0x5cb5a85ad25d728e614729134618830c2),(145,p 0x5cb5a85ad25d524e610728f34618830c2),(1014,p 0x2e5ad42d692678e730b1c318818c2)] [])
theorem t10906_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,0,4,6,0] [] [] t10906 = true := by
  decide +kernel
def t10905 : CertTree := (.dual 9999 [(217,p 0x5cb5a85ad25d728e622394834618830c2),(218,p 0x5cb5a85ad25d524e622394834518828c2),(435,p 0x5cb5a85ad25d320e61e394824418820c2),(434,p 0x5cb5a85ad255120e61e314824418820c2)] [])
theorem t10905_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,0,4,6,0] [] [] t10905 = true := by
  decide +kernel
def t10904 : CertTree := (.conflictDup 0 3 8 10)
theorem t10904_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,0,4,6,0] [] [] t10904 = true := by
  decide +kernel
def t10903 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae49cc44f34518828c2),(1,p 0xb96b50b5a4ba641cc3cd2c418820c2),(2,p 0xb96b50b5a4ba241cc3cd24418820c2),(3,p 0xb96b50b5a48a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t10903_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,4,6,0] [7] [] t10903 = true := by
  decide +kernel
def t10902 : CertTree := (.branch false t22533 [(2,t22534),(3,t22535),(5,t22536),(6,t22537),(7,t22538)])
theorem t10902_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,4,7,6] [] [] t10902 = true := by
  dsimp only [t10902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22533_ok,t22534_ok,t22535_ok,t22536_ok,t22537_ok,t22538_ok]
  decide +kernel
def t10901 : CertTree := (.dual 9 [(1,p 0x2e5a922d482a990628d2c518828c2),(1,p 0xa528318c)] [])
theorem t10901_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,7,4,0,6] [] [] t10901 = true := by
  decide +kernel
def t10900 : CertTree := (.branch false t22527 [(2,t22528),(3,t22529),(5,t22530),(7,t22531),(9,t22532)])
theorem t10900_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,7,0,4,0,6] [] [] t10900 = true := by
  dsimp only [t10900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22527_ok,t22528_ok,t22529_ok,t22530_ok,t22531_ok,t22532_ok]
  decide +kernel
def t10899 : CertTree := (.branch false t22521 [(2,t22522),(3,t22523),(6,t22524),(7,t22525),(9,t22526)])
theorem t10899_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,0,0,4,0,6] [] [] t10899 = true := by
  dsimp only [t10899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22521_ok,t22522_ok,t22523_ok,t22524_ok,t22525_ok,t22526_ok]
  decide +kernel
def t10898 : CertTree := (.dual 10 [(1,p 0x2e5a925d54c8314398834518828c2)] [])
theorem t10898_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,0,0,4,0,6] [] [] t10898 = true := by
  decide +kernel
def t10897 : CertTree := (.dual 10000 [(1111,p 0x2e5a925533c731468a41852082902),(4445,p 0xa52889e318c)] [])
theorem t10897_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,0,0,4,0,6] [] [] t10897 = true := by
  decide +kernel
def t10896 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10896_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,4,0,6] [7] [] t10896 = true := by
  decide +kernel
def t10895 : CertTree := (.branch false t22515 [(2,t22516),(3,t22517),(5,t22518),(6,t22519),(7,t22520)])
theorem t10895_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,4,6,7] [] [] t10895 = true := by
  dsimp only [t10895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22515_ok,t22516_ok,t22517_ok,t22518_ok,t22519_ok,t22520_ok]
  decide +kernel
def t10894 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t10894_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,7,4,6,0] [] [] t10894 = true := by
  decide +kernel
def t10893 : CertTree := (.dual 9999 [(833,p 0x5cb5a85ad25ca41c990628f2c518828c2),(834,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t10893_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,7,0,4,6,0] [] [] t10893 = true := by
  decide +kernel
def t10892 : CertTree := (.dual 10003 [(435,p 0x5cb5a85ad25d728e614729134618830c2),(145,p 0x5cb5a85ad25d524e610728f34618830c2),(1014,p 0x2e5ad42d692678e730b1c318818c2)] [])
theorem t10892_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,0,0,4,6,0] [] [] t10892 = true := by
  decide +kernel
def t10891 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25d544731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10891_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,0,0,4,6,0] [] [] t10891 = true := by
  decide +kernel
def t10890 : CertTree := (.conflictDup 0 3 8 10)
theorem t10890_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,0,0,4,6,0] [] [] t10890 = true := by
  decide +kernel
def t10889 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a4ba688e628d2c418820c2),(2,p 0xb96b50b5a4ba288e628d24418820c2),(3,p 0xb96b50b5a48a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t10889_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,4,6,0] [7] [] t10889 = true := by
  decide +kernel
def t4467 : CertTree := (.branch false t10910 [(2,t10911),(3,t10912),(4,t10913),(6,t10914),(7,t10915),(9,t10916)])
theorem t4467_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,0,4,0,6] [] [] t4467 = true := by
  dsimp only [t4467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10910_ok,t10911_ok,t10912_ok,t10913_ok,t10914_ok,t10915_ok,t10916_ok]
  decide +kernel
def t4466 : CertTree := (.branch false t10903 [(2,t10904),(3,t10905),(4,t10906),(6,t10907),(7,t10908),(10,t10909)])
theorem t4466_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,0,4,6,0] [] [] t4466 = true := by
  dsimp only [t4466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10903_ok,t10904_ok,t10905_ok,t10906_ok,t10907_ok,t10908_ok,t10909_ok]
  decide +kernel
def t4465 : CertTree := (.dual 9999 [(435,p 0xbae5a922d482a49cc44d34618828c2),(869,p 0xbae5a922d482641cc44d24418820c2),(1739,p 0x2e5294)] [])
theorem t4465_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,6,4,0,0] [] [] t4465 = true := by
  decide +kernel
def t4464 : CertTree := (.dual 10000 [(294,p 0xbae5a925cb41c5a0c4d13c718838c2),(784,p 0xbae5a9254941c420c3cd24418820c2),(197,p 0xbae5a924c841c420c3c91c318818c2),(98,p 0x175ca52442103491c318818c2),(2058,p 0x2e5294)] [])
theorem t4464_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,6,0,4,0,0] [] [] t4464 = true := by
  decide +kernel
def t4463 : CertTree := (.dual 10003 [(667,p 0xbae5a925d728e612728f34618830c2),(666,p 0x5d729492678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t4463_ok : checkTreeNode 12 85 7 [1,2,0,0,6,5,0,0,4,0,0] [] [] t4463 = true := by
  decide +kernel
def t4462 : CertTree := (.dual 9997 [(169,p 0xbae5a925d728e626414834618830c2),(113,p 0xbae5a925d524e61e394834618830c2),(509,p 0xbae5a925d320e61e39482c418820c2),(508,p 0xbae5a9255320e61e314824418820c2),(2091,p 0x2e5294)] [])
theorem t4462_ok : checkTreeNode 12 85 7 [1,2,0,6,0,5,0,0,4,0,0] [] [] t4462 = true := by
  decide +kernel
def t4461 : CertTree := (.dual 10002 [(286,p 0xbae5a925d724e62278c41852082902),(857,p 0xbae5a925d320e61e68a41842082102),(857,p 0xbae529244f1ce61a2108)] [])
theorem t4461_ok : checkTreeNode 12 85 7 [1,2,6,0,0,5,0,0,4,0,0] [] [] t4461 = true := by
  decide +kernel
def t4460 : CertTree := (.dual 48 [(2,p 0x175cb524bae49cc44f34518828c2),(1,p 0x175cb524ba641cc3cd2c418820c2),(2,p 0x175cb524ba241cc3cd24418820c2),(3,p 0x175cb5248a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t4460_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,0,4,0,0] [6] [] t4460 = true := by
  decide +kernel
def t4459 : CertTree := (.branch false t10896 [(2,t10897),(3,t10898),(5,t10899),(6,t10900),(7,t10901),(9,t10902)])
theorem t4459_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,0,4,0,6] [] [] t4459 = true := by
  dsimp only [t4459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10896_ok,t10897_ok,t10898_ok,t10899_ok,t10900_ok,t10901_ok,t10902_ok]
  decide +kernel
def t4458 : CertTree := (.branch false t10889 [(2,t10890),(3,t10891),(5,t10892),(6,t10893),(7,t10894),(10,t10895)])
theorem t4458_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,0,4,6,0] [] [] t4458 = true := by
  dsimp only [t4458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10889_ok,t10890_ok,t10891_ok,t10892_ok,t10893_ok,t10894_ok,t10895_ok]
  decide +kernel
def t4457 : CertTree := (.dual 10000 [(833,p 0xbae5a922d482a890628d2c518828c2),(417,p 0xbae5a922d482a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4457_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,6,4,0,0] [] [] t4457 = true := by
  decide +kernel
def t4456 : CertTree := (.dual 10000 [(714,p 0xbae5a925cb41c990628f34518828c2),(715,p 0xbae5a924c841c78e628b24318818c2),(1428,p 0x2e5294)] [])
theorem t4456_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,6,0,4,0,0] [] [] t4456 = true := by
  decide +kernel
def t4455 : CertTree := (.dual 10003 [(667,p 0xbae5a925d728e612728f34618830c2),(666,p 0x5d729492678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t4455_ok : checkTreeNode 12 85 7 [1,2,0,0,5,6,0,0,4,0,0] [] [] t4455 = true := by
  decide +kernel
def t4454 : CertTree := (.dual 8 [(1,p 0xbae5a925d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t4454_ok : checkTreeNode 12 85 7 [1,2,0,6,5,0,0,0,4,0,0] [] [] t4454 = true := by
  decide +kernel
def t4453 : CertTree := (.dual 9999 [(238,p 0xbae5a925d74c831478c41862083102),(159,p 0xbae5a925d74c831478c41852082902),(238,p 0xbae5a925d34c831478c41852082902),(317,p 0xbae5a925533c731458a41852082902),(1905,p 0x1754a52489e318c)] [])
theorem t4453_ok : checkTreeNode 12 85 7 [1,2,6,0,5,0,0,0,4,0,0] [] [] t4453 = true := by
  decide +kernel
def t4452 : CertTree := (.dual 48 [(2,p 0x175cb524bae990628f34518828c2),(1,p 0x175cb524ba688e628d2c418820c2),(2,p 0x175cb524ba288e628d24418820c2),(3,p 0x175cb5248a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t4452_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,0,4,0,0] [6] [] t4452 = true := by
  decide +kernel
def t1551 : CertTree := (.branch false t4460 [(2,t4461),(3,t4462),(4,t4463),(6,t4464),(7,t4465),(9,t4466),(10,t4467)])
theorem t1551_ok : checkTreeNode 12 85 6 [1,2,0,0,0,5,0,0,4,0,0] [] [] t1551 = true := by
  dsimp only [t1551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4460_ok,t4461_ok,t4462_ok,t4463_ok,t4464_ok,t4465_ok,t4466_ok,t4467_ok]
  decide +kernel
def t1550 : CertTree := (.branch false t4452 [(2,t4453),(3,t4454),(5,t4455),(6,t4456),(7,t4457),(9,t4458),(10,t4459)])
theorem t1550_ok : checkTreeNode 12 85 6 [1,2,0,0,5,0,0,0,4,0,0] [] [] t1550 = true := by
  dsimp only [t1550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4452_ok,t4453_ok,t4454_ok,t4455_ok,t4456_ok,t4457_ok,t4458_ok,t4459_ok]
  decide +kernel
end Pure12L85
