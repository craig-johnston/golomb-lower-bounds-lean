import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202629 : CertTree := (.conflictDup 4 6 7 9)
theorem t202629_ok : checkTreeNode 12 85 15 [1,4,6,0,7,14,2,13,8,9,3] [] [] t202629 = true := by
  decide +kernel
def t202628 : CertTree := (.conflictDup 2 4 8 11)
theorem t202628_ok : checkTreeNode 12 85 15 [1,4,6,14,7,0,2,13,8,9,3] [] [] t202628 = true := by
  decide +kernel
def t202627 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202627_ok : checkTreeNode 12 85 15 [1,4,6,0,7,0,2,13,8,9,3] [14] [] t202627 = true := by
  decide +kernel
def t202543 : CertTree := (.conflictDup 3 5 7 9)
theorem t202543_ok : checkTreeNode 12 85 15 [1,3,0,9,12,8,2,14,7,6,5] [] [] t202543 = true := by
  decide +kernel
def t202542 : CertTree := (.conflictDup 0 3 8 11)
theorem t202542_ok : checkTreeNode 12 85 15 [1,3,14,9,12,8,2,0,7,6,5] [] [] t202542 = true := by
  decide +kernel
def t202541 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202541_ok : checkTreeNode 12 85 15 [1,3,0,9,12,8,2,0,7,6,5] [14] [] t202541 = true := by
  decide +kernel
def t202540 : CertTree := (.conflictDup 2 4 7 9)
theorem t202540_ok : checkTreeNode 12 85 15 [1,3,12,9,0,8,2,14,7,6,5] [] [] t202540 = true := by
  decide +kernel
def t202539 : CertTree := (.conflictDup 1 4 4 7)
theorem t202539_ok : checkTreeNode 12 85 15 [1,3,12,9,14,8,2,0,7,6,5] [] [] t202539 = true := by
  decide +kernel
def t202538 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202538_ok : checkTreeNode 12 85 15 [1,3,12,9,0,8,2,0,7,6,5] [14] [] t202538 = true := by
  decide +kernel
def t202537 : CertTree := (.conflictDup 3 6 7 10)
theorem t202537_ok : checkTreeNode 12 85 15 [1,3,0,8,9,10,2,14,7,6,5] [] [] t202537 = true := by
  decide +kernel
def t202536 : CertTree := (.conflictDup 0 3 8 11)
theorem t202536_ok : checkTreeNode 12 85 15 [1,3,14,8,9,10,2,0,7,6,5] [] [] t202536 = true := by
  decide +kernel
def t202535 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202535_ok : checkTreeNode 12 85 15 [1,3,0,8,9,10,2,0,7,6,5] [14] [] t202535 = true := by
  decide +kernel
def t202534 : CertTree := (.conflictDup 4 6 8 10)
theorem t202534_ok : checkTreeNode 12 85 15 [1,3,0,8,13,7,2,10,14,6,5] [] [] t202534 = true := by
  decide +kernel
def t202533 : CertTree := (.conflictDup 2 4 4 7)
theorem t202533_ok : checkTreeNode 12 85 15 [1,3,14,8,13,7,2,10,0,6,5] [] [] t202533 = true := by
  decide +kernel
def t202532 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202532_ok : checkTreeNode 12 85 15 [1,3,0,8,13,7,2,10,0,6,5] [14] [] t202532 = true := by
  decide +kernel
def t202531 : CertTree := (.conflictDup 0 4 8 11)
theorem t202531_ok : checkTreeNode 12 85 15 [1,3,13,8,0,7,2,10,14,6,5] [] [] t202531 = true := by
  decide +kernel
def t202530 : CertTree := (.conflictDup 2 4 4 6)
theorem t202530_ok : checkTreeNode 12 85 15 [1,3,13,8,14,7,2,10,0,6,5] [] [] t202530 = true := by
  decide +kernel
def t202529 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202529_ok : checkTreeNode 12 85 15 [1,3,13,8,0,7,2,10,0,6,5] [14] [] t202529 = true := by
  decide +kernel
def t189181 : CertTree := (.branch false t202627 [(3,t202628),(5,t202629)])
theorem t189181_ok : checkTreeNode 12 85 14 [1,4,6,0,7,0,2,13,8,9,3] [] [] t189181 = true := by
  dsimp only [t189181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202627_ok,t202628_ok,t202629_ok]
  decide +kernel
def t189180 : CertTree := (.conflictDup 4 6 8 11)
theorem t189180_ok : checkTreeNode 12 85 14 [1,4,6,0,7,13,2,0,8,9,3] [] [] t189180 = true := by
  decide +kernel
def t189179 : CertTree := (.conflictDup 3 5 8 11)
theorem t189179_ok : checkTreeNode 12 85 14 [1,4,6,13,7,0,2,0,8,9,3] [] [] t189179 = true := by
  decide +kernel
def t189178 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t189178_ok : checkTreeNode 12 85 14 [1,4,6,0,7,0,2,0,8,9,3] [13] [] t189178 = true := by
  decide +kernel
def t188984 : CertTree := (.branch false t202541 [(2,t202542),(7,t202543)])
theorem t188984_ok : checkTreeNode 12 85 14 [1,3,0,9,12,8,2,0,7,6,5] [] [] t188984 = true := by
  dsimp only [t188984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202541_ok,t202542_ok,t202543_ok]
  decide +kernel
def t188983 : CertTree := (.branch false t202538 [(4,t202539),(7,t202540)])
theorem t188983_ok : checkTreeNode 12 85 14 [1,3,12,9,0,8,2,0,7,6,5] [] [] t188983 = true := by
  dsimp only [t188983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202538_ok,t202539_ok,t202540_ok]
  decide +kernel
def t188982 : CertTree := (.branch false t202535 [(2,t202536),(7,t202537)])
theorem t188982_ok : checkTreeNode 12 85 14 [1,3,0,8,9,10,2,0,7,6,5] [] [] t188982 = true := by
  dsimp only [t188982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202535_ok,t202536_ok,t202537_ok]
  decide +kernel
def t188981 : CertTree := (.conflictDup 1 3 6 8)
theorem t188981_ok : checkTreeNode 12 85 14 [1,3,12,10,0,7,2,13,8,6,5] [] [] t188981 = true := by
  decide +kernel
def t188980 : CertTree := (.conflictDup 2 4 4 7)
theorem t188980_ok : checkTreeNode 12 85 14 [1,3,12,10,13,7,2,0,8,6,5] [] [] t188980 = true := by
  decide +kernel
def t188979 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188979_ok : checkTreeNode 12 85 14 [1,3,12,10,0,7,2,0,8,6,5] [13] [] t188979 = true := by
  decide +kernel
def t188978 : CertTree := (.conflictDup 5 8 8 10)
theorem t188978_ok : checkTreeNode 12 85 14 [1,3,0,8,0,7,2,10,13,6,5] [] [] t188978 = true := by
  decide +kernel
def t188977 : CertTree := (.branch false t202532 [(2,t202533),(8,t202534)])
theorem t188977_ok : checkTreeNode 12 85 14 [1,3,0,8,13,7,2,10,0,6,5] [] [] t188977 = true := by
  dsimp only [t188977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202532_ok,t202533_ok,t202534_ok]
  decide +kernel
def t188976 : CertTree := (.branch false t202529 [(4,t202530),(8,t202531)])
theorem t188976_ok : checkTreeNode 12 85 14 [1,3,13,8,0,7,2,10,0,6,5] [] [] t188976 = true := by
  dsimp only [t188976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202529_ok,t202530_ok,t202531_ok]
  decide +kernel
def t188975 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t188975_ok : checkTreeNode 12 85 14 [1,3,0,8,0,7,2,10,0,6,5] [13] [] t188975 = true := by
  decide +kernel
def t162639 : CertTree := (.branch false t189178 [(3,t189179),(5,t189180),(7,t189181)])
theorem t162639_ok : checkTreeNode 12 85 13 [1,4,6,0,7,0,2,0,8,9,3] [] [] t162639 = true := by
  dsimp only [t162639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189178_ok,t189179_ok,t189180_ok,t189181_ok]
  decide +kernel
def t162354 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162354_ok : checkTreeNode 12 85 13 [1,3,0,9,0,8,2,12,7,6,5] [] [] t162354 = true := by
  decide +kernel
def t162353 : CertTree := (.advance 8 10 t188984)
theorem t162353_ok : checkTreeNode 12 85 13 [1,3,0,9,12,8,2,0,7,6,5] [] [] t162353 = true := by
  dsimp only [t162353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188984_ok]
  decide +kernel
def t162352 : CertTree := (.advance 8 10 t188983)
theorem t162352_ok : checkTreeNode 12 85 13 [1,3,12,9,0,8,2,0,7,6,5] [] [] t162352 = true := by
  dsimp only [t162352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188983_ok]
  decide +kernel
def t162351 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162351_ok : checkTreeNode 12 85 13 [1,3,0,9,0,8,2,0,7,6,5] [12] [] t162351 = true := by
  decide +kernel
def t162350 : CertTree := (.advance 8 10 t188982)
theorem t162350_ok : checkTreeNode 12 85 13 [1,3,0,8,9,10,2,0,7,6,5] [] [] t162350 = true := by
  dsimp only [t162350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188982_ok]
  decide +kernel
def t162349 : CertTree := (.conflictDup 6 8 8 10)
theorem t162349_ok : checkTreeNode 12 85 13 [1,3,0,10,0,7,2,12,8,6,5] [] [] t162349 = true := by
  decide +kernel
def t162348 : CertTree := (.conflictDup 4 6 8 11)
theorem t162348_ok : checkTreeNode 12 85 13 [1,3,0,10,12,7,2,0,8,6,5] [] [] t162348 = true := by
  decide +kernel
def t162347 : CertTree := (.branch false t188979 [(4,t188980),(7,t188981)])
theorem t162347_ok : checkTreeNode 12 85 13 [1,3,12,10,0,7,2,0,8,6,5] [] [] t162347 = true := by
  dsimp only [t162347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188979_ok,t188980_ok,t188981_ok]
  decide +kernel
def t162346 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162346_ok : checkTreeNode 12 85 13 [1,3,0,10,0,7,2,0,8,6,5] [12] [] t162346 = true := by
  decide +kernel
def t162345 : CertTree := (.conflictDup 5 8 8 11)
theorem t162345_ok : checkTreeNode 12 85 13 [1,3,0,8,0,7,2,12,10,6,5] [] [] t162345 = true := by
  decide +kernel
def t162344 : CertTree := (.conflictDup 4 7 8 11)
theorem t162344_ok : checkTreeNode 12 85 13 [1,3,0,8,12,7,2,0,10,6,5] [] [] t162344 = true := by
  decide +kernel
def t162343 : CertTree := (.conflictDup 0 3 8 10)
theorem t162343_ok : checkTreeNode 12 85 13 [1,3,12,8,0,7,2,0,10,6,5] [] [] t162343 = true := by
  decide +kernel
def t162342 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162342_ok : checkTreeNode 12 85 13 [1,3,0,8,0,7,2,0,10,6,5] [12] [] t162342 = true := by
  decide +kernel
def t162341 : CertTree := (.branch false t188975 [(2,t188976),(4,t188977),(8,t188978)])
theorem t162341_ok : checkTreeNode 12 85 13 [1,3,0,8,0,7,2,10,0,6,5] [] [] t162341 = true := by
  dsimp only [t162341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188975_ok,t188976_ok,t188977_ok,t188978_ok]
  decide +kernel
def t162340 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t162340_ok : checkTreeNode 12 85 13 [1,3,0,7,0,8,2,12,9,6,5] [] [] t162340 = true := by
  decide +kernel
def t162339 : CertTree := (.conflictDup 4 6 8 11)
theorem t162339_ok : checkTreeNode 12 85 13 [1,3,0,7,12,8,2,0,9,6,5] [] [] t162339 = true := by
  decide +kernel
def t162338 : CertTree := (.conflictDup 1 3 8 10)
theorem t162338_ok : checkTreeNode 12 85 13 [1,3,12,7,0,8,2,0,9,6,5] [] [] t162338 = true := by
  decide +kernel
def t162337 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162337_ok : checkTreeNode 12 85 13 [1,3,0,7,0,8,2,0,9,6,5] [12] [] t162337 = true := by
  decide +kernel
def t124673 : CertTree := (.advance 9 11 t162639)
theorem t124673_ok : checkTreeNode 12 85 12 [1,4,6,0,7,0,2,0,8,9,3] [] [] t124673 = true := by
  dsimp only [t124673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162639_ok]
  decide +kernel
def t124402 : CertTree := (.branch false t162351 [(2,t162352),(4,t162353),(7,t162354)])
theorem t124402_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,2,0,7,6,5] [] [] t124402 = true := by
  dsimp only [t124402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162351_ok,t162352_ok,t162353_ok,t162354_ok]
  decide +kernel
def t124401 : CertTree := (.advance 5 7 t162350)
theorem t124401_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,2,0,7,6,5] [] [] t124401 = true := by
  dsimp only [t124401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162350_ok]
  decide +kernel
def t124400 : CertTree := (.branch false t162346 [(2,t162347),(4,t162348),(7,t162349)])
theorem t124400_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,2,0,8,6,5] [] [] t124400 = true := by
  dsimp only [t124400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162346_ok,t162347_ok,t162348_ok,t162349_ok]
  decide +kernel
def t124399 : CertTree := (.branch false t162342 [(2,t162343),(4,t162344),(7,t162345)])
theorem t124399_ok : checkTreeNode 12 85 12 [1,3,0,8,0,7,2,0,10,6,5] [] [] t124399 = true := by
  dsimp only [t124399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162342_ok,t162343_ok,t162344_ok,t162345_ok]
  decide +kernel
def t124398 : CertTree := (.advance 6 8 t162341)
theorem t124398_ok : checkTreeNode 12 85 12 [1,3,0,8,0,7,2,10,0,6,5] [] [] t124398 = true := by
  dsimp only [t124398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162341_ok]
  decide +kernel
def t124397 : CertTree := (.branch false t162337 [(2,t162338),(4,t162339),(7,t162340)])
theorem t124397_ok : checkTreeNode 12 85 12 [1,3,0,7,0,8,2,0,9,6,5] [] [] t124397 = true := by
  dsimp only [t124397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162337_ok,t162338_ok,t162339_ok,t162340_ok]
  decide +kernel
def t87712 : CertTree := (.advance 0 3 t124673)
theorem t87712_ok : checkTreeNode 12 85 11 [1,4,6,0,7,0,2,0,8,9,3] [] [] t87712 = true := by
  dsimp only [t87712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124673_ok]
  decide +kernel
def t87404 : CertTree := (.advance 9 11 t124402)
theorem t87404_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,2,0,7,6,5] [] [] t87404 = true := by
  dsimp only [t87404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124402_ok]
  decide +kernel
def t87403 : CertTree := (.conflictDup 3 5 7 9)
theorem t87403_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,2,10,7,6,5] [] [] t87403 = true := by
  decide +kernel
def t87402 : CertTree := (.conflictDup 4 6 8 11)
theorem t87402_ok : checkTreeNode 12 85 11 [1,3,0,9,8,10,2,0,7,6,5] [] [] t87402 = true := by
  decide +kernel
def t87401 : CertTree := (.conflictDup 1 3 8 10)
theorem t87401_ok : checkTreeNode 12 85 11 [1,3,10,9,8,0,2,0,7,6,5] [] [] t87401 = true := by
  decide +kernel
def t87400 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87400_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,2,0,7,6,5] [10] [] t87400 = true := by
  decide +kernel
def t87399 : CertTree := (.conflictDup 3 5 7 9)
theorem t87399_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,2,10,7,6,5] [] [] t87399 = true := by
  decide +kernel
def t87398 : CertTree := (.advance 9 11 t124401)
theorem t87398_ok : checkTreeNode 12 85 11 [1,3,0,8,9,10,2,0,7,6,5] [] [] t87398 = true := by
  dsimp only [t87398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124401_ok]
  decide +kernel
def t87397 : CertTree := (.conflictDup 2 4 8 11)
theorem t87397_ok : checkTreeNode 12 85 11 [1,3,10,8,9,0,2,0,7,6,5] [] [] t87397 = true := by
  decide +kernel
def t87396 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87396_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,2,0,7,6,5] [10] [] t87396 = true := by
  decide +kernel
def t87395 : CertTree := (.conflictDup 5 8 8 11)
theorem t87395_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,2,10,8,6,5] [] [] t87395 = true := by
  decide +kernel
def t87394 : CertTree := (.conflictDup 4 7 8 11)
theorem t87394_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,2,0,8,6,5] [] [] t87394 = true := by
  decide +kernel
def t87393 : CertTree := (.advance 9 11 t124400)
theorem t87393_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,2,0,8,6,5] [] [] t87393 = true := by
  dsimp only [t87393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124400_ok]
  decide +kernel
def t87392 : CertTree := (.conflictDup 0 3 8 10)
theorem t87392_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,2,0,8,6,5] [] [] t87392 = true := by
  decide +kernel
def t87391 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87391_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,2,0,8,6,5] [10] [] t87391 = true := by
  decide +kernel
def t87390 : CertTree := (.advance 9 11 t124399)
theorem t87390_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,2,0,10,6,5] [] [] t87390 = true := by
  dsimp only [t87390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124399_ok]
  decide +kernel
def t87389 : CertTree := (.advance 9 11 t124398)
theorem t87389_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,2,10,0,6,5] [] [] t87389 = true := by
  dsimp only [t87389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124398_ok]
  decide +kernel
def t87388 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t87388_ok : checkTreeNode 12 85 11 [1,3,0,8,10,7,2,0,0,6,5] [] [] t87388 = true := by
  decide +kernel
def t87387 : CertTree := (.dual 9998 [(227,p 0x5d72d0716831320a40e51872883942),(1137,p 0xba64a0e21061e2948),(454,p 0x5d121071a2948)] [])
theorem t87387_ok : checkTreeNode 12 85 11 [1,3,10,8,0,7,2,0,0,6,5] [] [] t87387 = true := by
  decide +kernel
def t87386 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87386_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,2,0,0,6,5] [10] [] t87386 = true := by
  decide +kernel
def t87385 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t87385_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,2,10,8,6,5] [] [] t87385 = true := by
  decide +kernel
def t87384 : CertTree := (.conflictDup 4 7 8 11)
theorem t87384_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,2,0,8,6,5] [] [] t87384 = true := by
  decide +kernel
def t87383 : CertTree := (.conflictDup 2 4 8 11)
theorem t87383_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,2,0,8,6,5] [] [] t87383 = true := by
  decide +kernel
def t87382 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87382_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,2,0,8,6,5] [10] [] t87382 = true := by
  decide +kernel
def t87381 : CertTree := (.conflictDup 1 3 6 8)
theorem t87381_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,2,10,8,6,5] [] [] t87381 = true := by
  decide +kernel
def t87380 : CertTree := (.conflictDup 4 7 8 11)
theorem t87380_ok : checkTreeNode 12 85 11 [1,3,9,0,7,10,2,0,8,6,5] [] [] t87380 = true := by
  decide +kernel
def t87379 : CertTree := (.conflictDup 2 4 8 11)
theorem t87379_ok : checkTreeNode 12 85 11 [1,3,9,10,7,0,2,0,8,6,5] [] [] t87379 = true := by
  decide +kernel
def t87378 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87378_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,2,0,8,6,5] [10] [] t87378 = true := by
  decide +kernel
def t87377 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t87377_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,2,10,8,6,5] [] [] t87377 = true := by
  decide +kernel
def t87376 : CertTree := (.conflictDup 4 6 8 11)
theorem t87376_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,2,0,8,6,5] [] [] t87376 = true := by
  decide +kernel
def t87375 : CertTree := (.conflictDup 0 3 8 10)
theorem t87375_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,2,0,8,6,5] [] [] t87375 = true := by
  decide +kernel
def t87374 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87374_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,2,0,8,6,5] [10] [] t87374 = true := by
  decide +kernel
def t87373 : CertTree := (.advance 9 11 t124397)
theorem t87373_ok : checkTreeNode 12 85 11 [1,3,0,7,0,8,2,0,9,6,5] [] [] t87373 = true := by
  dsimp only [t87373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124397_ok]
  decide +kernel
def t51762 : CertTree := (.dual 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] [])
theorem t51762_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,2,0,7,9,3] [] [] t51762 = true := by
  decide +kernel
def t51761 : CertTree := (.conflictDup 0 3 6 8)
theorem t51761_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,2,9,7,0,3] [] [] t51761 = true := by
  decide +kernel
def t51760 : CertTree := (.conflictDup 0 3 5 7)
theorem t51760_ok : checkTreeNode 12 85 10 [1,4,6,0,8,9,2,0,7,0,3] [] [] t51760 = true := by
  decide +kernel
def t51759 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t51759_ok : checkTreeNode 12 85 10 [1,4,6,9,8,0,2,0,7,0,3] [] [] t51759 = true := by
  decide +kernel
def t51758 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51758_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,2,0,7,0,3] [9] [] t51758 = true := by
  decide +kernel
def t51757 : CertTree := (.advance 1 3 t87712)
theorem t51757_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,2,0,8,9,3] [] [] t51757 = true := by
  dsimp only [t51757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87712_ok]
  decide +kernel
def t51756 : CertTree := (.conflictDup 0 3 6 8)
theorem t51756_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,2,9,8,0,3] [] [] t51756 = true := by
  decide +kernel
def t51755 : CertTree := (.conflictDup 0 3 5 7)
theorem t51755_ok : checkTreeNode 12 85 10 [1,4,6,0,7,9,2,0,8,0,3] [] [] t51755 = true := by
  decide +kernel
def t51754 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t51754_ok : checkTreeNode 12 85 10 [1,4,6,9,7,0,2,0,8,0,3] [] [] t51754 = true := by
  decide +kernel
def t51753 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51753_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,2,0,8,0,3] [9] [] t51753 = true := by
  decide +kernel
def t51500 : CertTree := (.conflictDup 6 8 9 11)
theorem t51500_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,2,9,7,6,5] [] [] t51500 = true := by
  decide +kernel
def t51499 : CertTree := (.dual 10000 [(1111,p 0x13250710830b1c318818c2),(2222,p 0x890838b1c318818c2),(3334,p 0x2108)] [])
theorem t51499_ok : checkTreeNode 12 85 10 [1,3,0,0,9,8,2,0,7,6,5] [] [] t51499 = true := by
  decide +kernel
def t51498 : CertTree := (.advance 5 7 t87404)
theorem t51498_ok : checkTreeNode 12 85 10 [1,3,0,9,0,8,2,0,7,6,5] [] [] t51498 = true := by
  dsimp only [t51498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87404_ok]
  decide +kernel
def t51497 : CertTree := (.conflictDup 0 3 8 10)
theorem t51497_ok : checkTreeNode 12 85 10 [1,3,9,0,0,8,2,0,7,6,5] [] [] t51497 = true := by
  decide +kernel
def t51496 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51496_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,2,0,7,6,5] [9] [] t51496 = true := by
  decide +kernel
def t51495 : CertTree := (.conflictDup 6 8 9 11)
theorem t51495_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,9,7,6,5] [] [] t51495 = true := by
  decide +kernel
def t51494 : CertTree := (.conflictDup 5 7 9 11)
theorem t51494_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,2,0,7,6,5] [] [] t51494 = true := by
  decide +kernel
def t51493 : CertTree := (.branch false t87400 [(2,t87401),(5,t87402),(7,t87403)])
theorem t51493_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,2,0,7,6,5] [] [] t51493 = true := by
  dsimp only [t51493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87400_ok,t87401_ok,t87402_ok,t87403_ok]
  decide +kernel
def t51492 : CertTree := (.conflictDup 0 3 8 10)
theorem t51492_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,2,0,7,6,5] [] [] t51492 = true := by
  decide +kernel
def t51491 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51491_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,0,7,6,5] [9] [] t51491 = true := by
  decide +kernel
def t51490 : CertTree := (.conflictDup 6 8 9 11)
theorem t51490_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,2,9,7,6,5] [] [] t51490 = true := by
  decide +kernel
def t51489 : CertTree := (.conflictDup 5 7 9 11)
theorem t51489_ok : checkTreeNode 12 85 10 [1,3,0,8,0,9,2,0,7,6,5] [] [] t51489 = true := by
  decide +kernel
def t51488 : CertTree := (.branch false t87396 [(2,t87397),(5,t87398),(7,t87399)])
theorem t51488_ok : checkTreeNode 12 85 10 [1,3,0,8,9,0,2,0,7,6,5] [] [] t51488 = true := by
  dsimp only [t51488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87396_ok,t87397_ok,t87398_ok,t87399_ok]
  decide +kernel
def t51487 : CertTree := (.conflictDup 0 3 8 10)
theorem t51487_ok : checkTreeNode 12 85 10 [1,3,9,8,0,0,2,0,7,6,5] [] [] t51487 = true := by
  decide +kernel
def t51486 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51486_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,2,0,7,6,5] [9] [] t51486 = true := by
  decide +kernel
def t51485 : CertTree := (.branch false t87391 [(2,t87392),(3,t87393),(4,t87394),(7,t87395)])
theorem t51485_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,2,0,8,6,5] [] [] t51485 = true := by
  dsimp only [t51485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87391_ok,t87392_ok,t87393_ok,t87394_ok,t87395_ok]
  decide +kernel
def t51484 : CertTree := (.branch false t87386 [(2,t87387),(4,t87388),(7,t87389),(8,t87390)])
theorem t51484_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,2,0,0,6,5] [] [] t51484 = true := by
  dsimp only [t51484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87386_ok,t87387_ok,t87388_ok,t87389_ok,t87390_ok]
  decide +kernel
def t51483 : CertTree := (.conflictDup 6 8 9 11)
theorem t51483_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,2,9,8,6,5] [] [] t51483 = true := by
  decide +kernel
def t51482 : CertTree := (.conflictDup 5 7 9 11)
theorem t51482_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,2,0,8,6,5] [] [] t51482 = true := by
  decide +kernel
def t51481 : CertTree := (.branch false t87382 [(2,t87383),(5,t87384),(7,t87385)])
theorem t51481_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,2,0,8,6,5] [] [] t51481 = true := by
  dsimp only [t51481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87382_ok,t87383_ok,t87384_ok,t87385_ok]
  decide +kernel
def t51480 : CertTree := (.branch false t87378 [(3,t87379),(5,t87380),(7,t87381)])
theorem t51480_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,2,0,8,6,5] [] [] t51480 = true := by
  dsimp only [t51480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87378_ok,t87379_ok,t87380_ok,t87381_ok]
  decide +kernel
def t51479 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51479_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,2,0,8,6,5] [9] [] t51479 = true := by
  decide +kernel
def t51478 : CertTree := (.conflictDup 4 6 8 10)
theorem t51478_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,2,0,9,6,5] [] [] t51478 = true := by
  decide +kernel
def t51477 : CertTree := (.conflictDup 6 8 9 11)
theorem t51477_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,2,9,0,6,5] [] [] t51477 = true := by
  decide +kernel
def t51476 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t51476_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,2,0,0,6,5] [] [] t51476 = true := by
  decide +kernel
def t51475 : CertTree := (.dual 2 [(2,p 0x4c84202108)] [])
theorem t51475_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,2,0,0,6,5] [] [] t51475 = true := by
  decide +kernel
def t51474 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t51474_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,2,0,0,6,5] [9] [] t51474 = true := by
  decide +kernel
def t51473 : CertTree := (.conflictDup 3 5 8 10)
theorem t51473_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,2,0,9,6,5] [] [] t51473 = true := by
  decide +kernel
def t51472 : CertTree := (.conflictDup 6 8 9 11)
theorem t51472_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,2,9,0,6,5] [] [] t51472 = true := by
  decide +kernel
def t51471 : CertTree := (.conflictDup 5 7 9 11)
theorem t51471_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,2,0,0,6,5] [] [] t51471 = true := by
  decide +kernel
def t51470 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t51470_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,2,0,0,6,5] [] [] t51470 = true := by
  decide +kernel
def t51469 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51469_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,2,0,0,6,5] [9] [] t51469 = true := by
  decide +kernel
def t51468 : CertTree := (.conflictDup 6 8 9 11)
theorem t51468_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,2,9,8,6,5] [] [] t51468 = true := by
  decide +kernel
def t51467 : CertTree := (.conflictDup 5 7 9 11)
theorem t51467_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,2,0,8,6,5] [] [] t51467 = true := by
  decide +kernel
def t51466 : CertTree := (.branch false t87374 [(2,t87375),(5,t87376),(7,t87377)])
theorem t51466_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,2,0,8,6,5] [] [] t51466 = true := by
  dsimp only [t51466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87374_ok,t87375_ok,t87376_ok,t87377_ok]
  decide +kernel
def t51465 : CertTree := (.conflictDup 1 4 8 11)
theorem t51465_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,2,0,8,6,5] [] [] t51465 = true := by
  decide +kernel
def t51464 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51464_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,2,0,8,6,5] [9] [] t51464 = true := by
  decide +kernel
def t51463 : CertTree := (.advance 5 7 t87373)
theorem t51463_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,2,0,9,6,5] [] [] t51463 = true := by
  dsimp only [t51463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87373_ok]
  decide +kernel
def t51462 : CertTree := (.conflictDup 6 8 9 11)
theorem t51462_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,2,9,0,6,5] [] [] t51462 = true := by
  decide +kernel
def t51461 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t51461_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,2,0,0,6,5] [] [] t51461 = true := by
  decide +kernel
def t51460 : CertTree := (.dual 9999 [(3333,p 0x2e8908388418394a)] [])
theorem t51460_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,2,0,0,6,5] [] [] t51460 = true := by
  decide +kernel
def t51459 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t51459_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,2,0,0,6,5] [9] [] t51459 = true := by
  decide +kernel
def t51458 : CertTree := (.conflictDup 3 5 8 10)
theorem t51458_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,2,0,9,6,5] [] [] t51458 = true := by
  decide +kernel
def t51457 : CertTree := (.conflictDup 6 8 9 11)
theorem t51457_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,2,9,0,6,5] [] [] t51457 = true := by
  decide +kernel
def t51456 : CertTree := (.conflictDup 5 7 9 11)
theorem t51456_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,2,0,0,6,5] [] [] t51456 = true := by
  decide +kernel
def t51455 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t51455_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,2,0,0,6,5] [] [] t51455 = true := by
  decide +kernel
def t51454 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51454_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,2,0,0,6,5] [9] [] t51454 = true := by
  decide +kernel
def t27207 : CertTree := (.conflictDup 0 3 9 11)
theorem t27207_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,2,0,7,8,3] [] [] t27207 = true := by
  decide +kernel
def t27206 : CertTree := (.conflictDup 1 3 6 8)
theorem t27206_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,2,8,7,0,3] [] [] t27206 = true := by
  decide +kernel
def t27205 : CertTree := (.conflictDup 1 3 5 7)
theorem t27205_ok : checkTreeNode 12 85 9 [1,4,6,0,0,8,2,0,7,0,3] [] [] t27205 = true := by
  decide +kernel
def t27204 : CertTree := (.branch false t51758 [(3,t51759),(5,t51760),(7,t51761),(9,t51762)])
theorem t27204_ok : checkTreeNode 12 85 9 [1,4,6,0,8,0,2,0,7,0,3] [] [] t27204 = true := by
  dsimp only [t27204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51758_ok,t51759_ok,t51760_ok,t51761_ok,t51762_ok]
  decide +kernel
def t27203 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27203_ok : checkTreeNode 12 85 9 [1,4,6,8,0,0,2,0,7,0,3] [] [] t27203 = true := by
  decide +kernel
def t27202 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t27202_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,2,0,7,0,3] [8] [] t27202 = true := by
  decide +kernel
def t27201 : CertTree := (.conflictDup 0 3 9 11)
theorem t27201_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,2,0,0,8,3] [] [] t27201 = true := by
  decide +kernel
def t27200 : CertTree := (.branch false t51753 [(3,t51754),(5,t51755),(7,t51756),(9,t51757)])
theorem t27200_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,2,0,8,0,3] [] [] t27200 = true := by
  dsimp only [t27200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51753_ok,t51754_ok,t51755_ok,t51756_ok,t51757_ok]
  decide +kernel
def t27199 : CertTree := (.conflictDup 1 3 6 8)
theorem t27199_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,2,8,0,0,3] [] [] t27199 = true := by
  decide +kernel
def t27198 : CertTree := (.conflictDup 1 3 5 7)
theorem t27198_ok : checkTreeNode 12 85 9 [1,4,6,0,7,8,2,0,0,0,3] [] [] t27198 = true := by
  decide +kernel
def t27197 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t27197_ok : checkTreeNode 12 85 9 [1,4,6,8,7,0,2,0,0,0,3] [] [] t27197 = true := by
  decide +kernel
def t27196 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t27196_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,2,0,0,0,3] [8] [] t27196 = true := by
  decide +kernel
def t27003 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t27003_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,8,7,6,5] [] [] t27003 = true := by
  decide +kernel
def t27002 : CertTree := (.branch false t51496 [(2,t51497),(3,t51498),(4,t51499),(7,t51500)])
theorem t27002_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,2,0,7,6,5] [] [] t27002 = true := by
  dsimp only [t27002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51496_ok,t51497_ok,t51498_ok,t51499_ok,t51500_ok]
  decide +kernel
def t27001 : CertTree := (.branch false t51491 [(2,t51492),(3,t51493),(5,t51494),(7,t51495)])
theorem t27001_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,2,0,7,6,5] [] [] t27001 = true := by
  dsimp only [t27001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51491_ok,t51492_ok,t51493_ok,t51494_ok,t51495_ok]
  decide +kernel
def t27000 : CertTree := (.branch false t51486 [(2,t51487),(4,t51488),(5,t51489),(7,t51490)])
theorem t27000_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,2,0,7,6,5] [] [] t27000 = true := by
  dsimp only [t27000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51486_ok,t51487_ok,t51488_ok,t51489_ok,t51490_ok]
  decide +kernel
def t26999 : CertTree := (.conflictDup 1 3 9 11)
theorem t26999_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,2,0,7,6,5] [] [] t26999 = true := by
  decide +kernel
def t26998 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t26998_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,0,7,6,5] [8] [] t26998 = true := by
  decide +kernel
def t26997 : CertTree := (.advance 5 7 t51485)
theorem t26997_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,0,8,6,5] [] [] t26997 = true := by
  dsimp only [t26997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51485_ok]
  decide +kernel
def t26996 : CertTree := (.dual 10002 [(323,p 0xb96940b49c5a4c4d13c618830c2),(322,p 0xb96940a49c524c44f24418820c2),(1290,p 0x52523491c318818c2),(1613,p 0x2108)] [])
theorem t26996_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,8,0,6,5] [] [] t26996 = true := by
  decide +kernel
def t26995 : CertTree := (.dual 10007 [(455,p 0xbae5a0e2d061482913c718838c2),(303,p 0x5d3210710830b1c318818c2),(757,p 0x2e890838b1c318818c2),(152,p 0x94a42108)] [])
theorem t26995_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,2,0,0,6,5] [] [] t26995 = true := by
  decide +kernel
def t26994 : CertTree := (.advance 5 7 t51484)
theorem t26994_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,2,0,0,6,5] [] [] t26994 = true := by
  dsimp only [t26994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51484_ok]
  decide +kernel
def t26993 : CertTree := (.conflictDup 1 3 9 11)
theorem t26993_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,2,0,0,6,5] [] [] t26993 = true := by
  decide +kernel
def t26992 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t26992_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,0,0,6,5] [8] [] t26992 = true := by
  decide +kernel
def t26991 : CertTree := (.branch false t51479 [(2,t51480),(3,t51481),(5,t51482),(7,t51483)])
theorem t26991_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,0,8,6,5] [] [] t26991 = true := by
  dsimp only [t26991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51479_ok,t51480_ok,t51481_ok,t51482_ok,t51483_ok]
  decide +kernel
def t26990 : CertTree := (.dual 10000 [(34,p 0xb96940b49cb9462913c718838c2),(894,p 0xb96940b49c990628f2c518828c2),(103,p 0xa4a488e62891c318818c2),(378,p 0x25290e63091c318818c2)] [])
theorem t26990_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,8,0,6,5] [] [] t26990 = true := by
  decide +kernel
def t26989 : CertTree := (.branch false t51474 [(2,t51475),(3,t51476),(7,t51477),(8,t51478)])
theorem t26989_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,2,0,0,6,5] [] [] t26989 = true := by
  dsimp only [t26989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51474_ok,t51475_ok,t51476_ok,t51477_ok,t51478_ok]
  decide +kernel
def t26988 : CertTree := (.branch false t51469 [(2,t51470),(5,t51471),(7,t51472),(8,t51473)])
theorem t26988_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,2,0,0,6,5] [] [] t26988 = true := by
  dsimp only [t26988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51469_ok,t51470_ok,t51471_ok,t51472_ok,t51473_ok]
  decide +kernel
def t26987 : CertTree := (.conflictDup 1 3 9 11)
theorem t26987_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,2,0,0,6,5] [] [] t26987 = true := by
  decide +kernel
def t26986 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t26986_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,0,0,6,5] [8] [] t26986 = true := by
  decide +kernel
def t26985 : CertTree := (.branch false t51464 [(2,t51465),(4,t51466),(5,t51467),(7,t51468)])
theorem t26985_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,0,8,6,5] [] [] t26985 = true := by
  dsimp only [t26985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51464_ok,t51465_ok,t51466_ok,t51467_ok,t51468_ok]
  decide +kernel
def t26984 : CertTree := (.dual 10002 [(968,p 0xb96940b49c9a239482c518828c2),(322,p 0x25291e294a1c318818c2),(323,p 0x731818c6)] [])
theorem t26984_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,8,0,6,5] [] [] t26984 = true := by
  decide +kernel
def t26983 : CertTree := (.branch false t51459 [(2,t51460),(4,t51461),(7,t51462),(8,t51463)])
theorem t26983_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,2,0,0,6,5] [] [] t26983 = true := by
  dsimp only [t26983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51459_ok,t51460_ok,t51461_ok,t51462_ok,t51463_ok]
  decide +kernel
def t26982 : CertTree := (.branch false t51454 [(2,t51455),(5,t51456),(7,t51457),(8,t51458)])
theorem t26982_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,2,0,0,6,5] [] [] t26982 = true := by
  dsimp only [t26982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51454_ok,t51455_ok,t51456_ok,t51457_ok,t51458_ok]
  decide +kernel
def t26981 : CertTree := (.conflictDup 1 3 9 11)
theorem t26981_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,2,0,0,6,5] [] [] t26981 = true := by
  decide +kernel
def t26980 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t26980_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,0,0,6,5] [8] [] t26980 = true := by
  decide +kernel
def t13629 : CertTree := (.conflictDup 1 3 9 11)
theorem t13629_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,2,0,0,7,3] [] [] t13629 = true := by
  decide +kernel
def t13628 : CertTree := (.branch false t27202 [(3,t27203),(4,t27204),(5,t27205),(7,t27206),(9,t27207)])
theorem t13628_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,2,0,7,0,3] [] [] t13628 = true := by
  dsimp only [t13628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27202_ok,t27203_ok,t27204_ok,t27205_ok,t27206_ok,t27207_ok]
  decide +kernel
def t13627 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c9a278c41852082902),(357,p 0x2eb96940b49c89e58a41852082902),(357,p 0x2eb92940949c89e58841842082102),(1429,p 0x5c94a47962108)] [])
theorem t13627_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,2,7,0,0,3] [] [] t13627 = true := by
  decide +kernel
def t13626 : CertTree := (.dual 10006 [(27,p 0x2ebae5a0e25062278e41872083902),(1462,p 0x2eba64a0e21061e58841842082102),(240,p 0x175d121071e58841842082102),(851,p 0x1755121071e2108),(213,p 0x5a942108162108)] [])
theorem t13626_ok : checkTreeNode 12 85 8 [1,4,6,0,0,7,2,0,0,0,3] [] [] t13626 = true := by
  decide +kernel
def t13625 : CertTree := (.branch false t27196 [(3,t27197),(5,t27198),(7,t27199),(8,t27200),(9,t27201)])
theorem t13625_ok : checkTreeNode 12 85 8 [1,4,6,0,7,0,2,0,0,0,3] [] [] t13625 = true := by
  dsimp only [t13625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27196_ok,t27197_ok,t27198_ok,t27199_ok,t27200_ok,t27201_ok]
  decide +kernel
def t13624 : CertTree := (.dual 10000 [(294,p 0x2ebae5a0e4d11ca40c51852882942),(294,p 0x2ebae5a0e4d11ca40a51852882942),(294,p 0x5d74c841c89a2948),(883,p 0x5d744841c79a2948),(294,p 0x174d121071e294a)] [])
theorem t13624_ok : checkTreeNode 12 85 8 [1,4,6,7,0,0,2,0,0,0,3] [] [] t13624 = true := by
  decide +kernel
def t13623 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a278c41852082902),(1,p 0x5d75c941c89e68a41842082102),(2,p 0x5d75c841c89e68841842082102),(3,p 0x5d744841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t13623_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,2,0,0,0,3] [7] [] t13623 = true := by
  decide +kernel
def t13426 : CertTree := (.branch false t26998 [(2,t26999),(3,t27000),(4,t27001),(5,t27002),(7,t27003)])
theorem t13426_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,7,6,5] [] [] t13426 = true := by
  dsimp only [t13426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26998_ok,t26999_ok,t27000_ok,t27001_ok,t27002_ok,t27003_ok]
  decide +kernel
def t13425 : CertTree := (.dual 9999 [(952,p 0x172d2816939344f2c518828c2),(477,p 0x12948f2c91c318818c2)] [])
theorem t13425_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,7,0,6,5] [] [] t13425 = true := by
  decide +kernel
def t13424 : CertTree := (.branch false t26992 [(2,t26993),(3,t26994),(4,t26995),(7,t26996),(8,t26997)])
theorem t13424_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,2,0,0,6,5] [] [] t13424 = true := by
  dsimp only [t13424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26992_ok,t26993_ok,t26994_ok,t26995_ok,t26996_ok,t26997_ok]
  decide +kernel
def t13423 : CertTree := (.branch false t26986 [(2,t26987),(3,t26988),(5,t26989),(7,t26990),(8,t26991)])
theorem t13423_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,2,0,0,6,5] [] [] t13423 = true := by
  dsimp only [t13423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26986_ok,t26987_ok,t26988_ok,t26989_ok,t26990_ok,t26991_ok]
  decide +kernel
def t13422 : CertTree := (.branch false t26980 [(2,t26981),(4,t26982),(5,t26983),(7,t26984),(8,t26985)])
theorem t13422_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,2,0,0,6,5] [] [] t13422 = true := by
  dsimp only [t13422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26980_ok,t26981_ok,t26982_ok,t26983_ok,t26984_ok,t26985_ok]
  decide +kernel
def t13421 : CertTree := (.conflictDup 0 3 9 11)
theorem t13421_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,2,0,0,6,5] [] [] t13421 = true := by
  decide +kernel
def t13420 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t13420_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,0,6,5] [7] [] t13420 = true := by
  decide +kernel
def t6153 : CertTree := (.branch false t13623 [(3,t13624),(4,t13625),(5,t13626),(7,t13627),(8,t13628),(9,t13629)])
theorem t6153_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,2,0,0,0,3] [] [] t6153 = true := by
  dsimp only [t6153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13623_ok,t13624_ok,t13625_ok,t13626_ok,t13627_ok,t13628_ok,t13629_ok]
  decide +kernel
def t6152 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t6152_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,2,0,0,0,3] [6] [] t6152 = true := by
  decide +kernel
def t5970 : CertTree := (.branch false t13420 [(2,t13421),(3,t13422),(4,t13423),(5,t13424),(7,t13425),(8,t13426)])
theorem t5970_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,0,6,5] [] [] t5970 = true := by
  dsimp only [t5970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13420_ok,t13421_ok,t13422_ok,t13423_ok,t13424_ok,t13425_ok,t13426_ok]
  decide +kernel
end Pure12L85
