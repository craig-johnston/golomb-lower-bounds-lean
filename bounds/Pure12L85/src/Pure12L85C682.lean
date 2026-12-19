import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199461 : CertTree := (.conflictDup 1 3 8 10)
theorem t199461_ok : checkTreeNode 12 85 14 [3,1,13,5,12,7,11,9,6,8,2] [] [] t199461 = true := by
  decide +kernel
def t199460 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199460_ok : checkTreeNode 12 85 14 [3,1,0,5,12,7,11,9,6,8,2] [13] [] t199460 = true := by
  decide +kernel
def t199459 : CertTree := (.conflictDup 3 6 7 11)
theorem t199459_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,11,9,6,8,2] [] [] t199459 = true := by
  decide +kernel
def t199458 : CertTree := (.conflictDup 1 3 8 10)
theorem t199458_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,11,9,6,8,2] [] [] t199458 = true := by
  decide +kernel
def t199457 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199457_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,11,9,6,8,2] [13] [] t199457 = true := by
  decide +kernel
def t199456 : CertTree := (.conflictDup 3 6 7 10)
theorem t199456_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,9,11,6,8,2] [] [] t199456 = true := by
  decide +kernel
def t199455 : CertTree := (.conflictDup 1 3 8 10)
theorem t199455_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,9,11,6,8,2] [] [] t199455 = true := by
  decide +kernel
def t199454 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199454_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,9,11,6,8,2] [13] [] t199454 = true := by
  decide +kernel
def t199453 : CertTree := (.conflictDup 4 7 7 10)
theorem t199453_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,9,13,6,8,2] [] [] t199453 = true := by
  decide +kernel
def t199452 : CertTree := (.conflictDup 1 3 8 10)
theorem t199452_ok : checkTreeNode 12 85 14 [3,1,13,5,7,11,9,0,6,8,2] [] [] t199452 = true := by
  decide +kernel
def t199451 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199451_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,9,0,6,8,2] [13] [] t199451 = true := by
  decide +kernel
def t199450 : CertTree := (.conflictDup 3 6 7 11)
theorem t199450_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,10,8,6,9,2] [] [] t199450 = true := by
  decide +kernel
def t199449 : CertTree := (.conflictDup 0 3 8 11)
theorem t199449_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,10,8,6,9,2] [] [] t199449 = true := by
  decide +kernel
def t199448 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199448_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,10,8,6,9,2] [13] [] t199448 = true := by
  decide +kernel
def t199447 : CertTree := (.conflictDup 3 6 7 10)
theorem t199447_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,8,10,6,9,2] [] [] t199447 = true := by
  decide +kernel
def t199446 : CertTree := (.conflictDup 0 3 8 11)
theorem t199446_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,8,10,6,9,2] [] [] t199446 = true := by
  decide +kernel
def t199445 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199445_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,8,10,6,9,2] [13] [] t199445 = true := by
  decide +kernel
def t182033 : CertTree := (.conflictDup 4 6 7 10)
theorem t182033_ok : checkTreeNode 12 85 13 [3,1,0,5,12,11,8,10,6,7,2] [] [] t182033 = true := by
  decide +kernel
def t182032 : CertTree := (.conflictDup 1 3 8 10)
theorem t182032_ok : checkTreeNode 12 85 13 [3,1,12,5,0,11,8,10,6,7,2] [] [] t182032 = true := by
  decide +kernel
def t182031 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182031_ok : checkTreeNode 12 85 13 [3,1,0,5,0,11,8,10,6,7,2] [12] [] t182031 = true := by
  decide +kernel
def t182030 : CertTree := (.conflictDup 3 5 7 9)
theorem t182030_ok : checkTreeNode 12 85 13 [3,1,0,5,12,10,8,11,6,7,2] [] [] t182030 = true := by
  decide +kernel
def t182029 : CertTree := (.conflictDup 1 3 8 10)
theorem t182029_ok : checkTreeNode 12 85 13 [3,1,12,5,0,10,8,11,6,7,2] [] [] t182029 = true := by
  decide +kernel
def t182028 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182028_ok : checkTreeNode 12 85 13 [3,1,0,5,0,10,8,11,6,7,2] [12] [] t182028 = true := by
  decide +kernel
def t182027 : CertTree := (.conflictDup 5 7 7 9)
theorem t182027_ok : checkTreeNode 12 85 13 [3,1,0,5,11,10,8,12,6,7,2] [] [] t182027 = true := by
  decide +kernel
def t182026 : CertTree := (.conflictDup 1 3 8 10)
theorem t182026_ok : checkTreeNode 12 85 13 [3,1,12,5,11,10,8,0,6,7,2] [] [] t182026 = true := by
  decide +kernel
def t182025 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182025_ok : checkTreeNode 12 85 13 [3,1,0,5,11,10,8,0,6,7,2] [12] [] t182025 = true := by
  decide +kernel
def t182024 : CertTree := (.conflictDup 3 6 7 11)
theorem t182024_ok : checkTreeNode 12 85 13 [3,1,0,5,12,8,11,10,6,7,2] [] [] t182024 = true := by
  decide +kernel
def t182023 : CertTree := (.conflictDup 1 3 8 10)
theorem t182023_ok : checkTreeNode 12 85 13 [3,1,12,5,0,8,11,10,6,7,2] [] [] t182023 = true := by
  decide +kernel
def t182022 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182022_ok : checkTreeNode 12 85 13 [3,1,0,5,0,8,11,10,6,7,2] [12] [] t182022 = true := by
  decide +kernel
def t182021 : CertTree := (.conflictDup 3 5 7 9)
theorem t182021_ok : checkTreeNode 12 85 13 [3,1,0,5,12,8,10,11,6,7,2] [] [] t182021 = true := by
  decide +kernel
def t182020 : CertTree := (.conflictDup 1 3 8 10)
theorem t182020_ok : checkTreeNode 12 85 13 [3,1,12,5,0,8,10,11,6,7,2] [] [] t182020 = true := by
  decide +kernel
def t182019 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182019_ok : checkTreeNode 12 85 13 [3,1,0,5,0,8,10,11,6,7,2] [12] [] t182019 = true := by
  decide +kernel
def t182018 : CertTree := (.conflictDup 5 7 7 9)
theorem t182018_ok : checkTreeNode 12 85 13 [3,1,0,5,11,8,10,12,6,7,2] [] [] t182018 = true := by
  decide +kernel
def t182017 : CertTree := (.conflictDup 1 3 8 10)
theorem t182017_ok : checkTreeNode 12 85 13 [3,1,12,5,11,8,10,0,6,7,2] [] [] t182017 = true := by
  decide +kernel
def t182016 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182016_ok : checkTreeNode 12 85 13 [3,1,0,5,11,8,10,0,6,7,2] [12] [] t182016 = true := by
  decide +kernel
def t182015 : CertTree := (.branch false t199460 [(2,t199461)])
theorem t182015_ok : checkTreeNode 12 85 13 [3,1,0,5,12,7,11,9,6,8,2] [] [] t182015 = true := by
  dsimp only [t182015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199460_ok,t199461_ok]
  decide +kernel
def t182014 : CertTree := (.conflictDup 0 3 8 11)
theorem t182014_ok : checkTreeNode 12 85 13 [3,1,12,5,0,7,11,9,6,8,2] [] [] t182014 = true := by
  decide +kernel
def t182013 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182013_ok : checkTreeNode 12 85 13 [3,1,0,5,0,7,11,9,6,8,2] [12] [] t182013 = true := by
  decide +kernel
def t182012 : CertTree := (.branch false t199457 [(2,t199458),(5,t199459)])
theorem t182012_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,11,9,6,8,2] [] [] t182012 = true := by
  dsimp only [t182012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199457_ok,t199458_ok,t199459_ok]
  decide +kernel
def t182011 : CertTree := (.branch false t199454 [(2,t199455),(5,t199456)])
theorem t182011_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,9,11,6,8,2] [] [] t182011 = true := by
  dsimp only [t182011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199454_ok,t199455_ok,t199456_ok]
  decide +kernel
def t182010 : CertTree := (.branch false t199451 [(2,t199452),(7,t199453)])
theorem t182010_ok : checkTreeNode 12 85 13 [3,1,0,5,7,11,9,0,6,8,2] [] [] t182010 = true := by
  dsimp only [t182010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199451_ok,t199452_ok,t199453_ok]
  decide +kernel
def t182009 : CertTree := (.branch false t199448 [(2,t199449),(5,t199450)])
theorem t182009_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,10,8,6,9,2] [] [] t182009 = true := by
  dsimp only [t182009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199448_ok,t199449_ok,t199450_ok]
  decide +kernel
def t182008 : CertTree := (.branch false t199445 [(2,t199446),(5,t199447)])
theorem t182008_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,8,10,6,9,2] [] [] t182008 = true := by
  dsimp only [t182008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199445_ok,t199446_ok,t199447_ok]
  decide +kernel
def t151603 : CertTree := (.branch false t182031 [(2,t182032),(4,t182033)])
theorem t151603_ok : checkTreeNode 12 85 12 [3,1,0,5,0,11,8,10,6,7,2] [] [] t151603 = true := by
  dsimp only [t151603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182031_ok,t182032_ok,t182033_ok]
  decide +kernel
def t151602 : CertTree := (.conflictDup 3 5 7 9)
theorem t151602_ok : checkTreeNode 12 85 12 [3,1,0,5,11,0,8,10,6,7,2] [] [] t151602 = true := by
  decide +kernel
def t151601 : CertTree := (.conflictDup 0 3 8 11)
theorem t151601_ok : checkTreeNode 12 85 12 [3,1,11,5,0,0,8,10,6,7,2] [] [] t151601 = true := by
  decide +kernel
def t151600 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151600_ok : checkTreeNode 12 85 12 [3,1,0,5,0,0,8,10,6,7,2] [11] [] t151600 = true := by
  decide +kernel
def t151599 : CertTree := (.branch false t182028 [(2,t182029),(4,t182030)])
theorem t151599_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,8,11,6,7,2] [] [] t151599 = true := by
  dsimp only [t151599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182028_ok,t182029_ok,t182030_ok]
  decide +kernel
def t151598 : CertTree := (.branch false t182025 [(2,t182026),(7,t182027)])
theorem t151598_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,8,0,6,7,2] [] [] t151598 = true := by
  dsimp only [t151598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182025_ok,t182026_ok,t182027_ok]
  decide +kernel
def t151597 : CertTree := (.conflictDup 0 3 8 11)
theorem t151597_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,8,0,6,7,2] [] [] t151597 = true := by
  decide +kernel
def t151596 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151596_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,8,0,6,7,2] [11] [] t151596 = true := by
  decide +kernel
def t151595 : CertTree := (.branch false t182022 [(2,t182023),(4,t182024)])
theorem t151595_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,11,10,6,7,2] [] [] t151595 = true := by
  dsimp only [t151595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182022_ok,t182023_ok,t182024_ok]
  decide +kernel
def t151594 : CertTree := (.conflictDup 3 5 7 9)
theorem t151594_ok : checkTreeNode 12 85 12 [3,1,0,5,11,8,0,10,6,7,2] [] [] t151594 = true := by
  decide +kernel
def t151593 : CertTree := (.conflictDup 0 3 8 11)
theorem t151593_ok : checkTreeNode 12 85 12 [3,1,11,5,0,8,0,10,6,7,2] [] [] t151593 = true := by
  decide +kernel
def t151592 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151592_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,0,10,6,7,2] [11] [] t151592 = true := by
  decide +kernel
def t151591 : CertTree := (.branch false t182019 [(2,t182020),(4,t182021)])
theorem t151591_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,10,11,6,7,2] [] [] t151591 = true := by
  dsimp only [t151591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182019_ok,t182020_ok,t182021_ok]
  decide +kernel
def t151590 : CertTree := (.branch false t182016 [(2,t182017),(7,t182018)])
theorem t151590_ok : checkTreeNode 12 85 12 [3,1,0,5,11,8,10,0,6,7,2] [] [] t151590 = true := by
  dsimp only [t151590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182016_ok,t182017_ok,t182018_ok]
  decide +kernel
def t151589 : CertTree := (.conflictDup 0 3 8 11)
theorem t151589_ok : checkTreeNode 12 85 12 [3,1,11,5,0,8,10,0,6,7,2] [] [] t151589 = true := by
  decide +kernel
def t151588 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151588_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,10,0,6,7,2] [11] [] t151588 = true := by
  decide +kernel
def t151587 : CertTree := (.conflictDup 6 8 8 11)
theorem t151587_ok : checkTreeNode 12 85 12 [3,1,0,5,9,8,11,7,6,10,2] [] [] t151587 = true := by
  decide +kernel
def t151586 : CertTree := (.conflictDup 1 3 9 11)
theorem t151586_ok : checkTreeNode 12 85 12 [3,1,11,5,9,8,0,7,6,10,2] [] [] t151586 = true := by
  decide +kernel
def t151585 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151585_ok : checkTreeNode 12 85 12 [3,1,0,5,9,8,0,7,6,10,2] [11] [] t151585 = true := by
  decide +kernel
def t151584 : CertTree := (.conflictDup 6 8 8 11)
theorem t151584_ok : checkTreeNode 12 85 12 [3,1,0,5,9,8,7,11,6,10,2] [] [] t151584 = true := by
  decide +kernel
def t151583 : CertTree := (.conflictDup 1 3 9 11)
theorem t151583_ok : checkTreeNode 12 85 12 [3,1,11,5,9,8,7,0,6,10,2] [] [] t151583 = true := by
  decide +kernel
def t151582 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t151582_ok : checkTreeNode 12 85 12 [3,1,0,5,9,8,7,0,6,10,2] [11] [] t151582 = true := by
  decide +kernel
def t151581 : CertTree := (.branch false t182013 [(2,t182014),(4,t182015)])
theorem t151581_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,11,9,6,8,2] [] [] t151581 = true := by
  dsimp only [t151581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182013_ok,t182014_ok,t182015_ok]
  decide +kernel
def t151580 : CertTree := (.conflictDup 3 5 8 11)
theorem t151580_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,0,9,6,8,2] [] [] t151580 = true := by
  decide +kernel
def t151579 : CertTree := (.conflictDup 2 4 8 11)
theorem t151579_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,0,9,6,8,2] [] [] t151579 = true := by
  decide +kernel
def t151578 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151578_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,0,9,6,8,2] [11] [] t151578 = true := by
  decide +kernel
def t151577 : CertTree := (.advance 3 5 t182012)
theorem t151577_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,11,9,6,8,2] [] [] t151577 = true := by
  dsimp only [t151577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182012_ok]
  decide +kernel
def t151576 : CertTree := (.conflictDup 3 6 7 10)
theorem t151576_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,0,9,6,8,2] [] [] t151576 = true := by
  decide +kernel
def t151575 : CertTree := (.conflictDup 2 4 8 11)
theorem t151575_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,0,9,6,8,2] [] [] t151575 = true := by
  decide +kernel
def t151574 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151574_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,0,9,6,8,2] [11] [] t151574 = true := by
  decide +kernel
def t151573 : CertTree := (.advance 3 5 t182011)
theorem t151573_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,9,11,6,8,2] [] [] t151573 = true := by
  dsimp only [t151573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182011_ok]
  decide +kernel
def t151572 : CertTree := (.advance 3 5 t182010)
theorem t151572_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,9,0,6,8,2] [] [] t151572 = true := by
  dsimp only [t151572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182010_ok]
  decide +kernel
def t151571 : CertTree := (.conflictDup 2 4 8 11)
theorem t151571_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,9,0,6,8,2] [] [] t151571 = true := by
  decide +kernel
def t151570 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151570_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,9,0,6,8,2] [11] [] t151570 = true := by
  decide +kernel
def t151569 : CertTree := (.advance 3 5 t182009)
theorem t151569_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,10,8,6,9,2] [] [] t151569 = true := by
  dsimp only [t151569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182009_ok]
  decide +kernel
def t151568 : CertTree := (.advance 3 5 t182008)
theorem t151568_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,8,10,6,9,2] [] [] t151568 = true := by
  dsimp only [t151568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182008_ok]
  decide +kernel
def t111927 : CertTree := (.branch false t151600 [(2,t151601),(4,t151602),(5,t151603)])
theorem t111927_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,8,10,6,7,2] [] [] t111927 = true := by
  dsimp only [t111927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151600_ok,t151601_ok,t151602_ok,t151603_ok]
  decide +kernel
def t111926 : CertTree := (.branch false t151596 [(2,t151597),(4,t151598),(7,t151599)])
theorem t111926_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,8,0,6,7,2] [] [] t111926 = true := by
  dsimp only [t111926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151596_ok,t151597_ok,t151598_ok,t151599_ok]
  decide +kernel
def t111925 : CertTree := (.conflictDup 3 5 8 11)
theorem t111925_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,8,0,6,7,2] [] [] t111925 = true := by
  decide +kernel
def t111924 : CertTree := (.conflictDup 2 4 8 11)
theorem t111924_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,8,0,6,7,2] [] [] t111924 = true := by
  decide +kernel
def t111923 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t111923_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,8,0,6,7,2] [10] [] t111923 = true := by
  decide +kernel
def t111922 : CertTree := (.branch false t151592 [(2,t151593),(4,t151594),(6,t151595)])
theorem t111922_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,0,10,6,7,2] [] [] t111922 = true := by
  dsimp only [t111922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151592_ok,t151593_ok,t151594_ok,t151595_ok]
  decide +kernel
def t111921 : CertTree := (.branch false t151588 [(2,t151589),(4,t151590),(7,t151591)])
theorem t111921_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,10,0,6,7,2] [] [] t111921 = true := by
  dsimp only [t111921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151588_ok,t151589_ok,t151590_ok,t151591_ok]
  decide +kernel
def t111920 : CertTree := (.conflictDup 3 5 8 11)
theorem t111920_ok : checkTreeNode 12 85 11 [3,1,0,5,10,8,0,0,6,7,2] [] [] t111920 = true := by
  decide +kernel
def t111919 : CertTree := (.conflictDup 2 4 8 11)
theorem t111919_ok : checkTreeNode 12 85 11 [3,1,10,5,0,8,0,0,6,7,2] [] [] t111919 = true := by
  decide +kernel
def t111918 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t111918_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,0,0,6,7,2] [10] [] t111918 = true := by
  decide +kernel
def t111917 : CertTree := (.conflictDup 6 8 8 11)
theorem t111917_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,10,7,6,9,2] [] [] t111917 = true := by
  decide +kernel
def t111916 : CertTree := (.conflictDup 3 5 8 10)
theorem t111916_ok : checkTreeNode 12 85 11 [3,1,0,5,10,8,0,7,6,9,2] [] [] t111916 = true := by
  decide +kernel
def t111915 : CertTree := (.conflictDup 1 3 9 11)
theorem t111915_ok : checkTreeNode 12 85 11 [3,1,10,5,0,8,0,7,6,9,2] [] [] t111915 = true := by
  decide +kernel
def t111914 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111914_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,0,7,6,9,2] [10] [] t111914 = true := by
  decide +kernel
def t111913 : CertTree := (.branch false t151585 [(2,t151586),(6,t151587)])
theorem t111913_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,0,7,6,10,2] [] [] t111913 = true := by
  dsimp only [t111913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151585_ok,t151586_ok,t151587_ok]
  decide +kernel
def t111912 : CertTree := (.conflictDup 4 6 6 8)
theorem t111912_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,10,7,6,0,2] [] [] t111912 = true := by
  decide +kernel
def t111911 : CertTree := (.conflictDup 0 3 3 5)
theorem t111911_ok : checkTreeNode 12 85 11 [3,1,10,5,9,8,0,7,6,0,2] [] [] t111911 = true := by
  decide +kernel
def t111910 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111910_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,0,7,6,0,2] [10] [] t111910 = true := by
  decide +kernel
def t111909 : CertTree := (.branch false t151582 [(2,t151583),(7,t151584)])
theorem t111909_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,7,0,6,10,2] [] [] t111909 = true := by
  dsimp only [t111909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151582_ok,t151583_ok,t151584_ok]
  decide +kernel
def t111908 : CertTree := (.conflictDup 4 6 6 8)
theorem t111908_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,7,10,6,0,2] [] [] t111908 = true := by
  decide +kernel
def t111907 : CertTree := (.conflictDup 2 4 5 7)
theorem t111907_ok : checkTreeNode 12 85 11 [3,1,10,5,9,8,7,0,6,0,2] [] [] t111907 = true := by
  decide +kernel
def t111906 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111906_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,7,0,6,0,2] [10] [] t111906 = true := by
  decide +kernel
def t111905 : CertTree := (.conflictDup 6 8 8 11)
theorem t111905_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,7,10,6,9,2] [] [] t111905 = true := by
  decide +kernel
def t111904 : CertTree := (.conflictDup 5 7 8 11)
theorem t111904_ok : checkTreeNode 12 85 11 [3,1,0,5,8,10,7,0,6,9,2] [] [] t111904 = true := by
  decide +kernel
def t111903 : CertTree := (.conflictDup 1 3 9 11)
theorem t111903_ok : checkTreeNode 12 85 11 [3,1,10,5,8,0,7,0,6,9,2] [] [] t111903 = true := by
  decide +kernel
def t111902 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111902_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,7,0,6,9,2] [10] [] t111902 = true := by
  decide +kernel
def t111901 : CertTree := (.conflictDup 5 7 8 10)
theorem t111901_ok : checkTreeNode 12 85 11 [3,1,0,5,8,9,7,0,6,10,2] [] [] t111901 = true := by
  decide +kernel
def t111900 : CertTree := (.conflictDup 5 7 7 9)
theorem t111900_ok : checkTreeNode 12 85 11 [3,1,0,5,8,9,7,10,6,0,2] [] [] t111900 = true := by
  decide +kernel
def t111899 : CertTree := (.conflictDup 1 4 5 7)
theorem t111899_ok : checkTreeNode 12 85 11 [3,1,10,5,8,9,7,0,6,0,2] [] [] t111899 = true := by
  decide +kernel
def t111898 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111898_ok : checkTreeNode 12 85 11 [3,1,0,5,8,9,7,0,6,0,2] [10] [] t111898 = true := by
  decide +kernel
def t111897 : CertTree := (.branch false t151578 [(2,t151579),(4,t151580),(6,t151581)])
theorem t111897_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,9,6,8,2] [] [] t111897 = true := by
  dsimp only [t111897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151578_ok,t151579_ok,t151580_ok,t151581_ok]
  decide +kernel
def t111896 : CertTree := (.conflictDup 5 7 8 11)
theorem t111896_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,10,8,6,9,2] [] [] t111896 = true := by
  decide +kernel
def t111895 : CertTree := (.conflictDup 4 6 8 11)
theorem t111895_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,0,8,6,9,2] [] [] t111895 = true := by
  decide +kernel
def t111894 : CertTree := (.conflictDup 1 3 9 11)
theorem t111894_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,0,8,6,9,2] [] [] t111894 = true := by
  decide +kernel
def t111893 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111893_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,8,6,9,2] [10] [] t111893 = true := by
  decide +kernel
def t111892 : CertTree := (.conflictDup 4 6 8 10)
theorem t111892_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,8,0,6,10,2] [] [] t111892 = true := by
  decide +kernel
def t111891 : CertTree := (.conflictDup 4 6 7 9)
theorem t111891_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,8,10,6,0,2] [] [] t111891 = true := by
  decide +kernel
def t111890 : CertTree := (.conflictDup 2 4 5 7)
theorem t111890_ok : checkTreeNode 12 85 11 [3,1,10,5,9,7,8,0,6,0,2] [] [] t111890 = true := by
  decide +kernel
def t111889 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111889_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,8,0,6,0,2] [10] [] t111889 = true := by
  decide +kernel
def t111888 : CertTree := (.conflictDup 5 7 8 10)
theorem t111888_ok : checkTreeNode 12 85 11 [3,1,0,5,8,7,9,0,6,10,2] [] [] t111888 = true := by
  decide +kernel
def t111887 : CertTree := (.conflictDup 5 7 7 9)
theorem t111887_ok : checkTreeNode 12 85 11 [3,1,0,5,8,7,9,10,6,0,2] [] [] t111887 = true := by
  decide +kernel
def t111886 : CertTree := (.conflictDup 1 4 5 7)
theorem t111886_ok : checkTreeNode 12 85 11 [3,1,10,5,8,7,9,0,6,0,2] [] [] t111886 = true := by
  decide +kernel
def t111885 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111885_ok : checkTreeNode 12 85 11 [3,1,0,5,8,7,9,0,6,0,2] [10] [] t111885 = true := by
  decide +kernel
def t111884 : CertTree := (.branch false t151574 [(2,t151575),(5,t151576),(6,t151577)])
theorem t111884_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,0,9,6,8,2] [] [] t111884 = true := by
  dsimp only [t111884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151574_ok,t151575_ok,t151576_ok,t151577_ok]
  decide +kernel
def t111883 : CertTree := (.branch false t151570 [(2,t151571),(5,t151572),(7,t151573)])
theorem t111883_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,9,0,6,8,2] [] [] t111883 = true := by
  dsimp only [t111883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151570_ok,t151571_ok,t151572_ok,t151573_ok]
  decide +kernel
def t111882 : CertTree := (.advance 9 11 t151569)
theorem t111882_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,10,8,6,9,2] [] [] t111882 = true := by
  dsimp only [t111882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151569_ok]
  decide +kernel
def t111881 : CertTree := (.conflictDup 4 6 8 11)
theorem t111881_ok : checkTreeNode 12 85 11 [3,1,0,5,7,10,0,8,6,9,2] [] [] t111881 = true := by
  decide +kernel
def t111880 : CertTree := (.conflictDup 1 3 9 11)
theorem t111880_ok : checkTreeNode 12 85 11 [3,1,10,5,7,0,0,8,6,9,2] [] [] t111880 = true := by
  decide +kernel
def t111879 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111879_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,0,8,6,9,2] [10] [] t111879 = true := by
  decide +kernel
def t111878 : CertTree := (.conflictDup 3 5 9 11)
theorem t111878_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,0,8,6,10,2] [] [] t111878 = true := by
  decide +kernel
def t111877 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t111877_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,10,8,6,0,2] [] [] t111877 = true := by
  decide +kernel
def t111876 : CertTree := (.conflictDup 0 3 7 9)
theorem t111876_ok : checkTreeNode 12 85 11 [3,1,10,5,7,9,0,8,6,0,2] [] [] t111876 = true := by
  decide +kernel
def t111875 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111875_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,0,8,6,0,2] [10] [] t111875 = true := by
  decide +kernel
def t111874 : CertTree := (.advance 9 11 t151568)
theorem t111874_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,8,10,6,9,2] [] [] t111874 = true := by
  dsimp only [t111874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151568_ok]
  decide +kernel
def t111873 : CertTree := (.conflictDup 4 6 8 11)
theorem t111873_ok : checkTreeNode 12 85 11 [3,1,0,5,7,10,8,0,6,9,2] [] [] t111873 = true := by
  decide +kernel
def t111872 : CertTree := (.conflictDup 1 3 9 11)
theorem t111872_ok : checkTreeNode 12 85 11 [3,1,10,5,7,0,8,0,6,9,2] [] [] t111872 = true := by
  decide +kernel
def t111871 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111871_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,8,0,6,9,2] [10] [] t111871 = true := by
  decide +kernel
def t111870 : CertTree := (.conflictDup 3 5 9 11)
theorem t111870_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,8,0,6,10,2] [] [] t111870 = true := by
  decide +kernel
def t111869 : CertTree := (.conflictDup 4 6 7 9)
theorem t111869_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,8,10,6,0,2] [] [] t111869 = true := by
  decide +kernel
def t111868 : CertTree := (.conflictDup 1 4 4 6)
theorem t111868_ok : checkTreeNode 12 85 11 [3,1,10,5,7,9,8,0,6,0,2] [] [] t111868 = true := by
  decide +kernel
def t111867 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111867_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,8,0,6,0,2] [10] [] t111867 = true := by
  decide +kernel
def t111866 : CertTree := (.conflictDup 3 5 9 11)
theorem t111866_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,9,0,6,10,2] [] [] t111866 = true := by
  decide +kernel
def t111865 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t111865_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,9,10,6,0,2] [] [] t111865 = true := by
  decide +kernel
def t111864 : CertTree := (.conflictDup 2 4 4 6)
theorem t111864_ok : checkTreeNode 12 85 11 [3,1,10,5,7,8,9,0,6,0,2] [] [] t111864 = true := by
  decide +kernel
def t111863 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111863_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,9,0,6,0,2] [10] [] t111863 = true := by
  decide +kernel
def t73483 : CertTree := (.branch false t111923 [(2,t111924),(4,t111925),(5,t111926),(7,t111927)])
theorem t73483_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,8,0,6,7,2] [] [] t73483 = true := by
  dsimp only [t73483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111923_ok,t111924_ok,t111925_ok,t111926_ok,t111927_ok]
  decide +kernel
def t73482 : CertTree := (.branch false t111918 [(2,t111919),(4,t111920),(6,t111921),(7,t111922)])
theorem t73482_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,0,0,6,7,2] [] [] t73482 = true := by
  dsimp only [t73482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111918_ok,t111919_ok,t111920_ok,t111921_ok,t111922_ok]
  decide +kernel
def t73481 : CertTree := (.conflictDup 6 8 8 11)
theorem t73481_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,9,7,6,8,2] [] [] t73481 = true := by
  decide +kernel
def t73480 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t73480_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,0,7,6,8,2] [] [] t73480 = true := by
  decide +kernel
def t73479 : CertTree := (.conflictDup 3 5 8 10)
theorem t73479_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,0,7,6,8,2] [] [] t73479 = true := by
  decide +kernel
def t73478 : CertTree := (.conflictDup 1 3 9 11)
theorem t73478_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,0,7,6,8,2] [] [] t73478 = true := by
  decide +kernel
def t73477 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t73477_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,0,7,6,8,2] [9] [] t73477 = true := by
  decide +kernel
def t73476 : CertTree := (.branch false t111914 [(2,t111915),(4,t111916),(6,t111917)])
theorem t73476_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,0,7,6,9,2] [] [] t73476 = true := by
  dsimp only [t73476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111914_ok,t111915_ok,t111916_ok,t111917_ok]
  decide +kernel
def t73475 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73475_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,9,7,6,0,2] [] [] t73475 = true := by
  decide +kernel
def t73474 : CertTree := (.branch false t111910 [(2,t111911),(6,t111912),(9,t111913)])
theorem t73474_ok : checkTreeNode 12 85 10 [3,1,0,5,9,8,0,7,6,0,2] [] [] t73474 = true := by
  dsimp only [t73474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111910_ok,t111911_ok,t111912_ok,t111913_ok]
  decide +kernel
def t73473 : CertTree := (.conflictDup 0 3 7 9)
theorem t73473_ok : checkTreeNode 12 85 10 [3,1,9,5,0,8,0,7,6,0,2] [] [] t73473 = true := by
  decide +kernel
def t73472 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t73472_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,0,7,6,0,2] [9] [] t73472 = true := by
  decide +kernel
def t73471 : CertTree := (.conflictDup 6 8 8 11)
theorem t73471_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,7,9,6,8,2] [] [] t73471 = true := by
  decide +kernel
def t73470 : CertTree := (.conflictDup 5 7 8 11)
theorem t73470_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,7,0,6,8,2] [] [] t73470 = true := by
  decide +kernel
def t73469 : CertTree := (.conflictDup 3 5 8 10)
theorem t73469_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,7,0,6,8,2] [] [] t73469 = true := by
  decide +kernel
def t73468 : CertTree := (.conflictDup 1 3 9 11)
theorem t73468_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,7,0,6,8,2] [] [] t73468 = true := by
  decide +kernel
def t73467 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t73467_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,7,0,6,8,2] [9] [] t73467 = true := by
  decide +kernel
def t73466 : CertTree := (.conflictDup 5 7 8 10)
theorem t73466_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,7,0,6,9,2] [] [] t73466 = true := by
  decide +kernel
def t73465 : CertTree := (.conflictDup 5 7 7 9)
theorem t73465_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,7,9,6,0,2] [] [] t73465 = true := by
  decide +kernel
def t73464 : CertTree := (.branch false t111906 [(2,t111907),(7,t111908),(9,t111909)])
theorem t73464_ok : checkTreeNode 12 85 10 [3,1,0,5,9,8,7,0,6,0,2] [] [] t73464 = true := by
  dsimp only [t73464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111906_ok,t111907_ok,t111908_ok,t111909_ok]
  decide +kernel
def t73463 : CertTree := (.conflictDup 1 4 5 7)
theorem t73463_ok : checkTreeNode 12 85 10 [3,1,9,5,0,8,7,0,6,0,2] [] [] t73463 = true := by
  decide +kernel
def t73462 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t73462_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,7,0,6,0,2] [9] [] t73462 = true := by
  decide +kernel
def t73461 : CertTree := (.branch false t111902 [(2,t111903),(5,t111904),(7,t111905)])
theorem t73461_ok : checkTreeNode 12 85 10 [3,1,0,5,8,0,7,0,6,9,2] [] [] t73461 = true := by
  dsimp only [t73461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111902_ok,t111903_ok,t111904_ok,t111905_ok]
  decide +kernel
def t73460 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73460_ok : checkTreeNode 12 85 10 [3,1,0,5,8,0,7,9,6,0,2] [] [] t73460 = true := by
  decide +kernel
def t73459 : CertTree := (.branch false t111898 [(2,t111899),(7,t111900),(9,t111901)])
theorem t73459_ok : checkTreeNode 12 85 10 [3,1,0,5,8,9,7,0,6,0,2] [] [] t73459 = true := by
  dsimp only [t73459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111898_ok,t111899_ok,t111900_ok,t111901_ok]
  decide +kernel
def t73458 : CertTree := (.conflictDup 0 3 3 5)
theorem t73458_ok : checkTreeNode 12 85 10 [3,1,9,5,8,0,7,0,6,0,2] [] [] t73458 = true := by
  decide +kernel
def t73457 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73457_ok : checkTreeNode 12 85 10 [3,1,0,5,8,0,7,0,6,0,2] [9] [] t73457 = true := by
  decide +kernel
def t73456 : CertTree := (.advance 9 11 t111897)
theorem t73456_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,9,6,8,2] [] [] t73456 = true := by
  dsimp only [t73456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111897_ok]
  decide +kernel
def t73455 : CertTree := (.conflictDup 5 7 8 11)
theorem t73455_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,9,0,6,8,2] [] [] t73455 = true := by
  decide +kernel
def t73454 : CertTree := (.conflictDup 4 6 8 11)
theorem t73454_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,0,0,6,8,2] [] [] t73454 = true := by
  decide +kernel
def t73453 : CertTree := (.conflictDup 1 3 9 11)
theorem t73453_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,0,0,6,8,2] [] [] t73453 = true := by
  decide +kernel
def t73452 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t73452_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,0,6,8,2] [9] [] t73452 = true := by
  decide +kernel
def t73451 : CertTree := (.branch false t111893 [(2,t111894),(4,t111895),(6,t111896)])
theorem t73451_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,8,6,9,2] [] [] t73451 = true := by
  dsimp only [t73451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111893_ok,t111894_ok,t111895_ok,t111896_ok]
  decide +kernel
def t73450 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73450_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,9,8,6,0,2] [] [] t73450 = true := by
  decide +kernel
def t73449 : CertTree := (.conflictDup 3 5 7 9)
theorem t73449_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,0,8,6,0,2] [] [] t73449 = true := by
  decide +kernel
def t73448 : CertTree := (.conflictDup 2 4 7 9)
theorem t73448_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,0,8,6,0,2] [] [] t73448 = true := by
  decide +kernel
def t73447 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t73447_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,8,6,0,2] [9] [] t73447 = true := by
  decide +kernel
def t73446 : CertTree := (.conflictDup 5 7 8 10)
theorem t73446_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,8,0,6,9,2] [] [] t73446 = true := by
  decide +kernel
def t73445 : CertTree := (.conflictDup 5 7 7 9)
theorem t73445_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,8,9,6,0,2] [] [] t73445 = true := by
  decide +kernel
def t73444 : CertTree := (.branch false t111889 [(2,t111890),(7,t111891),(9,t111892)])
theorem t73444_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,8,0,6,0,2] [] [] t73444 = true := by
  dsimp only [t73444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111889_ok,t111890_ok,t111891_ok,t111892_ok]
  decide +kernel
def t73443 : CertTree := (.conflictDup 1 4 5 7)
theorem t73443_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,8,0,6,0,2] [] [] t73443 = true := by
  decide +kernel
def t73442 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t73442_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,8,0,6,0,2] [9] [] t73442 = true := by
  decide +kernel
def t73441 : CertTree := (.conflictDup 4 6 8 10)
theorem t73441_ok : checkTreeNode 12 85 10 [3,1,0,5,8,7,0,0,6,9,2] [] [] t73441 = true := by
  decide +kernel
def t73440 : CertTree := (.conflictDup 4 6 7 9)
theorem t73440_ok : checkTreeNode 12 85 10 [3,1,0,5,8,7,0,9,6,0,2] [] [] t73440 = true := by
  decide +kernel
def t73439 : CertTree := (.branch false t111885 [(2,t111886),(7,t111887),(9,t111888)])
theorem t73439_ok : checkTreeNode 12 85 10 [3,1,0,5,8,7,9,0,6,0,2] [] [] t73439 = true := by
  dsimp only [t73439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111885_ok,t111886_ok,t111887_ok,t111888_ok]
  decide +kernel
def t73438 : CertTree := (.conflictDup 1 4 4 6)
theorem t73438_ok : checkTreeNode 12 85 10 [3,1,9,5,8,7,0,0,6,0,2] [] [] t73438 = true := by
  decide +kernel
def t73437 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73437_ok : checkTreeNode 12 85 10 [3,1,0,5,8,7,0,0,6,0,2] [9] [] t73437 = true := by
  decide +kernel
def t73436 : CertTree := (.advance 9 11 t111884)
theorem t73436_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,9,6,8,2] [] [] t73436 = true := by
  dsimp only [t73436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111884_ok]
  decide +kernel
def t73435 : CertTree := (.advance 9 11 t111883)
theorem t73435_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,9,0,6,8,2] [] [] t73435 = true := by
  dsimp only [t73435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111883_ok]
  decide +kernel
def t73434 : CertTree := (.conflictDup 4 6 8 11)
theorem t73434_ok : checkTreeNode 12 85 10 [3,1,0,5,7,9,0,0,6,8,2] [] [] t73434 = true := by
  decide +kernel
def t73433 : CertTree := (.conflictDup 1 3 9 11)
theorem t73433_ok : checkTreeNode 12 85 10 [3,1,9,5,7,0,0,0,6,8,2] [] [] t73433 = true := by
  decide +kernel
def t73432 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t73432_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,0,6,8,2] [9] [] t73432 = true := by
  decide +kernel
def t73431 : CertTree := (.branch false t111879 [(2,t111880),(5,t111881),(6,t111882)])
theorem t73431_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,8,6,9,2] [] [] t73431 = true := by
  dsimp only [t73431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111879_ok,t111880_ok,t111881_ok,t111882_ok]
  decide +kernel
def t73430 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73430_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,9,8,6,0,2] [] [] t73430 = true := by
  decide +kernel
def t73429 : CertTree := (.branch false t111875 [(2,t111876),(6,t111877),(9,t111878)])
theorem t73429_ok : checkTreeNode 12 85 10 [3,1,0,5,7,9,0,8,6,0,2] [] [] t73429 = true := by
  dsimp only [t73429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111875_ok,t111876_ok,t111877_ok,t111878_ok]
  decide +kernel
def t73428 : CertTree := (.conflictDup 2 4 7 9)
theorem t73428_ok : checkTreeNode 12 85 10 [3,1,9,5,7,0,0,8,6,0,2] [] [] t73428 = true := by
  decide +kernel
def t73427 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t73427_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,8,6,0,2] [9] [] t73427 = true := by
  decide +kernel
def t73426 : CertTree := (.branch false t111871 [(2,t111872),(5,t111873),(7,t111874)])
theorem t73426_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,8,0,6,9,2] [] [] t73426 = true := by
  dsimp only [t73426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111871_ok,t111872_ok,t111873_ok,t111874_ok]
  decide +kernel
def t73425 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73425_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,8,9,6,0,2] [] [] t73425 = true := by
  decide +kernel
def t73424 : CertTree := (.branch false t111867 [(2,t111868),(7,t111869),(9,t111870)])
theorem t73424_ok : checkTreeNode 12 85 10 [3,1,0,5,7,9,8,0,6,0,2] [] [] t73424 = true := by
  dsimp only [t73424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111867_ok,t111868_ok,t111869_ok,t111870_ok]
  decide +kernel
def t73423 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t73423_ok : checkTreeNode 12 85 10 [3,1,9,5,7,0,8,0,6,0,2] [] [] t73423 = true := by
  decide +kernel
def t73422 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73422_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,8,0,6,0,2] [9] [] t73422 = true := by
  decide +kernel
def t73421 : CertTree := (.conflictDup 4 6 8 10)
theorem t73421_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,0,0,6,9,2] [] [] t73421 = true := by
  decide +kernel
def t73420 : CertTree := (.conflictDup 4 6 7 9)
theorem t73420_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,0,9,6,0,2] [] [] t73420 = true := by
  decide +kernel
def t73419 : CertTree := (.branch false t111863 [(2,t111864),(7,t111865),(9,t111866)])
theorem t73419_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,9,0,6,0,2] [] [] t73419 = true := by
  dsimp only [t73419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111863_ok,t111864_ok,t111865_ok,t111866_ok]
  decide +kernel
def t73418 : CertTree := (.conflictDup 1 4 4 6)
theorem t73418_ok : checkTreeNode 12 85 10 [3,1,9,5,7,8,0,0,6,0,2] [] [] t73418 = true := by
  decide +kernel
def t73417 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73417_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,0,0,6,0,2] [9] [] t73417 = true := by
  decide +kernel
def t39644 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t39644_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,8,6,7,2] [] [] t39644 = true := by
  decide +kernel
def t39643 : CertTree := (.advance 9 11 t73483)
theorem t39643_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,8,0,6,7,2] [] [] t39643 = true := by
  dsimp only [t39643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73483_ok]
  decide +kernel
def t39642 : CertTree := (.advance 9 11 t73482)
theorem t39642_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,0,0,6,7,2] [] [] t39642 = true := by
  dsimp only [t39642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73482_ok]
  decide +kernel
def t39641 : CertTree := (.conflictDup 3 5 8 10)
theorem t39641_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,0,0,6,7,2] [] [] t39641 = true := by
  decide +kernel
def t39640 : CertTree := (.conflictDup 1 3 9 11)
theorem t39640_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,0,0,6,7,2] [] [] t39640 = true := by
  decide +kernel
def t39639 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t39639_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,0,6,7,2] [8] [] t39639 = true := by
  decide +kernel
def t39638 : CertTree := (.branch false t73477 [(2,t73478),(4,t73479),(5,t73480),(6,t73481)])
theorem t39638_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,7,6,8,2] [] [] t39638 = true := by
  dsimp only [t39638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73477_ok,t73478_ok,t73479_ok,t73480_ok,t73481_ok]
  decide +kernel
def t39637 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t39637_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,8,7,6,0,2] [] [] t39637 = true := by
  decide +kernel
def t39636 : CertTree := (.branch false t73472 [(2,t73473),(4,t73474),(6,t73475),(9,t73476)])
theorem t39636_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,0,7,6,0,2] [] [] t39636 = true := by
  dsimp only [t39636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73472_ok,t73473_ok,t73474_ok,t73475_ok,t73476_ok]
  decide +kernel
def t39635 : CertTree := (.conflictDup 3 5 7 9)
theorem t39635_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,0,7,6,0,2] [] [] t39635 = true := by
  decide +kernel
def t39634 : CertTree := (.conflictDup 2 4 7 9)
theorem t39634_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,0,7,6,0,2] [] [] t39634 = true := by
  decide +kernel
def t39633 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t39633_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,7,6,0,2] [8] [] t39633 = true := by
  decide +kernel
def t39632 : CertTree := (.branch false t73467 [(2,t73468),(4,t73469),(5,t73470),(7,t73471)])
theorem t39632_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,7,0,6,8,2] [] [] t39632 = true := by
  dsimp only [t39632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73467_ok,t73468_ok,t73469_ok,t73470_ok,t73471_ok]
  decide +kernel
def t39631 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t39631_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,7,8,6,0,2] [] [] t39631 = true := by
  decide +kernel
def t39630 : CertTree := (.branch false t73462 [(2,t73463),(4,t73464),(7,t73465),(9,t73466)])
theorem t39630_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,7,0,6,0,2] [] [] t39630 = true := by
  dsimp only [t39630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73462_ok,t73463_ok,t73464_ok,t73465_ok,t73466_ok]
  decide +kernel
def t39629 : CertTree := (.branch false t73457 [(2,t73458),(5,t73459),(7,t73460),(9,t73461)])
theorem t39629_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,7,0,6,0,2] [] [] t39629 = true := by
  dsimp only [t39629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73457_ok,t73458_ok,t73459_ok,t73460_ok,t73461_ok]
  decide +kernel
def t39628 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t39628_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,7,0,6,0,2] [] [] t39628 = true := by
  decide +kernel
def t39627 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t39627_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,7,0,6,0,2] [8] [] t39627 = true := by
  decide +kernel
def t39626 : CertTree := (.branch false t73452 [(2,t73453),(4,t73454),(6,t73455),(7,t73456)])
theorem t39626_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,0,0,6,8,2] [] [] t39626 = true := by
  dsimp only [t39626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73452_ok,t73453_ok,t73454_ok,t73455_ok,t73456_ok]
  decide +kernel
def t39625 : CertTree := (.branch false t73447 [(2,t73448),(4,t73449),(6,t73450),(9,t73451)])
theorem t39625_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,0,8,6,0,2] [] [] t39625 = true := by
  dsimp only [t39625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73447_ok,t73448_ok,t73449_ok,t73450_ok,t73451_ok]
  decide +kernel
def t39624 : CertTree := (.branch false t73442 [(2,t73443),(4,t73444),(7,t73445),(9,t73446)])
theorem t39624_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,8,0,6,0,2] [] [] t39624 = true := by
  dsimp only [t39624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73442_ok,t73443_ok,t73444_ok,t73445_ok,t73446_ok]
  decide +kernel
def t39623 : CertTree := (.branch false t73437 [(2,t73438),(6,t73439),(7,t73440),(9,t73441)])
theorem t39623_ok : checkTreeNode 12 85 9 [3,1,0,5,8,7,0,0,6,0,2] [] [] t39623 = true := by
  dsimp only [t39623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73437_ok,t73438_ok,t73439_ok,t73440_ok,t73441_ok]
  decide +kernel
def t39622 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t39622_ok : checkTreeNode 12 85 9 [3,1,8,5,0,7,0,0,6,0,2] [] [] t39622 = true := by
  decide +kernel
def t39621 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t39621_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,0,0,6,0,2] [8] [] t39621 = true := by
  decide +kernel
def t39620 : CertTree := (.branch false t73432 [(2,t73433),(5,t73434),(6,t73435),(7,t73436)])
theorem t39620_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,0,0,6,8,2] [] [] t39620 = true := by
  dsimp only [t39620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73432_ok,t73433_ok,t73434_ok,t73435_ok,t73436_ok]
  decide +kernel
def t39619 : CertTree := (.branch false t73427 [(2,t73428),(5,t73429),(6,t73430),(9,t73431)])
theorem t39619_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,0,8,6,0,2] [] [] t39619 = true := by
  dsimp only [t39619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73427_ok,t73428_ok,t73429_ok,t73430_ok,t73431_ok]
  decide +kernel
def t39618 : CertTree := (.branch false t73422 [(2,t73423),(5,t73424),(7,t73425),(9,t73426)])
theorem t39618_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,8,0,6,0,2] [] [] t39618 = true := by
  dsimp only [t39618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73422_ok,t73423_ok,t73424_ok,t73425_ok,t73426_ok]
  decide +kernel
def t39617 : CertTree := (.branch false t73417 [(2,t73418),(6,t73419),(7,t73420),(9,t73421)])
theorem t39617_ok : checkTreeNode 12 85 9 [3,1,0,5,7,8,0,0,6,0,2] [] [] t39617 = true := by
  dsimp only [t39617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73417_ok,t73418_ok,t73419_ok,t73420_ok,t73421_ok]
  decide +kernel
def t39616 : CertTree := (.conflictDup 0 3 3 5)
theorem t39616_ok : checkTreeNode 12 85 9 [3,1,8,5,7,0,0,0,6,0,2] [] [] t39616 = true := by
  decide +kernel
def t39615 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t39615_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,0,0,6,0,2] [8] [] t39615 = true := by
  decide +kernel
def t19643 : CertTree := (.branch false t39639 [(2,t39640),(4,t39641),(5,t39642),(6,t39643),(7,t39644)])
theorem t19643_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,0,6,7,2] [] [] t19643 = true := by
  dsimp only [t19643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39639_ok,t39640_ok,t39641_ok,t39642_ok,t39643_ok,t39644_ok]
  decide +kernel
def t19642 : CertTree := (.branch false t39633 [(2,t39634),(4,t39635),(5,t39636),(6,t39637),(9,t39638)])
theorem t19642_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,7,6,0,2] [] [] t19642 = true := by
  dsimp only [t19642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39633_ok,t39634_ok,t39635_ok,t39636_ok,t39637_ok,t39638_ok]
  decide +kernel
def t19641 : CertTree := (.branch false t39627 [(2,t39628),(4,t39629),(5,t39630),(7,t39631),(9,t39632)])
theorem t19641_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,7,0,6,0,2] [] [] t19641 = true := by
  dsimp only [t19641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39627_ok,t39628_ok,t39629_ok,t39630_ok,t39631_ok,t39632_ok]
  decide +kernel
def t19640 : CertTree := (.branch false t39621 [(2,t39622),(4,t39623),(6,t39624),(7,t39625),(9,t39626)])
theorem t19640_ok : checkTreeNode 12 85 8 [3,1,0,5,0,7,0,0,6,0,2] [] [] t19640 = true := by
  dsimp only [t19640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39621_ok,t39622_ok,t39623_ok,t39624_ok,t39625_ok,t39626_ok]
  decide +kernel
def t19639 : CertTree := (.branch false t39615 [(2,t39616),(5,t39617),(6,t39618),(7,t39619),(9,t39620)])
theorem t19639_ok : checkTreeNode 12 85 8 [3,1,0,5,7,0,0,0,6,0,2] [] [] t19639 = true := by
  dsimp only [t19639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39615_ok,t39616_ok,t39617_ok,t39618_ok,t39619_ok,t39620_ok]
  decide +kernel
def t19638 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t19638_ok : checkTreeNode 12 85 8 [3,1,7,5,0,0,0,0,6,0,2] [] [] t19638 = true := by
  decide +kernel
def t19637 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t19637_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,0,6,0,2] [7] [] t19637 = true := by
  decide +kernel
def t9058 : CertTree := (.dual 10000 [(385,p 0x5d75d344731468a41852082902),(384,p 0x5d74d344731468a41852082902),(3077,p 0x174d13c63182108),(2308,p 0x2689e318c)] [])
theorem t9058_ok : checkTreeNode 12 85 7 [3,1,6,0,5,0,0,0,0,0,2] [] [] t9058 = true := by
  decide +kernel
def t9057 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t9057_ok : checkTreeNode 12 85 7 [3,1,0,0,5,0,0,0,0,0,2] [6] [] t9057 = true := by
  decide +kernel
def t9055 : CertTree := (.branch false t19637 [(2,t19638),(4,t19639),(5,t19640),(6,t19641),(7,t19642),(9,t19643)])
theorem t9055_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,0,0,6,0,2] [] [] t9055 = true := by
  dsimp only [t9055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19637_ok,t19638_ok,t19639_ok,t19640_ok,t19641_ok,t19642_ok,t19643_ok]
  decide +kernel
end Pure12L85
