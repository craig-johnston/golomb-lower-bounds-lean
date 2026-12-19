import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201993 : CertTree := (.conflictDup 4 7 7 9)
theorem t201993_ok : checkTreeNode 12 85 15 [1,4,0,2,10,6,7,14,9,8,3] [] [] t201993 = true := by
  decide +kernel
def t201992 : CertTree := (.conflictDup 1 4 8 11)
theorem t201992_ok : checkTreeNode 12 85 15 [1,4,14,2,10,6,7,0,9,8,3] [] [] t201992 = true := by
  decide +kernel
def t201991 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201991_ok : checkTreeNode 12 85 15 [1,4,0,2,10,6,7,0,9,8,3] [14] [] t201991 = true := by
  decide +kernel
def t187607 : CertTree := (.conflictDup 5 7 8 10)
theorem t187607_ok : checkTreeNode 12 85 14 [1,4,0,2,9,6,13,8,12,7,3] [] [] t187607 = true := by
  decide +kernel
def t187606 : CertTree := (.conflictDup 1 4 8 10)
theorem t187606_ok : checkTreeNode 12 85 14 [1,4,13,2,9,6,0,8,12,7,3] [] [] t187606 = true := by
  decide +kernel
def t187605 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187605_ok : checkTreeNode 12 85 14 [1,4,0,2,9,6,0,8,12,7,3] [13] [] t187605 = true := by
  decide +kernel
def t187604 : CertTree := (.conflictDup 6 8 8 10)
theorem t187604_ok : checkTreeNode 12 85 14 [1,4,0,2,9,6,12,8,13,7,3] [] [] t187604 = true := by
  decide +kernel
def t187603 : CertTree := (.conflictDup 0 4 6 8)
theorem t187603_ok : checkTreeNode 12 85 14 [1,4,13,2,9,6,12,8,0,7,3] [] [] t187603 = true := by
  decide +kernel
def t187602 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187602_ok : checkTreeNode 12 85 14 [1,4,0,2,9,6,12,8,0,7,3] [13] [] t187602 = true := by
  decide +kernel
def t187601 : CertTree := (.conflictDup 3 7 7 9)
theorem t187601_ok : checkTreeNode 12 85 14 [1,4,0,2,9,6,8,13,12,7,3] [] [] t187601 = true := by
  decide +kernel
def t187600 : CertTree := (.conflictDup 1 4 8 10)
theorem t187600_ok : checkTreeNode 12 85 14 [1,4,13,2,9,6,8,0,12,7,3] [] [] t187600 = true := by
  decide +kernel
def t187599 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187599_ok : checkTreeNode 12 85 14 [1,4,0,2,9,6,8,0,12,7,3] [13] [] t187599 = true := by
  decide +kernel
def t187598 : CertTree := (.conflictDup 4 7 8 11)
theorem t187598_ok : checkTreeNode 12 85 14 [1,4,0,2,9,6,8,12,13,7,3] [] [] t187598 = true := by
  decide +kernel
def t187597 : CertTree := (.conflictDup 0 4 6 8)
theorem t187597_ok : checkTreeNode 12 85 14 [1,4,13,2,9,6,8,12,0,7,3] [] [] t187597 = true := by
  decide +kernel
def t187596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187596_ok : checkTreeNode 12 85 14 [1,4,0,2,9,6,8,12,0,7,3] [13] [] t187596 = true := by
  decide +kernel
def t187595 : CertTree := (.branch false t201991 [(2,t201992),(7,t201993)])
theorem t187595_ok : checkTreeNode 12 85 14 [1,4,0,2,10,6,7,0,9,8,3] [] [] t187595 = true := by
  dsimp only [t187595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201991_ok,t201992_ok,t201993_ok]
  decide +kernel
def t160083 : CertTree := (.conflictDup 4 6 8 10)
theorem t160083_ok : checkTreeNode 12 85 13 [1,4,0,2,12,6,9,8,11,7,3] [] [] t160083 = true := by
  decide +kernel
def t160082 : CertTree := (.conflictDup 1 4 8 10)
theorem t160082_ok : checkTreeNode 12 85 13 [1,4,12,2,0,6,9,8,11,7,3] [] [] t160082 = true := by
  decide +kernel
def t160081 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160081_ok : checkTreeNode 12 85 13 [1,4,0,2,0,6,9,8,11,7,3] [12] [] t160081 = true := by
  decide +kernel
def t160080 : CertTree := (.branch false t187605 [(2,t187606),(6,t187607)])
theorem t160080_ok : checkTreeNode 12 85 13 [1,4,0,2,9,6,0,8,12,7,3] [] [] t160080 = true := by
  dsimp only [t160080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187605_ok,t187606_ok,t187607_ok]
  decide +kernel
def t160079 : CertTree := (.branch false t187602 [(2,t187603),(8,t187604)])
theorem t160079_ok : checkTreeNode 12 85 13 [1,4,0,2,9,6,12,8,0,7,3] [] [] t160079 = true := by
  dsimp only [t160079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187602_ok,t187603_ok,t187604_ok]
  decide +kernel
def t160078 : CertTree := (.conflictDup 0 3 3 6)
theorem t160078_ok : checkTreeNode 12 85 13 [1,4,12,2,9,6,0,8,0,7,3] [] [] t160078 = true := by
  decide +kernel
def t160077 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160077_ok : checkTreeNode 12 85 13 [1,4,0,2,9,6,0,8,0,7,3] [12] [] t160077 = true := by
  decide +kernel
def t160076 : CertTree := (.conflictDup 4 6 8 10)
theorem t160076_ok : checkTreeNode 12 85 13 [1,4,0,2,12,6,8,9,11,7,3] [] [] t160076 = true := by
  decide +kernel
def t160075 : CertTree := (.conflictDup 1 4 8 10)
theorem t160075_ok : checkTreeNode 12 85 13 [1,4,12,2,0,6,8,9,11,7,3] [] [] t160075 = true := by
  decide +kernel
def t160074 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160074_ok : checkTreeNode 12 85 13 [1,4,0,2,0,6,8,9,11,7,3] [12] [] t160074 = true := by
  decide +kernel
def t160073 : CertTree := (.branch false t187599 [(2,t187600),(7,t187601)])
theorem t160073_ok : checkTreeNode 12 85 13 [1,4,0,2,9,6,8,0,12,7,3] [] [] t160073 = true := by
  dsimp only [t160073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187599_ok,t187600_ok,t187601_ok]
  decide +kernel
def t160072 : CertTree := (.branch false t187596 [(2,t187597),(8,t187598)])
theorem t160072_ok : checkTreeNode 12 85 13 [1,4,0,2,9,6,8,12,0,7,3] [] [] t160072 = true := by
  dsimp only [t160072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187596_ok,t187597_ok,t187598_ok]
  decide +kernel
def t160071 : CertTree := (.conflictDup 2 4 5 7)
theorem t160071_ok : checkTreeNode 12 85 13 [1,4,12,2,9,6,8,0,0,7,3] [] [] t160071 = true := by
  decide +kernel
def t160070 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160070_ok : checkTreeNode 12 85 13 [1,4,0,2,9,6,8,0,0,7,3] [12] [] t160070 = true := by
  decide +kernel
def t160069 : CertTree := (.conflictDup 4 6 8 10)
theorem t160069_ok : checkTreeNode 12 85 13 [1,4,0,2,12,6,9,7,10,8,3] [] [] t160069 = true := by
  decide +kernel
def t160068 : CertTree := (.conflictDup 1 4 8 10)
theorem t160068_ok : checkTreeNode 12 85 13 [1,4,12,2,0,6,9,7,10,8,3] [] [] t160068 = true := by
  decide +kernel
def t160067 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160067_ok : checkTreeNode 12 85 13 [1,4,0,2,0,6,9,7,10,8,3] [12] [] t160067 = true := by
  decide +kernel
def t160066 : CertTree := (.advance 5 7 t187595)
theorem t160066_ok : checkTreeNode 12 85 13 [1,4,0,2,10,6,7,0,9,8,3] [] [] t160066 = true := by
  dsimp only [t160066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187595_ok]
  decide +kernel
def t160065 : CertTree := (.conflictDup 4 6 8 10)
theorem t160065_ok : checkTreeNode 12 85 13 [1,4,0,2,12,6,7,9,10,8,3] [] [] t160065 = true := by
  decide +kernel
def t160064 : CertTree := (.conflictDup 1 4 8 10)
theorem t160064_ok : checkTreeNode 12 85 13 [1,4,12,2,0,6,7,9,10,8,3] [] [] t160064 = true := by
  decide +kernel
def t160063 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160063_ok : checkTreeNode 12 85 13 [1,4,0,2,0,6,7,9,10,8,3] [12] [] t160063 = true := by
  decide +kernel
def t121524 : CertTree := (.conflictDup 5 7 7 9)
theorem t121524_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,11,9,8,7,3] [] [] t121524 = true := by
  decide +kernel
def t121523 : CertTree := (.conflictDup 4 6 7 9)
theorem t121523_ok : checkTreeNode 12 85 12 [1,4,0,2,11,6,0,9,8,7,3] [] [] t121523 = true := by
  decide +kernel
def t121522 : CertTree := (.conflictDup 0 4 8 11)
theorem t121522_ok : checkTreeNode 12 85 12 [1,4,11,2,0,6,0,9,8,7,3] [] [] t121522 = true := by
  decide +kernel
def t121521 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121521_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,0,9,8,7,3] [11] [] t121521 = true := by
  decide +kernel
def t121520 : CertTree := (.conflictDup 6 8 8 11)
theorem t121520_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,11,8,9,7,3] [] [] t121520 = true := by
  decide +kernel
def t121519 : CertTree := (.conflictDup 3 6 8 11)
theorem t121519_ok : checkTreeNode 12 85 12 [1,4,0,2,11,6,0,8,9,7,3] [] [] t121519 = true := by
  decide +kernel
def t121518 : CertTree := (.conflictDup 0 3 8 10)
theorem t121518_ok : checkTreeNode 12 85 12 [1,4,11,2,0,6,0,8,9,7,3] [] [] t121518 = true := by
  decide +kernel
def t121517 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121517_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,0,8,9,7,3] [11] [] t121517 = true := by
  decide +kernel
def t121516 : CertTree := (.branch false t160081 [(2,t160082),(4,t160083)])
theorem t121516_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,9,8,11,7,3] [] [] t121516 = true := by
  dsimp only [t121516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160081_ok,t160082_ok,t160083_ok]
  decide +kernel
def t121515 : CertTree := (.conflictDup 4 6 6 8)
theorem t121515_ok : checkTreeNode 12 85 12 [1,4,0,2,11,6,9,8,0,7,3] [] [] t121515 = true := by
  decide +kernel
def t121514 : CertTree := (.conflictDup 1 4 6 8)
theorem t121514_ok : checkTreeNode 12 85 12 [1,4,11,2,0,6,9,8,0,7,3] [] [] t121514 = true := by
  decide +kernel
def t121513 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121513_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,9,8,0,7,3] [11] [] t121513 = true := by
  decide +kernel
def t121512 : CertTree := (.branch false t160077 [(2,t160078),(6,t160079),(8,t160080)])
theorem t121512_ok : checkTreeNode 12 85 12 [1,4,0,2,9,6,0,8,0,7,3] [] [] t121512 = true := by
  dsimp only [t121512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160077_ok,t160078_ok,t160079_ok,t160080_ok]
  decide +kernel
def t121511 : CertTree := (.conflictDup 6 8 8 11)
theorem t121511_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,8,11,9,7,3] [] [] t121511 = true := by
  decide +kernel
def t121510 : CertTree := (.conflictDup 3 6 8 11)
theorem t121510_ok : checkTreeNode 12 85 12 [1,4,0,2,11,6,8,0,9,7,3] [] [] t121510 = true := by
  decide +kernel
def t121509 : CertTree := (.conflictDup 0 3 8 10)
theorem t121509_ok : checkTreeNode 12 85 12 [1,4,11,2,0,6,8,0,9,7,3] [] [] t121509 = true := by
  decide +kernel
def t121508 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121508_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,8,0,9,7,3] [11] [] t121508 = true := by
  decide +kernel
def t121507 : CertTree := (.branch false t160074 [(2,t160075),(4,t160076)])
theorem t121507_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,8,9,11,7,3] [] [] t121507 = true := by
  dsimp only [t121507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160074_ok,t160075_ok,t160076_ok]
  decide +kernel
def t121506 : CertTree := (.conflictDup 4 6 6 8)
theorem t121506_ok : checkTreeNode 12 85 12 [1,4,0,2,11,6,8,9,0,7,3] [] [] t121506 = true := by
  decide +kernel
def t121505 : CertTree := (.conflictDup 1 4 6 8)
theorem t121505_ok : checkTreeNode 12 85 12 [1,4,11,2,0,6,8,9,0,7,3] [] [] t121505 = true := by
  decide +kernel
def t121504 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121504_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,8,9,0,7,3] [11] [] t121504 = true := by
  decide +kernel
def t121503 : CertTree := (.branch false t160070 [(2,t160071),(7,t160072),(8,t160073)])
theorem t121503_ok : checkTreeNode 12 85 12 [1,4,0,2,9,6,8,0,0,7,3] [] [] t121503 = true := by
  dsimp only [t121503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160070_ok,t160071_ok,t160072_ok,t160073_ok]
  decide +kernel
def t121502 : CertTree := (.branch false t160067 [(2,t160068),(4,t160069)])
theorem t121502_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,9,7,10,8,3] [] [] t121502 = true := by
  dsimp only [t121502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160067_ok,t160068_ok,t160069_ok]
  decide +kernel
def t121501 : CertTree := (.advance 3 5 t160066)
theorem t121501_ok : checkTreeNode 12 85 12 [1,4,0,2,10,6,7,0,9,8,3] [] [] t121501 = true := by
  dsimp only [t121501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160066_ok]
  decide +kernel
def t121500 : CertTree := (.branch false t160063 [(2,t160064),(4,t160065)])
theorem t121500_ok : checkTreeNode 12 85 12 [1,4,0,2,0,6,7,9,10,8,3] [] [] t121500 = true := by
  dsimp only [t121500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160063_ok,t160064_ok,t160065_ok]
  decide +kernel
def t84540 : CertTree := (.branch false t121521 [(2,t121522),(4,t121523),(6,t121524)])
theorem t84540_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,0,9,8,7,3] [] [] t84540 = true := by
  dsimp only [t84540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121521_ok,t121522_ok,t121523_ok,t121524_ok]
  decide +kernel
def t84539 : CertTree := (.branch false t121517 [(2,t121518),(4,t121519),(6,t121520)])
theorem t84539_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,0,8,9,7,3] [] [] t84539 = true := by
  dsimp only [t84539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121517_ok,t121518_ok,t121519_ok,t121520_ok]
  decide +kernel
def t84538 : CertTree := (.branch false t121513 [(2,t121514),(4,t121515),(8,t121516)])
theorem t84538_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,9,8,0,7,3] [] [] t84538 = true := by
  dsimp only [t84538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121513_ok,t121514_ok,t121515_ok,t121516_ok]
  decide +kernel
def t84537 : CertTree := (.advance 3 5 t121512)
theorem t84537_ok : checkTreeNode 12 85 11 [1,4,0,2,9,6,0,8,0,7,3] [] [] t84537 = true := by
  dsimp only [t84537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121512_ok]
  decide +kernel
def t84536 : CertTree := (.branch false t121508 [(2,t121509),(4,t121510),(7,t121511)])
theorem t84536_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,8,0,9,7,3] [] [] t84536 = true := by
  dsimp only [t84536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121508_ok,t121509_ok,t121510_ok,t121511_ok]
  decide +kernel
def t84535 : CertTree := (.branch false t121504 [(2,t121505),(4,t121506),(8,t121507)])
theorem t84535_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,8,9,0,7,3] [] [] t84535 = true := by
  dsimp only [t84535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121504_ok,t121505_ok,t121506_ok,t121507_ok]
  decide +kernel
def t84534 : CertTree := (.advance 3 5 t121503)
theorem t84534_ok : checkTreeNode 12 85 11 [1,4,0,2,9,6,8,0,0,7,3] [] [] t84534 = true := by
  dsimp only [t84534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121503_ok]
  decide +kernel
def t84533 : CertTree := (.conflictDup 5 7 7 9)
theorem t84533_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,10,9,7,8,3] [] [] t84533 = true := by
  decide +kernel
def t84532 : CertTree := (.conflictDup 3 6 8 11)
theorem t84532_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,0,9,7,8,3] [] [] t84532 = true := by
  decide +kernel
def t84531 : CertTree := (.conflictDup 0 3 8 10)
theorem t84531_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,0,9,7,8,3] [] [] t84531 = true := by
  decide +kernel
def t84530 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84530_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,0,9,7,8,3] [10] [] t84530 = true := by
  decide +kernel
def t84529 : CertTree := (.conflictDup 5 7 8 10)
theorem t84529_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,10,8,7,9,3] [] [] t84529 = true := by
  decide +kernel
def t84528 : CertTree := (.conflictDup 3 5 9 11)
theorem t84528_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,0,8,7,9,3] [] [] t84528 = true := by
  decide +kernel
def t84527 : CertTree := (.conflictDup 2 4 9 11)
theorem t84527_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,0,8,7,9,3] [] [] t84527 = true := by
  decide +kernel
def t84526 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84526_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,0,8,7,9,3] [10] [] t84526 = true := by
  decide +kernel
def t84525 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84525_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,8,10,7,9,3] [] [] t84525 = true := by
  decide +kernel
def t84524 : CertTree := (.conflictDup 3 5 9 11)
theorem t84524_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,8,0,7,9,3] [] [] t84524 = true := by
  decide +kernel
def t84523 : CertTree := (.conflictDup 2 4 9 11)
theorem t84523_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,8,0,7,9,3] [] [] t84523 = true := by
  decide +kernel
def t84522 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84522_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,8,0,7,9,3] [10] [] t84522 = true := by
  decide +kernel
def t84521 : CertTree := (.conflictDup 3 6 8 10)
theorem t84521_ok : checkTreeNode 12 85 11 [1,4,0,2,9,6,8,0,7,10,3] [] [] t84521 = true := by
  decide +kernel
def t84520 : CertTree := (.conflictDup 3 6 7 9)
theorem t84520_ok : checkTreeNode 12 85 11 [1,4,0,2,9,6,8,10,7,0,3] [] [] t84520 = true := by
  decide +kernel
def t84519 : CertTree := (.conflictDup 1 3 5 7)
theorem t84519_ok : checkTreeNode 12 85 11 [1,4,10,2,9,6,8,0,7,0,3] [] [] t84519 = true := by
  decide +kernel
def t84518 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t84518_ok : checkTreeNode 12 85 11 [1,4,0,2,9,6,8,0,7,0,3] [10] [] t84518 = true := by
  decide +kernel
def t84517 : CertTree := (.conflictDup 6 8 8 10)
theorem t84517_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,10,7,9,8,3] [] [] t84517 = true := by
  decide +kernel
def t84516 : CertTree := (.conflictDup 4 6 7 9)
theorem t84516_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,0,7,9,8,3] [] [] t84516 = true := by
  decide +kernel
def t84515 : CertTree := (.conflictDup 0 4 8 10)
theorem t84515_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,0,7,9,8,3] [] [] t84515 = true := by
  decide +kernel
def t84514 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84514_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,0,7,9,8,3] [10] [] t84514 = true := by
  decide +kernel
def t84513 : CertTree := (.advance 9 11 t121502)
theorem t84513_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,9,7,10,8,3] [] [] t84513 = true := by
  dsimp only [t84513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121502_ok]
  decide +kernel
def t84512 : CertTree := (.conflictDup 4 6 6 8)
theorem t84512_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,9,7,0,8,3] [] [] t84512 = true := by
  decide +kernel
def t84511 : CertTree := (.conflictDup 1 4 6 8)
theorem t84511_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,9,7,0,8,3] [] [] t84511 = true := by
  decide +kernel
def t84510 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84510_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,9,7,0,8,3] [10] [] t84510 = true := by
  decide +kernel
def t84509 : CertTree := (.conflictDup 6 8 8 10)
theorem t84509_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,10,7,8,9,3] [] [] t84509 = true := by
  decide +kernel
def t84508 : CertTree := (.conflictDup 3 5 9 11)
theorem t84508_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,0,7,8,9,3] [] [] t84508 = true := by
  decide +kernel
def t84507 : CertTree := (.conflictDup 2 4 9 11)
theorem t84507_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,0,7,8,9,3] [] [] t84507 = true := by
  decide +kernel
def t84506 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84506_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,0,7,8,9,3] [10] [] t84506 = true := by
  decide +kernel
def t84505 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84505_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,8,7,10,9,3] [] [] t84505 = true := by
  decide +kernel
def t84504 : CertTree := (.conflictDup 3 5 9 11)
theorem t84504_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,8,7,0,9,3] [] [] t84504 = true := by
  decide +kernel
def t84503 : CertTree := (.conflictDup 2 4 9 11)
theorem t84503_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,8,7,0,9,3] [] [] t84503 = true := by
  decide +kernel
def t84502 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84502_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,8,7,0,9,3] [10] [] t84502 = true := by
  decide +kernel
def t84501 : CertTree := (.conflictDup 6 8 8 10)
theorem t84501_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,7,10,9,8,3] [] [] t84501 = true := by
  decide +kernel
def t84500 : CertTree := (.advance 9 11 t121501)
theorem t84500_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,7,0,9,8,3] [] [] t84500 = true := by
  dsimp only [t84500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121501_ok]
  decide +kernel
def t84499 : CertTree := (.conflictDup 0 4 8 10)
theorem t84499_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,7,0,9,8,3] [] [] t84499 = true := by
  decide +kernel
def t84498 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84498_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,7,0,9,8,3] [10] [] t84498 = true := by
  decide +kernel
def t84497 : CertTree := (.advance 9 11 t121500)
theorem t84497_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,7,9,10,8,3] [] [] t84497 = true := by
  dsimp only [t84497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121500_ok]
  decide +kernel
def t84496 : CertTree := (.conflictDup 4 6 6 8)
theorem t84496_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,7,9,0,8,3] [] [] t84496 = true := by
  decide +kernel
def t84495 : CertTree := (.conflictDup 1 4 6 8)
theorem t84495_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,7,9,0,8,3] [] [] t84495 = true := by
  decide +kernel
def t84494 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84494_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,7,9,0,8,3] [10] [] t84494 = true := by
  decide +kernel
def t84493 : CertTree := (.conflictDup 6 8 8 10)
theorem t84493_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,7,10,8,9,3] [] [] t84493 = true := by
  decide +kernel
def t84492 : CertTree := (.conflictDup 3 5 9 11)
theorem t84492_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,7,0,8,9,3] [] [] t84492 = true := by
  decide +kernel
def t84491 : CertTree := (.conflictDup 2 4 9 11)
theorem t84491_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,7,0,8,9,3] [] [] t84491 = true := by
  decide +kernel
def t84490 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84490_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,7,0,8,9,3] [10] [] t84490 = true := by
  decide +kernel
def t84489 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84489_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,7,8,10,9,3] [] [] t84489 = true := by
  decide +kernel
def t84488 : CertTree := (.conflictDup 3 5 9 11)
theorem t84488_ok : checkTreeNode 12 85 11 [1,4,0,2,10,6,7,8,0,9,3] [] [] t84488 = true := by
  decide +kernel
def t84487 : CertTree := (.conflictDup 2 4 9 11)
theorem t84487_ok : checkTreeNode 12 85 11 [1,4,10,2,0,6,7,8,0,9,3] [] [] t84487 = true := by
  decide +kernel
def t84486 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84486_ok : checkTreeNode 12 85 11 [1,4,0,2,0,6,7,8,0,9,3] [10] [] t84486 = true := by
  decide +kernel
def t48544 : CertTree := (.advance 9 11 t84540)
theorem t48544_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,9,8,7,3] [] [] t48544 = true := by
  dsimp only [t48544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84540_ok]
  decide +kernel
def t48543 : CertTree := (.conflictDup 5 7 8 10)
theorem t48543_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,9,0,8,7,3] [] [] t48543 = true := by
  decide +kernel
def t48542 : CertTree := (.conflictDup 4 6 8 10)
theorem t48542_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,0,0,8,7,3] [] [] t48542 = true := by
  decide +kernel
def t48541 : CertTree := (.conflictDup 1 4 8 10)
theorem t48541_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,0,0,8,7,3] [] [] t48541 = true := by
  decide +kernel
def t48540 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48540_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,0,8,7,3] [9] [] t48540 = true := by
  decide +kernel
def t48539 : CertTree := (.advance 9 11 t84539)
theorem t48539_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,8,9,7,3] [] [] t48539 = true := by
  dsimp only [t48539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84539_ok]
  decide +kernel
def t48538 : CertTree := (.advance 9 11 t84538)
theorem t48538_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,9,8,0,7,3] [] [] t48538 = true := by
  dsimp only [t48538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84538_ok]
  decide +kernel
def t48537 : CertTree := (.advance 9 11 t84537)
theorem t48537_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,0,8,0,7,3] [] [] t48537 = true := by
  dsimp only [t48537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84537_ok]
  decide +kernel
def t48536 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t48536_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,0,8,0,7,3] [] [] t48536 = true := by
  decide +kernel
def t48535 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48535_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,8,0,7,3] [9] [] t48535 = true := by
  decide +kernel
def t48534 : CertTree := (.advance 9 11 t84536)
theorem t48534_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,0,9,7,3] [] [] t48534 = true := by
  dsimp only [t48534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84536_ok]
  decide +kernel
def t48533 : CertTree := (.advance 9 11 t84535)
theorem t48533_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,9,0,7,3] [] [] t48533 = true := by
  dsimp only [t48533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84535_ok]
  decide +kernel
def t48532 : CertTree := (.advance 9 11 t84534)
theorem t48532_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,8,0,0,7,3] [] [] t48532 = true := by
  dsimp only [t48532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84534_ok]
  decide +kernel
def t48531 : CertTree := (.conflictDup 0 3 5 7)
theorem t48531_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,8,0,0,7,3] [] [] t48531 = true := by
  decide +kernel
def t48530 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48530_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,0,0,7,3] [9] [] t48530 = true := by
  decide +kernel
def t48529 : CertTree := (.branch false t84530 [(2,t84531),(4,t84532),(6,t84533)])
theorem t48529_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,9,7,8,3] [] [] t48529 = true := by
  dsimp only [t48529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84530_ok,t84531_ok,t84532_ok,t84533_ok]
  decide +kernel
def t48528 : CertTree := (.conflictDup 5 7 8 10)
theorem t48528_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,9,0,7,8,3] [] [] t48528 = true := by
  decide +kernel
def t48527 : CertTree := (.conflictDup 3 5 9 11)
theorem t48527_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,0,0,7,8,3] [] [] t48527 = true := by
  decide +kernel
def t48526 : CertTree := (.conflictDup 2 4 9 11)
theorem t48526_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,0,0,7,8,3] [] [] t48526 = true := by
  decide +kernel
def t48525 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48525_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,0,7,8,3] [9] [] t48525 = true := by
  decide +kernel
def t48524 : CertTree := (.branch false t84526 [(2,t84527),(4,t84528),(6,t84529)])
theorem t48524_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,8,7,9,3] [] [] t48524 = true := by
  dsimp only [t48524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84526_ok,t84527_ok,t84528_ok,t84529_ok]
  decide +kernel
def t48523 : CertTree := (.conflictDup 5 7 7 9)
theorem t48523_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,9,8,7,0,3] [] [] t48523 = true := by
  decide +kernel
def t48522 : CertTree := (.conflictDup 4 6 7 9)
theorem t48522_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,0,8,7,0,3] [] [] t48522 = true := by
  decide +kernel
def t48521 : CertTree := (.conflictDup 1 4 7 9)
theorem t48521_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,0,8,7,0,3] [] [] t48521 = true := by
  decide +kernel
def t48520 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48520_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,8,7,0,3] [9] [] t48520 = true := by
  decide +kernel
def t48519 : CertTree := (.branch false t84522 [(2,t84523),(4,t84524),(7,t84525)])
theorem t48519_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,0,7,9,3] [] [] t48519 = true := by
  dsimp only [t48519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84522_ok,t84523_ok,t84524_ok,t84525_ok]
  decide +kernel
def t48518 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48518_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,9,7,0,3] [] [] t48518 = true := by
  decide +kernel
def t48517 : CertTree := (.branch false t84518 [(2,t84519),(7,t84520),(9,t84521)])
theorem t48517_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,8,0,7,0,3] [] [] t48517 = true := by
  dsimp only [t48517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84518_ok,t84519_ok,t84520_ok,t84521_ok]
  decide +kernel
def t48516 : CertTree := (.conflictDup 0 3 5 7)
theorem t48516_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,8,0,7,0,3] [] [] t48516 = true := by
  decide +kernel
def t48515 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48515_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,0,7,0,3] [9] [] t48515 = true := by
  decide +kernel
def t48514 : CertTree := (.conflictDup 3 6 8 10)
theorem t48514_ok : checkTreeNode 12 85 10 [1,4,0,2,8,6,0,0,7,9,3] [] [] t48514 = true := by
  decide +kernel
def t48513 : CertTree := (.conflictDup 3 6 7 9)
theorem t48513_ok : checkTreeNode 12 85 10 [1,4,0,2,8,6,0,9,7,0,3] [] [] t48513 = true := by
  decide +kernel
def t48512 : CertTree := (.dual 9997 [(417,p 0xb96a4972d07128309414420834618830c2),(416,p 0xb96a4972907128308414420834618830c2)] [])
theorem t48512_ok : checkTreeNode 12 85 10 [1,4,0,2,8,6,9,0,7,0,3] [] [] t48512 = true := by
  decide +kernel
def t48511 : CertTree := (.conflictDup 0 3 4 6)
theorem t48511_ok : checkTreeNode 12 85 10 [1,4,9,2,8,6,0,0,7,0,3] [] [] t48511 = true := by
  decide +kernel
def t48510 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t48510_ok : checkTreeNode 12 85 10 [1,4,0,2,8,6,0,0,7,0,3] [9] [] t48510 = true := by
  decide +kernel
def t48509 : CertTree := (.branch false t84514 [(2,t84515),(4,t84516),(6,t84517)])
theorem t48509_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,7,9,8,3] [] [] t48509 = true := by
  dsimp only [t48509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84514_ok,t84515_ok,t84516_ok,t84517_ok]
  decide +kernel
def t48508 : CertTree := (.branch false t84510 [(2,t84511),(4,t84512),(8,t84513)])
theorem t48508_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,9,7,0,8,3] [] [] t48508 = true := by
  dsimp only [t48508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84510_ok,t84511_ok,t84512_ok,t84513_ok]
  decide +kernel
def t48507 : CertTree := (.conflictDup 3 5 9 11)
theorem t48507_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,0,7,0,8,3] [] [] t48507 = true := by
  decide +kernel
def t48506 : CertTree := (.conflictDup 2 4 9 11)
theorem t48506_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,0,7,0,8,3] [] [] t48506 = true := by
  decide +kernel
def t48505 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48505_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,7,0,8,3] [9] [] t48505 = true := by
  decide +kernel
def t48504 : CertTree := (.branch false t84506 [(2,t84507),(4,t84508),(6,t84509)])
theorem t48504_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,7,8,9,3] [] [] t48504 = true := by
  dsimp only [t48504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84506_ok,t84507_ok,t84508_ok,t84509_ok]
  decide +kernel
def t48503 : CertTree := (.conflictDup 5 7 7 9)
theorem t48503_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,9,7,8,0,3] [] [] t48503 = true := by
  decide +kernel
def t48502 : CertTree := (.conflictDup 4 6 7 9)
theorem t48502_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,0,7,8,0,3] [] [] t48502 = true := by
  decide +kernel
def t48501 : CertTree := (.conflictDup 1 4 7 9)
theorem t48501_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,0,7,8,0,3] [] [] t48501 = true := by
  decide +kernel
def t48500 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48500_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,0,7,8,0,3] [9] [] t48500 = true := by
  decide +kernel
def t48499 : CertTree := (.branch false t84502 [(2,t84503),(4,t84504),(8,t84505)])
theorem t48499_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,7,0,9,3] [] [] t48499 = true := by
  dsimp only [t48499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84502_ok,t84503_ok,t84504_ok,t84505_ok]
  decide +kernel
def t48498 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48498_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,7,9,0,3] [] [] t48498 = true := by
  decide +kernel
def t48497 : CertTree := (.conflictDup 4 6 6 8)
theorem t48497_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,8,7,0,0,3] [] [] t48497 = true := by
  decide +kernel
def t48496 : CertTree := (.conflictDup 1 4 6 8)
theorem t48496_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,8,7,0,0,3] [] [] t48496 = true := by
  decide +kernel
def t48495 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48495_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,8,7,0,0,3] [9] [] t48495 = true := by
  decide +kernel
def t48494 : CertTree := (.branch false t84498 [(2,t84499),(4,t84500),(7,t84501)])
theorem t48494_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,0,9,8,3] [] [] t48494 = true := by
  dsimp only [t48494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84498_ok,t84499_ok,t84500_ok,t84501_ok]
  decide +kernel
def t48493 : CertTree := (.branch false t84494 [(2,t84495),(4,t84496),(8,t84497)])
theorem t48493_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,9,0,8,3] [] [] t48493 = true := by
  dsimp only [t48493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84494_ok,t84495_ok,t84496_ok,t84497_ok]
  decide +kernel
def t48492 : CertTree := (.conflictDup 3 5 9 11)
theorem t48492_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,7,0,0,8,3] [] [] t48492 = true := by
  decide +kernel
def t48491 : CertTree := (.conflictDup 2 4 9 11)
theorem t48491_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,7,0,0,8,3] [] [] t48491 = true := by
  decide +kernel
def t48490 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48490_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,0,0,8,3] [9] [] t48490 = true := by
  decide +kernel
def t48489 : CertTree := (.branch false t84490 [(2,t84491),(4,t84492),(7,t84493)])
theorem t48489_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,0,8,9,3] [] [] t48489 = true := by
  dsimp only [t48489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84490_ok,t84491_ok,t84492_ok,t84493_ok]
  decide +kernel
def t48488 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48488_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,9,8,0,3] [] [] t48488 = true := by
  decide +kernel
def t48487 : CertTree := (.dual 9997 [(417,p 0xb96a4972d07128309414420834618830c2),(416,p 0xb96a4972907128308414420834618830c2)] [])
theorem t48487_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,7,0,8,0,3] [] [] t48487 = true := by
  decide +kernel
def t48486 : CertTree := (.conflictDup 1 3 5 7)
theorem t48486_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,7,0,8,0,3] [] [] t48486 = true := by
  decide +kernel
def t48485 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48485_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,0,8,0,3] [9] [] t48485 = true := by
  decide +kernel
def t48484 : CertTree := (.branch false t84486 [(2,t84487),(4,t84488),(8,t84489)])
theorem t48484_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,8,0,9,3] [] [] t48484 = true := by
  dsimp only [t48484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84486_ok,t84487_ok,t84488_ok,t84489_ok]
  decide +kernel
def t48483 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t48483_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,8,9,0,3] [] [] t48483 = true := by
  decide +kernel
def t48482 : CertTree := (.conflictDup 4 6 6 8)
theorem t48482_ok : checkTreeNode 12 85 10 [1,4,0,2,9,6,7,8,0,0,3] [] [] t48482 = true := by
  decide +kernel
def t48481 : CertTree := (.conflictDup 1 4 6 8)
theorem t48481_ok : checkTreeNode 12 85 10 [1,4,9,2,0,6,7,8,0,0,3] [] [] t48481 = true := by
  decide +kernel
def t48480 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48480_ok : checkTreeNode 12 85 10 [1,4,0,2,0,6,7,8,0,0,3] [9] [] t48480 = true := by
  decide +kernel
def t24929 : CertTree := (.branch false t48540 [(2,t48541),(4,t48542),(6,t48543),(7,t48544)])
theorem t24929_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,0,8,7,3] [] [] t24929 = true := by
  dsimp only [t24929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48540_ok,t48541_ok,t48542_ok,t48543_ok,t48544_ok]
  decide +kernel
def t24928 : CertTree := (.branch false t48535 [(2,t48536),(4,t48537),(6,t48538),(8,t48539)])
theorem t24928_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,8,0,7,3] [] [] t24928 = true := by
  dsimp only [t24928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48535_ok,t48536_ok,t48537_ok,t48538_ok,t48539_ok]
  decide +kernel
def t24927 : CertTree := (.branch false t48530 [(2,t48531),(4,t48532),(7,t48533),(8,t48534)])
theorem t24927_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,8,0,0,7,3] [] [] t24927 = true := by
  dsimp only [t24927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48530_ok,t48531_ok,t48532_ok,t48533_ok,t48534_ok]
  decide +kernel
def t24926 : CertTree := (.conflictDup 3 5 9 11)
theorem t24926_ok : checkTreeNode 12 85 9 [1,4,0,2,8,6,0,0,0,7,3] [] [] t24926 = true := by
  decide +kernel
def t24925 : CertTree := (.conflictDup 2 4 9 11)
theorem t24925_ok : checkTreeNode 12 85 9 [1,4,8,2,0,6,0,0,0,7,3] [] [] t24925 = true := by
  decide +kernel
def t24924 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24924_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,0,0,7,3] [8] [] t24924 = true := by
  decide +kernel
def t24923 : CertTree := (.branch false t48525 [(2,t48526),(4,t48527),(6,t48528),(7,t48529)])
theorem t24923_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,0,7,8,3] [] [] t24923 = true := by
  dsimp only [t24923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48525_ok,t48526_ok,t48527_ok,t48528_ok,t48529_ok]
  decide +kernel
def t24922 : CertTree := (.branch false t48520 [(2,t48521),(4,t48522),(6,t48523),(9,t48524)])
theorem t24922_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,8,7,0,3] [] [] t24922 = true := by
  dsimp only [t24922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48520_ok,t48521_ok,t48522_ok,t48523_ok,t48524_ok]
  decide +kernel
def t24921 : CertTree := (.branch false t48515 [(2,t48516),(4,t48517),(7,t48518),(9,t48519)])
theorem t24921_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,8,0,7,0,3] [] [] t24921 = true := by
  dsimp only [t24921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48515_ok,t48516_ok,t48517_ok,t48518_ok,t48519_ok]
  decide +kernel
def t24920 : CertTree := (.branch false t48510 [(2,t48511),(6,t48512),(7,t48513),(9,t48514)])
theorem t24920_ok : checkTreeNode 12 85 9 [1,4,0,2,8,6,0,0,7,0,3] [] [] t24920 = true := by
  dsimp only [t24920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48510_ok,t48511_ok,t48512_ok,t48513_ok,t48514_ok]
  decide +kernel
def t24919 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t24919_ok : checkTreeNode 12 85 9 [1,4,8,2,0,6,0,0,7,0,3] [] [] t24919 = true := by
  decide +kernel
def t24918 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24918_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,0,7,0,3] [8] [] t24918 = true := by
  decide +kernel
def t24917 : CertTree := (.branch false t48505 [(2,t48506),(4,t48507),(6,t48508),(8,t48509)])
theorem t24917_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,7,0,8,3] [] [] t24917 = true := by
  dsimp only [t24917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48505_ok,t48506_ok,t48507_ok,t48508_ok,t48509_ok]
  decide +kernel
def t24916 : CertTree := (.branch false t48500 [(2,t48501),(4,t48502),(6,t48503),(9,t48504)])
theorem t24916_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,7,8,0,3] [] [] t24916 = true := by
  dsimp only [t24916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48500_ok,t48501_ok,t48502_ok,t48503_ok,t48504_ok]
  decide +kernel
def t24915 : CertTree := (.branch false t48495 [(2,t48496),(4,t48497),(8,t48498),(9,t48499)])
theorem t24915_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,8,7,0,0,3] [] [] t24915 = true := by
  dsimp only [t24915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48495_ok,t48496_ok,t48497_ok,t48498_ok,t48499_ok]
  decide +kernel
def t24914 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t24914_ok : checkTreeNode 12 85 9 [1,4,0,2,8,6,0,7,0,0,3] [] [] t24914 = true := by
  decide +kernel
def t24913 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t24913_ok : checkTreeNode 12 85 9 [1,4,8,2,0,6,0,7,0,0,3] [] [] t24913 = true := by
  decide +kernel
def t24912 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t24912_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,0,7,0,0,3] [8] [] t24912 = true := by
  decide +kernel
def t24911 : CertTree := (.branch false t48490 [(2,t48491),(4,t48492),(7,t48493),(8,t48494)])
theorem t24911_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,7,0,0,8,3] [] [] t24911 = true := by
  dsimp only [t24911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48490_ok,t48491_ok,t48492_ok,t48493_ok,t48494_ok]
  decide +kernel
def t24910 : CertTree := (.branch false t48485 [(2,t48486),(4,t48487),(7,t48488),(9,t48489)])
theorem t24910_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,7,0,8,0,3] [] [] t24910 = true := by
  dsimp only [t24910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48485_ok,t48486_ok,t48487_ok,t48488_ok,t48489_ok]
  decide +kernel
def t24909 : CertTree := (.branch false t48480 [(2,t48481),(4,t48482),(8,t48483),(9,t48484)])
theorem t24909_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,7,8,0,0,3] [] [] t24909 = true := by
  dsimp only [t24909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48480_ok,t48481_ok,t48482_ok,t48483_ok,t48484_ok]
  decide +kernel
def t24908 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t24908_ok : checkTreeNode 12 85 9 [1,4,0,2,8,6,7,0,0,0,3] [] [] t24908 = true := by
  decide +kernel
def t24907 : CertTree := (.conflictDup 0 3 5 7)
theorem t24907_ok : checkTreeNode 12 85 9 [1,4,8,2,0,6,7,0,0,0,3] [] [] t24907 = true := by
  decide +kernel
def t24906 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t24906_ok : checkTreeNode 12 85 9 [1,4,0,2,0,6,7,0,0,0,3] [8] [] t24906 = true := by
  decide +kernel
def t12132 : CertTree := (.branch false t24924 [(2,t24925),(4,t24926),(6,t24927),(7,t24928),(8,t24929)])
theorem t12132_ok : checkTreeNode 12 85 8 [1,4,0,2,0,6,0,0,0,7,3] [] [] t12132 = true := by
  dsimp only [t12132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24924_ok,t24925_ok,t24926_ok,t24927_ok,t24928_ok,t24929_ok]
  decide +kernel
def t12131 : CertTree := (.branch false t24918 [(2,t24919),(4,t24920),(6,t24921),(7,t24922),(9,t24923)])
theorem t12131_ok : checkTreeNode 12 85 8 [1,4,0,2,0,6,0,0,7,0,3] [] [] t12131 = true := by
  dsimp only [t12131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24918_ok,t24919_ok,t24920_ok,t24921_ok,t24922_ok,t24923_ok]
  decide +kernel
def t12130 : CertTree := (.branch false t24912 [(2,t24913),(4,t24914),(6,t24915),(8,t24916),(9,t24917)])
theorem t12130_ok : checkTreeNode 12 85 8 [1,4,0,2,0,6,0,7,0,0,3] [] [] t12130 = true := by
  dsimp only [t12130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24912_ok,t24913_ok,t24914_ok,t24915_ok,t24916_ok,t24917_ok]
  decide +kernel
def t12129 : CertTree := (.branch false t24906 [(2,t24907),(4,t24908),(7,t24909),(8,t24910),(9,t24911)])
theorem t12129_ok : checkTreeNode 12 85 8 [1,4,0,2,0,6,7,0,0,0,3] [] [] t12129 = true := by
  dsimp only [t12129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24906_ok,t24907_ok,t24908_ok,t24909_ok,t24910_ok,t24911_ok]
  decide +kernel
def t12128 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12128_ok : checkTreeNode 12 85 8 [1,4,0,2,7,6,0,0,0,0,3] [] [] t12128 = true := by
  decide +kernel
def t12127 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t12127_ok : checkTreeNode 12 85 8 [1,4,7,2,0,6,0,0,0,0,3] [] [] t12127 = true := by
  decide +kernel
def t12126 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t12126_ok : checkTreeNode 12 85 8 [1,4,0,2,0,6,0,0,0,0,3] [7] [] t12126 = true := by
  decide +kernel
def t5104 : CertTree := (.branch false t12126 [(2,t12127),(4,t12128),(6,t12129),(7,t12130),(8,t12131),(9,t12132)])
theorem t5104_ok : checkTreeNode 12 85 7 [1,4,0,2,0,6,0,0,0,0,3] [] [] t5104 = true := by
  dsimp only [t5104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12126_ok,t12127_ok,t12128_ok,t12129_ok,t12130_ok,t12131_ok,t12132_ok]
  decide +kernel
end Pure12L85
