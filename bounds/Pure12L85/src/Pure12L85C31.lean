import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201125 : CertTree := (.conflictDup 6 8 8 11)
theorem t201125_ok : checkTreeNode 12 85 14 [4,3,0,1,11,9,5,13,10,6,2] [] [] t201125 = true := by
  decide +kernel
def t201124 : CertTree := (.conflictDup 1 3 8 10)
theorem t201124_ok : checkTreeNode 12 85 14 [4,3,13,1,11,9,5,0,10,6,2] [] [] t201124 = true := by
  decide +kernel
def t201123 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201123_ok : checkTreeNode 12 85 14 [4,3,0,1,11,9,5,0,10,6,2] [13] [] t201123 = true := by
  decide +kernel
def t185435 : CertTree := (.conflictDup 3 5 8 10)
theorem t185435_ok : checkTreeNode 12 85 13 [5,3,0,1,12,7,11,10,9,4,2] [] [] t185435 = true := by
  decide +kernel
def t185434 : CertTree := (.conflictDup 1 3 8 11)
theorem t185434_ok : checkTreeNode 12 85 13 [5,3,12,1,0,7,11,10,9,4,2] [] [] t185434 = true := by
  decide +kernel
def t185433 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185433_ok : checkTreeNode 12 85 13 [5,3,0,1,0,7,11,10,9,4,2] [12] [] t185433 = true := by
  decide +kernel
def t185432 : CertTree := (.conflictDup 3 5 8 10)
theorem t185432_ok : checkTreeNode 12 85 13 [5,3,0,1,12,7,10,11,9,4,2] [] [] t185432 = true := by
  decide +kernel
def t185431 : CertTree := (.conflictDup 1 3 8 11)
theorem t185431_ok : checkTreeNode 12 85 13 [5,3,12,1,0,7,10,11,9,4,2] [] [] t185431 = true := by
  decide +kernel
def t185430 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185430_ok : checkTreeNode 12 85 13 [5,3,0,1,0,7,10,11,9,4,2] [12] [] t185430 = true := by
  decide +kernel
def t185429 : CertTree := (.conflictDup 4 6 7 9)
theorem t185429_ok : checkTreeNode 12 85 13 [5,3,0,1,12,7,11,9,10,4,2] [] [] t185429 = true := by
  decide +kernel
def t185428 : CertTree := (.conflictDup 1 4 8 11)
theorem t185428_ok : checkTreeNode 12 85 13 [5,3,12,1,0,7,11,9,10,4,2] [] [] t185428 = true := by
  decide +kernel
def t185427 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185427_ok : checkTreeNode 12 85 13 [5,3,0,1,0,7,11,9,10,4,2] [12] [] t185427 = true := by
  decide +kernel
def t185426 : CertTree := (.conflictDup 4 6 6 8)
theorem t185426_ok : checkTreeNode 12 85 13 [5,3,0,1,12,7,9,10,11,4,2] [] [] t185426 = true := by
  decide +kernel
def t185425 : CertTree := (.conflictDup 1 3 8 10)
theorem t185425_ok : checkTreeNode 12 85 13 [5,3,12,1,0,7,9,10,11,4,2] [] [] t185425 = true := by
  decide +kernel
def t185424 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185424_ok : checkTreeNode 12 85 13 [5,3,0,1,0,7,9,10,11,4,2] [12] [] t185424 = true := by
  decide +kernel
def t185423 : CertTree := (.branch false t201123 [(2,t201124),(7,t201125)])
theorem t185423_ok : checkTreeNode 12 85 13 [4,3,0,1,11,9,5,0,10,6,2] [] [] t185423 = true := by
  dsimp only [t185423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201123_ok,t201124_ok,t201125_ok]
  decide +kernel
def t185422 : CertTree := (.conflictDup 4 6 8 11)
theorem t185422_ok : checkTreeNode 12 85 13 [4,3,0,1,12,5,11,10,9,6,2] [] [] t185422 = true := by
  decide +kernel
def t185421 : CertTree := (.conflictDup 1 3 8 10)
theorem t185421_ok : checkTreeNode 12 85 13 [4,3,12,1,0,5,11,10,9,6,2] [] [] t185421 = true := by
  decide +kernel
def t185420 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185420_ok : checkTreeNode 12 85 13 [4,3,0,1,0,5,11,10,9,6,2] [12] [] t185420 = true := by
  decide +kernel
def t185419 : CertTree := (.conflictDup 3 6 8 11)
theorem t185419_ok : checkTreeNode 12 85 13 [4,3,0,1,12,5,9,11,10,6,2] [] [] t185419 = true := by
  decide +kernel
def t185418 : CertTree := (.conflictDup 1 4 8 10)
theorem t185418_ok : checkTreeNode 12 85 13 [4,3,12,1,0,5,9,11,10,6,2] [] [] t185418 = true := by
  decide +kernel
def t185417 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185417_ok : checkTreeNode 12 85 13 [4,3,0,1,0,5,9,11,10,6,2] [12] [] t185417 = true := by
  decide +kernel
def t156649 : CertTree := (.branch false t185433 [(2,t185434),(4,t185435)])
theorem t156649_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,11,10,9,4,2] [] [] t156649 = true := by
  dsimp only [t156649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185433_ok,t185434_ok,t185435_ok]
  decide +kernel
def t156648 : CertTree := (.conflictDup 3 6 7 9)
theorem t156648_ok : checkTreeNode 12 85 12 [5,3,0,1,11,7,0,10,9,4,2] [] [] t156648 = true := by
  decide +kernel
def t156647 : CertTree := (.conflictDup 1 4 8 11)
theorem t156647_ok : checkTreeNode 12 85 12 [5,3,11,1,0,7,0,10,9,4,2] [] [] t156647 = true := by
  decide +kernel
def t156646 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156646_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,0,10,9,4,2] [11] [] t156646 = true := by
  decide +kernel
def t156645 : CertTree := (.branch false t185430 [(2,t185431),(4,t185432)])
theorem t156645_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,10,11,9,4,2] [] [] t156645 = true := by
  dsimp only [t156645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185430_ok,t185431_ok,t185432_ok]
  decide +kernel
def t156644 : CertTree := (.dual 8 [(1,p 0x5c941c420c2c518820c2),(1,p 0x4210)] [])
theorem t156644_ok : checkTreeNode 12 85 12 [5,3,0,1,11,7,10,0,9,4,2] [] [] t156644 = true := by
  decide +kernel
def t156643 : CertTree := (.conflictDup 1 4 8 11)
theorem t156643_ok : checkTreeNode 12 85 12 [5,3,11,1,0,7,10,0,9,4,2] [] [] t156643 = true := by
  decide +kernel
def t156642 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156642_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,10,0,9,4,2] [11] [] t156642 = true := by
  decide +kernel
def t156641 : CertTree := (.branch false t185427 [(2,t185428),(4,t185429)])
theorem t156641_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,11,9,10,4,2] [] [] t156641 = true := by
  dsimp only [t156641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185427_ok,t185428_ok,t185429_ok]
  decide +kernel
def t156640 : CertTree := (.conflictDup 3 6 7 9)
theorem t156640_ok : checkTreeNode 12 85 12 [5,3,0,1,11,7,0,9,10,4,2] [] [] t156640 = true := by
  decide +kernel
def t156639 : CertTree := (.conflictDup 1 3 8 10)
theorem t156639_ok : checkTreeNode 12 85 12 [5,3,11,1,0,7,0,9,10,4,2] [] [] t156639 = true := by
  decide +kernel
def t156638 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156638_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,0,9,10,4,2] [11] [] t156638 = true := by
  decide +kernel
def t156637 : CertTree := (.conflictDup 5 7 8 11)
theorem t156637_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,10,9,11,4,2] [] [] t156637 = true := by
  decide +kernel
def t156636 : CertTree := (.conflictDup 3 6 6 8)
theorem t156636_ok : checkTreeNode 12 85 12 [5,3,0,1,11,7,10,9,0,4,2] [] [] t156636 = true := by
  decide +kernel
def t156635 : CertTree := (.conflictDup 0 3 6 8)
theorem t156635_ok : checkTreeNode 12 85 12 [5,3,11,1,0,7,10,9,0,4,2] [] [] t156635 = true := by
  decide +kernel
def t156634 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156634_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,10,9,0,4,2] [11] [] t156634 = true := by
  decide +kernel
def t156633 : CertTree := (.branch false t185424 [(2,t185425),(4,t185426)])
theorem t156633_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,9,10,11,4,2] [] [] t156633 = true := by
  dsimp only [t156633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185424_ok,t185425_ok,t185426_ok]
  decide +kernel
def t156632 : CertTree := (.conflictDup 3 6 6 8)
theorem t156632_ok : checkTreeNode 12 85 12 [5,3,0,1,11,7,9,10,0,4,2] [] [] t156632 = true := by
  decide +kernel
def t156631 : CertTree := (.conflictDup 0 3 6 8)
theorem t156631_ok : checkTreeNode 12 85 12 [5,3,11,1,0,7,9,10,0,4,2] [] [] t156631 = true := by
  decide +kernel
def t156630 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156630_ok : checkTreeNode 12 85 12 [5,3,0,1,0,7,9,10,0,4,2] [11] [] t156630 = true := by
  decide +kernel
def t156629 : CertTree := (.dual 10003 [(146,p 0x2241483c718830c2),(631,p 0x1e39482c518820c2),(485,p 0x1e314824418820c2),(97,p 0x162948)] [])
theorem t156629_ok : checkTreeNode 12 85 12 [4,3,0,1,0,10,5,9,11,6,2] [] [] t156629 = true := by
  decide +kernel
def t156628 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t156628_ok : checkTreeNode 12 85 12 [4,3,0,1,11,10,5,9,0,6,2] [] [] t156628 = true := by
  decide +kernel
def t156627 : CertTree := (.conflictDup 1 3 6 8)
theorem t156627_ok : checkTreeNode 12 85 12 [4,3,11,1,0,10,5,9,0,6,2] [] [] t156627 = true := by
  decide +kernel
def t156626 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156626_ok : checkTreeNode 12 85 12 [4,3,0,1,0,10,5,9,0,6,2] [11] [] t156626 = true := by
  decide +kernel
def t156625 : CertTree := (.conflictDup 6 8 8 10)
theorem t156625_ok : checkTreeNode 12 85 12 [4,3,0,1,0,9,5,11,10,6,2] [] [] t156625 = true := by
  decide +kernel
def t156624 : CertTree := (.advance 3 5 t185423)
theorem t156624_ok : checkTreeNode 12 85 12 [4,3,0,1,11,9,5,0,10,6,2] [] [] t156624 = true := by
  dsimp only [t156624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185423_ok]
  decide +kernel
def t156623 : CertTree := (.conflictDup 0 3 8 11)
theorem t156623_ok : checkTreeNode 12 85 12 [4,3,11,1,0,9,5,0,10,6,2] [] [] t156623 = true := by
  decide +kernel
def t156622 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156622_ok : checkTreeNode 12 85 12 [4,3,0,1,0,9,5,0,10,6,2] [11] [] t156622 = true := by
  decide +kernel
def t156621 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156621_ok : checkTreeNode 12 85 12 [4,3,0,1,0,9,5,10,11,6,2] [] [] t156621 = true := by
  decide +kernel
def t156620 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t156620_ok : checkTreeNode 12 85 12 [4,3,0,1,11,9,5,10,0,6,2] [] [] t156620 = true := by
  decide +kernel
def t156619 : CertTree := (.conflictDup 1 4 6 8)
theorem t156619_ok : checkTreeNode 12 85 12 [4,3,11,1,0,9,5,10,0,6,2] [] [] t156619 = true := by
  decide +kernel
def t156618 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156618_ok : checkTreeNode 12 85 12 [4,3,0,1,0,9,5,10,0,6,2] [11] [] t156618 = true := by
  decide +kernel
def t156617 : CertTree := (.branch false t185420 [(2,t185421),(4,t185422)])
theorem t156617_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,11,10,9,6,2] [] [] t156617 = true := by
  dsimp only [t156617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185420_ok,t185421_ok,t185422_ok]
  decide +kernel
def t156616 : CertTree := (.conflictDup 3 6 8 11)
theorem t156616_ok : checkTreeNode 12 85 12 [4,3,0,1,11,5,0,10,9,6,2] [] [] t156616 = true := by
  decide +kernel
def t156615 : CertTree := (.conflictDup 1 4 8 10)
theorem t156615_ok : checkTreeNode 12 85 12 [4,3,11,1,0,5,0,10,9,6,2] [] [] t156615 = true := by
  decide +kernel
def t156614 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156614_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,0,10,9,6,2] [11] [] t156614 = true := by
  decide +kernel
def t156613 : CertTree := (.conflictDup 5 7 8 10)
theorem t156613_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,11,9,10,6,2] [] [] t156613 = true := by
  decide +kernel
def t156612 : CertTree := (.conflictDup 4 6 8 10)
theorem t156612_ok : checkTreeNode 12 85 12 [4,3,0,1,11,5,0,9,10,6,2] [] [] t156612 = true := by
  decide +kernel
def t156611 : CertTree := (.conflictDup 0 3 8 11)
theorem t156611_ok : checkTreeNode 12 85 12 [4,3,11,1,0,5,0,9,10,6,2] [] [] t156611 = true := by
  decide +kernel
def t156610 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156610_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,0,9,10,6,2] [11] [] t156610 = true := by
  decide +kernel
def t156609 : CertTree := (.conflictDup 6 8 8 11)
theorem t156609_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,10,9,11,6,2] [] [] t156609 = true := by
  decide +kernel
def t156608 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t156608_ok : checkTreeNode 12 85 12 [4,3,0,1,11,5,10,9,0,6,2] [] [] t156608 = true := by
  decide +kernel
def t156607 : CertTree := (.conflictDup 0 4 6 8)
theorem t156607_ok : checkTreeNode 12 85 12 [4,3,11,1,0,5,10,9,0,6,2] [] [] t156607 = true := by
  decide +kernel
def t156606 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156606_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,10,9,0,6,2] [11] [] t156606 = true := by
  decide +kernel
def t156605 : CertTree := (.branch false t185417 [(2,t185418),(4,t185419)])
theorem t156605_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,9,11,10,6,2] [] [] t156605 = true := by
  dsimp only [t156605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185417_ok,t185418_ok,t185419_ok]
  decide +kernel
def t156604 : CertTree := (.conflictDup 4 6 8 10)
theorem t156604_ok : checkTreeNode 12 85 12 [4,3,0,1,11,5,9,0,10,6,2] [] [] t156604 = true := by
  decide +kernel
def t156603 : CertTree := (.conflictDup 0 3 8 11)
theorem t156603_ok : checkTreeNode 12 85 12 [4,3,11,1,0,5,9,0,10,6,2] [] [] t156603 = true := by
  decide +kernel
def t156602 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156602_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,9,0,10,6,2] [11] [] t156602 = true := by
  decide +kernel
def t156601 : CertTree := (.conflictDup 6 8 8 11)
theorem t156601_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,9,10,11,6,2] [] [] t156601 = true := by
  decide +kernel
def t156600 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t156600_ok : checkTreeNode 12 85 12 [4,3,0,1,11,5,9,10,0,6,2] [] [] t156600 = true := by
  decide +kernel
def t156599 : CertTree := (.conflictDup 0 4 6 8)
theorem t156599_ok : checkTreeNode 12 85 12 [4,3,11,1,0,5,9,10,0,6,2] [] [] t156599 = true := by
  decide +kernel
def t156598 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156598_ok : checkTreeNode 12 85 12 [4,3,0,1,0,5,9,10,0,6,2] [11] [] t156598 = true := by
  decide +kernel
def t116646 : CertTree := (.branch false t156646 [(2,t156647),(4,t156648),(6,t156649)])
theorem t116646_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,0,10,9,4,2] [] [] t116646 = true := by
  dsimp only [t116646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156646_ok,t156647_ok,t156648_ok,t156649_ok]
  decide +kernel
def t116645 : CertTree := (.branch false t156642 [(2,t156643),(4,t156644),(7,t156645)])
theorem t116645_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,10,0,9,4,2] [] [] t116645 = true := by
  dsimp only [t116645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156642_ok,t156643_ok,t156644_ok,t156645_ok]
  decide +kernel
def t116644 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce),(1667,p 0x39ce)] [])
theorem t116644_ok : checkTreeNode 12 85 11 [5,3,0,1,10,7,0,0,9,4,2] [] [] t116644 = true := by
  decide +kernel
def t116643 : CertTree := (.conflictDup 1 3 8 10)
theorem t116643_ok : checkTreeNode 12 85 11 [5,3,10,1,0,7,0,0,9,4,2] [] [] t116643 = true := by
  decide +kernel
def t116642 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116642_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,0,0,9,4,2] [10] [] t116642 = true := by
  decide +kernel
def t116641 : CertTree := (.branch false t156638 [(2,t156639),(4,t156640),(6,t156641)])
theorem t116641_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,0,9,10,4,2] [] [] t116641 = true := by
  dsimp only [t116641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156638_ok,t156639_ok,t156640_ok,t156641_ok]
  decide +kernel
def t116640 : CertTree := (.branch false t156634 [(2,t156635),(4,t156636),(8,t156637)])
theorem t116640_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,10,9,0,4,2] [] [] t116640 = true := by
  dsimp only [t116640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156634_ok,t156635_ok,t156636_ok,t156637_ok]
  decide +kernel
def t116639 : CertTree := (.dual 10003 [(1429,p 0x5cb4a0890730739439c82c418820c2),(1428,p 0x94a439ce)] [])
theorem t116639_ok : checkTreeNode 12 85 11 [5,3,0,1,10,7,0,9,0,4,2] [] [] t116639 = true := by
  decide +kernel
def t116638 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t116638_ok : checkTreeNode 12 85 11 [5,3,10,1,0,7,0,9,0,4,2] [] [] t116638 = true := by
  decide +kernel
def t116637 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116637_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,0,9,0,4,2] [10] [] t116637 = true := by
  decide +kernel
def t116636 : CertTree := (.conflictDup 5 7 8 11)
theorem t116636_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,9,0,10,4,2] [] [] t116636 = true := by
  decide +kernel
def t116635 : CertTree := (.branch false t156630 [(2,t156631),(4,t156632),(8,t156633)])
theorem t116635_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,9,10,0,4,2] [] [] t116635 = true := by
  dsimp only [t116635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156630_ok,t156631_ok,t156632_ok,t156633_ok]
  decide +kernel
def t116634 : CertTree := (.dual 10003 [(385,p 0x5d72d07128308414420834518828c2),(769,p 0x175c941c420c2c518820c2),(769,p 0x4a52)] [])
theorem t116634_ok : checkTreeNode 12 85 11 [5,3,0,1,10,7,9,0,0,4,2] [] [] t116634 = true := by
  decide +kernel
def t116633 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t116633_ok : checkTreeNode 12 85 11 [5,3,10,1,0,7,9,0,0,4,2] [] [] t116633 = true := by
  decide +kernel
def t116632 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116632_ok : checkTreeNode 12 85 11 [5,3,0,1,0,7,9,0,0,4,2] [10] [] t116632 = true := by
  decide +kernel
def t116631 : CertTree := (.conflictDup 6 8 8 10)
theorem t116631_ok : checkTreeNode 12 85 11 [4,3,0,1,0,0,5,10,9,6,2] [] [] t116631 = true := by
  decide +kernel
def t116630 : CertTree := (.conflictDup 5 7 8 10)
theorem t116630_ok : checkTreeNode 12 85 11 [4,3,0,1,0,10,5,0,9,6,2] [] [] t116630 = true := by
  decide +kernel
def t116629 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439882c518828c2),(2,p 0x318c)] [])
theorem t116629_ok : checkTreeNode 12 85 11 [4,3,0,1,10,0,5,0,9,6,2] [] [] t116629 = true := by
  decide +kernel
def t116628 : CertTree := (.conflictDup 0 3 8 11)
theorem t116628_ok : checkTreeNode 12 85 11 [4,3,10,1,0,0,5,0,9,6,2] [] [] t116628 = true := by
  decide +kernel
def t116627 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116627_ok : checkTreeNode 12 85 11 [4,3,0,1,0,0,5,0,9,6,2] [10] [] t116627 = true := by
  decide +kernel
def t116626 : CertTree := (.dual 10004 [(146,p 0xba241483c718830c2),(631,p 0x89e39482c518820c2),(485,p 0x89e314824418820c2),(49,p 0x7962948),(48,p 0x6962948),(49,p 0x318c)] [])
theorem t116626_ok : checkTreeNode 12 85 11 [4,3,0,1,0,0,5,9,10,6,2] [] [] t116626 = true := by
  decide +kernel
def t116625 : CertTree := (.branch false t156626 [(2,t156627),(4,t156628),(8,t156629)])
theorem t116625_ok : checkTreeNode 12 85 11 [4,3,0,1,0,10,5,9,0,6,2] [] [] t116625 = true := by
  dsimp only [t116625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156626_ok,t156627_ok,t156628_ok,t156629_ok]
  decide +kernel
def t116624 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116624_ok : checkTreeNode 12 85 11 [4,3,0,1,10,0,5,9,0,6,2] [] [] t116624 = true := by
  decide +kernel
def t116623 : CertTree := (.conflictDup 1 4 6 8)
theorem t116623_ok : checkTreeNode 12 85 11 [4,3,10,1,0,0,5,9,0,6,2] [] [] t116623 = true := by
  decide +kernel
def t116622 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116622_ok : checkTreeNode 12 85 11 [4,3,0,1,0,0,5,9,0,6,2] [10] [] t116622 = true := by
  decide +kernel
def t116621 : CertTree := (.branch false t156622 [(2,t156623),(4,t156624),(7,t156625)])
theorem t116621_ok : checkTreeNode 12 85 11 [4,3,0,1,0,9,5,0,10,6,2] [] [] t116621 = true := by
  dsimp only [t116621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156622_ok,t156623_ok,t156624_ok,t156625_ok]
  decide +kernel
def t116620 : CertTree := (.branch false t156618 [(2,t156619),(4,t156620),(8,t156621)])
theorem t116620_ok : checkTreeNode 12 85 11 [4,3,0,1,0,9,5,10,0,6,2] [] [] t116620 = true := by
  dsimp only [t116620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156618_ok,t156619_ok,t156620_ok,t156621_ok]
  decide +kernel
def t116619 : CertTree := (.dual 10003 [(385,p 0x5d72d07128308414420834518828c2),(769,p 0x175c941c420c2c518820c2),(769,p 0x4a52)] [])
theorem t116619_ok : checkTreeNode 12 85 11 [4,3,0,1,10,9,5,0,0,6,2] [] [] t116619 = true := by
  decide +kernel
def t116618 : CertTree := (.conflictDup 1 4 5 7)
theorem t116618_ok : checkTreeNode 12 85 11 [4,3,10,1,0,9,5,0,0,6,2] [] [] t116618 = true := by
  decide +kernel
def t116617 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116617_ok : checkTreeNode 12 85 11 [4,3,0,1,0,9,5,0,0,6,2] [10] [] t116617 = true := by
  decide +kernel
def t116616 : CertTree := (.branch false t156614 [(2,t156615),(4,t156616),(6,t156617)])
theorem t116616_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,0,10,9,6,2] [] [] t116616 = true := by
  dsimp only [t116616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156614_ok,t156615_ok,t156616_ok,t156617_ok]
  decide +kernel
def t116615 : CertTree := (.conflictDup 5 7 8 10)
theorem t116615_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,10,0,9,6,2] [] [] t116615 = true := by
  decide +kernel
def t116614 : CertTree := (.conflictDup 4 6 8 10)
theorem t116614_ok : checkTreeNode 12 85 11 [4,3,0,1,10,5,0,0,9,6,2] [] [] t116614 = true := by
  decide +kernel
def t116613 : CertTree := (.conflictDup 0 3 8 11)
theorem t116613_ok : checkTreeNode 12 85 11 [4,3,10,1,0,5,0,0,9,6,2] [] [] t116613 = true := by
  decide +kernel
def t116612 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116612_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,0,0,9,6,2] [10] [] t116612 = true := by
  decide +kernel
def t116611 : CertTree := (.branch false t156610 [(2,t156611),(4,t156612),(6,t156613)])
theorem t116611_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,0,9,10,6,2] [] [] t116611 = true := by
  dsimp only [t116611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156610_ok,t156611_ok,t156612_ok,t156613_ok]
  decide +kernel
def t116610 : CertTree := (.branch false t156606 [(2,t156607),(4,t156608),(8,t156609)])
theorem t116610_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,10,9,0,6,2] [] [] t116610 = true := by
  dsimp only [t116610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156606_ok,t156607_ok,t156608_ok,t156609_ok]
  decide +kernel
def t116609 : CertTree := (.dual 10001 [(526,p 0x5cb4a0b94730839441c834618830c2),(527,p 0x5cb4a0890730739439c82c418820c2),(1052,p 0x4a52)] [])
theorem t116609_ok : checkTreeNode 12 85 11 [4,3,0,1,10,5,0,9,0,6,2] [] [] t116609 = true := by
  decide +kernel
def t116608 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116608_ok : checkTreeNode 12 85 11 [4,3,10,1,0,5,0,9,0,6,2] [] [] t116608 = true := by
  decide +kernel
def t116607 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116607_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,0,9,0,6,2] [10] [] t116607 = true := by
  decide +kernel
def t116606 : CertTree := (.branch false t156602 [(2,t156603),(4,t156604),(7,t156605)])
theorem t116606_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,9,0,10,6,2] [] [] t116606 = true := by
  dsimp only [t116606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156602_ok,t156603_ok,t156604_ok,t156605_ok]
  decide +kernel
def t116605 : CertTree := (.branch false t156598 [(2,t156599),(4,t156600),(8,t156601)])
theorem t116605_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,9,10,0,6,2] [] [] t116605 = true := by
  dsimp only [t116605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156598_ok,t156599_ok,t156600_ok,t156601_ok]
  decide +kernel
def t116604 : CertTree := (.dual 20 [(1,p 0x5d72d0714830841442083c618830c2),(1,p 0x1754841c420c2c418820c2),(2,p 0x2a4210)] [])
theorem t116604_ok : checkTreeNode 12 85 11 [4,3,0,1,10,5,9,0,0,6,2] [] [] t116604 = true := by
  decide +kernel
def t116603 : CertTree := (.conflictDup 1 4 5 7)
theorem t116603_ok : checkTreeNode 12 85 11 [4,3,10,1,0,5,9,0,0,6,2] [] [] t116603 = true := by
  decide +kernel
def t116602 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116602_ok : checkTreeNode 12 85 11 [4,3,0,1,0,5,9,0,0,6,2] [10] [] t116602 = true := by
  decide +kernel
def t77461 : CertTree := (.branch false t116642 [(2,t116643),(4,t116644),(6,t116645),(7,t116646)])
theorem t77461_ok : checkTreeNode 12 85 10 [5,3,0,1,0,7,0,0,9,4,2] [] [] t77461 = true := by
  dsimp only [t77461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116642_ok,t116643_ok,t116644_ok,t116645_ok,t116646_ok]
  decide +kernel
def t77460 : CertTree := (.branch false t116637 [(2,t116638),(4,t116639),(6,t116640),(8,t116641)])
theorem t77460_ok : checkTreeNode 12 85 10 [5,3,0,1,0,7,0,9,0,4,2] [] [] t77460 = true := by
  dsimp only [t77460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116637_ok,t116638_ok,t116639_ok,t116640_ok,t116641_ok]
  decide +kernel
def t77459 : CertTree := (.branch false t116632 [(2,t116633),(4,t116634),(7,t116635),(8,t116636)])
theorem t77459_ok : checkTreeNode 12 85 10 [5,3,0,1,0,7,9,0,0,4,2] [] [] t77459 = true := by
  dsimp only [t77459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116632_ok,t116633_ok,t116634_ok,t116635_ok,t116636_ok]
  decide +kernel
def t77458 : CertTree := (.dual 9995 [(169,p 0xbaeb94730839441c834618828c2),(1017,p 0xbae990730739439c82c518820c2),(339,p 0x2e89e39cc)] [])
theorem t77458_ok : checkTreeNode 12 85 10 [5,3,0,1,9,7,0,0,0,4,2] [] [] t77458 = true := by
  decide +kernel
def t77457 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t77457_ok : checkTreeNode 12 85 10 [5,3,9,1,0,7,0,0,0,4,2] [] [] t77457 = true := by
  decide +kernel
def t77456 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77456_ok : checkTreeNode 12 85 10 [5,3,0,1,0,7,0,0,0,4,2] [9] [] t77456 = true := by
  decide +kernel
def t77455 : CertTree := (.branch false t116627 [(2,t116628),(4,t116629),(5,t116630),(7,t116631)])
theorem t77455_ok : checkTreeNode 12 85 10 [4,3,0,1,0,0,5,0,9,6,2] [] [] t77455 = true := by
  dsimp only [t77455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116627_ok,t116628_ok,t116629_ok,t116630_ok,t116631_ok]
  decide +kernel
def t77454 : CertTree := (.branch false t116622 [(2,t116623),(4,t116624),(5,t116625),(8,t116626)])
theorem t77454_ok : checkTreeNode 12 85 10 [4,3,0,1,0,0,5,9,0,6,2] [] [] t77454 = true := by
  dsimp only [t77454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116622_ok,t116623_ok,t116624_ok,t116625_ok,t116626_ok]
  decide +kernel
def t77453 : CertTree := (.branch false t116617 [(2,t116618),(4,t116619),(7,t116620),(8,t116621)])
theorem t77453_ok : checkTreeNode 12 85 10 [4,3,0,1,0,9,5,0,0,6,2] [] [] t77453 = true := by
  dsimp only [t77453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116617_ok,t116618_ok,t116619_ok,t116620_ok,t116621_ok]
  decide +kernel
def t77452 : CertTree := (.dual 8 [(1,p 0xbae520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t77452_ok : checkTreeNode 12 85 10 [4,3,0,1,9,0,5,0,0,6,2] [] [] t77452 = true := by
  decide +kernel
def t77451 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t77451_ok : checkTreeNode 12 85 10 [4,3,9,1,0,0,5,0,0,6,2] [] [] t77451 = true := by
  decide +kernel
def t77450 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77450_ok : checkTreeNode 12 85 10 [4,3,0,1,0,0,5,0,0,6,2] [9] [] t77450 = true := by
  decide +kernel
def t77449 : CertTree := (.branch false t116612 [(2,t116613),(4,t116614),(6,t116615),(7,t116616)])
theorem t77449_ok : checkTreeNode 12 85 10 [4,3,0,1,0,5,0,0,9,6,2] [] [] t77449 = true := by
  dsimp only [t77449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116612_ok,t116613_ok,t116614_ok,t116615_ok,t116616_ok]
  decide +kernel
def t77448 : CertTree := (.branch false t116607 [(2,t116608),(4,t116609),(6,t116610),(8,t116611)])
theorem t77448_ok : checkTreeNode 12 85 10 [4,3,0,1,0,5,0,9,0,6,2] [] [] t77448 = true := by
  dsimp only [t77448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116607_ok,t116608_ok,t116609_ok,t116610_ok,t116611_ok]
  decide +kernel
def t77447 : CertTree := (.branch false t116602 [(2,t116603),(4,t116604),(7,t116605),(8,t116606)])
theorem t77447_ok : checkTreeNode 12 85 10 [4,3,0,1,0,5,9,0,0,6,2] [] [] t77447 = true := by
  dsimp only [t77447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116602_ok,t116603_ok,t116604_ok,t116605_ok,t116606_ok]
  decide +kernel
def t77446 : CertTree := (.dual 9998 [(476,p 0xbaeb94730839441c834618830c2),(476,p 0xbae890730739439c834518820c2),(953,p 0xaa239ce)] [])
theorem t77446_ok : checkTreeNode 12 85 10 [4,3,0,1,9,5,0,0,0,6,2] [] [] t77446 = true := by
  decide +kernel
def t77445 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t77445_ok : checkTreeNode 12 85 10 [4,3,9,1,0,5,0,0,0,6,2] [] [] t77445 = true := by
  decide +kernel
def t77444 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77444_ok : checkTreeNode 12 85 10 [4,3,0,1,0,5,0,0,0,6,2] [9] [] t77444 = true := by
  decide +kernel
def t41951 : CertTree := (.branch false t77456 [(2,t77457),(4,t77458),(6,t77459),(7,t77460),(8,t77461)])
theorem t41951_ok : checkTreeNode 12 85 9 [5,3,0,1,0,7,0,0,0,4,2] [] [] t41951 = true := by
  dsimp only [t41951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77456_ok,t77457_ok,t77458_ok,t77459_ok,t77460_ok,t77461_ok]
  decide +kernel
def t41950 : CertTree := (.branch false t77450 [(2,t77451),(4,t77452),(5,t77453),(7,t77454),(8,t77455)])
theorem t41950_ok : checkTreeNode 12 85 9 [4,3,0,1,0,0,5,0,0,6,2] [] [] t41950 = true := by
  dsimp only [t41950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77450_ok,t77451_ok,t77452_ok,t77453_ok,t77454_ok,t77455_ok]
  decide +kernel
def t41949 : CertTree := (.branch false t77444 [(2,t77445),(4,t77446),(6,t77447),(7,t77448),(8,t77449)])
theorem t41949_ok : checkTreeNode 12 85 9 [4,3,0,1,0,5,0,0,0,6,2] [] [] t41949 = true := by
  dsimp only [t41949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77444_ok,t77445_ok,t77446_ok,t77447_ok,t77448_ok,t77449_ok]
  decide +kernel
def t20854 : CertTree := (.dual 8 [(1,p 0xbaa89e39482c518820c2),(1,p 0x318c)] [])
theorem t20854_ok : checkTreeNode 12 85 8 [5,3,0,1,0,0,0,0,7,4,2] [] [] t20854 = true := by
  decide +kernel
def t20853 : CertTree := (.dual 8 [(1,p 0x172d282a89e39482c518820c2),(1,p 0x318c)] [])
theorem t20853_ok : checkTreeNode 12 85 8 [5,3,0,1,0,0,0,7,0,4,2] [] [] t20853 = true := by
  decide +kernel
def t20852 : CertTree := (.dual 8 [(1,p 0x175ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t20852_ok : checkTreeNode 12 85 8 [5,3,0,1,0,0,7,0,0,4,2] [] [] t20852 = true := by
  decide +kernel
def t20851 : CertTree := (.advance 0 2 t41951)
theorem t20851_ok : checkTreeNode 12 85 8 [5,3,0,1,0,7,0,0,0,4,2] [] [] t20851 = true := by
  dsimp only [t20851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41951_ok]
  decide +kernel
def t20850 : CertTree := (.conflictDup 0 2 3 5)
theorem t20850_ok : checkTreeNode 12 85 8 [5,3,0,1,7,0,0,0,0,4,2] [] [] t20850 = true := by
  decide +kernel
def t20849 : CertTree := (.conflictDup 0 2 2 4)
theorem t20849_ok : checkTreeNode 12 85 8 [5,3,7,1,0,0,0,0,0,4,2] [] [] t20849 = true := by
  decide +kernel
def t20848 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t20848_ok : checkTreeNode 12 85 8 [5,3,0,1,0,0,0,0,0,4,2] [7] [] t20848 = true := by
  decide +kernel
def t20847 : CertTree := (.advance 9 11 t41950)
theorem t20847_ok : checkTreeNode 12 85 8 [4,3,0,1,0,0,5,0,0,6,2] [] [] t20847 = true := by
  dsimp only [t20847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41950_ok]
  decide +kernel
def t20846 : CertTree := (.advance 9 11 t41949)
theorem t20846_ok : checkTreeNode 12 85 8 [4,3,0,1,0,5,0,0,0,6,2] [] [] t20846 = true := by
  dsimp only [t20846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41949_ok]
  decide +kernel
def t9813 : CertTree := (.branch false t20848 [(2,t20849),(4,t20850),(5,t20851),(6,t20852),(7,t20853),(8,t20854)])
theorem t9813_ok : checkTreeNode 12 85 7 [5,3,0,1,0,0,0,0,0,4,2] [] [] t9813 = true := by
  dsimp only [t9813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20848_ok,t20849_ok,t20850_ok,t20851_ok,t20852_ok,t20853_ok,t20854_ok]
  decide +kernel
def t9812 : CertTree := (.dual 10002 [(1111,p 0xba679a314824418820c2),(556,p 0x9a279a314824418820c2),(1666,p 0x89e6962948),(1667,p 0x1e318c),(556,p 0x39ce)] [])
theorem t9812_ok : checkTreeNode 12 85 7 [4,3,0,1,0,0,0,0,5,6,2] [] [] t9812 = true := by
  decide +kernel
def t9811 : CertTree := (.dual 9998 [(83,p 0x2e5a922d482eba6494834618830c2),(84,p 0x2e5a922d482e9a2394834518828c2),(1166,p 0x2e5a922d482689e31482c418820c2),(750,p 0xb52879a294a)] [])
theorem t9811_ok : checkTreeNode 12 85 7 [4,3,0,1,0,0,0,6,5,0,2] [] [] t9811 = true := by
  decide +kernel
def t9810 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t9810_ok : checkTreeNode 12 85 7 [4,3,0,1,0,0,6,0,5,0,2] [] [] t9810 = true := by
  decide +kernel
def t9809 : CertTree := (.dual 10003 [(1429,p 0x2e5a925d320e61e39482c418820c2),(1428,p 0x5294)] [])
theorem t9809_ok : checkTreeNode 12 85 7 [4,3,0,1,0,6,0,0,5,0,2] [] [] t9809 = true := by
  decide +kernel
def t9808 : CertTree := (.conflictDup 0 2 3 5)
theorem t9808_ok : checkTreeNode 12 85 7 [4,3,0,1,6,0,0,0,5,0,2] [] [] t9808 = true := by
  decide +kernel
def t9807 : CertTree := (.conflictDup 0 2 2 4)
theorem t9807_ok : checkTreeNode 12 85 7 [4,3,6,1,0,0,0,0,5,0,2] [] [] t9807 = true := by
  decide +kernel
def t9806 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t9806_ok : checkTreeNode 12 85 7 [4,3,0,1,0,0,0,0,5,0,2] [6] [] t9806 = true := by
  decide +kernel
def t9805 : CertTree := (.advance 0 2 t20847)
theorem t9805_ok : checkTreeNode 12 85 7 [4,3,0,1,0,0,5,0,0,6,2] [] [] t9805 = true := by
  dsimp only [t9805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20847_ok]
  decide +kernel
def t9804 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t9804_ok : checkTreeNode 12 85 7 [4,3,0,1,0,0,5,0,6,0,2] [] [] t9804 = true := by
  decide +kernel
def t9803 : CertTree := (.dual 9999 [(833,p 0x2eb96940b49c9a241482c518828c2),(417,p 0x175c94a0896294824418820c2),(417,p 0xb528318c),(833,p 0x5294)] [])
theorem t9803_ok : checkTreeNode 12 85 7 [4,3,0,1,0,0,5,6,0,0,2] [] [] t9803 = true := by
  decide +kernel
def t9802 : CertTree := (.dual 10003 [(556,p 0x2ebae4a0e25061e394824418820c2),(1111,p 0x2eba64a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t9802_ok : checkTreeNode 12 85 7 [4,3,0,1,0,6,5,0,0,0,2] [] [] t9802 = true := by
  decide +kernel
def t9801 : CertTree := (.conflictDup 0 2 3 5)
theorem t9801_ok : checkTreeNode 12 85 7 [4,3,0,1,6,0,5,0,0,0,2] [] [] t9801 = true := by
  decide +kernel
def t9800 : CertTree := (.conflictDup 0 2 2 4)
theorem t9800_ok : checkTreeNode 12 85 7 [4,3,6,1,0,0,5,0,0,0,2] [] [] t9800 = true := by
  decide +kernel
def t9799 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t9799_ok : checkTreeNode 12 85 7 [4,3,0,1,0,0,5,0,0,0,2] [6] [] t9799 = true := by
  decide +kernel
def t9798 : CertTree := (.advance 0 2 t20846)
theorem t9798_ok : checkTreeNode 12 85 7 [4,3,0,1,0,5,0,0,0,6,2] [] [] t9798 = true := by
  dsimp only [t9798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20846_ok]
  decide +kernel
def t9797 : CertTree := (.dual 10003 [(1429,p 0x2e5a925d320e61e39482c418820c2),(1428,p 0x5294)] [])
theorem t9797_ok : checkTreeNode 12 85 7 [4,3,0,1,0,5,0,0,6,0,2] [] [] t9797 = true := by
  decide +kernel
def t9796 : CertTree := (.dual 10004 [(556,p 0x2eb96941728e622414834618830c2),(555,p 0x2eb96941320e61a314824418820c2),(1667,p 0x5294)] [])
theorem t9796_ok : checkTreeNode 12 85 7 [4,3,0,1,0,5,0,6,0,0,2] [] [] t9796 = true := by
  decide +kernel
def t9795 : CertTree := (.dual 10003 [(556,p 0x2ebae4a0e25061e394824418820c2),(1111,p 0x2eba64a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t9795_ok : checkTreeNode 12 85 7 [4,3,0,1,0,5,6,0,0,0,2] [] [] t9795 = true := by
  decide +kernel
def t9794 : CertTree := (.conflictDup 0 2 3 5)
theorem t9794_ok : checkTreeNode 12 85 7 [4,3,0,1,6,5,0,0,0,0,2] [] [] t9794 = true := by
  decide +kernel
def t9793 : CertTree := (.conflictDup 0 2 2 4)
theorem t9793_ok : checkTreeNode 12 85 7 [4,3,6,1,0,5,0,0,0,0,2] [] [] t9793 = true := by
  decide +kernel
def t9792 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t9792_ok : checkTreeNode 12 85 7 [4,3,0,1,0,5,0,0,0,0,2] [6] [] t9792 = true := by
  decide +kernel
def t3928 : CertTree := (.dual 10000 [(118,p 0x175d33c729068c310b),(947,p 0x174d13c62905883109),(414,p 0x113cf2c52904883107),(1775,p 0x89e68a5285),(415,p 0x1e68a5285)] [])
theorem t3928_ok : checkTreeNode 12 85 6 [0,3,0,1,0,0,0,0,5,4,2] [] [] t3928 = true := by
  decide +kernel
def t3927 : CertTree := (.dual 10003 [(455,p 0x2e5a5055144629058a3109),(454,p 0x2e5a504d144629058a3109),(455,p 0x2e5a504d14462904883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3927_ok : checkTreeNode 12 85 6 [0,3,0,1,0,0,0,5,0,4,2] [] [] t3927 = true := by
  decide +kernel
def t3926 : CertTree := (.dual 10000 [(577,p 0x2eb9683933c729058a3109),(385,p 0x2ea9283913c729058a3109),(384,p 0x2e99283913c72904883109),(2308,p 0x5)] [])
theorem t3926_ok : checkTreeNode 12 85 6 [0,3,0,1,0,0,5,0,0,4,2] [] [] t3926 = true := by
  decide +kernel
def t3925 : CertTree := (.dual 20 [(1,p 0x2eba641cc3c729058a3109),(1,p 0x2eba641cc3c72904883109),(1,p 0x2eba241cc3c72904883109),(4,p 0x5)] [])
theorem t3925_ok : checkTreeNode 12 85 6 [0,3,0,1,0,5,0,0,0,4,2] [] [] t3925 = true := by
  decide +kernel
def t3924 : CertTree := (.conflictDup 3 5 9 11)
theorem t3924_ok : checkTreeNode 12 85 6 [0,3,0,1,5,0,0,0,0,4,2] [] [] t3924 = true := by
  decide +kernel
def t3923 : CertTree := (.conflictDup 2 4 9 11)
theorem t3923_ok : checkTreeNode 12 85 6 [0,3,5,1,0,0,0,0,0,4,2] [] [] t3923 = true := by
  decide +kernel
def t3922 : CertTree := (.advance 9 11 t9813)
theorem t3922_ok : checkTreeNode 12 85 6 [5,3,0,1,0,0,0,0,0,4,2] [] [] t3922 = true := by
  dsimp only [t3922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9813_ok]
  decide +kernel
def t3921 : CertTree := (.dual 48 [(2,p 0x5d75d344729068a310b),(1,p 0x5d74d13c62905883109),(2,p 0x5d74513c62904883109),(3,p 0x5d144f3452903863107),(1,p 0x89e68a5285),(15,p 0x3)] [])
theorem t3921_ok : checkTreeNode 12 85 6 [0,3,0,1,0,0,0,0,0,4,2] [5] [] t3921 = true := by
  decide +kernel
def t3920 : CertTree := (.conflictDup 0 2 9 11)
theorem t3920_ok : checkTreeNode 12 85 6 [4,3,0,1,0,0,0,0,0,5,2] [] [] t3920 = true := by
  decide +kernel
def t3919 : CertTree := (.branch false t9806 [(2,t9807),(4,t9808),(5,t9809),(6,t9810),(7,t9811),(9,t9812)])
theorem t3919_ok : checkTreeNode 12 85 6 [4,3,0,1,0,0,0,0,5,0,2] [] [] t3919 = true := by
  dsimp only [t3919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9806_ok,t9807_ok,t9808_ok,t9809_ok,t9810_ok,t9811_ok,t9812_ok]
  decide +kernel
def t3918 : CertTree := (.dual 9997 [(588,p 0x5d72d282e9a2414834518828c2),(588,p 0x5d72d282689a31482c418820c2),(589,p 0xb528318c)] [])
theorem t3918_ok : checkTreeNode 12 85 6 [4,3,0,1,0,0,0,5,0,0,2] [] [] t3918 = true := by
  decide +kernel
def t3917 : CertTree := (.branch false t9799 [(2,t9800),(4,t9801),(5,t9802),(7,t9803),(8,t9804),(9,t9805)])
theorem t3917_ok : checkTreeNode 12 85 6 [4,3,0,1,0,0,5,0,0,0,2] [] [] t3917 = true := by
  dsimp only [t3917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9799_ok,t9800_ok,t9801_ok,t9802_ok,t9803_ok,t9804_ok,t9805_ok]
  decide +kernel
def t3916 : CertTree := (.branch false t9792 [(2,t9793),(4,t9794),(6,t9795),(7,t9796),(8,t9797),(9,t9798)])
theorem t3916_ok : checkTreeNode 12 85 6 [4,3,0,1,0,5,0,0,0,0,2] [] [] t3916 = true := by
  dsimp only [t3916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9792_ok,t9793_ok,t9794_ok,t9795_ok,t9796_ok,t9797_ok,t9798_ok]
  decide +kernel
def t3915 : CertTree := (.dual 10003 [(526,p 0x5d75d5448314398834518828c2),(527,p 0x5d75d344731439882c518828c2),(1579,p 0xba689e318c),(526,p 0x4a52)] [])
theorem t3915_ok : checkTreeNode 12 85 6 [4,3,0,1,5,0,0,0,0,0,2] [] [] t3915 = true := by
  decide +kernel
def t3914 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t3914_ok : checkTreeNode 12 85 6 [4,3,5,1,0,0,0,0,0,0,2] [] [] t3914 = true := by
  decide +kernel
def t3913 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t3913_ok : checkTreeNode 12 85 6 [4,3,0,1,0,0,0,0,0,0,2] [5] [] t3913 = true := by
  decide +kernel
def t1276 : CertTree := (.branch false t3921 [(0,t3922),(2,t3923),(4,t3924),(5,t3925),(6,t3926),(7,t3927),(8,t3928)])
theorem t1276_ok : checkTreeNode 12 85 5 [0,3,0,1,0,0,0,0,0,4,2] [] [] t1276 = true := by
  dsimp only [t1276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3921_ok,t3922_ok,t3923_ok,t3924_ok,t3925_ok,t3926_ok,t3927_ok,t3928_ok]
  decide +kernel
def t1275 : CertTree := (.dual 10003 [(714,p 0xb96a4974d13c72905883109),(715,p 0xb96a4974d13c62905883109),(357,p 0x5cb52479e58a5205),(714,p 0x3)] [])
theorem t1275_ok : checkTreeNode 12 85 5 [0,3,0,1,0,0,0,0,4,0,2] [] [] t1275 = true := by
  decide +kernel
def t1274 : CertTree := (.dual 10000 [(606,p 0xbae5a505d344829068a310b),(303,p 0xbae5a504d13462905883109),(303,p 0xbae5a504513462904883109),(303,p 0x2d4a0c6305),(455,p 0x16a503)] [])
theorem t1274_ok : checkTreeNode 12 85 5 [0,3,0,1,0,0,0,4,0,0,2] [] [] t1274 = true := by
  decide +kernel
def t1273 : CertTree := (.dual 10003 [(476,p 0xbaeb9683913c72905883109),(953,p 0xbaea9283913c72905883109),(1428,p 0x14a503)] [])
theorem t1273_ok : checkTreeNode 12 85 5 [0,3,0,1,0,0,4,0,0,0,2] [] [] t1273 = true := by
  decide +kernel
def t1272 : CertTree := (.dual 10003 [(1429,p 0xbaeba641cc3c72905883109),(1428,p 0x14a503)] [])
theorem t1272_ok : checkTreeNode 12 85 5 [0,3,0,1,0,4,0,0,0,0,2] [] [] t1272 = true := by
  decide +kernel
def t1271 : CertTree := (.dual 9999 [(217,p 0xbaebae990628831068c310d),(218,p 0xbaebae990628731068a310b),(579,p 0xbaebaa78e628731058a310b),(145,p 0x175d33cd18c50c6205),(145,p 0x175d13cd18c50c6205),(508,p 0x2d4a2278c6305),(145,p 0xb52878c6305)] [])
theorem t1271_ok : checkTreeNode 12 85 5 [0,3,0,1,4,0,0,0,0,0,2] [] [] t1271 = true := by
  decide +kernel
def t1270 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394818a30a510b),(1,p 0x5d75d344f18a40a5189),(2,p 0x2ebae8a278c5209),(3,p 0x2eba289e68a5207),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t1270_ok : checkTreeNode 12 85 5 [0,3,4,1,0,0,0,0,0,0,2] [] [] t1270 = true := by
  decide +kernel
def t1269 : CertTree := (.branch false t3913 [(2,t3914),(4,t3915),(5,t3916),(6,t3917),(7,t3918),(8,t3919),(9,t3920)])
theorem t1269_ok : checkTreeNode 12 85 5 [4,3,0,1,0,0,0,0,0,0,2] [] [] t1269 = true := by
  dsimp only [t1269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3913_ok,t3914_ok,t3915_ok,t3916_ok,t3917_ok,t3918_ok,t3919_ok,t3920_ok]
  decide +kernel
def t1268 : CertTree := (.dual 48 [(2,p 0x175d75d344729068a310b),(1,p 0x175d74d13c62905883109),(2,p 0x175d74513c62904883109),(3,p 0x175d144f3452903863107),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t1268_ok : checkTreeNode 12 85 5 [0,3,0,1,0,0,0,0,0,0,2] [4] [] t1268 = true := by
  decide +kernel
def t309 : CertTree := (.dual 10003 [(714,p 0x172d492e9a278e520b249),(715,p 0x172d492e9a278c520b249),(357,p 0x172d491e7962948145),(714,p 0x143)] [])
theorem t309_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,0,0,3,0,2] [] [] t309 = true := by
  decide +kernel
def t308 : CertTree := (.dual 10000 [(606,p 0x175cb4a0ba6890520d2cb),(303,p 0x175cb4a09a268c520b249),(303,p 0x175cb4a08a268c5209249),(303,p 0xb528318c145),(455,p 0x5a94143)] [])
theorem t308_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,0,3,0,0,2] [] [] t308 = true := by
  decide +kernel
def t307 : CertTree := (.dual 10003 [(476,p 0x175d72d072278e520b249),(953,p 0x175d525072278e520b249),(1428,p 0x5294143)] [])
theorem t307_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,3,0,0,0,2] [] [] t307 = true := by
  decide +kernel
def t306 : CertTree := (.dual 10003 [(1429,p 0x175d74c839878e520b249),(1428,p 0x5294143)] [])
theorem t306_ok : checkTreeNode 12 85 4 [0,0,0,1,0,3,0,0,0,0,2] [] [] t306 = true := by
  decide +kernel
def t305 : CertTree := (.dual 10003 [(81,p 0x175d75d320c50e620d34d),(651,p 0x175d75d320c50e620d2cb),(81,p 0x175d74d11cc50e620d2cb),(163,p 0x175d74d11cc50c620b249),(81,p 0x175d53cf1cc50c620b249),(163,p 0xb96948f3463143188145),(4552,p 0x3)] [])
theorem t305_ok : checkTreeNode 12 85 4 [0,0,0,1,3,0,0,0,0,0,2] [] [] t305 = true := by
  decide +kernel
def t304 : CertTree := (.dual 48 [(2,p 0x175d75d344729031462cb),(1,p 0x175d74d13c62902946249),(2,p 0xbaeba289e3148249),(3,p 0xbae8a279a29481c7),(1,p 0x2d4a2279a294a145),(15,p 0x3)] [])
theorem t304_ok : checkTreeNode 12 85 4 [0,0,3,1,0,0,0,0,0,0,2] [] [] t304 = true := by
  decide +kernel
def t303 : CertTree := (.branch false t1268 [(0,t1269),(2,t1270),(4,t1271),(5,t1272),(6,t1273),(7,t1274),(8,t1275),(9,t1276)])
theorem t303_ok : checkTreeNode 12 85 4 [0,3,0,1,0,0,0,0,0,0,2] [] [] t303 = true := by
  dsimp only [t303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1268_ok,t1269_ok,t1270_ok,t1271_ok,t1272_ok,t1273_ok,t1274_ok,t1275_ok,t1276_ok]
  decide +kernel
end Pure12L85
