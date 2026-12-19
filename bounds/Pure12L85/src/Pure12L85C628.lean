import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209933 : CertTree := (.conflictDup 4 7 7 9)
theorem t209933_ok : checkTreeNode 12 85 16 [2,1,0,9,10,4,8,15,7,6,5] [] [] t209933 = true := by
  decide +kernel
def t209932 : CertTree := (.conflictDup 0 3 8 11)
theorem t209932_ok : checkTreeNode 12 85 16 [2,1,15,9,10,4,8,0,7,6,5] [] [] t209932 = true := by
  decide +kernel
def t209931 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209931_ok : checkTreeNode 12 85 16 [2,1,0,9,10,4,8,0,7,6,5] [15] [] t209931 = true := by
  decide +kernel
def t207040 : CertTree := (.branch false t209931 [(2,t209932),(7,t209933)])
theorem t207040_ok : checkTreeNode 12 85 15 [2,1,0,9,10,4,8,0,7,6,5] [] [] t207040 = true := by
  dsimp only [t207040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209931_ok,t209932_ok,t209933_ok]
  decide +kernel
def t198569 : CertTree := (.advance 4 6 t207040)
theorem t198569_ok : checkTreeNode 12 85 14 [2,1,0,9,10,4,8,0,7,6,5] [] [] t198569 = true := by
  dsimp only [t198569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207040_ok]
  decide +kernel
def t198568 : CertTree := (.conflictDup 4 7 7 9)
theorem t198568_ok : checkTreeNode 12 85 14 [2,1,0,7,10,4,8,13,9,6,5] [] [] t198568 = true := by
  decide +kernel
def t198567 : CertTree := (.conflictDup 2 4 8 11)
theorem t198567_ok : checkTreeNode 12 85 14 [2,1,13,7,10,4,8,0,9,6,5] [] [] t198567 = true := by
  decide +kernel
def t198566 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198566_ok : checkTreeNode 12 85 14 [2,1,0,7,10,4,8,0,9,6,5] [13] [] t198566 = true := by
  decide +kernel
def t179613 : CertTree := (.advance 8 10 t198569)
theorem t179613_ok : checkTreeNode 12 85 13 [2,1,0,9,10,4,8,0,7,6,5] [] [] t179613 = true := by
  dsimp only [t179613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198569_ok]
  decide +kernel
def t179612 : CertTree := (.conflictDup 3 5 5 7)
theorem t179612_ok : checkTreeNode 12 85 13 [2,1,0,7,9,4,12,10,8,6,5] [] [] t179612 = true := by
  decide +kernel
def t179611 : CertTree := (.conflictDup 2 4 8 11)
theorem t179611_ok : checkTreeNode 12 85 13 [2,1,12,7,9,4,0,10,8,6,5] [] [] t179611 = true := by
  decide +kernel
def t179610 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179610_ok : checkTreeNode 12 85 13 [2,1,0,7,9,4,0,10,8,6,5] [12] [] t179610 = true := by
  decide +kernel
def t179609 : CertTree := (.branch false t198566 [(2,t198567),(7,t198568)])
theorem t179609_ok : checkTreeNode 12 85 13 [2,1,0,7,10,4,8,0,9,6,5] [] [] t179609 = true := by
  dsimp only [t179609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198566_ok,t198567_ok,t198568_ok]
  decide +kernel
def t179608 : CertTree := (.conflictDup 4 7 7 10)
theorem t179608_ok : checkTreeNode 12 85 13 [2,1,0,10,7,4,12,9,6,8,5] [] [] t179608 = true := by
  decide +kernel
def t179607 : CertTree := (.conflictDup 1 3 9 11)
theorem t179607_ok : checkTreeNode 12 85 13 [2,1,12,10,7,4,0,9,6,8,5] [] [] t179607 = true := by
  decide +kernel
def t179606 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179606_ok : checkTreeNode 12 85 13 [2,1,0,10,7,4,0,9,6,8,5] [12] [] t179606 = true := by
  decide +kernel
def t147239 : CertTree := (.advance 5 7 t179613)
theorem t147239_ok : checkTreeNode 12 85 12 [2,1,0,9,10,4,8,0,7,6,5] [] [] t147239 = true := by
  dsimp only [t147239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179613_ok]
  decide +kernel
def t147238 : CertTree := (.branch false t179610 [(2,t179611),(6,t179612)])
theorem t147238_ok : checkTreeNode 12 85 12 [2,1,0,7,9,4,0,10,8,6,5] [] [] t147238 = true := by
  dsimp only [t147238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179610_ok,t179611_ok,t179612_ok]
  decide +kernel
def t147237 : CertTree := (.advance 5 7 t179609)
theorem t147237_ok : checkTreeNode 12 85 12 [2,1,0,7,10,4,8,0,9,6,5] [] [] t147237 = true := by
  dsimp only [t147237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179609_ok]
  decide +kernel
def t147236 : CertTree := (.branch false t179606 [(2,t179607),(6,t179608)])
theorem t147236_ok : checkTreeNode 12 85 12 [2,1,0,10,7,4,0,9,6,8,5] [] [] t147236 = true := by
  dsimp only [t147236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179606_ok,t179607_ok,t179608_ok]
  decide +kernel
def t107643 : CertTree := (.conflictDup 6 8 8 11)
theorem t107643_ok : checkTreeNode 12 85 11 [2,1,0,9,0,4,8,10,7,6,5] [] [] t107643 = true := by
  decide +kernel
def t107642 : CertTree := (.advance 9 11 t147239)
theorem t107642_ok : checkTreeNode 12 85 11 [2,1,0,9,10,4,8,0,7,6,5] [] [] t107642 = true := by
  dsimp only [t107642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147239_ok]
  decide +kernel
def t107641 : CertTree := (.conflictDup 1 3 9 11)
theorem t107641_ok : checkTreeNode 12 85 11 [2,1,10,9,0,4,8,0,7,6,5] [] [] t107641 = true := by
  decide +kernel
def t107640 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107640_ok : checkTreeNode 12 85 11 [2,1,0,9,0,4,8,0,7,6,5] [10] [] t107640 = true := by
  decide +kernel
def t107639 : CertTree := (.conflictDup 4 7 7 10)
theorem t107639_ok : checkTreeNode 12 85 11 [2,1,0,0,8,4,10,9,7,6,5] [] [] t107639 = true := by
  decide +kernel
def t107638 : CertTree := (.conflictDup 3 5 8 11)
theorem t107638_ok : checkTreeNode 12 85 11 [2,1,0,10,8,4,0,9,7,6,5] [] [] t107638 = true := by
  decide +kernel
def t107637 : CertTree := (.conflictDup 1 3 9 11)
theorem t107637_ok : checkTreeNode 12 85 11 [2,1,10,0,8,4,0,9,7,6,5] [] [] t107637 = true := by
  decide +kernel
def t107636 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107636_ok : checkTreeNode 12 85 11 [2,1,0,0,8,4,0,9,7,6,5] [10] [] t107636 = true := by
  decide +kernel
def t107635 : CertTree := (.conflictDup 3 5 7 9)
theorem t107635_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,0,10,7,6,5] [] [] t107635 = true := by
  decide +kernel
def t107634 : CertTree := (.dual 10000 [(3333,p 0x4a101c318818c2),(3334,p 0x4210)] [])
theorem t107634_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,10,0,7,6,5] [] [] t107634 = true := by
  decide +kernel
def t107633 : CertTree := (.conflictDup 1 3 9 11)
theorem t107633_ok : checkTreeNode 12 85 11 [2,1,10,9,8,4,0,0,7,6,5] [] [] t107633 = true := by
  decide +kernel
def t107632 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107632_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,0,0,7,6,5] [10] [] t107632 = true := by
  decide +kernel
def t107631 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t107631_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,10,9,7,6,5] [] [] t107631 = true := by
  decide +kernel
def t107630 : CertTree := (.conflictDup 3 5 8 11)
theorem t107630_ok : checkTreeNode 12 85 11 [2,1,0,8,10,4,0,9,7,6,5] [] [] t107630 = true := by
  decide +kernel
def t107629 : CertTree := (.conflictDup 1 3 9 11)
theorem t107629_ok : checkTreeNode 12 85 11 [2,1,10,8,0,4,0,9,7,6,5] [] [] t107629 = true := by
  decide +kernel
def t107628 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107628_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,0,9,7,6,5] [10] [] t107628 = true := by
  decide +kernel
def t107627 : CertTree := (.conflictDup 5 7 8 10)
theorem t107627_ok : checkTreeNode 12 85 11 [2,1,0,0,9,4,10,7,8,6,5] [] [] t107627 = true := by
  decide +kernel
def t107626 : CertTree := (.conflictDup 3 5 8 11)
theorem t107626_ok : checkTreeNode 12 85 11 [2,1,0,10,9,4,0,7,8,6,5] [] [] t107626 = true := by
  decide +kernel
def t107625 : CertTree := (.conflictDup 1 3 9 11)
theorem t107625_ok : checkTreeNode 12 85 11 [2,1,10,0,9,4,0,7,8,6,5] [] [] t107625 = true := by
  decide +kernel
def t107624 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107624_ok : checkTreeNode 12 85 11 [2,1,0,0,9,4,0,7,8,6,5] [10] [] t107624 = true := by
  decide +kernel
def t107623 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107623_ok : checkTreeNode 12 85 11 [2,1,0,9,0,4,8,7,10,6,5] [] [] t107623 = true := by
  decide +kernel
def t107622 : CertTree := (.conflictDup 3 5 5 8)
theorem t107622_ok : checkTreeNode 12 85 11 [2,1,0,9,10,4,8,7,0,6,5] [] [] t107622 = true := by
  decide +kernel
def t107621 : CertTree := (.conflictDup 1 3 9 11)
theorem t107621_ok : checkTreeNode 12 85 11 [2,1,10,9,0,4,8,7,0,6,5] [] [] t107621 = true := by
  decide +kernel
def t107620 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107620_ok : checkTreeNode 12 85 11 [2,1,0,9,0,4,8,7,0,6,5] [10] [] t107620 = true := by
  decide +kernel
def t107619 : CertTree := (.conflictDup 4 7 7 10)
theorem t107619_ok : checkTreeNode 12 85 11 [2,1,0,0,8,4,10,7,9,6,5] [] [] t107619 = true := by
  decide +kernel
def t107618 : CertTree := (.conflictDup 3 6 7 10)
theorem t107618_ok : checkTreeNode 12 85 11 [2,1,0,10,8,4,0,7,9,6,5] [] [] t107618 = true := by
  decide +kernel
def t107617 : CertTree := (.conflictDup 1 3 9 11)
theorem t107617_ok : checkTreeNode 12 85 11 [2,1,10,0,8,4,0,7,9,6,5] [] [] t107617 = true := by
  decide +kernel
def t107616 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107616_ok : checkTreeNode 12 85 11 [2,1,0,0,8,4,0,7,9,6,5] [10] [] t107616 = true := by
  decide +kernel
def t107615 : CertTree := (.conflictDup 4 7 8 11)
theorem t107615_ok : checkTreeNode 12 85 11 [2,1,0,0,8,4,9,7,10,6,5] [] [] t107615 = true := by
  decide +kernel
def t107614 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107614_ok : checkTreeNode 12 85 11 [2,1,0,10,8,4,9,7,0,6,5] [] [] t107614 = true := by
  decide +kernel
def t107613 : CertTree := (.conflictDup 1 3 9 11)
theorem t107613_ok : checkTreeNode 12 85 11 [2,1,10,0,8,4,9,7,0,6,5] [] [] t107613 = true := by
  decide +kernel
def t107612 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107612_ok : checkTreeNode 12 85 11 [2,1,0,0,8,4,9,7,0,6,5] [10] [] t107612 = true := by
  decide +kernel
def t107611 : CertTree := (.conflictDup 3 6 8 11)
theorem t107611_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,0,7,10,6,5] [] [] t107611 = true := by
  decide +kernel
def t107610 : CertTree := (.conflictDup 3 5 6 8)
theorem t107610_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,10,7,0,6,5] [] [] t107610 = true := by
  decide +kernel
def t107609 : CertTree := (.conflictDup 1 3 9 11)
theorem t107609_ok : checkTreeNode 12 85 11 [2,1,10,9,8,4,0,7,0,6,5] [] [] t107609 = true := by
  decide +kernel
def t107608 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107608_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,0,7,0,6,5] [10] [] t107608 = true := by
  decide +kernel
def t107607 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t107607_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,10,7,9,6,5] [] [] t107607 = true := by
  decide +kernel
def t107606 : CertTree := (.conflictDup 3 6 7 10)
theorem t107606_ok : checkTreeNode 12 85 11 [2,1,0,8,10,4,0,7,9,6,5] [] [] t107606 = true := by
  decide +kernel
def t107605 : CertTree := (.conflictDup 1 3 9 11)
theorem t107605_ok : checkTreeNode 12 85 11 [2,1,10,8,0,4,0,7,9,6,5] [] [] t107605 = true := by
  decide +kernel
def t107604 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107604_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,0,7,9,6,5] [10] [] t107604 = true := by
  decide +kernel
def t107603 : CertTree := (.conflictDup 6 8 8 10)
theorem t107603_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,9,7,10,6,5] [] [] t107603 = true := by
  decide +kernel
def t107602 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107602_ok : checkTreeNode 12 85 11 [2,1,0,8,10,4,9,7,0,6,5] [] [] t107602 = true := by
  decide +kernel
def t107601 : CertTree := (.conflictDup 1 3 9 11)
theorem t107601_ok : checkTreeNode 12 85 11 [2,1,10,8,0,4,9,7,0,6,5] [] [] t107601 = true := by
  decide +kernel
def t107600 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107600_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,9,7,0,6,5] [10] [] t107600 = true := by
  decide +kernel
def t107599 : CertTree := (.conflictDup 3 6 8 11)
theorem t107599_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,0,7,10,6,5] [] [] t107599 = true := by
  decide +kernel
def t107598 : CertTree := (.conflictDup 3 5 6 8)
theorem t107598_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,10,7,0,6,5] [] [] t107598 = true := by
  decide +kernel
def t107597 : CertTree := (.conflictDup 1 3 9 11)
theorem t107597_ok : checkTreeNode 12 85 11 [2,1,10,8,9,4,0,7,0,6,5] [] [] t107597 = true := by
  decide +kernel
def t107596 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107596_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,0,7,0,6,5] [10] [] t107596 = true := by
  decide +kernel
def t107595 : CertTree := (.conflictDup 6 8 8 11)
theorem t107595_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,10,9,8,6,5] [] [] t107595 = true := by
  decide +kernel
def t107594 : CertTree := (.conflictDup 4 6 8 10)
theorem t107594_ok : checkTreeNode 12 85 11 [2,1,0,7,10,4,0,9,8,6,5] [] [] t107594 = true := by
  decide +kernel
def t107593 : CertTree := (.conflictDup 1 3 9 11)
theorem t107593_ok : checkTreeNode 12 85 11 [2,1,10,7,0,4,0,9,8,6,5] [] [] t107593 = true := by
  decide +kernel
def t107592 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107592_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,0,9,8,6,5] [10] [] t107592 = true := by
  decide +kernel
def t107591 : CertTree := (.conflictDup 6 8 8 11)
theorem t107591_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,9,10,8,6,5] [] [] t107591 = true := by
  decide +kernel
def t107590 : CertTree := (.conflictDup 4 6 8 10)
theorem t107590_ok : checkTreeNode 12 85 11 [2,1,0,7,10,4,9,0,8,6,5] [] [] t107590 = true := by
  decide +kernel
def t107589 : CertTree := (.conflictDup 1 3 9 11)
theorem t107589_ok : checkTreeNode 12 85 11 [2,1,10,7,0,4,9,0,8,6,5] [] [] t107589 = true := by
  decide +kernel
def t107588 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107588_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,9,0,8,6,5] [10] [] t107588 = true := by
  decide +kernel
def t107587 : CertTree := (.advance 9 11 t147238)
theorem t107587_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,0,10,8,6,5] [] [] t107587 = true := by
  dsimp only [t107587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147238_ok]
  decide +kernel
def t107586 : CertTree := (.conflictDup 5 7 8 10)
theorem t107586_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,10,0,8,6,5] [] [] t107586 = true := by
  decide +kernel
def t107585 : CertTree := (.conflictDup 1 3 9 11)
theorem t107585_ok : checkTreeNode 12 85 11 [2,1,10,7,9,4,0,0,8,6,5] [] [] t107585 = true := by
  decide +kernel
def t107584 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107584_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,0,0,8,6,5] [10] [] t107584 = true := by
  decide +kernel
def t107583 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t107583_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,10,8,9,6,5] [] [] t107583 = true := by
  decide +kernel
def t107582 : CertTree := (.conflictDup 3 5 7 9)
theorem t107582_ok : checkTreeNode 12 85 11 [2,1,0,7,10,4,0,8,9,6,5] [] [] t107582 = true := by
  decide +kernel
def t107581 : CertTree := (.conflictDup 1 3 9 11)
theorem t107581_ok : checkTreeNode 12 85 11 [2,1,10,7,0,4,0,8,9,6,5] [] [] t107581 = true := by
  decide +kernel
def t107580 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107580_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,0,8,9,6,5] [10] [] t107580 = true := by
  decide +kernel
def t107579 : CertTree := (.conflictDup 5 8 8 11)
theorem t107579_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,9,8,10,6,5] [] [] t107579 = true := by
  decide +kernel
def t107578 : CertTree := (.conflictDup 3 5 6 8)
theorem t107578_ok : checkTreeNode 12 85 11 [2,1,0,7,10,4,9,8,0,6,5] [] [] t107578 = true := by
  decide +kernel
def t107577 : CertTree := (.conflictDup 1 3 9 11)
theorem t107577_ok : checkTreeNode 12 85 11 [2,1,10,7,0,4,9,8,0,6,5] [] [] t107577 = true := by
  decide +kernel
def t107576 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107576_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,9,8,0,6,5] [10] [] t107576 = true := by
  decide +kernel
def t107575 : CertTree := (.conflictDup 3 5 8 10)
theorem t107575_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,0,8,10,6,5] [] [] t107575 = true := by
  decide +kernel
def t107574 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107574_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,10,8,0,6,5] [] [] t107574 = true := by
  decide +kernel
def t107573 : CertTree := (.conflictDup 1 3 9 11)
theorem t107573_ok : checkTreeNode 12 85 11 [2,1,10,7,9,4,0,8,0,6,5] [] [] t107573 = true := by
  decide +kernel
def t107572 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107572_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,0,8,0,6,5] [10] [] t107572 = true := by
  decide +kernel
def t107571 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t107571_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,8,10,9,6,5] [] [] t107571 = true := by
  decide +kernel
def t107570 : CertTree := (.advance 9 11 t147237)
theorem t107570_ok : checkTreeNode 12 85 11 [2,1,0,7,10,4,8,0,9,6,5] [] [] t107570 = true := by
  dsimp only [t107570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147237_ok]
  decide +kernel
def t107569 : CertTree := (.conflictDup 1 3 9 11)
theorem t107569_ok : checkTreeNode 12 85 11 [2,1,10,7,0,4,8,0,9,6,5] [] [] t107569 = true := by
  decide +kernel
def t107568 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107568_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,8,0,9,6,5] [10] [] t107568 = true := by
  decide +kernel
def t107567 : CertTree := (.conflictDup 5 8 8 11)
theorem t107567_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,8,9,10,6,5] [] [] t107567 = true := by
  decide +kernel
def t107566 : CertTree := (.conflictDup 3 5 6 8)
theorem t107566_ok : checkTreeNode 12 85 11 [2,1,0,7,10,4,8,9,0,6,5] [] [] t107566 = true := by
  decide +kernel
def t107565 : CertTree := (.conflictDup 1 3 9 11)
theorem t107565_ok : checkTreeNode 12 85 11 [2,1,10,7,0,4,8,9,0,6,5] [] [] t107565 = true := by
  decide +kernel
def t107564 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107564_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,8,9,0,6,5] [10] [] t107564 = true := by
  decide +kernel
def t107563 : CertTree := (.conflictDup 4 7 8 11)
theorem t107563_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,8,0,10,6,5] [] [] t107563 = true := by
  decide +kernel
def t107562 : CertTree := (.dual 10003 [(556,p 0x2e5a502d271693094944a483c718838c2),(277,p 0x2e4a5024418820c2),(1111,p 0x4a52)] [])
theorem t107562_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,8,10,0,6,5] [] [] t107562 = true := by
  decide +kernel
def t107561 : CertTree := (.conflictDup 1 3 9 11)
theorem t107561_ok : checkTreeNode 12 85 11 [2,1,10,7,9,4,8,0,0,6,5] [] [] t107561 = true := by
  decide +kernel
def t107560 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107560_ok : checkTreeNode 12 85 11 [2,1,0,7,9,4,8,0,0,6,5] [10] [] t107560 = true := by
  decide +kernel
def t107559 : CertTree := (.conflictDup 3 6 7 9)
theorem t107559_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,0,9,10,6,5] [] [] t107559 = true := by
  decide +kernel
def t107558 : CertTree := (.conflictDup 3 6 6 8)
theorem t107558_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,10,9,0,6,5] [] [] t107558 = true := by
  decide +kernel
def t107557 : CertTree := (.conflictDup 1 3 9 11)
theorem t107557_ok : checkTreeNode 12 85 11 [2,1,10,7,8,4,0,9,0,6,5] [] [] t107557 = true := by
  decide +kernel
def t107556 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107556_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,0,9,0,6,5] [10] [] t107556 = true := by
  decide +kernel
def t107555 : CertTree := (.conflictDup 4 7 8 11)
theorem t107555_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,9,0,10,6,5] [] [] t107555 = true := by
  decide +kernel
def t107554 : CertTree := (.conflictDup 3 6 6 8)
theorem t107554_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,9,10,0,6,5] [] [] t107554 = true := by
  decide +kernel
def t107553 : CertTree := (.conflictDup 1 3 9 11)
theorem t107553_ok : checkTreeNode 12 85 11 [2,1,10,7,8,4,9,0,0,6,5] [] [] t107553 = true := by
  decide +kernel
def t107552 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107552_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,9,0,0,6,5] [10] [] t107552 = true := by
  decide +kernel
def t107551 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107551_ok : checkTreeNode 12 85 11 [2,1,0,9,0,4,7,10,6,8,5] [] [] t107551 = true := by
  decide +kernel
def t107550 : CertTree := (.conflictDup 3 5 8 11)
theorem t107550_ok : checkTreeNode 12 85 11 [2,1,0,9,10,4,7,0,6,8,5] [] [] t107550 = true := by
  decide +kernel
def t107549 : CertTree := (.conflictDup 0 3 9 11)
theorem t107549_ok : checkTreeNode 12 85 11 [2,1,10,9,0,4,7,0,6,8,5] [] [] t107549 = true := by
  decide +kernel
def t107548 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107548_ok : checkTreeNode 12 85 11 [2,1,0,9,0,4,7,0,6,8,5] [10] [] t107548 = true := by
  decide +kernel
def t107547 : CertTree := (.conflictDup 6 8 8 11)
theorem t107547_ok : checkTreeNode 12 85 11 [2,1,0,0,7,4,10,9,6,8,5] [] [] t107547 = true := by
  decide +kernel
def t107546 : CertTree := (.advance 4 6 t147236)
theorem t107546_ok : checkTreeNode 12 85 11 [2,1,0,10,7,4,0,9,6,8,5] [] [] t107546 = true := by
  dsimp only [t107546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147236_ok]
  decide +kernel
def t107545 : CertTree := (.conflictDup 0 3 9 11)
theorem t107545_ok : checkTreeNode 12 85 11 [2,1,10,0,7,4,0,9,6,8,5] [] [] t107545 = true := by
  decide +kernel
def t107544 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107544_ok : checkTreeNode 12 85 11 [2,1,0,0,7,4,0,9,6,8,5] [10] [] t107544 = true := by
  decide +kernel
def t107543 : CertTree := (.conflictDup 3 5 7 9)
theorem t107543_ok : checkTreeNode 12 85 11 [2,1,0,9,7,4,0,10,6,8,5] [] [] t107543 = true := by
  decide +kernel
def t107542 : CertTree := (.conflictDup 5 7 8 10)
theorem t107542_ok : checkTreeNode 12 85 11 [2,1,0,9,7,4,10,0,6,8,5] [] [] t107542 = true := by
  decide +kernel
def t107541 : CertTree := (.conflictDup 0 3 9 11)
theorem t107541_ok : checkTreeNode 12 85 11 [2,1,10,9,7,4,0,0,6,8,5] [] [] t107541 = true := by
  decide +kernel
def t107540 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107540_ok : checkTreeNode 12 85 11 [2,1,0,9,7,4,0,0,6,8,5] [10] [] t107540 = true := by
  decide +kernel
def t69635 : CertTree := (.conflictDup 5 7 8 10)
theorem t69635_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,9,8,7,6,5] [] [] t69635 = true := by
  decide +kernel
def t69634 : CertTree := (.conflictDup 4 6 8 10)
theorem t69634_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,0,8,7,6,5] [] [] t69634 = true := by
  decide +kernel
def t69633 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69633_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,0,8,7,6,5] [] [] t69633 = true := by
  decide +kernel
def t69632 : CertTree := (.dual 10000 [(64,p 0x1320e61e68c41852082902),(1082,p 0x1320e61e68a41842082102),(128,p 0x1120e61e58841842082102),(382,p 0x111ce61a2908),(382,p 0x1ce71a2108),(64,p 0x739c314a),(382,p 0x739c294a)] [])
theorem t69632_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,0,8,7,6,5] [] [] t69632 = true := by
  decide +kernel
def t69631 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t69631_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,0,8,7,6,5] [9] [] t69631 = true := by
  decide +kernel
def t69630 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t69630_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,8,9,7,6,5] [] [] t69630 = true := by
  decide +kernel
def t69629 : CertTree := (.conflictDup 4 6 8 10)
theorem t69629_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,8,0,7,6,5] [] [] t69629 = true := by
  decide +kernel
def t69628 : CertTree := (.branch false t107640 [(2,t107641),(4,t107642),(7,t107643)])
theorem t69628_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,8,0,7,6,5] [] [] t69628 = true := by
  dsimp only [t69628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107640_ok,t107641_ok,t107642_ok,t107643_ok]
  decide +kernel
def t69627 : CertTree := (.conflictDup 0 3 5 7)
theorem t69627_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,8,0,7,6,5] [] [] t69627 = true := by
  decide +kernel
def t69626 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t69626_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,8,0,7,6,5] [9] [] t69626 = true := by
  decide +kernel
def t69625 : CertTree := (.branch false t107636 [(2,t107637),(3,t107638),(6,t107639)])
theorem t69625_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,0,9,7,6,5] [] [] t69625 = true := by
  dsimp only [t69625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107636_ok,t107637_ok,t107638_ok,t107639_ok]
  decide +kernel
def t69624 : CertTree := (.conflictDup 5 7 8 10)
theorem t69624_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,9,0,7,6,5] [] [] t69624 = true := by
  decide +kernel
def t69623 : CertTree := (.branch false t107632 [(2,t107633),(6,t107634),(7,t107635)])
theorem t69623_ok : checkTreeNode 12 85 10 [2,1,0,9,8,4,0,0,7,6,5] [] [] t69623 = true := by
  dsimp only [t69623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107632_ok,t107633_ok,t107634_ok,t107635_ok]
  decide +kernel
def t69622 : CertTree := (.conflictDup 0 3 4 6)
theorem t69622_ok : checkTreeNode 12 85 10 [2,1,9,0,8,4,0,0,7,6,5] [] [] t69622 = true := by
  decide +kernel
def t69621 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69621_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,0,0,7,6,5] [9] [] t69621 = true := by
  decide +kernel
def t69620 : CertTree := (.branch false t107628 [(2,t107629),(4,t107630),(6,t107631)])
theorem t69620_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,9,7,6,5] [] [] t69620 = true := by
  dsimp only [t69620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107628_ok,t107629_ok,t107630_ok,t107631_ok]
  decide +kernel
def t69619 : CertTree := (.conflictDup 5 7 8 10)
theorem t69619_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,9,0,7,6,5] [] [] t69619 = true := by
  decide +kernel
def t69618 : CertTree := (.conflictDup 4 6 8 10)
theorem t69618_ok : checkTreeNode 12 85 10 [2,1,0,8,9,4,0,0,7,6,5] [] [] t69618 = true := by
  decide +kernel
def t69617 : CertTree := (.conflictDup 1 4 8 11)
theorem t69617_ok : checkTreeNode 12 85 10 [2,1,9,8,0,4,0,0,7,6,5] [] [] t69617 = true := by
  decide +kernel
def t69616 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69616_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,0,7,6,5] [9] [] t69616 = true := by
  decide +kernel
def t69615 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t69615_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,9,7,8,6,5] [] [] t69615 = true := by
  decide +kernel
def t69614 : CertTree := (.branch false t107624 [(2,t107625),(3,t107626),(6,t107627)])
theorem t69614_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,0,7,8,6,5] [] [] t69614 = true := by
  dsimp only [t69614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107624_ok,t107625_ok,t107626_ok,t107627_ok]
  decide +kernel
def t69613 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69613_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,0,7,8,6,5] [] [] t69613 = true := by
  decide +kernel
def t69612 : CertTree := (.dual 10000 [(64,p 0x1320e61e68c41852082902),(1082,p 0x1320e61e68a41842082102),(128,p 0x1120e61e58841842082102),(382,p 0x111ce61a2908),(382,p 0x1ce71a2108),(64,p 0x739c314a),(382,p 0x739c294a)] [])
theorem t69612_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,0,7,8,6,5] [] [] t69612 = true := by
  decide +kernel
def t69611 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t69611_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,0,7,8,6,5] [9] [] t69611 = true := by
  decide +kernel
def t69610 : CertTree := (.conflictDup 6 8 8 10)
theorem t69610_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,8,7,9,6,5] [] [] t69610 = true := by
  decide +kernel
def t69609 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(2,p 0xa92940b1c318818c2),(1,p 0x1294891c318818c2)] [])
theorem t69609_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,8,7,0,6,5] [] [] t69609 = true := by
  decide +kernel
def t69608 : CertTree := (.branch false t107620 [(2,t107621),(4,t107622),(8,t107623)])
theorem t69608_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,8,7,0,6,5] [] [] t69608 = true := by
  dsimp only [t69608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107620_ok,t107621_ok,t107622_ok,t107623_ok]
  decide +kernel
def t69607 : CertTree := (.conflictDup 0 3 5 7)
theorem t69607_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,8,7,0,6,5] [] [] t69607 = true := by
  decide +kernel
def t69606 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t69606_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,8,7,0,6,5] [9] [] t69606 = true := by
  decide +kernel
def t69605 : CertTree := (.branch false t107616 [(2,t107617),(3,t107618),(6,t107619)])
theorem t69605_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,0,7,9,6,5] [] [] t69605 = true := by
  dsimp only [t69605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107616_ok,t107617_ok,t107618_ok,t107619_ok]
  decide +kernel
def t69604 : CertTree := (.branch false t107612 [(2,t107613),(3,t107614),(8,t107615)])
theorem t69604_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,9,7,0,6,5] [] [] t69604 = true := by
  dsimp only [t69604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107612_ok,t107613_ok,t107614_ok,t107615_ok]
  decide +kernel
def t69603 : CertTree := (.branch false t107608 [(2,t107609),(6,t107610),(8,t107611)])
theorem t69603_ok : checkTreeNode 12 85 10 [2,1,0,9,8,4,0,7,0,6,5] [] [] t69603 = true := by
  dsimp only [t69603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107608_ok,t107609_ok,t107610_ok,t107611_ok]
  decide +kernel
def t69602 : CertTree := (.conflictDup 0 3 4 6)
theorem t69602_ok : checkTreeNode 12 85 10 [2,1,9,0,8,4,0,7,0,6,5] [] [] t69602 = true := by
  decide +kernel
def t69601 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69601_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,0,7,0,6,5] [9] [] t69601 = true := by
  decide +kernel
def t69600 : CertTree := (.branch false t107604 [(2,t107605),(4,t107606),(6,t107607)])
theorem t69600_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,7,9,6,5] [] [] t69600 = true := by
  dsimp only [t69600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107604_ok,t107605_ok,t107606_ok,t107607_ok]
  decide +kernel
def t69599 : CertTree := (.branch false t107600 [(2,t107601),(4,t107602),(8,t107603)])
theorem t69599_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,9,7,0,6,5] [] [] t69599 = true := by
  dsimp only [t69599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107600_ok,t107601_ok,t107602_ok,t107603_ok]
  decide +kernel
def t69598 : CertTree := (.branch false t107596 [(2,t107597),(6,t107598),(8,t107599)])
theorem t69598_ok : checkTreeNode 12 85 10 [2,1,0,8,9,4,0,7,0,6,5] [] [] t69598 = true := by
  dsimp only [t69598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107596_ok,t107597_ok,t107598_ok,t107599_ok]
  decide +kernel
def t69597 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t69597_ok : checkTreeNode 12 85 10 [2,1,9,8,0,4,0,7,0,6,5] [] [] t69597 = true := by
  decide +kernel
def t69596 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69596_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,7,0,6,5] [9] [] t69596 = true := by
  decide +kernel
def t69595 : CertTree := (.branch false t107592 [(2,t107593),(4,t107594),(6,t107595)])
theorem t69595_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,9,8,6,5] [] [] t69595 = true := by
  dsimp only [t69595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107592_ok,t107593_ok,t107594_ok,t107595_ok]
  decide +kernel
def t69594 : CertTree := (.branch false t107588 [(2,t107589),(4,t107590),(7,t107591)])
theorem t69594_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,9,0,8,6,5] [] [] t69594 = true := by
  dsimp only [t69594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107588_ok,t107589_ok,t107590_ok,t107591_ok]
  decide +kernel
def t69593 : CertTree := (.branch false t107584 [(2,t107585),(6,t107586),(7,t107587)])
theorem t69593_ok : checkTreeNode 12 85 10 [2,1,0,7,9,4,0,0,8,6,5] [] [] t69593 = true := by
  dsimp only [t69593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107584_ok,t107585_ok,t107586_ok,t107587_ok]
  decide +kernel
def t69592 : CertTree := (.conflictDup 0 4 8 11)
theorem t69592_ok : checkTreeNode 12 85 10 [2,1,9,7,0,4,0,0,8,6,5] [] [] t69592 = true := by
  decide +kernel
def t69591 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69591_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,0,8,6,5] [9] [] t69591 = true := by
  decide +kernel
def t69590 : CertTree := (.branch false t107580 [(2,t107581),(4,t107582),(6,t107583)])
theorem t69590_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,8,9,6,5] [] [] t69590 = true := by
  dsimp only [t69590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107580_ok,t107581_ok,t107582_ok,t107583_ok]
  decide +kernel
def t69589 : CertTree := (.branch false t107576 [(2,t107577),(4,t107578),(8,t107579)])
theorem t69589_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,9,8,0,6,5] [] [] t69589 = true := by
  dsimp only [t69589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107576_ok,t107577_ok,t107578_ok,t107579_ok]
  decide +kernel
def t69588 : CertTree := (.branch false t107572 [(2,t107573),(6,t107574),(8,t107575)])
theorem t69588_ok : checkTreeNode 12 85 10 [2,1,0,7,9,4,0,8,0,6,5] [] [] t69588 = true := by
  dsimp only [t69588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107572_ok,t107573_ok,t107574_ok,t107575_ok]
  decide +kernel
def t69587 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t69587_ok : checkTreeNode 12 85 10 [2,1,9,7,0,4,0,8,0,6,5] [] [] t69587 = true := by
  decide +kernel
def t69586 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69586_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,8,0,6,5] [9] [] t69586 = true := by
  decide +kernel
def t69585 : CertTree := (.branch false t107568 [(2,t107569),(4,t107570),(7,t107571)])
theorem t69585_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,8,0,9,6,5] [] [] t69585 = true := by
  dsimp only [t69585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107568_ok,t107569_ok,t107570_ok,t107571_ok]
  decide +kernel
def t69584 : CertTree := (.branch false t107564 [(2,t107565),(4,t107566),(8,t107567)])
theorem t69584_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,8,9,0,6,5] [] [] t69584 = true := by
  dsimp only [t69584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107564_ok,t107565_ok,t107566_ok,t107567_ok]
  decide +kernel
def t69583 : CertTree := (.branch false t107560 [(2,t107561),(7,t107562),(8,t107563)])
theorem t69583_ok : checkTreeNode 12 85 10 [2,1,0,7,9,4,8,0,0,6,5] [] [] t69583 = true := by
  dsimp only [t69583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107560_ok,t107561_ok,t107562_ok,t107563_ok]
  decide +kernel
def t69582 : CertTree := (.conflictDup 0 3 5 7)
theorem t69582_ok : checkTreeNode 12 85 10 [2,1,9,7,0,4,8,0,0,6,5] [] [] t69582 = true := by
  decide +kernel
def t69581 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69581_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,8,0,0,6,5] [9] [] t69581 = true := by
  decide +kernel
def t69580 : CertTree := (.conflictDup 3 5 8 10)
theorem t69580_ok : checkTreeNode 12 85 10 [2,1,0,7,8,4,0,0,9,6,5] [] [] t69580 = true := by
  decide +kernel
def t69579 : CertTree := (.branch false t107556 [(2,t107557),(6,t107558),(8,t107559)])
theorem t69579_ok : checkTreeNode 12 85 10 [2,1,0,7,8,4,0,9,0,6,5] [] [] t69579 = true := by
  dsimp only [t69579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107556_ok,t107557_ok,t107558_ok,t107559_ok]
  decide +kernel
def t69578 : CertTree := (.branch false t107552 [(2,t107553),(7,t107554),(8,t107555)])
theorem t69578_ok : checkTreeNode 12 85 10 [2,1,0,7,8,4,9,0,0,6,5] [] [] t69578 = true := by
  dsimp only [t69578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107552_ok,t107553_ok,t107554_ok,t107555_ok]
  decide +kernel
def t69577 : CertTree := (.conflictDup 0 3 4 6)
theorem t69577_ok : checkTreeNode 12 85 10 [2,1,9,7,8,4,0,0,0,6,5] [] [] t69577 = true := by
  decide +kernel
def t69576 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t69576_ok : checkTreeNode 12 85 10 [2,1,0,7,8,4,0,0,0,6,5] [9] [] t69576 = true := by
  decide +kernel
def t69575 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69575_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,9,6,7,5] [] [] t69575 = true := by
  decide +kernel
def t69574 : CertTree := (.conflictDup 5 7 8 10)
theorem t69574_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,9,0,6,7,5] [] [] t69574 = true := by
  decide +kernel
def t69573 : CertTree := (.conflictDup 4 6 8 10)
theorem t69573_ok : checkTreeNode 12 85 10 [2,1,0,8,9,4,0,0,6,7,5] [] [] t69573 = true := by
  decide +kernel
def t69572 : CertTree := (.conflictDup 0 3 9 11)
theorem t69572_ok : checkTreeNode 12 85 10 [2,1,9,8,0,4,0,0,6,7,5] [] [] t69572 = true := by
  decide +kernel
def t69571 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69571_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,0,6,7,5] [9] [] t69571 = true := by
  decide +kernel
def t69570 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t69570_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,7,9,6,8,5] [] [] t69570 = true := by
  decide +kernel
def t69569 : CertTree := (.conflictDup 4 6 9 11)
theorem t69569_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,7,0,6,8,5] [] [] t69569 = true := by
  decide +kernel
def t69568 : CertTree := (.branch false t107548 [(2,t107549),(4,t107550),(7,t107551)])
theorem t69568_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,7,0,6,8,5] [] [] t69568 = true := by
  dsimp only [t69568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107548_ok,t107549_ok,t107550_ok,t107551_ok]
  decide +kernel
def t69567 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e68a41842082102),(3,p 0x162108),(1,p 0x294a)] [])
theorem t69567_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,7,0,6,8,5] [] [] t69567 = true := by
  decide +kernel
def t69566 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t69566_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,7,0,6,8,5] [9] [] t69566 = true := by
  decide +kernel
def t69565 : CertTree := (.branch false t107544 [(2,t107545),(3,t107546),(6,t107547)])
theorem t69565_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,0,9,6,8,5] [] [] t69565 = true := by
  dsimp only [t69565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107544_ok,t107545_ok,t107546_ok,t107547_ok]
  decide +kernel
def t69564 : CertTree := (.conflictDup 5 7 9 11)
theorem t69564_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,9,0,6,8,5] [] [] t69564 = true := by
  decide +kernel
def t69563 : CertTree := (.branch false t107540 [(2,t107541),(6,t107542),(7,t107543)])
theorem t69563_ok : checkTreeNode 12 85 10 [2,1,0,9,7,4,0,0,6,8,5] [] [] t69563 = true := by
  dsimp only [t69563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107540_ok,t107541_ok,t107542_ok,t107543_ok]
  decide +kernel
def t69562 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t69562_ok : checkTreeNode 12 85 10 [2,1,9,0,7,4,0,0,6,8,5] [] [] t69562 = true := by
  decide +kernel
def t69561 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69561_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,0,0,6,8,5] [9] [] t69561 = true := by
  decide +kernel
def t69560 : CertTree := (.conflictDup 7 9 9 11)
theorem t69560_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,0,8,6,9,5] [] [] t69560 = true := by
  decide +kernel
def t69559 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t69559_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,9,8,6,0,5] [] [] t69559 = true := by
  decide +kernel
def t69558 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t69558_ok : checkTreeNode 12 85 10 [2,1,0,9,7,4,0,8,6,0,5] [] [] t69558 = true := by
  decide +kernel
def t69557 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t69557_ok : checkTreeNode 12 85 10 [2,1,9,0,7,4,0,8,6,0,5] [] [] t69557 = true := by
  decide +kernel
def t69556 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t69556_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,0,8,6,0,5] [9] [] t69556 = true := by
  decide +kernel
def t69555 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69555_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,9,6,8,5] [] [] t69555 = true := by
  decide +kernel
def t69554 : CertTree := (.conflictDup 5 7 9 11)
theorem t69554_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,9,0,6,8,5] [] [] t69554 = true := by
  decide +kernel
def t69553 : CertTree := (.conflictDup 4 6 9 11)
theorem t69553_ok : checkTreeNode 12 85 10 [2,1,0,7,9,4,0,0,6,8,5] [] [] t69553 = true := by
  decide +kernel
def t69552 : CertTree := (.conflictDup 0 4 8 11)
theorem t69552_ok : checkTreeNode 12 85 10 [2,1,9,7,0,4,0,0,6,8,5] [] [] t69552 = true := by
  decide +kernel
def t69551 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69551_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,0,6,8,5] [9] [] t69551 = true := by
  decide +kernel
def t37293 : CertTree := (.branch false t69631 [(2,t69632),(3,t69633),(4,t69634),(6,t69635)])
theorem t37293_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,8,7,6,5] [] [] t37293 = true := by
  dsimp only [t37293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69631_ok,t69632_ok,t69633_ok,t69634_ok,t69635_ok]
  decide +kernel
def t37292 : CertTree := (.branch false t69626 [(2,t69627),(3,t69628),(4,t69629),(7,t69630)])
theorem t37292_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,8,0,7,6,5] [] [] t37292 = true := by
  dsimp only [t37292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69626_ok,t69627_ok,t69628_ok,t69629_ok,t69630_ok]
  decide +kernel
def t37291 : CertTree := (.branch false t69621 [(2,t69622),(3,t69623),(6,t69624),(7,t69625)])
theorem t37291_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,0,0,7,6,5] [] [] t37291 = true := by
  dsimp only [t37291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69621_ok,t69622_ok,t69623_ok,t69624_ok,t69625_ok]
  decide +kernel
def t37290 : CertTree := (.branch false t69616 [(2,t69617),(4,t69618),(6,t69619),(7,t69620)])
theorem t37290_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,0,0,7,6,5] [] [] t37290 = true := by
  dsimp only [t37290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69616_ok,t69617_ok,t69618_ok,t69619_ok,t69620_ok]
  decide +kernel
def t37289 : CertTree := (.conflictDup 0 3 9 11)
theorem t37289_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,0,0,7,6,5] [] [] t37289 = true := by
  decide +kernel
def t37288 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37288_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,0,7,6,5] [8] [] t37288 = true := by
  decide +kernel
def t37287 : CertTree := (.branch false t69611 [(2,t69612),(3,t69613),(4,t69614),(6,t69615)])
theorem t37287_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,7,8,6,5] [] [] t37287 = true := by
  dsimp only [t37287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69611_ok,t69612_ok,t69613_ok,t69614_ok,t69615_ok]
  decide +kernel
def t37286 : CertTree := (.branch false t69606 [(2,t69607),(3,t69608),(4,t69609),(8,t69610)])
theorem t37286_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,8,7,0,6,5] [] [] t37286 = true := by
  dsimp only [t37286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69606_ok,t69607_ok,t69608_ok,t69609_ok,t69610_ok]
  decide +kernel
def t37285 : CertTree := (.branch false t69601 [(2,t69602),(3,t69603),(6,t69604),(8,t69605)])
theorem t37285_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,0,7,0,6,5] [] [] t37285 = true := by
  dsimp only [t37285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69601_ok,t69602_ok,t69603_ok,t69604_ok,t69605_ok]
  decide +kernel
def t37284 : CertTree := (.branch false t69596 [(2,t69597),(4,t69598),(6,t69599),(8,t69600)])
theorem t37284_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,0,7,0,6,5] [] [] t37284 = true := by
  dsimp only [t37284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69596_ok,t69597_ok,t69598_ok,t69599_ok,t69600_ok]
  decide +kernel
def t37283 : CertTree := (.conflictDup 0 3 9 11)
theorem t37283_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,0,7,0,6,5] [] [] t37283 = true := by
  decide +kernel
def t37282 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37282_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,7,0,6,5] [8] [] t37282 = true := by
  decide +kernel
def t37281 : CertTree := (.branch false t69591 [(2,t69592),(4,t69593),(6,t69594),(7,t69595)])
theorem t37281_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,0,8,6,5] [] [] t37281 = true := by
  dsimp only [t37281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69591_ok,t69592_ok,t69593_ok,t69594_ok,t69595_ok]
  decide +kernel
def t37280 : CertTree := (.branch false t69586 [(2,t69587),(4,t69588),(6,t69589),(8,t69590)])
theorem t37280_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,8,0,6,5] [] [] t37280 = true := by
  dsimp only [t37280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69586_ok,t69587_ok,t69588_ok,t69589_ok,t69590_ok]
  decide +kernel
def t37279 : CertTree := (.branch false t69581 [(2,t69582),(4,t69583),(7,t69584),(8,t69585)])
theorem t37279_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,8,0,0,6,5] [] [] t37279 = true := by
  dsimp only [t37279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69581_ok,t69582_ok,t69583_ok,t69584_ok,t69585_ok]
  decide +kernel
def t37278 : CertTree := (.branch false t69576 [(2,t69577),(6,t69578),(7,t69579),(8,t69580)])
theorem t37278_ok : checkTreeNode 12 85 9 [2,1,0,7,8,4,0,0,0,6,5] [] [] t37278 = true := by
  dsimp only [t37278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69576_ok,t69577_ok,t69578_ok,t69579_ok,t69580_ok]
  decide +kernel
def t37277 : CertTree := (.conflictDup 0 3 9 11)
theorem t37277_ok : checkTreeNode 12 85 9 [2,1,8,7,0,4,0,0,0,6,5] [] [] t37277 = true := by
  decide +kernel
def t37276 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37276_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,0,0,6,5] [8] [] t37276 = true := by
  decide +kernel
def t37275 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37275_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,8,6,7,5] [] [] t37275 = true := by
  decide +kernel
def t37274 : CertTree := (.conflictDup 5 7 9 11)
theorem t37274_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,8,0,6,7,5] [] [] t37274 = true := by
  decide +kernel
def t37273 : CertTree := (.conflictDup 4 6 9 11)
theorem t37273_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,0,0,6,7,5] [] [] t37273 = true := by
  decide +kernel
def t37272 : CertTree := (.branch false t69571 [(2,t69572),(4,t69573),(6,t69574),(7,t69575)])
theorem t37272_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,0,0,6,7,5] [] [] t37272 = true := by
  dsimp only [t37272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69571_ok,t69572_ok,t69573_ok,t69574_ok,t69575_ok]
  decide +kernel
def t37271 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t37271_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,0,0,6,7,5] [] [] t37271 = true := by
  decide +kernel
def t37270 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37270_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,0,6,7,5] [8] [] t37270 = true := by
  decide +kernel
def t37269 : CertTree := (.branch false t69566 [(2,t69567),(3,t69568),(4,t69569),(7,t69570)])
theorem t37269_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,7,0,6,8,5] [] [] t37269 = true := by
  dsimp only [t37269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69566_ok,t69567_ok,t69568_ok,t69569_ok,t69570_ok]
  decide +kernel
def t37268 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t37268_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,7,8,6,0,5] [] [] t37268 = true := by
  decide +kernel
def t37267 : CertTree := (.dual 10003 [(115,p 0x172d492e5a0e2d061682933c718838c2),(345,p 0x172d492e5a0e29061282913c718838c2),(1034,p 0x5cb524990838b1c318818c2)] [])
theorem t37267_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,7,0,6,0,5] [] [] t37267 = true := by
  decide +kernel
def t37266 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t37266_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,7,0,6,0,5] [] [] t37266 = true := by
  decide +kernel
def t37265 : CertTree := (.conflictDup 0 3 5 7)
theorem t37265_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,7,0,6,0,5] [] [] t37265 = true := by
  decide +kernel
def t37264 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t37264_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,7,0,6,0,5] [8] [] t37264 = true := by
  decide +kernel
def t37263 : CertTree := (.branch false t69561 [(2,t69562),(3,t69563),(6,t69564),(7,t69565)])
theorem t37263_ok : checkTreeNode 12 85 9 [2,1,0,0,7,4,0,0,6,8,5] [] [] t37263 = true := by
  dsimp only [t37263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69561_ok,t69562_ok,t69563_ok,t69564_ok,t69565_ok]
  decide +kernel
def t37262 : CertTree := (.branch false t69556 [(2,t69557),(3,t69558),(6,t69559),(9,t69560)])
theorem t37262_ok : checkTreeNode 12 85 9 [2,1,0,0,7,4,0,8,6,0,5] [] [] t37262 = true := by
  dsimp only [t37262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69556_ok,t69557_ok,t69558_ok,t69559_ok,t69560_ok]
  decide +kernel
def t37261 : CertTree := (.dual 10003 [(115,p 0x172d492e5a0e2d061682933c718838c2),(345,p 0x172d492e5a0e29061282913c718838c2),(1034,p 0x5cb524990838b1c318818c2)] [])
theorem t37261_ok : checkTreeNode 12 85 9 [2,1,0,0,7,4,8,0,6,0,5] [] [] t37261 = true := by
  decide +kernel
def t37260 : CertTree := (.dual 10000 [(556,p 0x172d492eb94730939441c834618830c2),(277,p 0x172d492e992730739439c834618830c2)] [])
theorem t37260_ok : checkTreeNode 12 85 9 [2,1,0,8,7,4,0,0,6,0,5] [] [] t37260 = true := by
  decide +kernel
def t37259 : CertTree := (.conflictDup 0 3 4 6)
theorem t37259_ok : checkTreeNode 12 85 9 [2,1,8,0,7,4,0,0,6,0,5] [] [] t37259 = true := by
  decide +kernel
def t37258 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t37258_ok : checkTreeNode 12 85 9 [2,1,0,0,7,4,0,0,6,0,5] [8] [] t37258 = true := by
  decide +kernel
def t37257 : CertTree := (.branch false t69551 [(2,t69552),(4,t69553),(6,t69554),(7,t69555)])
theorem t37257_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,0,6,8,5] [] [] t37257 = true := by
  dsimp only [t37257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69551_ok,t69552_ok,t69553_ok,t69554_ok,t69555_ok]
  decide +kernel
def t37256 : CertTree := (.dual 9997 [(208,p 0x172d4916a41728e626414834618830c2),(834,p 0x172d4916a41320e61e314824418820c2),(416,p 0x172d4916a41120e61e314824418820c2),(625,p 0xa528294a)] [])
theorem t37256_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,8,6,0,5] [] [] t37256 = true := by
  decide +kernel
def t37255 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t37255_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,8,0,6,0,5] [] [] t37255 = true := by
  decide +kernel
def t37254 : CertTree := (.dual 10000 [(556,p 0x172d492eb94730939441c834618830c2),(277,p 0x172d492e992730739439c834618830c2)] [])
theorem t37254_ok : checkTreeNode 12 85 9 [2,1,0,7,8,4,0,0,6,0,5] [] [] t37254 = true := by
  decide +kernel
def t37253 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t37253_ok : checkTreeNode 12 85 9 [2,1,8,7,0,4,0,0,6,0,5] [] [] t37253 = true := by
  decide +kernel
def t37252 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t37252_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,0,6,0,5] [8] [] t37252 = true := by
  decide +kernel
def t18762 : CertTree := (.branch false t37288 [(2,t37289),(3,t37290),(4,t37291),(6,t37292),(7,t37293)])
theorem t18762_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,0,7,6,5] [] [] t18762 = true := by
  dsimp only [t18762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37288_ok,t37289_ok,t37290_ok,t37291_ok,t37292_ok,t37293_ok]
  decide +kernel
def t18761 : CertTree := (.branch false t37282 [(2,t37283),(3,t37284),(4,t37285),(6,t37286),(8,t37287)])
theorem t18761_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,7,0,6,5] [] [] t18761 = true := by
  dsimp only [t18761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37282_ok,t37283_ok,t37284_ok,t37285_ok,t37286_ok,t37287_ok]
  decide +kernel
def t18760 : CertTree := (.conflictDup 5 7 9 11)
theorem t18760_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,7,0,0,6,5] [] [] t18760 = true := by
  decide +kernel
def t18759 : CertTree := (.conflictDup 4 6 9 11)
theorem t18759_ok : checkTreeNode 12 85 8 [2,1,0,0,7,4,0,0,0,6,5] [] [] t18759 = true := by
  decide +kernel
def t18758 : CertTree := (.branch false t37276 [(2,t37277),(4,t37278),(6,t37279),(7,t37280),(8,t37281)])
theorem t18758_ok : checkTreeNode 12 85 8 [2,1,0,7,0,4,0,0,0,6,5] [] [] t18758 = true := by
  dsimp only [t18758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37276_ok,t37277_ok,t37278_ok,t37279_ok,t37280_ok,t37281_ok]
  decide +kernel
def t18757 : CertTree := (.dual 1 [(1,p 0x4d11ce7162108)] [])
theorem t18757_ok : checkTreeNode 12 85 8 [2,1,7,0,0,4,0,0,0,6,5] [] [] t18757 = true := by
  decide +kernel
def t18756 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t18756_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,0,0,6,5] [7] [] t18756 = true := by
  decide +kernel
def t18755 : CertTree := (.branch false t37270 [(2,t37271),(3,t37272),(4,t37273),(6,t37274),(7,t37275)])
theorem t18755_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,0,6,7,5] [] [] t18755 = true := by
  dsimp only [t18755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37270_ok,t37271_ok,t37272_ok,t37273_ok,t37274_ok,t37275_ok]
  decide +kernel
def t18754 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3cd24418820c2)] [])
theorem t18754_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,7,6,0,5] [] [] t18754 = true := by
  decide +kernel
def t18753 : CertTree := (.branch false t37264 [(2,t37265),(3,t37266),(4,t37267),(7,t37268),(9,t37269)])
theorem t18753_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,7,0,6,0,5] [] [] t18753 = true := by
  dsimp only [t18753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37264_ok,t37265_ok,t37266_ok,t37267_ok,t37268_ok,t37269_ok]
  decide +kernel
def t18752 : CertTree := (.branch false t37258 [(2,t37259),(3,t37260),(6,t37261),(7,t37262),(9,t37263)])
theorem t18752_ok : checkTreeNode 12 85 8 [2,1,0,0,7,4,0,0,6,0,5] [] [] t18752 = true := by
  dsimp only [t18752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37258_ok,t37259_ok,t37260_ok,t37261_ok,t37262_ok,t37263_ok]
  decide +kernel
def t18751 : CertTree := (.branch false t37252 [(2,t37253),(4,t37254),(6,t37255),(7,t37256),(9,t37257)])
theorem t18751_ok : checkTreeNode 12 85 8 [2,1,0,7,0,4,0,0,6,0,5] [] [] t18751 = true := by
  dsimp only [t18751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37252_ok,t37253_ok,t37254_ok,t37255_ok,t37256_ok,t37257_ok]
  decide +kernel
def t18750 : CertTree := (.dual 10002 [(118,p 0x2e5a925d728e62678c41862083102),(60,p 0x2e5a925d324e62278c41862083102),(118,p 0x2e5a925d324e61e68a41842082102),(769,p 0x2e5a925d320e61e68a41842082102),(118,p 0x2e5a9255320e61e58841842082102),(888,p 0x2e529244f1ce61a2108)] [])
theorem t18750_ok : checkTreeNode 12 85 8 [2,1,7,0,0,4,0,0,6,0,5] [] [] t18750 = true := by
  decide +kernel
def t18749 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t18749_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,0,6,0,5] [7] [] t18749 = true := by
  decide +kernel
def t8741 : CertTree := (.dual 10000 [(370,p 0x5d754941c89e68a41852082102),(371,p 0x5d74c941c79e58a41852082102),(864,p 0x5d74c941c79e58841842082102),(123,p 0x5d344841c7962108),(1235,p 0x174d121071e294a),(123,p 0x5d321081a294a),(124,p 0x5494a4294a),(123,p 0xa528294a)] [])
theorem t8741_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,4,0,0,0,5] [] [] t8741 = true := by
  decide +kernel
def t8740 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t8740_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,0,0,5] [6] [] t8740 = true := by
  decide +kernel
def t8723 : CertTree := (.branch false t18756 [(2,t18757),(3,t18758),(4,t18759),(6,t18760),(7,t18761),(8,t18762)])
theorem t8723_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,0,6,5] [] [] t8723 = true := by
  dsimp only [t8723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18756_ok,t18757_ok,t18758_ok,t18759_ok,t18760_ok,t18761_ok,t18762_ok]
  decide +kernel
def t8722 : CertTree := (.branch false t18749 [(2,t18750),(3,t18751),(4,t18752),(6,t18753),(7,t18754),(9,t18755)])
theorem t8722_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,6,0,5] [] [] t8722 = true := by
  dsimp only [t8722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18749_ok,t18750_ok,t18751_ok,t18752_ok,t18753_ok,t18754_ok,t18755_ok]
  decide +kernel
end Pure12L85
