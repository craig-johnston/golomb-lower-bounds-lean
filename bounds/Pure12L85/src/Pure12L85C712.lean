import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207533 : CertTree := (.conflictDup 4 7 7 11)
theorem t207533_ok : checkTreeNode 12 85 15 [4,1,0,9,8,3,14,7,6,10,2] [] [] t207533 = true := by
  decide +kernel
def t207532 : CertTree := (.conflictDup 2 4 7 10)
theorem t207532_ok : checkTreeNode 12 85 15 [4,1,14,9,8,3,0,7,6,10,2] [] [] t207532 = true := by
  decide +kernel
def t207531 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207531_ok : checkTreeNode 12 85 15 [4,1,0,9,8,3,0,7,6,10,2] [14] [] t207531 = true := by
  decide +kernel
def t200540 : CertTree := (.branch false t207531 [(2,t207532),(6,t207533)])
theorem t200540_ok : checkTreeNode 12 85 14 [4,1,0,9,8,3,0,7,6,10,2] [] [] t200540 = true := by
  dsimp only [t200540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207531_ok,t207532_ok,t207533_ok]
  decide +kernel
def t200539 : CertTree := (.conflictDup 4 7 7 10)
theorem t200539_ok : checkTreeNode 12 85 14 [4,1,0,12,7,3,13,8,6,9,2] [] [] t200539 = true := by
  decide +kernel
def t200538 : CertTree := (.conflictDup 2 4 7 11)
theorem t200538_ok : checkTreeNode 12 85 14 [4,1,13,12,7,3,0,8,6,9,2] [] [] t200538 = true := by
  decide +kernel
def t200537 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200537_ok : checkTreeNode 12 85 14 [4,1,0,12,7,3,0,8,6,9,2] [13] [] t200537 = true := by
  decide +kernel
def t184329 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t184329_ok : checkTreeNode 12 85 13 [4,1,0,10,0,3,8,12,6,7,2] [] [] t184329 = true := by
  decide +kernel
def t184328 : CertTree := (.conflictDup 4 6 8 11)
theorem t184328_ok : checkTreeNode 12 85 13 [4,1,0,10,12,3,8,0,6,7,2] [] [] t184328 = true := by
  decide +kernel
def t184327 : CertTree := (.conflictDup 1 3 8 10)
theorem t184327_ok : checkTreeNode 12 85 13 [4,1,12,10,0,3,8,0,6,7,2] [] [] t184327 = true := by
  decide +kernel
def t184326 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184326_ok : checkTreeNode 12 85 13 [4,1,0,10,0,3,8,0,6,7,2] [12] [] t184326 = true := by
  decide +kernel
def t184325 : CertTree := (.conflictDup 5 7 8 11)
theorem t184325_ok : checkTreeNode 12 85 13 [4,1,0,8,11,3,12,10,6,7,2] [] [] t184325 = true := by
  decide +kernel
def t184324 : CertTree := (.conflictDup 1 3 8 10)
theorem t184324_ok : checkTreeNode 12 85 13 [4,1,12,8,11,3,0,10,6,7,2] [] [] t184324 = true := by
  decide +kernel
def t184323 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184323_ok : checkTreeNode 12 85 13 [4,1,0,8,11,3,0,10,6,7,2] [12] [] t184323 = true := by
  decide +kernel
def t184322 : CertTree := (.advance 7 9 t200540)
theorem t184322_ok : checkTreeNode 12 85 13 [4,1,0,9,8,3,0,7,6,10,2] [] [] t184322 = true := by
  dsimp only [t184322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200540_ok]
  decide +kernel
def t184321 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t184321_ok : checkTreeNode 12 85 13 [4,1,0,8,0,3,7,12,6,9,2] [] [] t184321 = true := by
  decide +kernel
def t184320 : CertTree := (.conflictDup 4 6 8 10)
theorem t184320_ok : checkTreeNode 12 85 13 [4,1,0,8,12,3,7,0,6,9,2] [] [] t184320 = true := by
  decide +kernel
def t184319 : CertTree := (.conflictDup 0 3 8 11)
theorem t184319_ok : checkTreeNode 12 85 13 [4,1,12,8,0,3,7,0,6,9,2] [] [] t184319 = true := by
  decide +kernel
def t184318 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184318_ok : checkTreeNode 12 85 13 [4,1,0,8,0,3,7,0,6,9,2] [12] [] t184318 = true := by
  decide +kernel
def t184317 : CertTree := (.conflictDup 5 7 8 10)
theorem t184317_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,12,8,6,9,2] [] [] t184317 = true := by
  decide +kernel
def t184316 : CertTree := (.branch false t200537 [(2,t200538),(6,t200539)])
theorem t184316_ok : checkTreeNode 12 85 13 [4,1,0,12,7,3,0,8,6,9,2] [] [] t184316 = true := by
  dsimp only [t184316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200537_ok,t200538_ok,t200539_ok]
  decide +kernel
def t184315 : CertTree := (.conflictDup 0 3 8 11)
theorem t184315_ok : checkTreeNode 12 85 13 [4,1,12,0,7,3,0,8,6,9,2] [] [] t184315 = true := by
  decide +kernel
def t184314 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184314_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,0,8,6,9,2] [12] [] t184314 = true := by
  decide +kernel
def t154787 : CertTree := (.branch false t184326 [(2,t184327),(4,t184328),(7,t184329)])
theorem t154787_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,8,0,6,7,2] [] [] t154787 = true := by
  dsimp only [t154787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184326_ok,t184327_ok,t184328_ok,t184329_ok]
  decide +kernel
def t154786 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t154786_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,11,10,6,7,2] [] [] t154786 = true := by
  decide +kernel
def t154785 : CertTree := (.branch false t184323 [(2,t184324),(6,t184325)])
theorem t154785_ok : checkTreeNode 12 85 12 [4,1,0,8,11,3,0,10,6,7,2] [] [] t154785 = true := by
  dsimp only [t154785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184323_ok,t184324_ok,t184325_ok]
  decide +kernel
def t154784 : CertTree := (.conflictDup 0 3 7 9)
theorem t154784_ok : checkTreeNode 12 85 12 [4,1,11,8,0,3,0,10,6,7,2] [] [] t154784 = true := by
  decide +kernel
def t154783 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154783_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,0,10,6,7,2] [11] [] t154783 = true := by
  decide +kernel
def t154782 : CertTree := (.advance 9 11 t184322)
theorem t154782_ok : checkTreeNode 12 85 12 [4,1,0,9,8,3,0,7,6,10,2] [] [] t154782 = true := by
  dsimp only [t154782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184322_ok]
  decide +kernel
def t154781 : CertTree := (.branch false t184318 [(2,t184319),(4,t184320),(7,t184321)])
theorem t154781_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,7,0,6,9,2] [] [] t154781 = true := by
  dsimp only [t154781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184318_ok,t184319_ok,t184320_ok,t184321_ok]
  decide +kernel
def t154780 : CertTree := (.branch false t184314 [(2,t184315),(3,t184316),(6,t184317)])
theorem t154780_ok : checkTreeNode 12 85 12 [4,1,0,0,7,3,0,8,6,9,2] [] [] t154780 = true := by
  dsimp only [t154780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184314_ok,t184315_ok,t184316_ok,t184317_ok]
  decide +kernel
def t154779 : CertTree := (.conflictDup 5 7 8 10)
theorem t154779_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,11,9,6,8,2] [] [] t154779 = true := by
  decide +kernel
def t154778 : CertTree := (.conflictDup 4 6 8 10)
theorem t154778_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,0,9,6,8,2] [] [] t154778 = true := by
  decide +kernel
def t154777 : CertTree := (.conflictDup 0 3 8 11)
theorem t154777_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,0,9,6,8,2] [] [] t154777 = true := by
  decide +kernel
def t154776 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154776_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,0,9,6,8,2] [11] [] t154776 = true := by
  decide +kernel
def t154775 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154775_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,9,11,6,8,2] [] [] t154775 = true := by
  decide +kernel
def t154774 : CertTree := (.conflictDup 4 6 8 10)
theorem t154774_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,9,0,6,8,2] [] [] t154774 = true := by
  decide +kernel
def t154773 : CertTree := (.conflictDup 0 3 8 11)
theorem t154773_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,9,0,6,8,2] [] [] t154773 = true := by
  decide +kernel
def t154772 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154772_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,9,0,6,8,2] [11] [] t154772 = true := by
  decide +kernel
def t114817 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t114817_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,8,10,6,7,2] [] [] t114817 = true := by
  decide +kernel
def t114816 : CertTree := (.conflictDup 4 6 8 10)
theorem t114816_ok : checkTreeNode 12 85 11 [4,1,0,0,10,3,8,0,6,7,2] [] [] t114816 = true := by
  decide +kernel
def t114815 : CertTree := (.advance 5 7 t154787)
theorem t114815_ok : checkTreeNode 12 85 11 [4,1,0,10,0,3,8,0,6,7,2] [] [] t114815 = true := by
  dsimp only [t114815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154787_ok]
  decide +kernel
def t114814 : CertTree := (.conflictDup 0 3 8 11)
theorem t114814_ok : checkTreeNode 12 85 11 [4,1,10,0,0,3,8,0,6,7,2] [] [] t114814 = true := by
  decide +kernel
def t114813 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t114813_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,8,0,6,7,2] [10] [] t114813 = true := by
  decide +kernel
def t114812 : CertTree := (.branch false t154783 [(2,t154784),(4,t154785),(6,t154786)])
theorem t114812_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,0,10,6,7,2] [] [] t114812 = true := by
  dsimp only [t114812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154783_ok,t154784_ok,t154785_ok,t154786_ok]
  decide +kernel
def t114811 : CertTree := (.conflictDup 5 7 8 10)
theorem t114811_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,10,0,6,7,2] [] [] t114811 = true := by
  decide +kernel
def t114810 : CertTree := (.conflictDup 4 6 8 10)
theorem t114810_ok : checkTreeNode 12 85 11 [4,1,0,8,10,3,0,0,6,7,2] [] [] t114810 = true := by
  decide +kernel
def t114809 : CertTree := (.conflictDup 0 3 8 11)
theorem t114809_ok : checkTreeNode 12 85 11 [4,1,10,8,0,3,0,0,6,7,2] [] [] t114809 = true := by
  decide +kernel
def t114808 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114808_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,0,0,6,7,2] [10] [] t114808 = true := by
  decide +kernel
def t114807 : CertTree := (.advance 4 6 t154782)
theorem t114807_ok : checkTreeNode 12 85 11 [4,1,0,9,8,3,0,7,6,10,2] [] [] t114807 = true := by
  dsimp only [t114807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154782_ok]
  decide +kernel
def t114806 : CertTree := (.conflictDup 5 7 7 9)
theorem t114806_ok : checkTreeNode 12 85 11 [4,1,0,9,8,3,10,7,6,0,2] [] [] t114806 = true := by
  decide +kernel
def t114805 : CertTree := (.conflictDup 1 3 4 6)
theorem t114805_ok : checkTreeNode 12 85 11 [4,1,10,9,8,3,0,7,6,0,2] [] [] t114805 = true := by
  decide +kernel
def t114804 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t114804_ok : checkTreeNode 12 85 11 [4,1,0,9,8,3,0,7,6,0,2] [10] [] t114804 = true := by
  decide +kernel
def t114803 : CertTree := (.conflictDup 4 6 9 11)
theorem t114803_ok : checkTreeNode 12 85 11 [4,1,0,8,9,3,0,7,6,10,2] [] [] t114803 = true := by
  decide +kernel
def t114802 : CertTree := (.conflictDup 5 7 7 9)
theorem t114802_ok : checkTreeNode 12 85 11 [4,1,0,8,9,3,10,7,6,0,2] [] [] t114802 = true := by
  decide +kernel
def t114801 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t114801_ok : checkTreeNode 12 85 11 [4,1,10,8,9,3,0,7,6,0,2] [] [] t114801 = true := by
  decide +kernel
def t114800 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t114800_ok : checkTreeNode 12 85 11 [4,1,0,8,9,3,0,7,6,0,2] [10] [] t114800 = true := by
  decide +kernel
def t114799 : CertTree := (.advance 9 11 t154781)
theorem t114799_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,7,0,6,9,2] [] [] t114799 = true := by
  dsimp only [t114799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154781_ok]
  decide +kernel
def t114798 : CertTree := (.advance 9 11 t154780)
theorem t114798_ok : checkTreeNode 12 85 11 [4,1,0,0,7,3,0,8,6,9,2] [] [] t114798 = true := by
  dsimp only [t114798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154780_ok]
  decide +kernel
def t114797 : CertTree := (.branch false t154776 [(2,t154777),(4,t154778),(6,t154779)])
theorem t114797_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,0,9,6,8,2] [] [] t114797 = true := by
  dsimp only [t114797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154776_ok,t154777_ok,t154778_ok,t154779_ok]
  decide +kernel
def t114796 : CertTree := (.branch false t154772 [(2,t154773),(4,t154774),(7,t154775)])
theorem t114796_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,9,0,6,8,2] [] [] t114796 = true := by
  dsimp only [t114796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154772_ok,t154773_ok,t154774_ok,t154775_ok]
  decide +kernel
def t114795 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114795_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,10,8,6,9,2] [] [] t114795 = true := by
  decide +kernel
def t114794 : CertTree := (.conflictDup 3 5 8 11)
theorem t114794_ok : checkTreeNode 12 85 11 [4,1,0,7,10,3,0,8,6,9,2] [] [] t114794 = true := by
  decide +kernel
def t114793 : CertTree := (.conflictDup 1 3 9 11)
theorem t114793_ok : checkTreeNode 12 85 11 [4,1,10,7,0,3,0,8,6,9,2] [] [] t114793 = true := by
  decide +kernel
def t114792 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114792_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,0,8,6,9,2] [10] [] t114792 = true := by
  decide +kernel
def t114791 : CertTree := (.conflictDup 4 6 9 11)
theorem t114791_ok : checkTreeNode 12 85 11 [4,1,0,7,9,3,0,8,6,10,2] [] [] t114791 = true := by
  decide +kernel
def t114790 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t114790_ok : checkTreeNode 12 85 11 [4,1,0,7,9,3,10,8,6,0,2] [] [] t114790 = true := by
  decide +kernel
def t114789 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t114789_ok : checkTreeNode 12 85 11 [4,1,10,7,9,3,0,8,6,0,2] [] [] t114789 = true := by
  decide +kernel
def t114788 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t114788_ok : checkTreeNode 12 85 11 [4,1,0,7,9,3,0,8,6,0,2] [10] [] t114788 = true := by
  decide +kernel
def t75648 : CertTree := (.branch false t114813 [(2,t114814),(3,t114815),(4,t114816),(7,t114817)])
theorem t75648_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,8,0,6,7,2] [] [] t75648 = true := by
  dsimp only [t75648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114813_ok,t114814_ok,t114815_ok,t114816_ok,t114817_ok]
  decide +kernel
def t75647 : CertTree := (.branch false t114808 [(2,t114809),(4,t114810),(6,t114811),(7,t114812)])
theorem t75647_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,0,0,6,7,2] [] [] t75647 = true := by
  dsimp only [t75647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114808_ok,t114809_ok,t114810_ok,t114811_ok,t114812_ok]
  decide +kernel
def t75646 : CertTree := (.conflictDup 4 6 9 11)
theorem t75646_ok : checkTreeNode 12 85 10 [4,1,0,0,8,3,0,7,6,9,2] [] [] t75646 = true := by
  decide +kernel
def t75645 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75645_ok : checkTreeNode 12 85 10 [4,1,0,0,8,3,9,7,6,0,2] [] [] t75645 = true := by
  decide +kernel
def t75644 : CertTree := (.branch false t114804 [(2,t114805),(6,t114806),(9,t114807)])
theorem t75644_ok : checkTreeNode 12 85 10 [4,1,0,9,8,3,0,7,6,0,2] [] [] t75644 = true := by
  dsimp only [t75644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114804_ok,t114805_ok,t114806_ok,t114807_ok]
  decide +kernel
def t75643 : CertTree := (.dual 10001 [(625,p 0xb96a48b520992730839468c41862082902),(938,p 0x5a944473982108),(2187,p 0x16a50739c2108)] [])
theorem t75643_ok : checkTreeNode 12 85 10 [4,1,9,0,8,3,0,7,6,0,2] [] [] t75643 = true := by
  decide +kernel
def t75642 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75642_ok : checkTreeNode 12 85 10 [4,1,0,0,8,3,0,7,6,0,2] [9] [] t75642 = true := by
  decide +kernel
def t75641 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75641_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,0,7,6,9,2] [] [] t75641 = true := by
  decide +kernel
def t75640 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75640_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,9,7,6,0,2] [] [] t75640 = true := by
  decide +kernel
def t75639 : CertTree := (.branch false t114800 [(2,t114801),(6,t114802),(9,t114803)])
theorem t75639_ok : checkTreeNode 12 85 10 [4,1,0,8,9,3,0,7,6,0,2] [] [] t75639 = true := by
  dsimp only [t75639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114800_ok,t114801_ok,t114802_ok,t114803_ok]
  decide +kernel
def t75638 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t75638_ok : checkTreeNode 12 85 10 [4,1,9,8,0,3,0,7,6,0,2] [] [] t75638 = true := by
  decide +kernel
def t75637 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75637_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,0,7,6,0,2] [9] [] t75637 = true := by
  decide +kernel
def t75636 : CertTree := (.advance 5 7 t114799)
theorem t75636_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,7,0,6,9,2] [] [] t75636 = true := by
  dsimp only [t75636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114799_ok]
  decide +kernel
def t75635 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75635_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,7,9,6,0,2] [] [] t75635 = true := by
  decide +kernel
def t75634 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75634_ok : checkTreeNode 12 85 10 [4,1,0,8,9,3,7,0,6,0,2] [] [] t75634 = true := by
  decide +kernel
def t75633 : CertTree := (.conflictDup 1 3 5 7)
theorem t75633_ok : checkTreeNode 12 85 10 [4,1,9,8,0,3,7,0,6,0,2] [] [] t75633 = true := by
  decide +kernel
def t75632 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75632_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,7,0,6,0,2] [9] [] t75632 = true := by
  decide +kernel
def t75631 : CertTree := (.advance 4 6 t114798)
theorem t75631_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,0,8,6,9,2] [] [] t75631 = true := by
  dsimp only [t75631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114798_ok]
  decide +kernel
def t75630 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75630_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,9,8,6,0,2] [] [] t75630 = true := by
  decide +kernel
def t75629 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75629_ok : checkTreeNode 12 85 10 [4,1,0,9,7,3,0,8,6,0,2] [] [] t75629 = true := by
  decide +kernel
def t75628 : CertTree := (.conflictDup 0 3 7 9)
theorem t75628_ok : checkTreeNode 12 85 10 [4,1,9,0,7,3,0,8,6,0,2] [] [] t75628 = true := by
  decide +kernel
def t75627 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75627_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,0,8,6,0,2] [9] [] t75627 = true := by
  decide +kernel
def t75626 : CertTree := (.conflictDup 3 5 8 10)
theorem t75626_ok : checkTreeNode 12 85 10 [4,1,0,8,7,3,0,0,6,9,2] [] [] t75626 = true := by
  decide +kernel
def t75625 : CertTree := (.conflictDup 3 5 7 9)
theorem t75625_ok : checkTreeNode 12 85 10 [4,1,0,8,7,3,0,9,6,0,2] [] [] t75625 = true := by
  decide +kernel
def t75624 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75624_ok : checkTreeNode 12 85 10 [4,1,0,8,7,3,9,0,6,0,2] [] [] t75624 = true := by
  decide +kernel
def t75623 : CertTree := (.conflictDup 1 3 4 6)
theorem t75623_ok : checkTreeNode 12 85 10 [4,1,9,8,7,3,0,0,6,0,2] [] [] t75623 = true := by
  decide +kernel
def t75622 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t75622_ok : checkTreeNode 12 85 10 [4,1,0,8,7,3,0,0,6,0,2] [9] [] t75622 = true := by
  decide +kernel
def t75621 : CertTree := (.advance 9 11 t114797)
theorem t75621_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,9,6,8,2] [] [] t75621 = true := by
  dsimp only [t75621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114797_ok]
  decide +kernel
def t75620 : CertTree := (.advance 9 11 t114796)
theorem t75620_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,9,0,6,8,2] [] [] t75620 = true := by
  dsimp only [t75620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114796_ok]
  decide +kernel
def t75619 : CertTree := (.conflictDup 3 5 8 11)
theorem t75619_ok : checkTreeNode 12 85 10 [4,1,0,7,9,3,0,0,6,8,2] [] [] t75619 = true := by
  decide +kernel
def t75618 : CertTree := (.conflictDup 1 3 9 11)
theorem t75618_ok : checkTreeNode 12 85 10 [4,1,9,7,0,3,0,0,6,8,2] [] [] t75618 = true := by
  decide +kernel
def t75617 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75617_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,0,6,8,2] [9] [] t75617 = true := by
  decide +kernel
def t75616 : CertTree := (.branch false t114792 [(2,t114793),(4,t114794),(6,t114795)])
theorem t75616_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,8,6,9,2] [] [] t75616 = true := by
  dsimp only [t75616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114792_ok,t114793_ok,t114794_ok,t114795_ok]
  decide +kernel
def t75615 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75615_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,9,8,6,0,2] [] [] t75615 = true := by
  decide +kernel
def t75614 : CertTree := (.branch false t114788 [(2,t114789),(6,t114790),(9,t114791)])
theorem t75614_ok : checkTreeNode 12 85 10 [4,1,0,7,9,3,0,8,6,0,2] [] [] t75614 = true := by
  dsimp only [t75614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114788_ok,t114789_ok,t114790_ok,t114791_ok]
  decide +kernel
def t75613 : CertTree := (.conflictDup 0 3 7 9)
theorem t75613_ok : checkTreeNode 12 85 10 [4,1,9,7,0,3,0,8,6,0,2] [] [] t75613 = true := by
  decide +kernel
def t75612 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75612_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,8,6,0,2] [9] [] t75612 = true := by
  decide +kernel
def t75611 : CertTree := (.conflictDup 5 7 9 11)
theorem t75611_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,8,0,6,9,2] [] [] t75611 = true := by
  decide +kernel
def t75610 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75610_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,8,9,6,0,2] [] [] t75610 = true := by
  decide +kernel
def t75609 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75609_ok : checkTreeNode 12 85 10 [4,1,0,7,9,3,8,0,6,0,2] [] [] t75609 = true := by
  decide +kernel
def t75608 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t75608_ok : checkTreeNode 12 85 10 [4,1,9,7,0,3,8,0,6,0,2] [] [] t75608 = true := by
  decide +kernel
def t75607 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75607_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,8,0,6,0,2] [9] [] t75607 = true := by
  decide +kernel
def t75606 : CertTree := (.conflictDup 4 6 9 11)
theorem t75606_ok : checkTreeNode 12 85 10 [4,1,0,7,8,3,0,0,6,9,2] [] [] t75606 = true := by
  decide +kernel
def t75605 : CertTree := (.conflictDup 3 5 7 9)
theorem t75605_ok : checkTreeNode 12 85 10 [4,1,0,7,8,3,0,9,6,0,2] [] [] t75605 = true := by
  decide +kernel
def t75604 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75604_ok : checkTreeNode 12 85 10 [4,1,0,7,8,3,9,0,6,0,2] [] [] t75604 = true := by
  decide +kernel
def t75603 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t75603_ok : checkTreeNode 12 85 10 [4,1,9,7,8,3,0,0,6,0,2] [] [] t75603 = true := by
  decide +kernel
def t75602 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t75602_ok : checkTreeNode 12 85 10 [4,1,0,7,8,3,0,0,6,0,2] [9] [] t75602 = true := by
  decide +kernel
def t40746 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40746_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,8,6,7,2] [] [] t40746 = true := by
  decide +kernel
def t40745 : CertTree := (.advance 9 11 t75648)
theorem t40745_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,8,0,6,7,2] [] [] t40745 = true := by
  dsimp only [t40745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75648_ok]
  decide +kernel
def t40744 : CertTree := (.dual 2 [(1,p 0x133c739858e18c4)] [])
theorem t40744_ok : checkTreeNode 12 85 9 [4,1,0,0,8,3,0,0,6,7,2] [] [] t40744 = true := by
  decide +kernel
def t40743 : CertTree := (.advance 9 11 t75647)
theorem t40743_ok : checkTreeNode 12 85 9 [4,1,0,8,0,3,0,0,6,7,2] [] [] t40743 = true := by
  dsimp only [t40743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75647_ok]
  decide +kernel
def t40742 : CertTree := (.conflictDup 1 3 9 11)
theorem t40742_ok : checkTreeNode 12 85 9 [4,1,8,0,0,3,0,0,6,7,2] [] [] t40742 = true := by
  decide +kernel
def t40741 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t40741_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,0,6,7,2] [8] [] t40741 = true := by
  decide +kernel
def t40740 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t40740_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,7,6,8,2] [] [] t40740 = true := by
  decide +kernel
def t40739 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40739_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,8,7,6,0,2] [] [] t40739 = true := by
  decide +kernel
def t40738 : CertTree := (.branch false t75642 [(2,t75643),(3,t75644),(6,t75645),(9,t75646)])
theorem t40738_ok : checkTreeNode 12 85 9 [4,1,0,0,8,3,0,7,6,0,2] [] [] t40738 = true := by
  dsimp only [t40738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75642_ok,t75643_ok,t75644_ok,t75645_ok,t75646_ok]
  decide +kernel
def t40737 : CertTree := (.branch false t75637 [(2,t75638),(4,t75639),(6,t75640),(9,t75641)])
theorem t40737_ok : checkTreeNode 12 85 9 [4,1,0,8,0,3,0,7,6,0,2] [] [] t40737 = true := by
  dsimp only [t40737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75637_ok,t75638_ok,t75639_ok,t75640_ok,t75641_ok]
  decide +kernel
def t40736 : CertTree := (.conflictDup 0 3 7 9)
theorem t40736_ok : checkTreeNode 12 85 9 [4,1,8,0,0,3,0,7,6,0,2] [] [] t40736 = true := by
  decide +kernel
def t40735 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t40735_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,7,6,0,2] [8] [] t40735 = true := by
  decide +kernel
def t40734 : CertTree := (.conflictDup 5 7 9 11)
theorem t40734_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,7,0,6,8,2] [] [] t40734 = true := by
  decide +kernel
def t40733 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40733_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,7,8,6,0,2] [] [] t40733 = true := by
  decide +kernel
def t40732 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t40732_ok : checkTreeNode 12 85 9 [4,1,0,0,8,3,7,0,6,0,2] [] [] t40732 = true := by
  decide +kernel
def t40731 : CertTree := (.branch false t75632 [(2,t75633),(4,t75634),(7,t75635),(9,t75636)])
theorem t40731_ok : checkTreeNode 12 85 9 [4,1,0,8,0,3,7,0,6,0,2] [] [] t40731 = true := by
  dsimp only [t40731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75632_ok,t75633_ok,t75634_ok,t75635_ok,t75636_ok]
  decide +kernel
def t40730 : CertTree := (.dual 10000 [(385,p 0x172d49264a0e25061e68841842082102),(769,p 0x172d49264a0e21061e68841842082102),(384,p 0xb96a493250710830f24420c2104),(1154,p 0x5a9421081a2108),(770,p 0x5a942108162108)] [])
theorem t40730_ok : checkTreeNode 12 85 9 [4,1,8,0,0,3,7,0,6,0,2] [] [] t40730 = true := by
  decide +kernel
def t40729 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40729_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,7,0,6,0,2] [8] [] t40729 = true := by
  decide +kernel
def t40728 : CertTree := (.conflictDup 4 6 9 11)
theorem t40728_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,0,0,6,8,2] [] [] t40728 = true := by
  decide +kernel
def t40727 : CertTree := (.branch false t75627 [(2,t75628),(3,t75629),(6,t75630),(9,t75631)])
theorem t40727_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,0,8,6,0,2] [] [] t40727 = true := by
  dsimp only [t40727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75627_ok,t75628_ok,t75629_ok,t75630_ok,t75631_ok]
  decide +kernel
def t40726 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t40726_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,8,0,6,0,2] [] [] t40726 = true := by
  decide +kernel
def t40725 : CertTree := (.branch false t75622 [(2,t75623),(6,t75624),(7,t75625),(9,t75626)])
theorem t40725_ok : checkTreeNode 12 85 9 [4,1,0,8,7,3,0,0,6,0,2] [] [] t40725 = true := by
  dsimp only [t40725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75622_ok,t75623_ok,t75624_ok,t75625_ok,t75626_ok]
  decide +kernel
def t40724 : CertTree := (.dual 20 [(1,p 0x172d492e992730939478c41862083102),(7,p 0x5a9444739c2108),(3,p 0x2239ce)] [])
theorem t40724_ok : checkTreeNode 12 85 9 [4,1,8,0,7,3,0,0,6,0,2] [] [] t40724 = true := by
  decide +kernel
def t40723 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t40723_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,0,0,6,0,2] [8] [] t40723 = true := by
  decide +kernel
def t40722 : CertTree := (.branch false t75617 [(2,t75618),(4,t75619),(6,t75620),(7,t75621)])
theorem t40722_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,0,0,6,8,2] [] [] t40722 = true := by
  dsimp only [t40722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75617_ok,t75618_ok,t75619_ok,t75620_ok,t75621_ok]
  decide +kernel
def t40721 : CertTree := (.branch false t75612 [(2,t75613),(4,t75614),(6,t75615),(9,t75616)])
theorem t40721_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,0,8,6,0,2] [] [] t40721 = true := by
  dsimp only [t40721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75612_ok,t75613_ok,t75614_ok,t75615_ok,t75616_ok]
  decide +kernel
def t40720 : CertTree := (.branch false t75607 [(2,t75608),(4,t75609),(7,t75610),(9,t75611)])
theorem t40720_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,8,0,6,0,2] [] [] t40720 = true := by
  dsimp only [t40720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75607_ok,t75608_ok,t75609_ok,t75610_ok,t75611_ok]
  decide +kernel
def t40719 : CertTree := (.branch false t75602 [(2,t75603),(6,t75604),(7,t75605),(9,t75606)])
theorem t40719_ok : checkTreeNode 12 85 9 [4,1,0,7,8,3,0,0,6,0,2] [] [] t40719 = true := by
  dsimp only [t40719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75602_ok,t75603_ok,t75604_ok,t75605_ok,t75606_ok]
  decide +kernel
def t40718 : CertTree := (.dual 100 [(1,p 0x172d492e99273111ca40c51862883142),(11,p 0x5cb524ba641cc3c62902946),(7,p 0x2e5a924511ce61a2948)] [])
theorem t40718_ok : checkTreeNode 12 85 9 [4,1,8,7,0,3,0,0,6,0,2] [] [] t40718 = true := by
  decide +kernel
def t40717 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40717_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,0,0,6,0,2] [8] [] t40717 = true := by
  decide +kernel
def t20012 : CertTree := (.branch false t40741 [(2,t40742),(3,t40743),(4,t40744),(6,t40745),(7,t40746)])
theorem t20012_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,0,6,7,2] [] [] t20012 = true := by
  dsimp only [t20012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40741_ok,t40742_ok,t40743_ok,t40744_ok,t40745_ok,t40746_ok]
  decide +kernel
def t20011 : CertTree := (.branch false t40735 [(2,t40736),(3,t40737),(4,t40738),(6,t40739),(9,t40740)])
theorem t20011_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,7,6,0,2] [] [] t20011 = true := by
  dsimp only [t20011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40735_ok,t40736_ok,t40737_ok,t40738_ok,t40739_ok,t40740_ok]
  decide +kernel
def t20010 : CertTree := (.branch false t40729 [(2,t40730),(3,t40731),(4,t40732),(7,t40733),(9,t40734)])
theorem t20010_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,7,0,6,0,2] [] [] t20010 = true := by
  dsimp only [t20010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40729_ok,t40730_ok,t40731_ok,t40732_ok,t40733_ok,t40734_ok]
  decide +kernel
def t20009 : CertTree := (.branch false t40723 [(2,t40724),(3,t40725),(6,t40726),(7,t40727),(9,t40728)])
theorem t20009_ok : checkTreeNode 12 85 8 [4,1,0,0,7,3,0,0,6,0,2] [] [] t20009 = true := by
  dsimp only [t20009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40723_ok,t40724_ok,t40725_ok,t40726_ok,t40727_ok,t40728_ok]
  decide +kernel
def t20008 : CertTree := (.branch false t40717 [(2,t40718),(4,t40719),(6,t40720),(7,t40721),(9,t40722)])
theorem t20008_ok : checkTreeNode 12 85 8 [4,1,0,7,0,3,0,0,6,0,2] [] [] t20008 = true := by
  dsimp only [t20008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40717_ok,t40718_ok,t40719_ok,t40720_ok,t40721_ok,t40722_ok]
  decide +kernel
def t20007 : CertTree := (.dual 10000 [(333,p 0x2e5a925d324e62268c41862082902),(334,p 0x2e5a924d120e61e68841842082102),(1000,p 0x172d492688e730d24420c2104),(1333,p 0x5a944cf1ce61a2108)] [])
theorem t20007_ok : checkTreeNode 12 85 8 [4,1,7,0,0,3,0,0,6,0,2] [] [] t20007 = true := by
  decide +kernel
def t20006 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t20006_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,0,6,0,2] [7] [] t20006 = true := by
  decide +kernel
def t9139 : CertTree := (.dual 10001 [(833,p 0x5d74c941c89e58a41852082102),(834,p 0x5d74c941c89e58841842082102),(1666,p 0x5d321081a294a)] [])
theorem t9139_ok : checkTreeNode 12 85 7 [4,1,6,0,0,0,3,0,0,0,2] [] [] t9139 = true := by
  decide +kernel
def t9138 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t9138_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,3,0,0,0,2] [6] [] t9138 = true := by
  decide +kernel
def t9133 : CertTree := (.branch false t20006 [(2,t20007),(3,t20008),(4,t20009),(6,t20010),(7,t20011),(9,t20012)])
theorem t9133_ok : checkTreeNode 12 85 7 [4,1,0,0,0,3,0,0,6,0,2] [] [] t9133 = true := by
  dsimp only [t9133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20006_ok,t20007_ok,t20008_ok,t20009_ok,t20010_ok,t20011_ok,t20012_ok]
  decide +kernel
end Pure12L85
