import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210022 : CertTree := (.conflictDup 3 6 8 11)
theorem t210022_ok : checkTreeNode 12 85 16 [3,1,0,11,9,5,7,6,15,8,2] [] [] t210022 = true := by
  decide +kernel
def t210021 : CertTree := (.conflictDup 1 4 4 8)
theorem t210021_ok : checkTreeNode 12 85 16 [3,1,15,11,9,5,7,6,0,8,2] [] [] t210021 = true := by
  decide +kernel
def t210020 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210020_ok : checkTreeNode 12 85 16 [3,1,0,11,9,5,7,6,0,8,2] [15] [] t210020 = true := by
  decide +kernel
def t207328 : CertTree := (.conflictDup 3 6 8 11)
theorem t207328_ok : checkTreeNode 12 85 15 [3,1,11,10,8,5,0,6,14,7,2] [] [] t207328 = true := by
  decide +kernel
def t207327 : CertTree := (.conflictDup 0 4 5 8)
theorem t207327_ok : checkTreeNode 12 85 15 [3,1,11,10,8,5,14,6,0,7,2] [] [] t207327 = true := by
  decide +kernel
def t207326 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t207326_ok : checkTreeNode 12 85 15 [3,1,11,10,8,5,0,6,0,7,2] [14] [] t207326 = true := by
  decide +kernel
def t207325 : CertTree := (.branch false t210020 [(2,t210021),(8,t210022)])
theorem t207325_ok : checkTreeNode 12 85 15 [3,1,0,11,9,5,7,6,0,8,2] [] [] t207325 = true := by
  dsimp only [t207325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210020_ok,t210021_ok,t210022_ok]
  decide +kernel
def t207324 : CertTree := (.conflictDup 3 5 7 9)
theorem t207324_ok : checkTreeNode 12 85 15 [3,1,0,9,11,5,7,6,14,8,2] [] [] t207324 = true := by
  decide +kernel
def t207323 : CertTree := (.conflictDup 0 3 5 8)
theorem t207323_ok : checkTreeNode 12 85 15 [3,1,14,9,11,5,7,6,0,8,2] [] [] t207323 = true := by
  decide +kernel
def t207322 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207322_ok : checkTreeNode 12 85 15 [3,1,0,9,11,5,7,6,0,8,2] [14] [] t207322 = true := by
  decide +kernel
def t199864 : CertTree := (.branch false t207326 [(6,t207327),(8,t207328)])
theorem t199864_ok : checkTreeNode 12 85 14 [3,1,11,10,8,5,0,6,0,7,2] [] [] t199864 = true := by
  dsimp only [t199864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207326_ok,t207327_ok,t207328_ok]
  decide +kernel
def t199863 : CertTree := (.advance 4 6 t207325)
theorem t199863_ok : checkTreeNode 12 85 14 [3,1,0,11,9,5,7,6,0,8,2] [] [] t199863 = true := by
  dsimp only [t199863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207325_ok]
  decide +kernel
def t199862 : CertTree := (.branch false t207322 [(2,t207323),(8,t207324)])
theorem t199862_ok : checkTreeNode 12 85 14 [3,1,0,9,11,5,7,6,0,8,2] [] [] t199862 = true := by
  dsimp only [t199862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207322_ok,t207323_ok,t207324_ok]
  decide +kernel
def t199861 : CertTree := (.conflictDup 3 6 8 11)
theorem t199861_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,9,6,13,8,2] [] [] t199861 = true := by
  decide +kernel
def t199860 : CertTree := (.conflictDup 1 3 5 7)
theorem t199860_ok : checkTreeNode 12 85 14 [3,1,13,11,7,5,9,6,0,8,2] [] [] t199860 = true := by
  decide +kernel
def t199859 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199859_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,9,6,0,8,2] [13] [] t199859 = true := by
  decide +kernel
def t199858 : CertTree := (.conflictDup 6 8 8 10)
theorem t199858_ok : checkTreeNode 12 85 14 [3,1,0,8,7,5,13,6,10,9,2] [] [] t199858 = true := by
  decide +kernel
def t199857 : CertTree := (.conflictDup 2 4 8 11)
theorem t199857_ok : checkTreeNode 12 85 14 [3,1,13,8,7,5,0,6,10,9,2] [] [] t199857 = true := by
  decide +kernel
def t199856 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199856_ok : checkTreeNode 12 85 14 [3,1,0,8,7,5,0,6,10,9,2] [13] [] t199856 = true := by
  decide +kernel
def t182684 : CertTree := (.conflictDup 3 5 8 11)
theorem t182684_ok : checkTreeNode 12 85 13 [3,1,0,11,10,5,8,6,12,7,2] [] [] t182684 = true := by
  decide +kernel
def t182683 : CertTree := (.conflictDup 1 3 5 7)
theorem t182683_ok : checkTreeNode 12 85 13 [3,1,12,11,10,5,8,6,0,7,2] [] [] t182683 = true := by
  decide +kernel
def t182682 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182682_ok : checkTreeNode 12 85 13 [3,1,0,11,10,5,8,6,0,7,2] [12] [] t182682 = true := by
  decide +kernel
def t182681 : CertTree := (.conflictDup 3 5 8 11)
theorem t182681_ok : checkTreeNode 12 85 13 [3,1,0,10,11,5,8,6,12,7,2] [] [] t182681 = true := by
  decide +kernel
def t182680 : CertTree := (.conflictDup 1 3 5 7)
theorem t182680_ok : checkTreeNode 12 85 13 [3,1,12,10,11,5,8,6,0,7,2] [] [] t182680 = true := by
  decide +kernel
def t182679 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182679_ok : checkTreeNode 12 85 13 [3,1,0,10,11,5,8,6,0,7,2] [12] [] t182679 = true := by
  decide +kernel
def t182678 : CertTree := (.conflictDup 5 8 8 11)
theorem t182678_ok : checkTreeNode 12 85 13 [3,1,0,11,8,5,10,6,12,7,2] [] [] t182678 = true := by
  decide +kernel
def t182677 : CertTree := (.conflictDup 0 3 6 8)
theorem t182677_ok : checkTreeNode 12 85 13 [3,1,12,11,8,5,10,6,0,7,2] [] [] t182677 = true := by
  decide +kernel
def t182676 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182676_ok : checkTreeNode 12 85 13 [3,1,0,11,8,5,10,6,0,7,2] [12] [] t182676 = true := by
  decide +kernel
def t182675 : CertTree := (.conflictDup 3 5 7 9)
theorem t182675_ok : checkTreeNode 12 85 13 [3,1,0,10,8,5,11,6,12,7,2] [] [] t182675 = true := by
  decide +kernel
def t182674 : CertTree := (.conflictDup 2 4 5 8)
theorem t182674_ok : checkTreeNode 12 85 13 [3,1,12,10,8,5,11,6,0,7,2] [] [] t182674 = true := by
  decide +kernel
def t182673 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182673_ok : checkTreeNode 12 85 13 [3,1,0,10,8,5,11,6,0,7,2] [12] [] t182673 = true := by
  decide +kernel
def t182672 : CertTree := (.advance 4 6 t199864)
theorem t182672_ok : checkTreeNode 12 85 13 [3,1,11,10,8,5,0,6,0,7,2] [] [] t182672 = true := by
  dsimp only [t182672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199864_ok]
  decide +kernel
def t182671 : CertTree := (.conflictDup 3 5 8 11)
theorem t182671_ok : checkTreeNode 12 85 13 [3,1,0,8,12,5,10,6,11,7,2] [] [] t182671 = true := by
  decide +kernel
def t182670 : CertTree := (.conflictDup 2 4 8 11)
theorem t182670_ok : checkTreeNode 12 85 13 [3,1,12,8,0,5,10,6,11,7,2] [] [] t182670 = true := by
  decide +kernel
def t182669 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182669_ok : checkTreeNode 12 85 13 [3,1,0,8,0,5,10,6,11,7,2] [12] [] t182669 = true := by
  decide +kernel
def t182668 : CertTree := (.conflictDup 3 5 7 9)
theorem t182668_ok : checkTreeNode 12 85 13 [3,1,0,8,10,5,11,6,12,7,2] [] [] t182668 = true := by
  decide +kernel
def t182667 : CertTree := (.conflictDup 0 3 5 7)
theorem t182667_ok : checkTreeNode 12 85 13 [3,1,12,8,10,5,11,6,0,7,2] [] [] t182667 = true := by
  decide +kernel
def t182666 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182666_ok : checkTreeNode 12 85 13 [3,1,0,8,10,5,11,6,0,7,2] [12] [] t182666 = true := by
  decide +kernel
def t182665 : CertTree := (.conflictDup 5 7 8 11)
theorem t182665_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,12,6,7,8,2] [] [] t182665 = true := by
  decide +kernel
def t182664 : CertTree := (.conflictDup 2 4 7 11)
theorem t182664_ok : checkTreeNode 12 85 13 [3,1,12,11,9,5,0,6,7,8,2] [] [] t182664 = true := by
  decide +kernel
def t182663 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182663_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,0,6,7,8,2] [12] [] t182663 = true := by
  decide +kernel
def t182662 : CertTree := (.conflictDup 5 7 8 11)
theorem t182662_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,12,6,7,8,2] [] [] t182662 = true := by
  decide +kernel
def t182661 : CertTree := (.conflictDup 2 4 7 10)
theorem t182661_ok : checkTreeNode 12 85 13 [3,1,12,9,11,5,0,6,7,8,2] [] [] t182661 = true := by
  decide +kernel
def t182660 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182660_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,0,6,7,8,2] [12] [] t182660 = true := by
  decide +kernel
def t182659 : CertTree := (.advance 6 8 t199863)
theorem t182659_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,7,6,0,8,2] [] [] t182659 = true := by
  dsimp only [t182659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199863_ok]
  decide +kernel
def t182658 : CertTree := (.advance 6 8 t199862)
theorem t182658_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,7,6,0,8,2] [] [] t182658 = true := by
  dsimp only [t182658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199862_ok]
  decide +kernel
def t182657 : CertTree := (.branch false t199859 [(2,t199860),(8,t199861)])
theorem t182657_ok : checkTreeNode 12 85 13 [3,1,0,11,7,5,9,6,0,8,2] [] [] t182657 = true := by
  dsimp only [t182657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199859_ok,t199860_ok,t199861_ok]
  decide +kernel
def t182656 : CertTree := (.branch false t199856 [(2,t199857),(6,t199858)])
theorem t182656_ok : checkTreeNode 12 85 13 [3,1,0,8,7,5,0,6,10,9,2] [] [] t182656 = true := by
  dsimp only [t182656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199856_ok,t199857_ok,t199858_ok]
  decide +kernel
def t152401 : CertTree := (.conflictDup 6 8 8 11)
theorem t152401_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,11,6,8,7,2] [] [] t152401 = true := by
  decide +kernel
def t152400 : CertTree := (.conflictDup 3 5 7 10)
theorem t152400_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,0,6,8,7,2] [] [] t152400 = true := by
  decide +kernel
def t152399 : CertTree := (.conflictDup 0 3 8 10)
theorem t152399_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,0,6,8,7,2] [] [] t152399 = true := by
  decide +kernel
def t152398 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152398_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,0,6,8,7,2] [11] [] t152398 = true := by
  decide +kernel
def t152397 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t152397_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,8,6,11,7,2] [] [] t152397 = true := by
  decide +kernel
def t152396 : CertTree := (.branch false t182682 [(2,t182683),(8,t182684)])
theorem t152396_ok : checkTreeNode 12 85 12 [3,1,0,11,10,5,8,6,0,7,2] [] [] t152396 = true := by
  dsimp only [t152396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182682_ok,t182683_ok,t182684_ok]
  decide +kernel
def t152395 : CertTree := (.conflictDup 0 3 4 6)
theorem t152395_ok : checkTreeNode 12 85 12 [3,1,11,0,10,5,8,6,0,7,2] [] [] t152395 = true := by
  decide +kernel
def t152394 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152394_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,8,6,0,7,2] [11] [] t152394 = true := by
  decide +kernel
def t152393 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t152393_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,8,6,11,7,2] [] [] t152393 = true := by
  decide +kernel
def t152392 : CertTree := (.branch false t182679 [(2,t182680),(8,t182681)])
theorem t152392_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,8,6,0,7,2] [] [] t152392 = true := by
  dsimp only [t152392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182679_ok,t182680_ok,t182681_ok]
  decide +kernel
def t152391 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t152391_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,8,6,0,7,2] [] [] t152391 = true := by
  decide +kernel
def t152390 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152390_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,8,6,0,7,2] [11] [] t152390 = true := by
  decide +kernel
def t152389 : CertTree := (.conflictDup 6 8 8 10)
theorem t152389_ok : checkTreeNode 12 85 12 [3,1,0,0,8,5,11,6,10,7,2] [] [] t152389 = true := by
  decide +kernel
def t152388 : CertTree := (.conflictDup 3 5 8 11)
theorem t152388_ok : checkTreeNode 12 85 12 [3,1,0,11,8,5,0,6,10,7,2] [] [] t152388 = true := by
  decide +kernel
def t152387 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t152387_ok : checkTreeNode 12 85 12 [3,1,11,0,8,5,0,6,10,7,2] [] [] t152387 = true := by
  decide +kernel
def t152386 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152386_ok : checkTreeNode 12 85 12 [3,1,0,0,8,5,0,6,10,7,2] [11] [] t152386 = true := by
  decide +kernel
def t152385 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t152385_ok : checkTreeNode 12 85 12 [3,1,0,0,8,5,10,6,11,7,2] [] [] t152385 = true := by
  decide +kernel
def t152384 : CertTree := (.branch false t182676 [(2,t182677),(8,t182678)])
theorem t152384_ok : checkTreeNode 12 85 12 [3,1,0,11,8,5,10,6,0,7,2] [] [] t152384 = true := by
  dsimp only [t152384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182676_ok,t182677_ok,t182678_ok]
  decide +kernel
def t152383 : CertTree := (.conflictDup 0 3 5 7)
theorem t152383_ok : checkTreeNode 12 85 12 [3,1,11,0,8,5,10,6,0,7,2] [] [] t152383 = true := by
  decide +kernel
def t152382 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152382_ok : checkTreeNode 12 85 12 [3,1,0,0,8,5,10,6,0,7,2] [11] [] t152382 = true := by
  decide +kernel
def t152381 : CertTree := (.conflictDup 3 5 8 10)
theorem t152381_ok : checkTreeNode 12 85 12 [3,1,0,10,8,5,0,6,11,7,2] [] [] t152381 = true := by
  decide +kernel
def t152380 : CertTree := (.branch false t182673 [(2,t182674),(8,t182675)])
theorem t152380_ok : checkTreeNode 12 85 12 [3,1,0,10,8,5,11,6,0,7,2] [] [] t152380 = true := by
  dsimp only [t152380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182673_ok,t182674_ok,t182675_ok]
  decide +kernel
def t152379 : CertTree := (.advance 1 3 t182672)
theorem t152379_ok : checkTreeNode 12 85 12 [3,1,11,10,8,5,0,6,0,7,2] [] [] t152379 = true := by
  dsimp only [t152379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182672_ok]
  decide +kernel
def t152378 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152378_ok : checkTreeNode 12 85 12 [3,1,0,10,8,5,0,6,0,7,2] [11] [] t152378 = true := by
  decide +kernel
def t152377 : CertTree := (.conflictDup 6 8 8 10)
theorem t152377_ok : checkTreeNode 12 85 12 [3,1,0,8,0,5,11,6,10,7,2] [] [] t152377 = true := by
  decide +kernel
def t152376 : CertTree := (.conflictDup 3 5 8 11)
theorem t152376_ok : checkTreeNode 12 85 12 [3,1,0,8,11,5,0,6,10,7,2] [] [] t152376 = true := by
  decide +kernel
def t152375 : CertTree := (.conflictDup 2 4 8 11)
theorem t152375_ok : checkTreeNode 12 85 12 [3,1,11,8,0,5,0,6,10,7,2] [] [] t152375 = true := by
  decide +kernel
def t152374 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152374_ok : checkTreeNode 12 85 12 [3,1,0,8,0,5,0,6,10,7,2] [11] [] t152374 = true := by
  decide +kernel
def t152373 : CertTree := (.branch false t182669 [(2,t182670),(4,t182671)])
theorem t152373_ok : checkTreeNode 12 85 12 [3,1,0,8,0,5,10,6,11,7,2] [] [] t152373 = true := by
  dsimp only [t152373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182669_ok,t182670_ok,t182671_ok]
  decide +kernel
def t152372 : CertTree := (.conflictDup 4 6 6 8)
theorem t152372_ok : checkTreeNode 12 85 12 [3,1,0,8,11,5,10,6,0,7,2] [] [] t152372 = true := by
  decide +kernel
def t152371 : CertTree := (.conflictDup 0 3 5 7)
theorem t152371_ok : checkTreeNode 12 85 12 [3,1,11,8,0,5,10,6,0,7,2] [] [] t152371 = true := by
  decide +kernel
def t152370 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152370_ok : checkTreeNode 12 85 12 [3,1,0,8,0,5,10,6,0,7,2] [11] [] t152370 = true := by
  decide +kernel
def t152369 : CertTree := (.conflictDup 3 5 8 10)
theorem t152369_ok : checkTreeNode 12 85 12 [3,1,0,8,10,5,0,6,11,7,2] [] [] t152369 = true := by
  decide +kernel
def t152368 : CertTree := (.branch false t182666 [(2,t182667),(8,t182668)])
theorem t152368_ok : checkTreeNode 12 85 12 [3,1,0,8,10,5,11,6,0,7,2] [] [] t152368 = true := by
  dsimp only [t152368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182666_ok,t182667_ok,t182668_ok]
  decide +kernel
def t152367 : CertTree := (.conflictDup 0 3 4 6)
theorem t152367_ok : checkTreeNode 12 85 12 [3,1,11,8,10,5,0,6,0,7,2] [] [] t152367 = true := by
  decide +kernel
def t152366 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152366_ok : checkTreeNode 12 85 12 [3,1,0,8,10,5,0,6,0,7,2] [11] [] t152366 = true := by
  decide +kernel
def t152365 : CertTree := (.conflictDup 6 8 8 11)
theorem t152365_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,11,6,7,8,2] [] [] t152365 = true := by
  decide +kernel
def t152364 : CertTree := (.branch false t182663 [(2,t182664),(6,t182665)])
theorem t152364_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,0,6,7,8,2] [] [] t152364 = true := by
  dsimp only [t152364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182663_ok,t182664_ok,t182665_ok]
  decide +kernel
def t152363 : CertTree := (.conflictDup 0 3 8 10)
theorem t152363_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,0,6,7,8,2] [] [] t152363 = true := by
  decide +kernel
def t152362 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152362_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,0,6,7,8,2] [11] [] t152362 = true := by
  decide +kernel
def t152361 : CertTree := (.conflictDup 6 8 8 11)
theorem t152361_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,11,6,7,8,2] [] [] t152361 = true := by
  decide +kernel
def t152360 : CertTree := (.branch false t182660 [(2,t182661),(6,t182662)])
theorem t152360_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,0,6,7,8,2] [] [] t152360 = true := by
  dsimp only [t152360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182660_ok,t182661_ok,t182662_ok]
  decide +kernel
def t152359 : CertTree := (.conflictDup 0 3 8 10)
theorem t152359_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,0,6,7,8,2] [] [] t152359 = true := by
  decide +kernel
def t152358 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152358_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,0,6,7,8,2] [11] [] t152358 = true := by
  decide +kernel
def t152357 : CertTree := (.conflictDup 4 7 8 11)
theorem t152357_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,7,6,11,8,2] [] [] t152357 = true := by
  decide +kernel
def t152356 : CertTree := (.advance 5 7 t182659)
theorem t152356_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,7,6,0,8,2] [] [] t152356 = true := by
  dsimp only [t152356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182659_ok]
  decide +kernel
def t152355 : CertTree := (.conflictDup 1 3 5 7)
theorem t152355_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,7,6,0,8,2] [] [] t152355 = true := by
  decide +kernel
def t152354 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152354_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,7,6,0,8,2] [11] [] t152354 = true := by
  decide +kernel
def t152353 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t152353_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,6,11,8,2] [] [] t152353 = true := by
  decide +kernel
def t152352 : CertTree := (.advance 5 7 t182658)
theorem t152352_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,7,6,0,8,2] [] [] t152352 = true := by
  dsimp only [t152352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182658_ok]
  decide +kernel
def t152351 : CertTree := (.conflictDup 1 3 5 7)
theorem t152351_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,7,6,0,8,2] [] [] t152351 = true := by
  decide +kernel
def t152350 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152350_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,6,0,8,2] [11] [] t152350 = true := by
  decide +kernel
def t152349 : CertTree := (.conflictDup 6 8 8 10)
theorem t152349_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,11,6,9,8,2] [] [] t152349 = true := by
  decide +kernel
def t152348 : CertTree := (.conflictDup 3 6 7 10)
theorem t152348_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,0,6,9,8,2] [] [] t152348 = true := by
  decide +kernel
def t152347 : CertTree := (.conflictDup 0 3 7 9)
theorem t152347_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,0,6,9,8,2] [] [] t152347 = true := by
  decide +kernel
def t152346 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152346_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,0,6,9,8,2] [11] [] t152346 = true := by
  decide +kernel
def t152345 : CertTree := (.conflictDup 4 7 8 11)
theorem t152345_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,9,6,11,8,2] [] [] t152345 = true := by
  decide +kernel
def t152344 : CertTree := (.advance 4 6 t182657)
theorem t152344_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,9,6,0,8,2] [] [] t152344 = true := by
  dsimp only [t152344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182657_ok]
  decide +kernel
def t152343 : CertTree := (.conflictDup 0 3 6 8)
theorem t152343_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,9,6,0,8,2] [] [] t152343 = true := by
  decide +kernel
def t152342 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152342_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,9,6,0,8,2] [11] [] t152342 = true := by
  decide +kernel
def t152341 : CertTree := (.conflictDup 3 6 8 11)
theorem t152341_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,0,6,11,8,2] [] [] t152341 = true := by
  decide +kernel
def t152340 : CertTree := (.conflictDup 3 5 5 7)
theorem t152340_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,11,6,0,8,2] [] [] t152340 = true := by
  decide +kernel
def t152339 : CertTree := (.conflictDup 1 3 4 6)
theorem t152339_ok : checkTreeNode 12 85 12 [3,1,11,9,7,5,0,6,0,8,2] [] [] t152339 = true := by
  decide +kernel
def t152338 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152338_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,0,6,0,8,2] [11] [] t152338 = true := by
  decide +kernel
def t152337 : CertTree := (.advance 4 6 t182656)
theorem t152337_ok : checkTreeNode 12 85 12 [3,1,0,8,7,5,0,6,10,9,2] [] [] t152337 = true := by
  dsimp only [t152337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182656_ok]
  decide +kernel
def t112750 : CertTree := (.conflictDup 5 7 8 10)
theorem t112750_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,10,6,8,7,2] [] [] t112750 = true := by
  decide +kernel
def t112749 : CertTree := (.conflictDup 4 6 8 10)
theorem t112749_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,0,6,8,7,2] [] [] t112749 = true := by
  decide +kernel
def t112748 : CertTree := (.branch false t152398 [(2,t152399),(4,t152400),(6,t152401)])
theorem t112748_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,0,6,8,7,2] [] [] t112748 = true := by
  dsimp only [t112748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152398_ok,t152399_ok,t152400_ok,t152401_ok]
  decide +kernel
def t112747 : CertTree := (.conflictDup 0 3 7 9)
theorem t112747_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,0,6,8,7,2] [] [] t112747 = true := by
  decide +kernel
def t112746 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t112746_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,0,6,8,7,2] [10] [] t112746 = true := by
  decide +kernel
def t112745 : CertTree := (.conflictDup 5 8 8 11)
theorem t112745_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,8,6,10,7,2] [] [] t112745 = true := by
  decide +kernel
def t112744 : CertTree := (.branch false t152394 [(2,t152395),(3,t152396),(8,t152397)])
theorem t112744_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,8,6,0,7,2] [] [] t112744 = true := by
  dsimp only [t112744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152394_ok,t152395_ok,t152396_ok,t152397_ok]
  decide +kernel
def t112743 : CertTree := (.branch false t152390 [(2,t152391),(4,t152392),(8,t152393)])
theorem t112743_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,8,6,0,7,2] [] [] t112743 = true := by
  dsimp only [t112743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152390_ok,t152391_ok,t152392_ok,t152393_ok]
  decide +kernel
def t112742 : CertTree := (.conflictDup 0 3 6 8)
theorem t112742_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,8,6,0,7,2] [] [] t112742 = true := by
  decide +kernel
def t112741 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t112741_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,8,6,0,7,2] [10] [] t112741 = true := by
  decide +kernel
def t112740 : CertTree := (.branch false t152386 [(2,t152387),(3,t152388),(6,t152389)])
theorem t112740_ok : checkTreeNode 12 85 11 [3,1,0,0,8,5,0,6,10,7,2] [] [] t112740 = true := by
  dsimp only [t112740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152386_ok,t152387_ok,t152388_ok,t152389_ok]
  decide +kernel
def t112739 : CertTree := (.branch false t152382 [(2,t152383),(3,t152384),(8,t152385)])
theorem t112739_ok : checkTreeNode 12 85 11 [3,1,0,0,8,5,10,6,0,7,2] [] [] t112739 = true := by
  dsimp only [t112739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152382_ok,t152383_ok,t152384_ok,t152385_ok]
  decide +kernel
def t112738 : CertTree := (.branch false t152378 [(2,t152379),(6,t152380),(8,t152381)])
theorem t112738_ok : checkTreeNode 12 85 11 [3,1,0,10,8,5,0,6,0,7,2] [] [] t112738 = true := by
  dsimp only [t112738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152378_ok,t152379_ok,t152380_ok,t152381_ok]
  decide +kernel
def t112737 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t112737_ok : checkTreeNode 12 85 11 [3,1,10,0,8,5,0,6,0,7,2] [] [] t112737 = true := by
  decide +kernel
def t112736 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112736_ok : checkTreeNode 12 85 11 [3,1,0,0,8,5,0,6,0,7,2] [10] [] t112736 = true := by
  decide +kernel
def t112735 : CertTree := (.branch false t152374 [(2,t152375),(4,t152376),(6,t152377)])
theorem t112735_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,0,6,10,7,2] [] [] t112735 = true := by
  dsimp only [t112735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152374_ok,t152375_ok,t152376_ok,t152377_ok]
  decide +kernel
def t112734 : CertTree := (.branch false t152370 [(2,t152371),(4,t152372),(8,t152373)])
theorem t112734_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,10,6,0,7,2] [] [] t112734 = true := by
  dsimp only [t112734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152370_ok,t152371_ok,t152372_ok,t152373_ok]
  decide +kernel
def t112733 : CertTree := (.branch false t152366 [(2,t152367),(6,t152368),(8,t152369)])
theorem t112733_ok : checkTreeNode 12 85 11 [3,1,0,8,10,5,0,6,0,7,2] [] [] t112733 = true := by
  dsimp only [t112733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152366_ok,t152367_ok,t152368_ok,t152369_ok]
  decide +kernel
def t112732 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t112732_ok : checkTreeNode 12 85 11 [3,1,10,8,0,5,0,6,0,7,2] [] [] t112732 = true := by
  decide +kernel
def t112731 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112731_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,0,6,0,7,2] [10] [] t112731 = true := by
  decide +kernel
def t112730 : CertTree := (.branch false t152362 [(2,t152363),(3,t152364),(6,t152365)])
theorem t112730_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,0,6,7,8,2] [] [] t112730 = true := by
  dsimp only [t112730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152362_ok,t152363_ok,t152364_ok,t152365_ok]
  decide +kernel
def t112729 : CertTree := (.branch false t152358 [(2,t152359),(4,t152360),(6,t152361)])
theorem t112729_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,0,6,7,8,2] [] [] t112729 = true := by
  dsimp only [t112729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152358_ok,t152359_ok,t152360_ok,t152361_ok]
  decide +kernel
def t112728 : CertTree := (.conflictDup 6 8 8 10)
theorem t112728_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,10,6,7,9,2] [] [] t112728 = true := by
  decide +kernel
def t112727 : CertTree := (.conflictDup 3 5 8 11)
theorem t112727_ok : checkTreeNode 12 85 11 [3,1,0,8,10,5,0,6,7,9,2] [] [] t112727 = true := by
  decide +kernel
def t112726 : CertTree := (.conflictDup 1 3 9 11)
theorem t112726_ok : checkTreeNode 12 85 11 [3,1,10,8,0,5,0,6,7,9,2] [] [] t112726 = true := by
  decide +kernel
def t112725 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112725_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,0,6,7,9,2] [10] [] t112725 = true := by
  decide +kernel
def t112724 : CertTree := (.conflictDup 3 5 8 10)
theorem t112724_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,0,6,7,10,2] [] [] t112724 = true := by
  decide +kernel
def t112723 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112723_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,10,6,7,0,2] [] [] t112723 = true := by
  decide +kernel
def t112722 : CertTree := (.conflictDup 0 3 4 6)
theorem t112722_ok : checkTreeNode 12 85 11 [3,1,10,8,9,5,0,6,7,0,2] [] [] t112722 = true := by
  decide +kernel
def t112721 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112721_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,0,6,7,0,2] [10] [] t112721 = true := by
  decide +kernel
def t112720 : CertTree := (.conflictDup 0 3 9 11)
theorem t112720_ok : checkTreeNode 12 85 11 [3,1,8,0,0,5,0,6,7,10,2] [] [] t112720 = true := by
  decide +kernel
def t112719 : CertTree := (.dual 9998 [(30,p 0xb96a48b5205a8e2d462e89041882084102),(149,p 0xb96a48b5205a8e2d462e88c41862083102),(29,p 0xb96a48b5205a8e2d462a88c41862083102),(1151,p 0x2e5a922d481e68841842082102),(278,p 0xb528314a)] [])
theorem t112719_ok : checkTreeNode 12 85 11 [3,1,8,0,0,5,10,6,7,0,2] [] [] t112719 = true := by
  decide +kernel
def t112718 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t112718_ok : checkTreeNode 12 85 11 [3,1,8,0,10,5,0,6,7,0,2] [] [] t112718 = true := by
  decide +kernel
def t112717 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t112717_ok : checkTreeNode 12 85 11 [3,1,8,10,0,5,0,6,7,0,2] [] [] t112717 = true := by
  decide +kernel
def t112716 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t112716_ok : checkTreeNode 12 85 11 [3,1,8,0,0,5,0,6,7,0,2] [10] [] t112716 = true := by
  decide +kernel
def t112715 : CertTree := (.branch false t152354 [(2,t152355),(3,t152356),(8,t152357)])
theorem t112715_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,7,6,0,8,2] [] [] t112715 = true := by
  dsimp only [t112715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152354_ok,t152355_ok,t152356_ok,t152357_ok]
  decide +kernel
def t112714 : CertTree := (.branch false t152350 [(2,t152351),(4,t152352),(8,t152353)])
theorem t112714_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,7,6,0,8,2] [] [] t112714 = true := by
  dsimp only [t112714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152350_ok,t152351_ok,t152352_ok,t152353_ok]
  decide +kernel
def t112713 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t112713_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,7,6,10,9,2] [] [] t112713 = true := by
  decide +kernel
def t112712 : CertTree := (.conflictDup 3 5 5 8)
theorem t112712_ok : checkTreeNode 12 85 11 [3,1,0,8,10,5,7,6,0,9,2] [] [] t112712 = true := by
  decide +kernel
def t112711 : CertTree := (.conflictDup 1 3 9 11)
theorem t112711_ok : checkTreeNode 12 85 11 [3,1,10,8,0,5,7,6,0,9,2] [] [] t112711 = true := by
  decide +kernel
def t112710 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t112710_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,7,6,0,9,2] [10] [] t112710 = true := by
  decide +kernel
def t112709 : CertTree := (.branch false t152346 [(2,t152347),(3,t152348),(6,t152349)])
theorem t112709_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,6,9,8,2] [] [] t112709 = true := by
  dsimp only [t112709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152346_ok,t152347_ok,t152348_ok,t152349_ok]
  decide +kernel
def t112708 : CertTree := (.branch false t152342 [(2,t152343),(3,t152344),(8,t152345)])
theorem t112708_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,9,6,0,8,2] [] [] t112708 = true := by
  dsimp only [t112708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152342_ok,t152343_ok,t152344_ok,t152345_ok]
  decide +kernel
def t112707 : CertTree := (.branch false t152338 [(2,t152339),(6,t152340),(8,t152341)])
theorem t112707_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,6,0,8,2] [] [] t112707 = true := by
  dsimp only [t112707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152338_ok,t152339_ok,t152340_ok,t152341_ok]
  decide +kernel
def t112706 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t112706_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,10,6,8,9,2] [] [] t112706 = true := by
  decide +kernel
def t112705 : CertTree := (.conflictDup 3 5 8 10)
theorem t112705_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,0,6,8,9,2] [] [] t112705 = true := by
  decide +kernel
def t112704 : CertTree := (.conflictDup 1 3 9 11)
theorem t112704_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,0,6,8,9,2] [] [] t112704 = true := by
  decide +kernel
def t112703 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112703_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,6,8,9,2] [10] [] t112703 = true := by
  decide +kernel
def t112702 : CertTree := (.conflictDup 4 6 9 11)
theorem t112702_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,6,8,10,2] [] [] t112702 = true := by
  decide +kernel
def t112701 : CertTree := (.conflictDup 3 5 6 8)
theorem t112701_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,10,6,8,0,2] [] [] t112701 = true := by
  decide +kernel
def t112700 : CertTree := (.conflictDup 0 3 7 9)
theorem t112700_ok : checkTreeNode 12 85 11 [3,1,10,9,7,5,0,6,8,0,2] [] [] t112700 = true := by
  decide +kernel
def t112699 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112699_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,6,8,0,2] [10] [] t112699 = true := by
  decide +kernel
def t112698 : CertTree := (.conflictDup 5 8 8 10)
theorem t112698_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,8,6,10,9,2] [] [] t112698 = true := by
  decide +kernel
def t112697 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t112697_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,8,6,0,9,2] [] [] t112697 = true := by
  decide +kernel
def t112696 : CertTree := (.conflictDup 1 3 9 11)
theorem t112696_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,8,6,0,9,2] [] [] t112696 = true := by
  decide +kernel
def t112695 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t112695_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,8,6,0,9,2] [10] [] t112695 = true := by
  decide +kernel
def t112694 : CertTree := (.advance 9 11 t152337)
theorem t112694_ok : checkTreeNode 12 85 11 [3,1,0,8,7,5,0,6,10,9,2] [] [] t112694 = true := by
  dsimp only [t112694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152337_ok]
  decide +kernel
def t112693 : CertTree := (.conflictDup 3 5 5 7)
theorem t112693_ok : checkTreeNode 12 85 11 [3,1,0,8,7,5,10,6,0,9,2] [] [] t112693 = true := by
  decide +kernel
def t112692 : CertTree := (.conflictDup 1 3 9 11)
theorem t112692_ok : checkTreeNode 12 85 11 [3,1,10,8,7,5,0,6,0,9,2] [] [] t112692 = true := by
  decide +kernel
def t112691 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t112691_ok : checkTreeNode 12 85 11 [3,1,0,8,7,5,0,6,0,9,2] [10] [] t112691 = true := by
  decide +kernel
def t74119 : CertTree := (.branch false t112746 [(2,t112747),(3,t112748),(4,t112749),(6,t112750)])
theorem t74119_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,6,8,7,2] [] [] t74119 = true := by
  dsimp only [t74119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112746_ok,t112747_ok,t112748_ok,t112749_ok,t112750_ok]
  decide +kernel
def t74118 : CertTree := (.branch false t112741 [(2,t112742),(3,t112743),(4,t112744),(8,t112745)])
theorem t74118_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,8,6,0,7,2] [] [] t74118 = true := by
  dsimp only [t74118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112741_ok,t112742_ok,t112743_ok,t112744_ok,t112745_ok]
  decide +kernel
def t74117 : CertTree := (.branch false t112736 [(2,t112737),(3,t112738),(6,t112739),(8,t112740)])
theorem t74117_ok : checkTreeNode 12 85 10 [3,1,0,0,8,5,0,6,0,7,2] [] [] t74117 = true := by
  dsimp only [t74117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112736_ok,t112737_ok,t112738_ok,t112739_ok,t112740_ok]
  decide +kernel
def t74116 : CertTree := (.branch false t112731 [(2,t112732),(4,t112733),(6,t112734),(8,t112735)])
theorem t74116_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,0,6,0,7,2] [] [] t74116 = true := by
  dsimp only [t74116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112731_ok,t112732_ok,t112733_ok,t112734_ok,t112735_ok]
  decide +kernel
def t74115 : CertTree := (.conflictDup 6 8 8 10)
theorem t74115_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,9,6,7,8,2] [] [] t74115 = true := by
  decide +kernel
def t74114 : CertTree := (.advance 9 11 t112730)
theorem t74114_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,0,6,7,8,2] [] [] t74114 = true := by
  dsimp only [t74114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112730_ok]
  decide +kernel
def t74113 : CertTree := (.advance 9 11 t112729)
theorem t74113_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,0,6,7,8,2] [] [] t74113 = true := by
  dsimp only [t74113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112729_ok]
  decide +kernel
def t74112 : CertTree := (.conflictDup 1 3 9 11)
theorem t74112_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,0,6,7,8,2] [] [] t74112 = true := by
  decide +kernel
def t74111 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t74111_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,6,7,8,2] [9] [] t74111 = true := by
  decide +kernel
def t74110 : CertTree := (.branch false t112725 [(2,t112726),(4,t112727),(6,t112728)])
theorem t74110_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,0,6,7,9,2] [] [] t74110 = true := by
  dsimp only [t74110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112725_ok,t112726_ok,t112727_ok,t112728_ok]
  decide +kernel
def t74109 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74109_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,9,6,7,0,2] [] [] t74109 = true := by
  decide +kernel
def t74108 : CertTree := (.branch false t112721 [(2,t112722),(6,t112723),(9,t112724)])
theorem t74108_ok : checkTreeNode 12 85 10 [3,1,0,8,9,5,0,6,7,0,2] [] [] t74108 = true := by
  dsimp only [t74108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112721_ok,t112722_ok,t112723_ok,t112724_ok]
  decide +kernel
def t74107 : CertTree := (.conflictDup 0 3 7 9)
theorem t74107_ok : checkTreeNode 12 85 10 [3,1,9,8,0,5,0,6,7,0,2] [] [] t74107 = true := by
  decide +kernel
def t74106 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74106_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,0,6,7,0,2] [9] [] t74106 = true := by
  decide +kernel
def t74105 : CertTree := (.branch false t112716 [(3,t112717),(4,t112718),(6,t112719),(9,t112720)])
theorem t74105_ok : checkTreeNode 12 85 10 [3,1,8,0,0,5,0,6,7,0,2] [] [] t74105 = true := by
  dsimp only [t74105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112716_ok,t112717_ok,t112718_ok,t112719_ok,t112720_ok]
  decide +kernel
def t74104 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74104_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,6,9,8,2] [] [] t74104 = true := by
  decide +kernel
def t74103 : CertTree := (.advance 9 11 t112715)
theorem t74103_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,7,6,0,8,2] [] [] t74103 = true := by
  dsimp only [t74103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112715_ok]
  decide +kernel
def t74102 : CertTree := (.advance 9 11 t112714)
theorem t74102_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,7,6,0,8,2] [] [] t74102 = true := by
  dsimp only [t74102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112714_ok]
  decide +kernel
def t74101 : CertTree := (.conflictDup 1 3 9 11)
theorem t74101_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,7,6,0,8,2] [] [] t74101 = true := by
  decide +kernel
def t74100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t74100_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,6,0,8,2] [9] [] t74100 = true := by
  decide +kernel
def t74099 : CertTree := (.branch false t112710 [(2,t112711),(4,t112712),(8,t112713)])
theorem t74099_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,7,6,0,9,2] [] [] t74099 = true := by
  dsimp only [t74099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112710_ok,t112711_ok,t112712_ok,t112713_ok]
  decide +kernel
def t74098 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74098_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,7,6,9,0,2] [] [] t74098 = true := by
  decide +kernel
def t74097 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t74097_ok : checkTreeNode 12 85 10 [3,1,0,8,9,5,7,6,0,0,2] [] [] t74097 = true := by
  decide +kernel
def t74096 : CertTree := (.conflictDup 0 3 6 8)
theorem t74096_ok : checkTreeNode 12 85 10 [3,1,9,8,0,5,7,6,0,0,2] [] [] t74096 = true := by
  decide +kernel
def t74095 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74095_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,7,6,0,0,2] [9] [] t74095 = true := by
  decide +kernel
def t74094 : CertTree := (.advance 9 11 t112709)
theorem t74094_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,6,9,8,2] [] [] t74094 = true := by
  dsimp only [t74094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112709_ok]
  decide +kernel
def t74093 : CertTree := (.advance 9 11 t112708)
theorem t74093_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,9,6,0,8,2] [] [] t74093 = true := by
  dsimp only [t74093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112708_ok]
  decide +kernel
def t74092 : CertTree := (.advance 9 11 t112707)
theorem t74092_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,0,6,0,8,2] [] [] t74092 = true := by
  dsimp only [t74092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112707_ok]
  decide +kernel
def t74091 : CertTree := (.conflictDup 1 3 9 11)
theorem t74091_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,0,6,0,8,2] [] [] t74091 = true := by
  decide +kernel
def t74090 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t74090_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,6,0,8,2] [9] [] t74090 = true := by
  decide +kernel
def t74089 : CertTree := (.branch false t112703 [(2,t112704),(3,t112705),(6,t112706)])
theorem t74089_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,6,8,9,2] [] [] t74089 = true := by
  dsimp only [t74089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112703_ok,t112704_ok,t112705_ok,t112706_ok]
  decide +kernel
def t74088 : CertTree := (.conflictDup 5 7 7 9)
theorem t74088_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,9,6,8,0,2] [] [] t74088 = true := by
  decide +kernel
def t74087 : CertTree := (.branch false t112699 [(2,t112700),(6,t112701),(9,t112702)])
theorem t74087_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,0,6,8,0,2] [] [] t74087 = true := by
  dsimp only [t74087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112699_ok,t112700_ok,t112701_ok,t112702_ok]
  decide +kernel
def t74086 : CertTree := (.dual 10001 [(625,p 0xb96a48b520992730839468c41862082902),(938,p 0x5a944473982108),(2187,p 0x16a50739c2108)] [])
theorem t74086_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,0,6,8,0,2] [] [] t74086 = true := by
  decide +kernel
def t74085 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t74085_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,6,8,0,2] [9] [] t74085 = true := by
  decide +kernel
def t74084 : CertTree := (.branch false t112695 [(2,t112696),(3,t112697),(8,t112698)])
theorem t74084_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,8,6,0,9,2] [] [] t74084 = true := by
  dsimp only [t74084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112695_ok,t112696_ok,t112697_ok,t112698_ok]
  decide +kernel
def t74083 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74083_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,8,6,9,0,2] [] [] t74083 = true := by
  decide +kernel
def t74082 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t74082_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,8,6,0,0,2] [] [] t74082 = true := by
  decide +kernel
def t74081 : CertTree := (.conflictDup 0 3 5 7)
theorem t74081_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,8,6,0,0,2] [] [] t74081 = true := by
  decide +kernel
def t74080 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t74080_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,8,6,0,0,2] [9] [] t74080 = true := by
  decide +kernel
def t74079 : CertTree := (.branch false t112691 [(2,t112692),(6,t112693),(8,t112694)])
theorem t74079_ok : checkTreeNode 12 85 10 [3,1,0,8,7,5,0,6,0,9,2] [] [] t74079 = true := by
  dsimp only [t74079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112691_ok,t112692_ok,t112693_ok,t112694_ok]
  decide +kernel
def t74078 : CertTree := (.conflictDup 3 5 7 9)
theorem t74078_ok : checkTreeNode 12 85 10 [3,1,0,8,7,5,0,6,9,0,2] [] [] t74078 = true := by
  decide +kernel
def t74077 : CertTree := (.conflictDup 3 5 6 8)
theorem t74077_ok : checkTreeNode 12 85 10 [3,1,0,8,7,5,9,6,0,0,2] [] [] t74077 = true := by
  decide +kernel
def t74076 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t74076_ok : checkTreeNode 12 85 10 [3,1,9,8,7,5,0,6,0,0,2] [] [] t74076 = true := by
  decide +kernel
def t74075 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t74075_ok : checkTreeNode 12 85 10 [3,1,0,8,7,5,0,6,0,0,2] [9] [] t74075 = true := by
  decide +kernel
def t39921 : CertTree := (.advance 9 11 t74119)
theorem t39921_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,6,8,7,2] [] [] t39921 = true := by
  dsimp only [t39921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74119_ok]
  decide +kernel
def t39920 : CertTree := (.advance 9 11 t74118)
theorem t39920_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,8,6,0,7,2] [] [] t39920 = true := by
  dsimp only [t39920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74118_ok]
  decide +kernel
def t39919 : CertTree := (.advance 9 11 t74117)
theorem t39919_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,0,6,0,7,2] [] [] t39919 = true := by
  dsimp only [t39919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74117_ok]
  decide +kernel
def t39918 : CertTree := (.advance 9 11 t74116)
theorem t39918_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,0,6,0,7,2] [] [] t39918 = true := by
  dsimp only [t39918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74116_ok]
  decide +kernel
def t39917 : CertTree := (.conflictDup 1 3 9 11)
theorem t39917_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,0,6,0,7,2] [] [] t39917 = true := by
  decide +kernel
def t39916 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t39916_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,6,0,7,2] [8] [] t39916 = true := by
  decide +kernel
def t39915 : CertTree := (.branch false t74111 [(2,t74112),(3,t74113),(4,t74114),(6,t74115)])
theorem t39915_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,6,7,8,2] [] [] t39915 = true := by
  dsimp only [t39915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74111_ok,t74112_ok,t74113_ok,t74114_ok,t74115_ok]
  decide +kernel
def t39914 : CertTree := (.conflictDup 5 7 7 9)
theorem t39914_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,8,6,7,0,2] [] [] t39914 = true := by
  decide +kernel
def t39913 : CertTree := (.conflictDup 4 6 7 9)
theorem t39913_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,0,6,7,0,2] [] [] t39913 = true := by
  decide +kernel
def t39912 : CertTree := (.branch false t74106 [(2,t74107),(4,t74108),(6,t74109),(9,t74110)])
theorem t39912_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,0,6,7,0,2] [] [] t39912 = true := by
  dsimp only [t39912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74106_ok,t74107_ok,t74108_ok,t74109_ok,t74110_ok]
  decide +kernel
def t39911 : CertTree := (.advance 1 3 t74105)
theorem t39911_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,0,6,7,0,2] [] [] t39911 = true := by
  dsimp only [t39911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74105_ok]
  decide +kernel
def t39910 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t39910_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,6,7,0,2] [8] [] t39910 = true := by
  decide +kernel
def t39909 : CertTree := (.branch false t74100 [(2,t74101),(3,t74102),(4,t74103),(8,t74104)])
theorem t39909_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,7,6,0,8,2] [] [] t39909 = true := by
  dsimp only [t39909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74100_ok,t74101_ok,t74102_ok,t74103_ok,t74104_ok]
  decide +kernel
def t39908 : CertTree := (.dual 6 [(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t39908_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,7,6,8,0,2] [] [] t39908 = true := by
  decide +kernel
def t39907 : CertTree := (.conflictDup 4 6 6 8)
theorem t39907_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,7,6,0,0,2] [] [] t39907 = true := by
  decide +kernel
def t39906 : CertTree := (.branch false t74095 [(2,t74096),(4,t74097),(8,t74098),(9,t74099)])
theorem t39906_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,7,6,0,0,2] [] [] t39906 = true := by
  dsimp only [t39906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74095_ok,t74096_ok,t74097_ok,t74098_ok,t74099_ok]
  decide +kernel
def t39905 : CertTree := (.conflictDup 0 3 5 7)
theorem t39905_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,7,6,0,0,2] [] [] t39905 = true := by
  decide +kernel
def t39904 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t39904_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,7,6,0,0,2] [8] [] t39904 = true := by
  decide +kernel
def t39903 : CertTree := (.branch false t74090 [(2,t74091),(3,t74092),(6,t74093),(8,t74094)])
theorem t39903_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,0,6,0,8,2] [] [] t39903 = true := by
  dsimp only [t39903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74090_ok,t74091_ok,t74092_ok,t74093_ok,t74094_ok]
  decide +kernel
def t39902 : CertTree := (.branch false t74085 [(2,t74086),(3,t74087),(6,t74088),(9,t74089)])
theorem t39902_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,0,6,8,0,2] [] [] t39902 = true := by
  dsimp only [t39902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74085_ok,t74086_ok,t74087_ok,t74088_ok,t74089_ok]
  decide +kernel
def t39901 : CertTree := (.branch false t74080 [(2,t74081),(3,t74082),(8,t74083),(9,t74084)])
theorem t39901_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,8,6,0,0,2] [] [] t39901 = true := by
  dsimp only [t39901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74080_ok,t74081_ok,t74082_ok,t74083_ok,t74084_ok]
  decide +kernel
def t39900 : CertTree := (.branch false t74075 [(2,t74076),(6,t74077),(8,t74078),(9,t74079)])
theorem t39900_ok : checkTreeNode 12 85 9 [3,1,0,8,7,5,0,6,0,0,2] [] [] t39900 = true := by
  dsimp only [t39900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74075_ok,t74076_ok,t74077_ok,t74078_ok,t74079_ok]
  decide +kernel
def t39899 : CertTree := (.conflictDup 0 3 4 6)
theorem t39899_ok : checkTreeNode 12 85 9 [3,1,8,0,7,5,0,6,0,0,2] [] [] t39899 = true := by
  decide +kernel
def t39898 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t39898_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,0,6,0,0,2] [8] [] t39898 = true := by
  decide +kernel
def t19729 : CertTree := (.conflictDup 1 3 9 11)
theorem t19729_ok : checkTreeNode 12 85 8 [3,1,7,0,0,5,0,0,0,6,2] [] [] t19729 = true := by
  decide +kernel
def t19728 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t19728_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,0,0,6,2] [7] [] t19728 = true := by
  decide +kernel
def t19720 : CertTree := (.branch false t39916 [(2,t39917),(3,t39918),(4,t39919),(6,t39920),(8,t39921)])
theorem t19720_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,6,0,7,2] [] [] t19720 = true := by
  dsimp only [t19720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39916_ok,t39917_ok,t39918_ok,t39919_ok,t39920_ok,t39921_ok]
  decide +kernel
def t19719 : CertTree := (.branch false t39910 [(2,t39911),(3,t39912),(4,t39913),(6,t39914),(9,t39915)])
theorem t19719_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,6,7,0,2] [] [] t19719 = true := by
  dsimp only [t19719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39910_ok,t39911_ok,t39912_ok,t39913_ok,t39914_ok,t39915_ok]
  decide +kernel
def t19718 : CertTree := (.branch false t39904 [(2,t39905),(3,t39906),(4,t39907),(8,t39908),(9,t39909)])
theorem t19718_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,7,6,0,0,2] [] [] t19718 = true := by
  dsimp only [t19718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39904_ok,t39905_ok,t39906_ok,t39907_ok,t39908_ok,t39909_ok]
  decide +kernel
def t19717 : CertTree := (.branch false t39898 [(2,t39899),(3,t39900),(6,t39901),(8,t39902),(9,t39903)])
theorem t19717_ok : checkTreeNode 12 85 8 [3,1,0,0,7,5,0,6,0,0,2] [] [] t19717 = true := by
  dsimp only [t19717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39898_ok,t39899_ok,t39900_ok,t39901_ok,t39902_ok,t39903_ok]
  decide +kernel
end Pure12L85
