import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210415 : CertTree := (.conflictDup 3 7 7 11)
theorem t210415_ok : checkTreeNode 12 85 17 [1,8,13,6,14,4,7,16,10,2,3] [] [] t210415 = true := by
  decide +kernel
def t210414 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210414_ok : checkTreeNode 12 85 17 [1,8,13,6,14,4,7,0,10,2,3] [16] [] t210414 = true := by
  decide +kernel
def t208877 : CertTree := (.conflictDup 6 8 8 11)
theorem t208877_ok : checkTreeNode 12 85 16 [1,9,0,6,8,4,7,13,15,2,3] [] [] t208877 = true := by
  decide +kernel
def t208876 : CertTree := (.conflictDup 1 3 5 8)
theorem t208876_ok : checkTreeNode 12 85 16 [1,9,15,6,8,4,7,13,0,2,3] [] [] t208876 = true := by
  decide +kernel
def t208875 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208875_ok : checkTreeNode 12 85 16 [1,9,0,6,8,4,7,13,0,2,3] [15] [] t208875 = true := by
  decide +kernel
def t208874 : CertTree := (.branch false t210414 [(7,t210415)])
theorem t208874_ok : checkTreeNode 12 85 16 [1,8,13,6,14,4,7,0,10,2,3] [] [] t208874 = true := by
  dsimp only [t208874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210414_ok,t210415_ok]
  decide +kernel
def t208873 : CertTree := (.conflictDup 3 6 8 10)
theorem t208873_ok : checkTreeNode 12 85 16 [1,8,0,6,7,4,10,12,15,2,3] [] [] t208873 = true := by
  decide +kernel
def t208872 : CertTree := (.conflictDup 2 4 4 7)
theorem t208872_ok : checkTreeNode 12 85 16 [1,8,15,6,7,4,10,12,0,2,3] [] [] t208872 = true := by
  decide +kernel
def t208871 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208871_ok : checkTreeNode 12 85 16 [1,8,0,6,7,4,10,12,0,2,3] [15] [] t208871 = true := by
  decide +kernel
def t208870 : CertTree := (.conflictDup 2 4 7 10)
theorem t208870_ok : checkTreeNode 12 85 16 [1,7,15,6,12,4,13,10,9,2,3] [] [] t208870 = true := by
  decide +kernel
def t208869 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208869_ok : checkTreeNode 12 85 16 [1,7,0,6,12,4,13,10,9,2,3] [15] [] t208869 = true := by
  decide +kernel
def t203790 : CertTree := (.branch false t208875 [(2,t208876),(8,t208877)])
theorem t203790_ok : checkTreeNode 12 85 15 [1,9,0,6,8,4,7,13,0,2,3] [] [] t203790 = true := by
  dsimp only [t203790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208875_ok,t208876_ok,t208877_ok]
  decide +kernel
def t203789 : CertTree := (.conflictDup 4 7 7 10)
theorem t203789_ok : checkTreeNode 12 85 15 [1,8,0,6,14,4,7,13,10,2,3] [] [] t203789 = true := by
  decide +kernel
def t203788 : CertTree := (.conflictDup 1 4 7 11)
theorem t203788_ok : checkTreeNode 12 85 15 [1,8,14,6,0,4,7,13,10,2,3] [] [] t203788 = true := by
  decide +kernel
def t203787 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203787_ok : checkTreeNode 12 85 15 [1,8,0,6,0,4,7,13,10,2,3] [14] [] t203787 = true := by
  decide +kernel
def t203786 : CertTree := (.conflictDup 4 7 7 9)
theorem t203786_ok : checkTreeNode 12 85 15 [1,8,0,6,13,4,7,14,10,2,3] [] [] t203786 = true := by
  decide +kernel
def t203785 : CertTree := (.conflictDup 0 3 3 6)
theorem t203785_ok : checkTreeNode 12 85 15 [1,8,14,6,13,4,7,0,10,2,3] [] [] t203785 = true := by
  decide +kernel
def t203784 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203784_ok : checkTreeNode 12 85 15 [1,8,0,6,13,4,7,0,10,2,3] [14] [] t203784 = true := by
  decide +kernel
def t203783 : CertTree := (.conflictDup 1 3 6 8)
theorem t203783_ok : checkTreeNode 12 85 15 [1,8,13,6,0,4,7,14,10,2,3] [] [] t203783 = true := by
  decide +kernel
def t203782 : CertTree := (.advance 8 11 t208874)
theorem t203782_ok : checkTreeNode 12 85 15 [1,8,13,6,14,4,7,0,10,2,3] [] [] t203782 = true := by
  dsimp only [t203782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208874_ok]
  decide +kernel
def t203781 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203781_ok : checkTreeNode 12 85 15 [1,8,13,6,0,4,7,0,10,2,3] [14] [] t203781 = true := by
  decide +kernel
def t203780 : CertTree := (.conflictDup 5 7 8 10)
theorem t203780_ok : checkTreeNode 12 85 15 [1,9,0,6,7,4,12,8,14,2,3] [] [] t203780 = true := by
  decide +kernel
def t203779 : CertTree := (.conflictDup 2 4 6 8)
theorem t203779_ok : checkTreeNode 12 85 15 [1,9,14,6,7,4,12,8,0,2,3] [] [] t203779 = true := by
  decide +kernel
def t203778 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203778_ok : checkTreeNode 12 85 15 [1,9,0,6,7,4,12,8,0,2,3] [14] [] t203778 = true := by
  decide +kernel
def t203777 : CertTree := (.conflictDup 5 7 8 10)
theorem t203777_ok : checkTreeNode 12 85 15 [1,8,0,6,7,4,12,10,14,2,3] [] [] t203777 = true := by
  decide +kernel
def t203776 : CertTree := (.conflictDup 1 3 6 8)
theorem t203776_ok : checkTreeNode 12 85 15 [1,8,14,6,7,4,12,10,0,2,3] [] [] t203776 = true := by
  decide +kernel
def t203775 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203775_ok : checkTreeNode 12 85 15 [1,8,0,6,7,4,12,10,0,2,3] [14] [] t203775 = true := by
  decide +kernel
def t203774 : CertTree := (.branch false t208871 [(2,t208872),(8,t208873)])
theorem t203774_ok : checkTreeNode 12 85 15 [1,8,0,6,7,4,10,12,0,2,3] [] [] t203774 = true := by
  dsimp only [t203774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208871_ok,t208872_ok,t208873_ok]
  decide +kernel
def t203773 : CertTree := (.branch false t208869 [(2,t208870)])
theorem t203773_ok : checkTreeNode 12 85 15 [1,7,0,6,12,4,13,10,9,2,3] [] [] t203773 = true := by
  dsimp only [t203773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208869_ok,t208870_ok]
  decide +kernel
def t203772 : CertTree := (.conflictDup 3 5 6 8)
theorem t203772_ok : checkTreeNode 12 85 15 [1,7,0,6,14,4,9,11,10,2,3] [] [] t203772 = true := by
  decide +kernel
def t203771 : CertTree := (.conflictDup 1 3 7 9)
theorem t203771_ok : checkTreeNode 12 85 15 [1,7,14,6,0,4,9,11,10,2,3] [] [] t203771 = true := by
  decide +kernel
def t203770 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203770_ok : checkTreeNode 12 85 15 [1,7,0,6,0,4,9,11,10,2,3] [14] [] t203770 = true := by
  decide +kernel
def t203769 : CertTree := (.conflictDup 1 4 7 9)
theorem t203769_ok : checkTreeNode 12 85 15 [1,7,11,6,0,4,9,14,10,2,3] [] [] t203769 = true := by
  decide +kernel
def t203768 : CertTree := (.conflictDup 1 3 4 6)
theorem t203768_ok : checkTreeNode 12 85 15 [1,7,11,6,14,4,9,0,10,2,3] [] [] t203768 = true := by
  decide +kernel
def t203767 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203767_ok : checkTreeNode 12 85 15 [1,7,11,6,0,4,9,0,10,2,3] [14] [] t203767 = true := by
  decide +kernel
def t191548 : CertTree := (.conflictDup 3 5 8 11)
theorem t191548_ok : checkTreeNode 12 85 14 [1,9,0,6,12,4,7,8,13,2,3] [] [] t191548 = true := by
  decide +kernel
def t191547 : CertTree := (.conflictDup 2 4 5 8)
theorem t191547_ok : checkTreeNode 12 85 14 [1,9,13,6,12,4,7,8,0,2,3] [] [] t191547 = true := by
  decide +kernel
def t191546 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191546_ok : checkTreeNode 12 85 14 [1,9,0,6,12,4,7,8,0,2,3] [13] [] t191546 = true := by
  decide +kernel
def t191545 : CertTree := (.conflictDup 2 4 8 11)
theorem t191545_ok : checkTreeNode 12 85 14 [1,9,12,6,0,4,7,8,13,2,3] [] [] t191545 = true := by
  decide +kernel
def t191544 : CertTree := (.conflictDup 3 5 5 8)
theorem t191544_ok : checkTreeNode 12 85 14 [1,9,12,6,13,4,7,8,0,2,3] [] [] t191544 = true := by
  decide +kernel
def t191543 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191543_ok : checkTreeNode 12 85 14 [1,9,12,6,0,4,7,8,0,2,3] [13] [] t191543 = true := by
  decide +kernel
def t191542 : CertTree := (.conflictDup 3 6 8 11)
theorem t191542_ok : checkTreeNode 12 85 14 [1,9,0,6,8,4,7,0,13,2,3] [] [] t191542 = true := by
  decide +kernel
def t191541 : CertTree := (.advance 3 5 t203790)
theorem t191541_ok : checkTreeNode 12 85 14 [1,9,0,6,8,4,7,13,0,2,3] [] [] t191541 = true := by
  dsimp only [t191541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203790_ok]
  decide +kernel
def t191540 : CertTree := (.conflictDup 2 4 4 7)
theorem t191540_ok : checkTreeNode 12 85 14 [1,9,13,6,8,4,7,0,0,2,3] [] [] t191540 = true := by
  decide +kernel
def t191539 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t191539_ok : checkTreeNode 12 85 14 [1,9,0,6,8,4,7,0,0,2,3] [13] [] t191539 = true := by
  decide +kernel
def t191538 : CertTree := (.branch false t203787 [(2,t203788),(4,t203789)])
theorem t191538_ok : checkTreeNode 12 85 14 [1,8,0,6,0,4,7,13,10,2,3] [] [] t191538 = true := by
  dsimp only [t191538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203787_ok,t203788_ok,t203789_ok]
  decide +kernel
def t191537 : CertTree := (.branch false t203784 [(2,t203785),(7,t203786)])
theorem t191537_ok : checkTreeNode 12 85 14 [1,8,0,6,13,4,7,0,10,2,3] [] [] t191537 = true := by
  dsimp only [t191537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203784_ok,t203785_ok,t203786_ok]
  decide +kernel
def t191536 : CertTree := (.branch false t203781 [(4,t203782),(7,t203783)])
theorem t191536_ok : checkTreeNode 12 85 14 [1,8,13,6,0,4,7,0,10,2,3] [] [] t191536 = true := by
  dsimp only [t191536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203781_ok,t203782_ok,t203783_ok]
  decide +kernel
def t191535 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t191535_ok : checkTreeNode 12 85 14 [1,8,0,6,0,4,7,0,10,2,3] [13] [] t191535 = true := by
  decide +kernel
def t191534 : CertTree := (.conflictDup 3 5 8 11)
theorem t191534_ok : checkTreeNode 12 85 14 [1,8,0,6,12,4,7,10,13,2,3] [] [] t191534 = true := by
  decide +kernel
def t191533 : CertTree := (.conflictDup 1 3 5 8)
theorem t191533_ok : checkTreeNode 12 85 14 [1,8,13,6,12,4,7,10,0,2,3] [] [] t191533 = true := by
  decide +kernel
def t191532 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191532_ok : checkTreeNode 12 85 14 [1,8,0,6,12,4,7,10,0,2,3] [13] [] t191532 = true := by
  decide +kernel
def t191531 : CertTree := (.conflictDup 3 7 7 10)
theorem t191531_ok : checkTreeNode 12 85 14 [1,8,0,6,10,4,7,12,13,2,3] [] [] t191531 = true := by
  decide +kernel
def t191530 : CertTree := (.conflictDup 2 4 6 8)
theorem t191530_ok : checkTreeNode 12 85 14 [1,8,13,6,10,4,7,12,0,2,3] [] [] t191530 = true := by
  decide +kernel
def t191529 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191529_ok : checkTreeNode 12 85 14 [1,8,0,6,10,4,7,12,0,2,3] [13] [] t191529 = true := by
  decide +kernel
def t191528 : CertTree := (.conflictDup 0 4 7 9)
theorem t191528_ok : checkTreeNode 12 85 14 [1,8,10,6,0,4,7,13,12,2,3] [] [] t191528 = true := by
  decide +kernel
def t191527 : CertTree := (.conflictDup 4 6 8 11)
theorem t191527_ok : checkTreeNode 12 85 14 [1,8,10,6,13,4,7,0,12,2,3] [] [] t191527 = true := by
  decide +kernel
def t191526 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t191526_ok : checkTreeNode 12 85 14 [1,8,10,6,0,4,7,0,12,2,3] [13] [] t191526 = true := by
  decide +kernel
def t191525 : CertTree := (.branch false t203778 [(2,t203779),(8,t203780)])
theorem t191525_ok : checkTreeNode 12 85 14 [1,9,0,6,7,4,12,8,0,2,3] [] [] t191525 = true := by
  dsimp only [t191525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203778_ok,t203779_ok,t203780_ok]
  decide +kernel
def t191524 : CertTree := (.branch false t203775 [(2,t203776),(8,t203777)])
theorem t191524_ok : checkTreeNode 12 85 14 [1,8,0,6,7,4,12,10,0,2,3] [] [] t191524 = true := by
  dsimp only [t191524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203775_ok,t203776_ok,t203777_ok]
  decide +kernel
def t191523 : CertTree := (.advance 5 7 t203774)
theorem t191523_ok : checkTreeNode 12 85 14 [1,8,0,6,7,4,10,12,0,2,3] [] [] t191523 = true := by
  dsimp only [t191523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203774_ok]
  decide +kernel
def t191522 : CertTree := (.conflictDup 3 5 7 9)
theorem t191522_ok : checkTreeNode 12 85 14 [1,7,0,6,13,4,12,10,9,2,3] [] [] t191522 = true := by
  decide +kernel
def t191521 : CertTree := (.conflictDup 0 3 7 10)
theorem t191521_ok : checkTreeNode 12 85 14 [1,7,13,6,0,4,12,10,9,2,3] [] [] t191521 = true := by
  decide +kernel
def t191520 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191520_ok : checkTreeNode 12 85 14 [1,7,0,6,0,4,12,10,9,2,3] [13] [] t191520 = true := by
  decide +kernel
def t191519 : CertTree := (.advance 8 11 t203773)
theorem t191519_ok : checkTreeNode 12 85 14 [1,7,0,6,12,4,13,10,9,2,3] [] [] t191519 = true := by
  dsimp only [t191519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203773_ok]
  decide +kernel
def t191518 : CertTree := (.conflictDup 0 3 7 10)
theorem t191518_ok : checkTreeNode 12 85 14 [1,7,13,6,12,4,0,10,9,2,3] [] [] t191518 = true := by
  decide +kernel
def t191517 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t191517_ok : checkTreeNode 12 85 14 [1,7,0,6,12,4,0,10,9,2,3] [13] [] t191517 = true := by
  decide +kernel
def t191516 : CertTree := (.branch false t203770 [(2,t203771),(4,t203772)])
theorem t191516_ok : checkTreeNode 12 85 14 [1,7,0,6,0,4,9,11,10,2,3] [] [] t191516 = true := by
  dsimp only [t191516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203770_ok,t203771_ok,t203772_ok]
  decide +kernel
def t191515 : CertTree := (.branch false t203767 [(4,t203768),(7,t203769)])
theorem t191515_ok : checkTreeNode 12 85 14 [1,7,11,6,0,4,9,0,10,2,3] [] [] t191515 = true := by
  dsimp only [t191515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203767_ok,t203768_ok,t203769_ok]
  decide +kernel
def t167130 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t167130_ok : checkTreeNode 12 85 13 [1,9,0,6,0,4,7,8,12,2,3] [] [] t167130 = true := by
  decide +kernel
def t167129 : CertTree := (.branch false t191546 [(2,t191547),(8,t191548)])
theorem t167129_ok : checkTreeNode 12 85 13 [1,9,0,6,12,4,7,8,0,2,3] [] [] t167129 = true := by
  dsimp only [t167129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191546_ok,t191547_ok,t191548_ok]
  decide +kernel
def t167128 : CertTree := (.branch false t191543 [(4,t191544),(8,t191545)])
theorem t167128_ok : checkTreeNode 12 85 13 [1,9,12,6,0,4,7,8,0,2,3] [] [] t167128 = true := by
  dsimp only [t167128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191543_ok,t191544_ok,t191545_ok]
  decide +kernel
def t167127 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167127_ok : checkTreeNode 12 85 13 [1,9,0,6,0,4,7,8,0,2,3] [12] [] t167127 = true := by
  decide +kernel
def t167126 : CertTree := (.branch false t191539 [(2,t191540),(7,t191541),(8,t191542)])
theorem t167126_ok : checkTreeNode 12 85 13 [1,9,0,6,8,4,7,0,0,2,3] [] [] t167126 = true := by
  dsimp only [t167126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191539_ok,t191540_ok,t191541_ok,t191542_ok]
  decide +kernel
def t167125 : CertTree := (.conflictDup 1 3 8 11)
theorem t167125_ok : checkTreeNode 12 85 13 [1,9,8,6,0,4,7,0,12,2,3] [] [] t167125 = true := by
  decide +kernel
def t167124 : CertTree := (.conflictDup 1 4 5 8)
theorem t167124_ok : checkTreeNode 12 85 13 [1,9,8,6,0,4,7,12,0,2,3] [] [] t167124 = true := by
  decide +kernel
def t167123 : CertTree := (.conflictDup 1 4 4 7)
theorem t167123_ok : checkTreeNode 12 85 13 [1,9,8,6,12,4,7,0,0,2,3] [] [] t167123 = true := by
  decide +kernel
def t167122 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167122_ok : checkTreeNode 12 85 13 [1,9,8,6,0,4,7,0,0,2,3] [12] [] t167122 = true := by
  decide +kernel
def t167121 : CertTree := (.branch false t191535 [(2,t191536),(4,t191537),(7,t191538)])
theorem t167121_ok : checkTreeNode 12 85 13 [1,8,0,6,0,4,7,0,10,2,3] [] [] t167121 = true := by
  dsimp only [t167121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191535_ok,t191536_ok,t191537_ok,t191538_ok]
  decide +kernel
def t167120 : CertTree := (.conflictDup 6 8 8 11)
theorem t167120_ok : checkTreeNode 12 85 13 [1,8,0,6,0,4,7,10,12,2,3] [] [] t167120 = true := by
  decide +kernel
def t167119 : CertTree := (.branch false t191532 [(2,t191533),(8,t191534)])
theorem t167119_ok : checkTreeNode 12 85 13 [1,8,0,6,12,4,7,10,0,2,3] [] [] t167119 = true := by
  dsimp only [t167119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191532_ok,t191533_ok,t191534_ok]
  decide +kernel
def t167118 : CertTree := (.conflictDup 0 3 5 8)
theorem t167118_ok : checkTreeNode 12 85 13 [1,8,12,6,0,4,7,10,0,2,3] [] [] t167118 = true := by
  decide +kernel
def t167117 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167117_ok : checkTreeNode 12 85 13 [1,8,0,6,0,4,7,10,0,2,3] [12] [] t167117 = true := by
  decide +kernel
def t167116 : CertTree := (.conflictDup 4 6 8 10)
theorem t167116_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,7,0,12,2,3] [] [] t167116 = true := by
  decide +kernel
def t167115 : CertTree := (.branch false t191529 [(2,t191530),(8,t191531)])
theorem t167115_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,7,12,0,2,3] [] [] t167115 = true := by
  dsimp only [t167115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191529_ok,t191530_ok,t191531_ok]
  decide +kernel
def t167114 : CertTree := (.conflictDup 0 3 4 7)
theorem t167114_ok : checkTreeNode 12 85 13 [1,8,12,6,10,4,7,0,0,2,3] [] [] t167114 = true := by
  decide +kernel
def t167113 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167113_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,7,0,0,2,3] [12] [] t167113 = true := by
  decide +kernel
def t167112 : CertTree := (.branch false t191526 [(4,t191527),(7,t191528)])
theorem t167112_ok : checkTreeNode 12 85 13 [1,8,10,6,0,4,7,0,12,2,3] [] [] t167112 = true := by
  dsimp only [t167112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191526_ok,t191527_ok,t191528_ok]
  decide +kernel
def t167111 : CertTree := (.conflictDup 0 3 6 8)
theorem t167111_ok : checkTreeNode 12 85 13 [1,8,10,6,0,4,7,12,0,2,3] [] [] t167111 = true := by
  decide +kernel
def t167110 : CertTree := (.conflictDup 2 4 4 6)
theorem t167110_ok : checkTreeNode 12 85 13 [1,8,10,6,12,4,7,0,0,2,3] [] [] t167110 = true := by
  decide +kernel
def t167109 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167109_ok : checkTreeNode 12 85 13 [1,8,10,6,0,4,7,0,0,2,3] [12] [] t167109 = true := by
  decide +kernel
def t167108 : CertTree := (.conflictDup 3 6 8 11)
theorem t167108_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,0,8,12,2,3] [] [] t167108 = true := by
  decide +kernel
def t167107 : CertTree := (.advance 3 5 t191525)
theorem t167107_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,12,8,0,2,3] [] [] t167107 = true := by
  dsimp only [t167107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191525_ok]
  decide +kernel
def t167106 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t167106_ok : checkTreeNode 12 85 13 [1,9,12,6,7,4,0,8,0,2,3] [] [] t167106 = true := by
  decide +kernel
def t167105 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167105_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,0,8,0,2,3] [12] [] t167105 = true := by
  decide +kernel
def t167104 : CertTree := (.conflictDup 3 6 8 11)
theorem t167104_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,0,10,12,2,3] [] [] t167104 = true := by
  decide +kernel
def t167103 : CertTree := (.advance 3 5 t191524)
theorem t167103_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,12,10,0,2,3] [] [] t167103 = true := by
  dsimp only [t167103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191524_ok]
  decide +kernel
def t167102 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t167102_ok : checkTreeNode 12 85 13 [1,8,12,6,7,4,0,10,0,2,3] [] [] t167102 = true := by
  decide +kernel
def t167101 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t167101_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,0,10,0,2,3] [12] [] t167101 = true := by
  decide +kernel
def t167100 : CertTree := (.conflictDup 3 6 8 11)
theorem t167100_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,10,0,12,2,3] [] [] t167100 = true := by
  decide +kernel
def t167099 : CertTree := (.advance 3 5 t191523)
theorem t167099_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,10,12,0,2,3] [] [] t167099 = true := by
  dsimp only [t167099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191523_ok]
  decide +kernel
def t167098 : CertTree := (.conflictDup 0 3 4 7)
theorem t167098_ok : checkTreeNode 12 85 13 [1,8,12,6,7,4,10,0,0,2,3] [] [] t167098 = true := by
  decide +kernel
def t167097 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167097_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,10,0,0,2,3] [12] [] t167097 = true := by
  decide +kernel
def t167096 : CertTree := (.branch false t191520 [(2,t191521),(4,t191522)])
theorem t167096_ok : checkTreeNode 12 85 13 [1,7,0,6,0,4,12,10,9,2,3] [] [] t167096 = true := by
  dsimp only [t167096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191520_ok,t191521_ok,t191522_ok]
  decide +kernel
def t167095 : CertTree := (.branch false t191517 [(2,t191518),(6,t191519)])
theorem t167095_ok : checkTreeNode 12 85 13 [1,7,0,6,12,4,0,10,9,2,3] [] [] t167095 = true := by
  dsimp only [t167095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191517_ok,t191518_ok,t191519_ok]
  decide +kernel
def t167094 : CertTree := (.conflictDup 1 3 7 9)
theorem t167094_ok : checkTreeNode 12 85 13 [1,7,12,6,0,4,0,10,9,2,3] [] [] t167094 = true := by
  decide +kernel
def t167093 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t167093_ok : checkTreeNode 12 85 13 [1,7,0,6,0,4,0,10,9,2,3] [12] [] t167093 = true := by
  decide +kernel
def t167092 : CertTree := (.conflictDup 4 6 8 11)
theorem t167092_ok : checkTreeNode 12 85 13 [1,7,0,6,12,4,10,9,11,2,3] [] [] t167092 = true := by
  decide +kernel
def t167091 : CertTree := (.conflictDup 1 4 7 11)
theorem t167091_ok : checkTreeNode 12 85 13 [1,7,12,6,0,4,10,9,11,2,3] [] [] t167091 = true := by
  decide +kernel
def t167090 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t167090_ok : checkTreeNode 12 85 13 [1,7,0,6,0,4,10,9,11,2,3] [12] [] t167090 = true := by
  decide +kernel
def t167089 : CertTree := (.conflictDup 3 5 8 11)
theorem t167089_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,10,9,12,2,3] [] [] t167089 = true := by
  decide +kernel
def t167088 : CertTree := (.conflictDup 1 3 6 8)
theorem t167088_ok : checkTreeNode 12 85 13 [1,7,12,6,11,4,10,9,0,2,3] [] [] t167088 = true := by
  decide +kernel
def t167087 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167087_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,10,9,0,2,3] [12] [] t167087 = true := by
  decide +kernel
def t167086 : CertTree := (.conflictDup 2 4 8 11)
theorem t167086_ok : checkTreeNode 12 85 13 [1,7,11,6,10,4,0,9,12,2,3] [] [] t167086 = true := by
  decide +kernel
def t167085 : CertTree := (.conflictDup 0 4 5 8)
theorem t167085_ok : checkTreeNode 12 85 13 [1,7,11,6,10,4,12,9,0,2,3] [] [] t167085 = true := by
  decide +kernel
def t167084 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167084_ok : checkTreeNode 12 85 13 [1,7,11,6,10,4,0,9,0,2,3] [12] [] t167084 = true := by
  decide +kernel
def t167083 : CertTree := (.advance 5 7 t191516)
theorem t167083_ok : checkTreeNode 12 85 13 [1,7,0,6,0,4,9,11,10,2,3] [] [] t167083 = true := by
  dsimp only [t167083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191516_ok]
  decide +kernel
def t167082 : CertTree := (.advance 5 7 t191515)
theorem t167082_ok : checkTreeNode 12 85 13 [1,7,11,6,0,4,9,0,10,2,3] [] [] t167082 = true := by
  dsimp only [t167082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191515_ok]
  decide +kernel
def t167081 : CertTree := (.conflictDup 3 5 8 11)
theorem t167081_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,9,10,12,2,3] [] [] t167081 = true := by
  decide +kernel
def t167080 : CertTree := (.conflictDup 1 3 6 8)
theorem t167080_ok : checkTreeNode 12 85 13 [1,7,12,6,11,4,9,10,0,2,3] [] [] t167080 = true := by
  decide +kernel
def t167079 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167079_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,9,10,0,2,3] [12] [] t167079 = true := by
  decide +kernel
def t167078 : CertTree := (.conflictDup 5 7 8 10)
theorem t167078_ok : checkTreeNode 12 85 13 [1,7,0,6,9,4,10,11,12,2,3] [] [] t167078 = true := by
  decide +kernel
def t167077 : CertTree := (.conflictDup 1 4 5 8)
theorem t167077_ok : checkTreeNode 12 85 13 [1,7,12,6,9,4,10,11,0,2,3] [] [] t167077 = true := by
  decide +kernel
def t167076 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167076_ok : checkTreeNode 12 85 13 [1,7,0,6,9,4,10,11,0,2,3] [12] [] t167076 = true := by
  decide +kernel
def t167075 : CertTree := (.conflictDup 0 3 8 11)
theorem t167075_ok : checkTreeNode 12 85 13 [1,7,9,6,0,4,10,11,12,2,3] [] [] t167075 = true := by
  decide +kernel
def t167074 : CertTree := (.conflictDup 1 3 4 6)
theorem t167074_ok : checkTreeNode 12 85 13 [1,7,9,6,12,4,10,11,0,2,3] [] [] t167074 = true := by
  decide +kernel
def t167073 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167073_ok : checkTreeNode 12 85 13 [1,7,9,6,0,4,10,11,0,2,3] [12] [] t167073 = true := by
  decide +kernel
def t131385 : CertTree := (.branch false t167127 [(2,t167128),(4,t167129),(8,t167130)])
theorem t131385_ok : checkTreeNode 12 85 12 [1,9,0,6,0,4,7,8,0,2,3] [] [] t131385 = true := by
  dsimp only [t131385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167127_ok,t167128_ok,t167129_ok,t167130_ok]
  decide +kernel
def t131384 : CertTree := (.advance 4 6 t167126)
theorem t131384_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,7,0,0,2,3] [] [] t131384 = true := by
  dsimp only [t131384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167126_ok]
  decide +kernel
def t131383 : CertTree := (.branch false t167122 [(4,t167123),(7,t167124),(8,t167125)])
theorem t131383_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,7,0,0,2,3] [] [] t131383 = true := by
  dsimp only [t131383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167122_ok,t167123_ok,t167124_ok,t167125_ok]
  decide +kernel
def t131382 : CertTree := (.advance 8 10 t167121)
theorem t131382_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,7,0,10,2,3] [] [] t131382 = true := by
  dsimp only [t131382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167121_ok]
  decide +kernel
def t131381 : CertTree := (.branch false t167117 [(2,t167118),(4,t167119),(8,t167120)])
theorem t131381_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,7,10,0,2,3] [] [] t131381 = true := by
  dsimp only [t131381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167117_ok,t167118_ok,t167119_ok,t167120_ok]
  decide +kernel
def t131380 : CertTree := (.branch false t167113 [(2,t167114),(7,t167115),(8,t167116)])
theorem t131380_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,7,0,0,2,3] [] [] t131380 = true := by
  dsimp only [t131380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167113_ok,t167114_ok,t167115_ok,t167116_ok]
  decide +kernel
def t131379 : CertTree := (.branch false t167109 [(4,t167110),(7,t167111),(8,t167112)])
theorem t131379_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,7,0,0,2,3] [] [] t131379 = true := by
  dsimp only [t131379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167109_ok,t167110_ok,t167111_ok,t167112_ok]
  decide +kernel
def t131378 : CertTree := (.branch false t167105 [(2,t167106),(6,t167107),(8,t167108)])
theorem t131378_ok : checkTreeNode 12 85 12 [1,9,0,6,7,4,0,8,0,2,3] [] [] t131378 = true := by
  dsimp only [t131378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167105_ok,t167106_ok,t167107_ok,t167108_ok]
  decide +kernel
def t131377 : CertTree := (.branch false t167101 [(2,t167102),(6,t167103),(8,t167104)])
theorem t131377_ok : checkTreeNode 12 85 12 [1,8,0,6,7,4,0,10,0,2,3] [] [] t131377 = true := by
  dsimp only [t131377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167101_ok,t167102_ok,t167103_ok,t167104_ok]
  decide +kernel
def t131376 : CertTree := (.branch false t167097 [(2,t167098),(7,t167099),(8,t167100)])
theorem t131376_ok : checkTreeNode 12 85 12 [1,8,0,6,7,4,10,0,0,2,3] [] [] t131376 = true := by
  dsimp only [t131376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167097_ok,t167098_ok,t167099_ok,t167100_ok]
  decide +kernel
def t131375 : CertTree := (.conflictDup 1 3 8 11)
theorem t131375_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,0,8,11,2,3] [] [] t131375 = true := by
  decide +kernel
def t131374 : CertTree := (.conflictDup 0 4 5 8)
theorem t131374_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,11,8,0,2,3] [] [] t131374 = true := by
  decide +kernel
def t131373 : CertTree := (.conflictDup 0 3 3 5)
theorem t131373_ok : checkTreeNode 12 85 12 [1,9,7,6,11,4,0,8,0,2,3] [] [] t131373 = true := by
  decide +kernel
def t131372 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131372_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,0,8,0,2,3] [11] [] t131372 = true := by
  decide +kernel
def t131371 : CertTree := (.conflictDup 1 3 8 11)
theorem t131371_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,8,0,11,2,3] [] [] t131371 = true := by
  decide +kernel
def t131370 : CertTree := (.conflictDup 0 4 5 8)
theorem t131370_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,8,11,0,2,3] [] [] t131370 = true := by
  decide +kernel
def t131369 : CertTree := (.conflictDup 0 4 4 7)
theorem t131369_ok : checkTreeNode 12 85 12 [1,9,7,6,11,4,8,0,0,2,3] [] [] t131369 = true := by
  decide +kernel
def t131368 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131368_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,8,0,0,2,3] [11] [] t131368 = true := by
  decide +kernel
def t131367 : CertTree := (.conflictDup 0 3 8 11)
theorem t131367_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,0,10,11,2,3] [] [] t131367 = true := by
  decide +kernel
def t131366 : CertTree := (.conflictDup 1 4 6 8)
theorem t131366_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,11,10,0,2,3] [] [] t131366 = true := by
  decide +kernel
def t131365 : CertTree := (.conflictDup 1 3 4 6)
theorem t131365_ok : checkTreeNode 12 85 12 [1,8,7,6,11,4,0,10,0,2,3] [] [] t131365 = true := by
  decide +kernel
def t131364 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131364_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,0,10,0,2,3] [11] [] t131364 = true := by
  decide +kernel
def t131363 : CertTree := (.conflictDup 0 3 8 11)
theorem t131363_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,10,0,11,2,3] [] [] t131363 = true := by
  decide +kernel
def t131362 : CertTree := (.conflictDup 1 4 6 8)
theorem t131362_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,10,11,0,2,3] [] [] t131362 = true := by
  decide +kernel
def t131361 : CertTree := (.conflictDup 1 3 4 6)
theorem t131361_ok : checkTreeNode 12 85 12 [1,8,7,6,11,4,10,0,0,2,3] [] [] t131361 = true := by
  decide +kernel
def t131360 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131360_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,10,0,0,2,3] [11] [] t131360 = true := by
  decide +kernel
def t131359 : CertTree := (.branch false t167093 [(2,t167094),(4,t167095),(6,t167096)])
theorem t131359_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,0,10,9,2,3] [] [] t131359 = true := by
  dsimp only [t131359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167093_ok,t167094_ok,t167095_ok,t167096_ok]
  decide +kernel
def t131358 : CertTree := (.conflictDup 5 7 8 11)
theorem t131358_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,11,9,10,2,3] [] [] t131358 = true := by
  decide +kernel
def t131357 : CertTree := (.conflictDup 4 6 8 11)
theorem t131357_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,0,9,10,2,3] [] [] t131357 = true := by
  decide +kernel
def t131356 : CertTree := (.conflictDup 1 4 7 11)
theorem t131356_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,0,9,10,2,3] [] [] t131356 = true := by
  decide +kernel
def t131355 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t131355_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,0,9,10,2,3] [11] [] t131355 = true := by
  decide +kernel
def t131354 : CertTree := (.branch false t167090 [(2,t167091),(4,t167092)])
theorem t131354_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,10,9,11,2,3] [] [] t131354 = true := by
  dsimp only [t131354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167090_ok,t167091_ok,t167092_ok]
  decide +kernel
def t131353 : CertTree := (.branch false t167087 [(2,t167088),(8,t167089)])
theorem t131353_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,10,9,0,2,3] [] [] t131353 = true := by
  dsimp only [t131353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167087_ok,t167088_ok,t167089_ok]
  decide +kernel
def t131352 : CertTree := (.conflictDup 0 3 6 8)
theorem t131352_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,10,9,0,2,3] [] [] t131352 = true := by
  decide +kernel
def t131351 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131351_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,10,9,0,2,3] [11] [] t131351 = true := by
  decide +kernel
def t131350 : CertTree := (.conflictDup 3 5 8 11)
theorem t131350_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,0,9,11,2,3] [] [] t131350 = true := by
  decide +kernel
def t131349 : CertTree := (.conflictDup 3 6 6 8)
theorem t131349_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,11,9,0,2,3] [] [] t131349 = true := by
  decide +kernel
def t131348 : CertTree := (.branch false t167084 [(6,t167085),(8,t167086)])
theorem t131348_ok : checkTreeNode 12 85 12 [1,7,11,6,10,4,0,9,0,2,3] [] [] t131348 = true := by
  dsimp only [t131348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167084_ok,t167085_ok,t167086_ok]
  decide +kernel
def t131347 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131347_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,0,9,0,2,3] [11] [] t131347 = true := by
  decide +kernel
def t131346 : CertTree := (.conflictDup 2 4 8 11)
theorem t131346_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,0,9,11,2,3] [] [] t131346 = true := by
  decide +kernel
def t131345 : CertTree := (.conflictDup 0 4 5 8)
theorem t131345_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,11,9,0,2,3] [] [] t131345 = true := by
  decide +kernel
def t131344 : CertTree := (.conflictDup 1 3 3 5)
theorem t131344_ok : checkTreeNode 12 85 12 [1,7,10,6,11,4,0,9,0,2,3] [] [] t131344 = true := by
  decide +kernel
def t131343 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131343_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,0,9,0,2,3] [11] [] t131343 = true := by
  decide +kernel
def t131342 : CertTree := (.advance 8 10 t167083)
theorem t131342_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,9,11,10,2,3] [] [] t131342 = true := by
  dsimp only [t131342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167083_ok]
  decide +kernel
def t131341 : CertTree := (.conflictDup 4 6 8 11)
theorem t131341_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,9,0,10,2,3] [] [] t131341 = true := by
  decide +kernel
def t131340 : CertTree := (.advance 8 10 t167082)
theorem t131340_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,9,0,10,2,3] [] [] t131340 = true := by
  dsimp only [t131340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167082_ok]
  decide +kernel
def t131339 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t131339_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,9,0,10,2,3] [11] [] t131339 = true := by
  decide +kernel
def t131338 : CertTree := (.conflictDup 5 7 8 10)
theorem t131338_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,9,10,11,2,3] [] [] t131338 = true := by
  decide +kernel
def t131337 : CertTree := (.branch false t167079 [(2,t167080),(8,t167081)])
theorem t131337_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,9,10,0,2,3] [] [] t131337 = true := by
  dsimp only [t131337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167079_ok,t167080_ok,t167081_ok]
  decide +kernel
def t131336 : CertTree := (.conflictDup 0 3 6 8)
theorem t131336_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,9,10,0,2,3] [] [] t131336 = true := by
  decide +kernel
def t131335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131335_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,9,10,0,2,3] [11] [] t131335 = true := by
  decide +kernel
def t131334 : CertTree := (.conflictDup 3 5 8 11)
theorem t131334_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,9,0,11,2,3] [] [] t131334 = true := by
  decide +kernel
def t131333 : CertTree := (.conflictDup 3 6 6 8)
theorem t131333_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,9,11,0,2,3] [] [] t131333 = true := by
  decide +kernel
def t131332 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t131332_ok : checkTreeNode 12 85 12 [1,7,11,6,10,4,9,0,0,2,3] [] [] t131332 = true := by
  decide +kernel
def t131331 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131331_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,9,0,0,2,3] [11] [] t131331 = true := by
  decide +kernel
def t131330 : CertTree := (.conflictDup 2 4 8 11)
theorem t131330_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,9,0,11,2,3] [] [] t131330 = true := by
  decide +kernel
def t131329 : CertTree := (.conflictDup 0 4 5 8)
theorem t131329_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,9,11,0,2,3] [] [] t131329 = true := by
  decide +kernel
def t131328 : CertTree := (.conflictDup 0 4 4 7)
theorem t131328_ok : checkTreeNode 12 85 12 [1,7,10,6,11,4,9,0,0,2,3] [] [] t131328 = true := by
  decide +kernel
def t131327 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131327_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,9,0,0,2,3] [11] [] t131327 = true := by
  decide +kernel
def t131326 : CertTree := (.conflictDup 4 6 8 10)
theorem t131326_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,0,10,11,2,3] [] [] t131326 = true := by
  decide +kernel
def t131325 : CertTree := (.conflictDup 3 5 5 7)
theorem t131325_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,11,10,0,2,3] [] [] t131325 = true := by
  decide +kernel
def t131324 : CertTree := (.conflictDup 0 3 3 6)
theorem t131324_ok : checkTreeNode 12 85 12 [1,7,11,6,9,4,0,10,0,2,3] [] [] t131324 = true := by
  decide +kernel
def t131323 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131323_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,0,10,0,2,3] [11] [] t131323 = true := by
  decide +kernel
def t131322 : CertTree := (.conflictDup 4 6 8 10)
theorem t131322_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,10,0,11,2,3] [] [] t131322 = true := by
  decide +kernel
def t131321 : CertTree := (.branch false t167076 [(2,t167077),(8,t167078)])
theorem t131321_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,10,11,0,2,3] [] [] t131321 = true := by
  dsimp only [t131321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167076_ok,t167077_ok,t167078_ok]
  decide +kernel
def t131320 : CertTree := (.conflictDup 0 3 3 6)
theorem t131320_ok : checkTreeNode 12 85 12 [1,7,11,6,9,4,10,0,0,2,3] [] [] t131320 = true := by
  decide +kernel
def t131319 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131319_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,10,0,0,2,3] [11] [] t131319 = true := by
  decide +kernel
def t131318 : CertTree := (.conflictDup 1 3 8 11)
theorem t131318_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,0,10,11,2,3] [] [] t131318 = true := by
  decide +kernel
def t131317 : CertTree := (.conflictDup 2 4 5 7)
theorem t131317_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,11,10,0,2,3] [] [] t131317 = true := by
  decide +kernel
def t131316 : CertTree := (.conflictDup 2 4 4 6)
theorem t131316_ok : checkTreeNode 12 85 12 [1,7,9,6,11,4,0,10,0,2,3] [] [] t131316 = true := by
  decide +kernel
def t131315 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131315_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,0,10,0,2,3] [11] [] t131315 = true := by
  decide +kernel
def t131314 : CertTree := (.conflictDup 1 3 8 11)
theorem t131314_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,10,0,11,2,3] [] [] t131314 = true := by
  decide +kernel
def t131313 : CertTree := (.branch false t167073 [(4,t167074),(8,t167075)])
theorem t131313_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,10,11,0,2,3] [] [] t131313 = true := by
  dsimp only [t131313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167073_ok,t167074_ok,t167075_ok]
  decide +kernel
def t131312 : CertTree := (.conflictDup 2 4 4 6)
theorem t131312_ok : checkTreeNode 12 85 12 [1,7,9,6,11,4,10,0,0,2,3] [] [] t131312 = true := by
  decide +kernel
def t131311 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131311_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,10,0,0,2,3] [11] [] t131311 = true := by
  decide +kernel
def t93351 : CertTree := (.advance 5 7 t131385)
theorem t93351_ok : checkTreeNode 12 85 11 [1,9,0,6,0,4,7,8,0,2,3] [] [] t93351 = true := by
  dsimp only [t93351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131385_ok]
  decide +kernel
def t93350 : CertTree := (.advance 5 7 t131384)
theorem t93350_ok : checkTreeNode 12 85 11 [1,9,0,6,8,4,7,0,0,2,3] [] [] t93350 = true := by
  dsimp only [t93350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131384_ok]
  decide +kernel
def t93349 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93349_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,7,9,10,2,3] [] [] t93349 = true := by
  decide +kernel
def t93348 : CertTree := (.conflictDup 3 5 6 8)
theorem t93348_ok : checkTreeNode 12 85 11 [1,0,8,6,10,4,7,9,0,2,3] [] [] t93348 = true := by
  decide +kernel
def t93347 : CertTree := (.conflictDup 0 2 5 7)
theorem t93347_ok : checkTreeNode 12 85 11 [1,10,8,6,0,4,7,9,0,2,3] [] [] t93347 = true := by
  decide +kernel
def t93346 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93346_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,7,9,0,2,3] [10] [] t93346 = true := by
  decide +kernel
def t93345 : CertTree := (.advance 5 7 t131383)
theorem t93345_ok : checkTreeNode 12 85 11 [1,9,8,6,0,4,7,0,0,2,3] [] [] t93345 = true := by
  dsimp only [t93345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131383_ok]
  decide +kernel
def t93344 : CertTree := (.advance 5 7 t131382)
theorem t93344_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,7,0,10,2,3] [] [] t93344 = true := by
  dsimp only [t93344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131382_ok]
  decide +kernel
def t93343 : CertTree := (.advance 5 7 t131381)
theorem t93343_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,7,10,0,2,3] [] [] t93343 = true := by
  dsimp only [t93343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131381_ok]
  decide +kernel
def t93342 : CertTree := (.advance 5 7 t131380)
theorem t93342_ok : checkTreeNode 12 85 11 [1,8,0,6,10,4,7,0,0,2,3] [] [] t93342 = true := by
  dsimp only [t93342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131380_ok]
  decide +kernel
def t93341 : CertTree := (.advance 5 7 t131379)
theorem t93341_ok : checkTreeNode 12 85 11 [1,8,10,6,0,4,7,0,0,2,3] [] [] t93341 = true := by
  dsimp only [t93341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131379_ok]
  decide +kernel
def t93340 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t93340_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,7,0,0,2,3] [10] [] t93340 = true := by
  decide +kernel
def t93339 : CertTree := (.advance 4 6 t131378)
theorem t93339_ok : checkTreeNode 12 85 11 [1,9,0,6,7,4,0,8,0,2,3] [] [] t93339 = true := by
  dsimp only [t93339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131378_ok]
  decide +kernel
def t93338 : CertTree := (.dual 4 [(1,p 0x89e39cc24318818c2),(2,p 0x2239ce)] [])
theorem t93338_ok : checkTreeNode 12 85 11 [1,8,0,6,7,4,0,0,10,2,3] [] [] t93338 = true := by
  decide +kernel
def t93337 : CertTree := (.advance 4 6 t131377)
theorem t93337_ok : checkTreeNode 12 85 11 [1,8,0,6,7,4,0,10,0,2,3] [] [] t93337 = true := by
  dsimp only [t93337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131377_ok]
  decide +kernel
def t93336 : CertTree := (.advance 4 6 t131376)
theorem t93336_ok : checkTreeNode 12 85 11 [1,8,0,6,7,4,10,0,0,2,3] [] [] t93336 = true := by
  dsimp only [t93336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131376_ok]
  decide +kernel
def t93335 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t93335_ok : checkTreeNode 12 85 11 [1,8,10,6,7,4,0,0,0,2,3] [] [] t93335 = true := by
  decide +kernel
def t93334 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t93334_ok : checkTreeNode 12 85 11 [1,8,0,6,7,4,0,0,0,2,3] [10] [] t93334 = true := by
  decide +kernel
def t93333 : CertTree := (.branch false t131372 [(4,t131373),(6,t131374),(8,t131375)])
theorem t93333_ok : checkTreeNode 12 85 11 [1,9,7,6,0,4,0,8,0,2,3] [] [] t93333 = true := by
  dsimp only [t93333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131372_ok,t131373_ok,t131374_ok,t131375_ok]
  decide +kernel
def t93332 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93332_ok : checkTreeNode 12 85 11 [1,0,7,6,0,4,8,10,9,2,3] [] [] t93332 = true := by
  decide +kernel
def t93331 : CertTree := (.conflictDup 4 6 8 11)
theorem t93331_ok : checkTreeNode 12 85 11 [1,0,7,6,10,4,8,0,9,2,3] [] [] t93331 = true := by
  decide +kernel
def t93330 : CertTree := (.conflictDup 0 2 8 10)
theorem t93330_ok : checkTreeNode 12 85 11 [1,10,7,6,0,4,8,0,9,2,3] [] [] t93330 = true := by
  decide +kernel
def t93329 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t93329_ok : checkTreeNode 12 85 11 [1,0,7,6,0,4,8,0,9,2,3] [10] [] t93329 = true := by
  decide +kernel
def t93328 : CertTree := (.conflictDup 5 7 8 10)
theorem t93328_ok : checkTreeNode 12 85 11 [1,0,7,6,0,4,8,9,10,2,3] [] [] t93328 = true := by
  decide +kernel
def t93327 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93327_ok : checkTreeNode 12 85 11 [1,0,7,6,10,4,8,9,0,2,3] [] [] t93327 = true := by
  decide +kernel
def t93326 : CertTree := (.conflictDup 1 3 6 8)
theorem t93326_ok : checkTreeNode 12 85 11 [1,10,7,6,0,4,8,9,0,2,3] [] [] t93326 = true := by
  decide +kernel
def t93325 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93325_ok : checkTreeNode 12 85 11 [1,0,7,6,0,4,8,9,0,2,3] [10] [] t93325 = true := by
  decide +kernel
def t93324 : CertTree := (.branch false t131368 [(4,t131369),(7,t131370),(8,t131371)])
theorem t93324_ok : checkTreeNode 12 85 11 [1,9,7,6,0,4,8,0,0,2,3] [] [] t93324 = true := by
  dsimp only [t93324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131368_ok,t131369_ok,t131370_ok,t131371_ok]
  decide +kernel
def t93323 : CertTree := (.conflictDup 1 3 8 11)
theorem t93323_ok : checkTreeNode 12 85 11 [1,8,7,6,0,4,0,0,10,2,3] [] [] t93323 = true := by
  decide +kernel
def t93322 : CertTree := (.branch false t131364 [(4,t131365),(6,t131366),(8,t131367)])
theorem t93322_ok : checkTreeNode 12 85 11 [1,8,7,6,0,4,0,10,0,2,3] [] [] t93322 = true := by
  dsimp only [t93322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131364_ok,t131365_ok,t131366_ok,t131367_ok]
  decide +kernel
def t93321 : CertTree := (.branch false t131360 [(4,t131361),(7,t131362),(8,t131363)])
theorem t93321_ok : checkTreeNode 12 85 11 [1,8,7,6,0,4,10,0,0,2,3] [] [] t93321 = true := by
  dsimp only [t93321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131360_ok,t131361_ok,t131362_ok,t131363_ok]
  decide +kernel
def t93320 : CertTree := (.conflictDup 0 3 3 5)
theorem t93320_ok : checkTreeNode 12 85 11 [1,8,7,6,10,4,0,0,0,2,3] [] [] t93320 = true := by
  decide +kernel
def t93319 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t93319_ok : checkTreeNode 12 85 11 [1,8,7,6,0,4,0,0,0,2,3] [10] [] t93319 = true := by
  decide +kernel
def t93318 : CertTree := (.advance 8 10 t131359)
theorem t93318_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,0,10,9,2,3] [] [] t93318 = true := by
  dsimp only [t93318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131359_ok]
  decide +kernel
def t93317 : CertTree := (.conflictDup 5 7 8 11)
theorem t93317_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,10,0,9,2,3] [] [] t93317 = true := by
  decide +kernel
def t93316 : CertTree := (.conflictDup 4 6 8 11)
theorem t93316_ok : checkTreeNode 12 85 11 [1,7,0,6,10,4,0,0,9,2,3] [] [] t93316 = true := by
  decide +kernel
def t93315 : CertTree := (.dual 10002 [(1429,p 0x5d11ce61a3148),(1428,p 0x113c7398314a),(1429,p 0x113c7398294a)] [])
theorem t93315_ok : checkTreeNode 12 85 11 [1,7,10,6,0,4,0,0,9,2,3] [] [] t93315 = true := by
  decide +kernel
def t93314 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t93314_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,0,0,9,2,3] [10] [] t93314 = true := by
  decide +kernel
def t93313 : CertTree := (.branch false t131355 [(2,t131356),(4,t131357),(6,t131358)])
theorem t93313_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,0,9,10,2,3] [] [] t93313 = true := by
  dsimp only [t93313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131355_ok,t131356_ok,t131357_ok,t131358_ok]
  decide +kernel
def t93312 : CertTree := (.branch false t131351 [(2,t131352),(4,t131353),(8,t131354)])
theorem t93312_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,10,9,0,2,3] [] [] t93312 = true := by
  dsimp only [t93312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131351_ok,t131352_ok,t131353_ok,t131354_ok]
  decide +kernel
def t93311 : CertTree := (.branch false t131347 [(2,t131348),(6,t131349),(8,t131350)])
theorem t93311_ok : checkTreeNode 12 85 11 [1,7,0,6,10,4,0,9,0,2,3] [] [] t93311 = true := by
  dsimp only [t93311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131347_ok,t131348_ok,t131349_ok,t131350_ok]
  decide +kernel
def t93310 : CertTree := (.branch false t131343 [(4,t131344),(6,t131345),(8,t131346)])
theorem t93310_ok : checkTreeNode 12 85 11 [1,7,10,6,0,4,0,9,0,2,3] [] [] t93310 = true := by
  dsimp only [t93310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131343_ok,t131344_ok,t131345_ok,t131346_ok]
  decide +kernel
def t93309 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93309_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,0,9,0,2,3] [10] [] t93309 = true := by
  decide +kernel
def t93308 : CertTree := (.branch false t131339 [(2,t131340),(4,t131341),(7,t131342)])
theorem t93308_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,9,0,10,2,3] [] [] t93308 = true := by
  dsimp only [t93308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131339_ok,t131340_ok,t131341_ok,t131342_ok]
  decide +kernel
def t93307 : CertTree := (.branch false t131335 [(2,t131336),(4,t131337),(8,t131338)])
theorem t93307_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,9,10,0,2,3] [] [] t93307 = true := by
  dsimp only [t93307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131335_ok,t131336_ok,t131337_ok,t131338_ok]
  decide +kernel
def t93306 : CertTree := (.branch false t131331 [(2,t131332),(7,t131333),(8,t131334)])
theorem t93306_ok : checkTreeNode 12 85 11 [1,7,0,6,10,4,9,0,0,2,3] [] [] t93306 = true := by
  dsimp only [t93306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131331_ok,t131332_ok,t131333_ok,t131334_ok]
  decide +kernel
def t93305 : CertTree := (.branch false t131327 [(4,t131328),(7,t131329),(8,t131330)])
theorem t93305_ok : checkTreeNode 12 85 11 [1,7,10,6,0,4,9,0,0,2,3] [] [] t93305 = true := by
  dsimp only [t93305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131327_ok,t131328_ok,t131329_ok,t131330_ok]
  decide +kernel
def t93304 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t93304_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,9,0,0,2,3] [10] [] t93304 = true := by
  decide +kernel
def t93303 : CertTree := (.conflictDup 3 5 8 11)
theorem t93303_ok : checkTreeNode 12 85 11 [1,7,0,6,9,4,0,0,10,2,3] [] [] t93303 = true := by
  decide +kernel
def t93302 : CertTree := (.branch false t131323 [(2,t131324),(6,t131325),(8,t131326)])
theorem t93302_ok : checkTreeNode 12 85 11 [1,7,0,6,9,4,0,10,0,2,3] [] [] t93302 = true := by
  dsimp only [t93302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131323_ok,t131324_ok,t131325_ok,t131326_ok]
  decide +kernel
def t93301 : CertTree := (.branch false t131319 [(2,t131320),(7,t131321),(8,t131322)])
theorem t93301_ok : checkTreeNode 12 85 11 [1,7,0,6,9,4,10,0,0,2,3] [] [] t93301 = true := by
  dsimp only [t93301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131319_ok,t131320_ok,t131321_ok,t131322_ok]
  decide +kernel
def t93300 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t93300_ok : checkTreeNode 12 85 11 [1,7,10,6,9,4,0,0,0,2,3] [] [] t93300 = true := by
  decide +kernel
def t93299 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t93299_ok : checkTreeNode 12 85 11 [1,7,0,6,9,4,0,0,0,2,3] [10] [] t93299 = true := by
  decide +kernel
def t93298 : CertTree := (.conflictDup 2 4 8 11)
theorem t93298_ok : checkTreeNode 12 85 11 [1,7,9,6,0,4,0,0,10,2,3] [] [] t93298 = true := by
  decide +kernel
def t93297 : CertTree := (.branch false t131315 [(4,t131316),(6,t131317),(8,t131318)])
theorem t93297_ok : checkTreeNode 12 85 11 [1,7,9,6,0,4,0,10,0,2,3] [] [] t93297 = true := by
  dsimp only [t93297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131315_ok,t131316_ok,t131317_ok,t131318_ok]
  decide +kernel
def t93296 : CertTree := (.branch false t131311 [(4,t131312),(7,t131313),(8,t131314)])
theorem t93296_ok : checkTreeNode 12 85 11 [1,7,9,6,0,4,10,0,0,2,3] [] [] t93296 = true := by
  dsimp only [t93296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131311_ok,t131312_ok,t131313_ok,t131314_ok]
  decide +kernel
def t93295 : CertTree := (.conflictDup 1 3 3 5)
theorem t93295_ok : checkTreeNode 12 85 11 [1,7,9,6,10,4,0,0,0,2,3] [] [] t93295 = true := by
  decide +kernel
def t93294 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t93294_ok : checkTreeNode 12 85 11 [1,7,9,6,0,4,0,0,0,2,3] [10] [] t93294 = true := by
  decide +kernel
def t56645 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t56645_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,7,9,8,2,3] [] [] t56645 = true := by
  decide +kernel
def t56644 : CertTree := (.conflictDup 4 6 8 11)
theorem t56644_ok : checkTreeNode 12 85 10 [1,0,0,6,9,4,7,0,8,2,3] [] [] t56644 = true := by
  decide +kernel
def t56643 : CertTree := (.dual 16 [(1,p 0x2e5a0e29061e394818a3122082),(3,p 0x421018a50a1082),(2,p 0x421014a50a1082)] [])
theorem t56643_ok : checkTreeNode 12 85 10 [1,0,9,6,0,4,7,0,8,2,3] [] [] t56643 = true := by
  decide +kernel
def t56642 : CertTree := (.conflictDup 0 2 8 10)
theorem t56642_ok : checkTreeNode 12 85 10 [1,9,0,6,0,4,7,0,8,2,3] [] [] t56642 = true := by
  decide +kernel
def t56641 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t56641_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,7,0,8,2,3] [9] [] t56641 = true := by
  decide +kernel
def t56640 : CertTree := (.conflictDup 5 7 8 10)
theorem t56640_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,7,8,9,2,3] [] [] t56640 = true := by
  decide +kernel
def t56639 : CertTree := (.conflictDup 3 5 6 8)
theorem t56639_ok : checkTreeNode 12 85 10 [1,0,0,6,9,4,7,8,0,2,3] [] [] t56639 = true := by
  decide +kernel
def t56638 : CertTree := (.conflictDup 2 4 6 8)
theorem t56638_ok : checkTreeNode 12 85 10 [1,0,9,6,0,4,7,8,0,2,3] [] [] t56638 = true := by
  decide +kernel
def t56637 : CertTree := (.advance 0 2 t93351)
theorem t56637_ok : checkTreeNode 12 85 10 [1,9,0,6,0,4,7,8,0,2,3] [] [] t56637 = true := by
  dsimp only [t56637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93351_ok]
  decide +kernel
def t56636 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56636_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,7,8,0,2,3] [9] [] t56636 = true := by
  decide +kernel
def t56635 : CertTree := (.conflictDup 3 5 8 11)
theorem t56635_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,7,0,9,2,3] [] [] t56635 = true := by
  decide +kernel
def t56634 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56634_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,7,9,0,2,3] [] [] t56634 = true := by
  decide +kernel
def t56633 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56633_ok : checkTreeNode 12 85 10 [1,0,9,6,8,4,7,0,0,2,3] [] [] t56633 = true := by
  decide +kernel
def t56632 : CertTree := (.advance 0 2 t93350)
theorem t56632_ok : checkTreeNode 12 85 10 [1,9,0,6,8,4,7,0,0,2,3] [] [] t56632 = true := by
  dsimp only [t56632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93350_ok]
  decide +kernel
def t56631 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56631_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,7,0,0,2,3] [9] [] t56631 = true := by
  decide +kernel
def t56630 : CertTree := (.conflictDup 2 4 8 11)
theorem t56630_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,7,0,9,2,3] [] [] t56630 = true := by
  decide +kernel
def t56629 : CertTree := (.branch false t93346 [(1,t93347),(4,t93348),(8,t93349)])
theorem t56629_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,7,9,0,2,3] [] [] t56629 = true := by
  dsimp only [t56629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93346_ok,t93347_ok,t93348_ok,t93349_ok]
  decide +kernel
def t56628 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56628_ok : checkTreeNode 12 85 10 [1,0,8,6,9,4,7,0,0,2,3] [] [] t56628 = true := by
  decide +kernel
def t56627 : CertTree := (.advance 0 2 t93345)
theorem t56627_ok : checkTreeNode 12 85 10 [1,9,8,6,0,4,7,0,0,2,3] [] [] t56627 = true := by
  dsimp only [t56627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93345_ok]
  decide +kernel
def t56626 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56626_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,7,0,0,2,3] [9] [] t56626 = true := by
  decide +kernel
def t56625 : CertTree := (.branch false t93340 [(2,t93341),(4,t93342),(7,t93343),(8,t93344)])
theorem t56625_ok : checkTreeNode 12 85 10 [1,8,0,6,0,4,7,0,0,2,3] [] [] t56625 = true := by
  dsimp only [t56625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93340_ok,t93341_ok,t93342_ok,t93343_ok,t93344_ok]
  decide +kernel
def t56624 : CertTree := (.conflictDup 4 6 8 10)
theorem t56624_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,0,8,9,2,3] [] [] t56624 = true := by
  decide +kernel
def t56623 : CertTree := (.conflictDup 3 6 6 8)
theorem t56623_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,9,8,0,2,3] [] [] t56623 = true := by
  decide +kernel
def t56622 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56622_ok : checkTreeNode 12 85 10 [1,0,9,6,7,4,0,8,0,2,3] [] [] t56622 = true := by
  decide +kernel
def t56621 : CertTree := (.advance 0 2 t93339)
theorem t56621_ok : checkTreeNode 12 85 10 [1,9,0,6,7,4,0,8,0,2,3] [] [] t56621 = true := by
  dsimp only [t56621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93339_ok]
  decide +kernel
def t56620 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56620_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,0,8,0,2,3] [9] [] t56620 = true := by
  decide +kernel
def t56619 : CertTree := (.branch false t93334 [(2,t93335),(6,t93336),(7,t93337),(8,t93338)])
theorem t56619_ok : checkTreeNode 12 85 10 [1,8,0,6,7,4,0,0,0,2,3] [] [] t56619 = true := by
  dsimp only [t56619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93334_ok,t93335_ok,t93336_ok,t93337_ok,t93338_ok]
  decide +kernel
def t56618 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t56618_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,0,8,9,2,3] [] [] t56618 = true := by
  decide +kernel
def t56617 : CertTree := (.conflictDup 2 4 5 7)
theorem t56617_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,9,8,0,2,3] [] [] t56617 = true := by
  decide +kernel
def t56616 : CertTree := (.conflictDup 2 4 4 6)
theorem t56616_ok : checkTreeNode 12 85 10 [1,0,7,6,9,4,0,8,0,2,3] [] [] t56616 = true := by
  decide +kernel
def t56615 : CertTree := (.advance 0 2 t93333)
theorem t56615_ok : checkTreeNode 12 85 10 [1,9,7,6,0,4,0,8,0,2,3] [] [] t56615 = true := by
  dsimp only [t56615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93333_ok]
  decide +kernel
def t56614 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56614_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,0,8,0,2,3] [9] [] t56614 = true := by
  decide +kernel
def t56613 : CertTree := (.branch false t93329 [(1,t93330),(4,t93331),(7,t93332)])
theorem t56613_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,8,0,9,2,3] [] [] t56613 = true := by
  dsimp only [t56613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93329_ok,t93330_ok,t93331_ok,t93332_ok]
  decide +kernel
def t56612 : CertTree := (.branch false t93325 [(1,t93326),(4,t93327),(8,t93328)])
theorem t56612_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,8,9,0,2,3] [] [] t56612 = true := by
  dsimp only [t56612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93325_ok,t93326_ok,t93327_ok,t93328_ok]
  decide +kernel
def t56611 : CertTree := (.conflictDup 2 4 4 6)
theorem t56611_ok : checkTreeNode 12 85 10 [1,0,7,6,9,4,8,0,0,2,3] [] [] t56611 = true := by
  decide +kernel
def t56610 : CertTree := (.advance 0 2 t93324)
theorem t56610_ok : checkTreeNode 12 85 10 [1,9,7,6,0,4,8,0,0,2,3] [] [] t56610 = true := by
  dsimp only [t56610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93324_ok]
  decide +kernel
def t56609 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56609_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,8,0,0,2,3] [9] [] t56609 = true := by
  decide +kernel
def t56608 : CertTree := (.branch false t93319 [(4,t93320),(6,t93321),(7,t93322),(8,t93323)])
theorem t56608_ok : checkTreeNode 12 85 10 [1,8,7,6,0,4,0,0,0,2,3] [] [] t56608 = true := by
  dsimp only [t56608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93319_ok,t93320_ok,t93321_ok,t93322_ok,t93323_ok]
  decide +kernel
def t56607 : CertTree := (.branch false t93314 [(2,t93315),(4,t93316),(6,t93317),(7,t93318)])
theorem t56607_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,0,0,9,2,3] [] [] t56607 = true := by
  dsimp only [t56607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93314_ok,t93315_ok,t93316_ok,t93317_ok,t93318_ok]
  decide +kernel
def t56606 : CertTree := (.branch false t93309 [(2,t93310),(4,t93311),(6,t93312),(8,t93313)])
theorem t56606_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,0,9,0,2,3] [] [] t56606 = true := by
  dsimp only [t56606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93309_ok,t93310_ok,t93311_ok,t93312_ok,t93313_ok]
  decide +kernel
def t56605 : CertTree := (.branch false t93304 [(2,t93305),(4,t93306),(7,t93307),(8,t93308)])
theorem t56605_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,9,0,0,2,3] [] [] t56605 = true := by
  dsimp only [t56605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93304_ok,t93305_ok,t93306_ok,t93307_ok,t93308_ok]
  decide +kernel
def t56604 : CertTree := (.branch false t93299 [(2,t93300),(6,t93301),(7,t93302),(8,t93303)])
theorem t56604_ok : checkTreeNode 12 85 10 [1,7,0,6,9,4,0,0,0,2,3] [] [] t56604 = true := by
  dsimp only [t56604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93299_ok,t93300_ok,t93301_ok,t93302_ok,t93303_ok]
  decide +kernel
def t56603 : CertTree := (.branch false t93294 [(4,t93295),(6,t93296),(7,t93297),(8,t93298)])
theorem t56603_ok : checkTreeNode 12 85 10 [1,7,9,6,0,4,0,0,0,2,3] [] [] t56603 = true := by
  dsimp only [t56603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93294_ok,t93295_ok,t93296_ok,t93297_ok,t93298_ok]
  decide +kernel
def t56602 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t56602_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,0,0,0,2,3] [9] [] t56602 = true := by
  decide +kernel
def t30282 : CertTree := (.branch false t56641 [(1,t56642),(2,t56643),(4,t56644),(7,t56645)])
theorem t30282_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,7,0,8,2,3] [] [] t30282 = true := by
  dsimp only [t30282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56641_ok,t56642_ok,t56643_ok,t56644_ok,t56645_ok]
  decide +kernel
def t30281 : CertTree := (.branch false t56636 [(1,t56637),(2,t56638),(4,t56639),(8,t56640)])
theorem t30281_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,7,8,0,2,3] [] [] t30281 = true := by
  dsimp only [t30281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56636_ok,t56637_ok,t56638_ok,t56639_ok,t56640_ok]
  decide +kernel
def t30280 : CertTree := (.branch false t56631 [(1,t56632),(2,t56633),(7,t56634),(8,t56635)])
theorem t30280_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,7,0,0,2,3] [] [] t30280 = true := by
  dsimp only [t30280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56631_ok,t56632_ok,t56633_ok,t56634_ok,t56635_ok]
  decide +kernel
def t30279 : CertTree := (.branch false t56626 [(1,t56627),(4,t56628),(7,t56629),(8,t56630)])
theorem t30279_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,7,0,0,2,3] [] [] t30279 = true := by
  dsimp only [t30279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56626_ok,t56627_ok,t56628_ok,t56629_ok,t56630_ok]
  decide +kernel
def t30278 : CertTree := (.advance 0 2 t56625)
theorem t30278_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,7,0,0,2,3] [] [] t30278 = true := by
  dsimp only [t30278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56625_ok]
  decide +kernel
def t30277 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t30277_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,7,0,0,2,3] [8] [] t30277 = true := by
  decide +kernel
def t30276 : CertTree := (.conflictDup 3 5 8 11)
theorem t30276_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,0,0,8,2,3] [] [] t30276 = true := by
  decide +kernel
def t30275 : CertTree := (.branch false t56620 [(1,t56621),(2,t56622),(6,t56623),(8,t56624)])
theorem t30275_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,0,8,0,2,3] [] [] t30275 = true := by
  dsimp only [t30275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56620_ok,t56621_ok,t56622_ok,t56623_ok,t56624_ok]
  decide +kernel
def t30274 : CertTree := (.dual 10001 [(625,p 0xbae5a0e290610828841079a3082),(1042,p 0x5c842038a1082),(833,p 0x842038a1082)] [])
theorem t30274_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,8,0,0,2,3] [] [] t30274 = true := by
  decide +kernel
def t30273 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t30273_ok : checkTreeNode 12 85 9 [1,0,8,6,7,4,0,0,0,2,3] [] [] t30273 = true := by
  decide +kernel
def t30272 : CertTree := (.advance 0 2 t56619)
theorem t30272_ok : checkTreeNode 12 85 9 [1,8,0,6,7,4,0,0,0,2,3] [] [] t30272 = true := by
  dsimp only [t30272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56619_ok]
  decide +kernel
def t30271 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t30271_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,0,0,0,2,3] [8] [] t30271 = true := by
  decide +kernel
def t30270 : CertTree := (.conflictDup 2 4 8 11)
theorem t30270_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,0,0,8,2,3] [] [] t30270 = true := by
  decide +kernel
def t30269 : CertTree := (.branch false t56614 [(1,t56615),(4,t56616),(6,t56617),(8,t56618)])
theorem t30269_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,0,8,0,2,3] [] [] t30269 = true := by
  dsimp only [t30269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56614_ok,t56615_ok,t56616_ok,t56617_ok,t56618_ok]
  decide +kernel
def t30268 : CertTree := (.branch false t56609 [(1,t56610),(4,t56611),(7,t56612),(8,t56613)])
theorem t30268_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,8,0,0,2,3] [] [] t30268 = true := by
  dsimp only [t30268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56609_ok,t56610_ok,t56611_ok,t56612_ok,t56613_ok]
  decide +kernel
def t30267 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t30267_ok : checkTreeNode 12 85 9 [1,0,7,6,8,4,0,0,0,2,3] [] [] t30267 = true := by
  decide +kernel
def t30266 : CertTree := (.advance 0 2 t56608)
theorem t30266_ok : checkTreeNode 12 85 9 [1,8,7,6,0,4,0,0,0,2,3] [] [] t30266 = true := by
  dsimp only [t30266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56608_ok]
  decide +kernel
def t30265 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t30265_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,0,0,0,2,3] [8] [] t30265 = true := by
  decide +kernel
def t30264 : CertTree := (.branch false t56602 [(2,t56603),(4,t56604),(6,t56605),(7,t56606),(8,t56607)])
theorem t30264_ok : checkTreeNode 12 85 9 [1,7,0,6,0,4,0,0,0,2,3] [] [] t30264 = true := by
  dsimp only [t30264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56602_ok,t56603_ok,t56604_ok,t56605_ok,t56606_ok,t56607_ok]
  decide +kernel
def t15304 : CertTree := (.branch false t30277 [(1,t30278),(2,t30279),(4,t30280),(7,t30281),(8,t30282)])
theorem t15304_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,7,0,0,2,3] [] [] t15304 = true := by
  dsimp only [t15304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30277_ok,t30278_ok,t30279_ok,t30280_ok,t30281_ok,t30282_ok]
  decide +kernel
def t15303 : CertTree := (.branch false t30271 [(1,t30272),(2,t30273),(6,t30274),(7,t30275),(8,t30276)])
theorem t15303_ok : checkTreeNode 12 85 8 [1,0,0,6,7,4,0,0,0,2,3] [] [] t15303 = true := by
  dsimp only [t15303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30271_ok,t30272_ok,t30273_ok,t30274_ok,t30275_ok,t30276_ok]
  decide +kernel
def t15302 : CertTree := (.branch false t30265 [(1,t30266),(4,t30267),(6,t30268),(7,t30269),(8,t30270)])
theorem t15302_ok : checkTreeNode 12 85 8 [1,0,7,6,0,4,0,0,0,2,3] [] [] t15302 = true := by
  dsimp only [t15302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30265_ok,t30266_ok,t30267_ok,t30268_ok,t30269_ok,t30270_ok]
  decide +kernel
def t15301 : CertTree := (.advance 0 2 t30264)
theorem t15301_ok : checkTreeNode 12 85 8 [1,7,0,6,0,4,0,0,0,2,3] [] [] t15301 = true := by
  dsimp only [t15301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30264_ok]
  decide +kernel
end Pure12L85
