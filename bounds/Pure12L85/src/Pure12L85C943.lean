import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t193536 : CertTree := (.conflictDup 1 3 8 11)
theorem t193536_ok : checkTreeNode 12 85 14 [1,3,13,6,11,12,8,10,9,5,2] [] [] t193536 = true := by
  decide +kernel
def t193535 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193535_ok : checkTreeNode 12 85 14 [1,3,0,6,11,12,8,10,9,5,2] [13] [] t193535 = true := by
  decide +kernel
def t193534 : CertTree := (.conflictDup 1 3 8 11)
theorem t193534_ok : checkTreeNode 12 85 14 [1,3,13,6,11,8,10,12,9,5,2] [] [] t193534 = true := by
  decide +kernel
def t193533 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193533_ok : checkTreeNode 12 85 14 [1,3,0,6,11,8,10,12,9,5,2] [13] [] t193533 = true := by
  decide +kernel
def t193532 : CertTree := (.conflictDup 1 3 8 10)
theorem t193532_ok : checkTreeNode 12 85 14 [1,3,13,6,9,8,12,10,11,5,2] [] [] t193532 = true := by
  decide +kernel
def t193531 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193531_ok : checkTreeNode 12 85 14 [1,3,0,6,9,8,12,10,11,5,2] [13] [] t193531 = true := by
  decide +kernel
def t193530 : CertTree := (.conflictDup 0 3 8 11)
theorem t193530_ok : checkTreeNode 12 85 14 [1,3,13,6,8,11,9,12,10,5,2] [] [] t193530 = true := by
  decide +kernel
def t193529 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193529_ok : checkTreeNode 12 85 14 [1,3,0,6,8,11,9,12,10,5,2] [13] [] t193529 = true := by
  decide +kernel
def t170765 : CertTree := (.branch false t193535 [(2,t193536)])
theorem t170765_ok : checkTreeNode 12 85 13 [1,3,0,6,11,12,8,10,9,5,2] [] [] t170765 = true := by
  dsimp only [t170765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193535_ok,t193536_ok]
  decide +kernel
def t170764 : CertTree := (.conflictDup 0 3 8 11)
theorem t170764_ok : checkTreeNode 12 85 13 [1,3,12,6,11,0,8,10,9,5,2] [] [] t170764 = true := by
  decide +kernel
def t170763 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170763_ok : checkTreeNode 12 85 13 [1,3,0,6,11,0,8,10,9,5,2] [12] [] t170763 = true := by
  decide +kernel
def t170762 : CertTree := (.conflictDup 3 6 6 9)
theorem t170762_ok : checkTreeNode 12 85 13 [1,3,0,6,12,10,8,11,9,5,2] [] [] t170762 = true := by
  decide +kernel
def t170761 : CertTree := (.conflictDup 0 3 8 11)
theorem t170761_ok : checkTreeNode 12 85 13 [1,3,12,6,0,10,8,11,9,5,2] [] [] t170761 = true := by
  decide +kernel
def t170760 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170760_ok : checkTreeNode 12 85 13 [1,3,0,6,0,10,8,11,9,5,2] [12] [] t170760 = true := by
  decide +kernel
def t170759 : CertTree := (.conflictDup 4 6 7 9)
theorem t170759_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,8,12,9,5,2] [] [] t170759 = true := by
  decide +kernel
def t170758 : CertTree := (.conflictDup 0 3 8 11)
theorem t170758_ok : checkTreeNode 12 85 13 [1,3,12,6,11,10,8,0,9,5,2] [] [] t170758 = true := by
  decide +kernel
def t170757 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170757_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,8,0,9,5,2] [12] [] t170757 = true := by
  decide +kernel
def t170756 : CertTree := (.conflictDup 5 7 8 11)
theorem t170756_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,8,9,12,5,2] [] [] t170756 = true := by
  decide +kernel
def t170755 : CertTree := (.conflictDup 2 5 5 8)
theorem t170755_ok : checkTreeNode 12 85 13 [1,3,12,6,10,11,8,9,0,5,2] [] [] t170755 = true := by
  decide +kernel
def t170754 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170754_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,8,9,0,5,2] [12] [] t170754 = true := by
  decide +kernel
def t170753 : CertTree := (.conflictDup 5 7 8 11)
theorem t170753_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,8,10,12,5,2] [] [] t170753 = true := by
  decide +kernel
def t170752 : CertTree := (.conflictDup 2 4 6 8)
theorem t170752_ok : checkTreeNode 12 85 13 [1,3,12,6,9,11,8,10,0,5,2] [] [] t170752 = true := by
  decide +kernel
def t170751 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170751_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,8,10,0,5,2] [12] [] t170751 = true := by
  decide +kernel
def t170750 : CertTree := (.conflictDup 4 6 7 9)
theorem t170750_ok : checkTreeNode 12 85 13 [1,3,0,6,12,8,10,11,9,5,2] [] [] t170750 = true := by
  decide +kernel
def t170749 : CertTree := (.conflictDup 0 3 8 11)
theorem t170749_ok : checkTreeNode 12 85 13 [1,3,12,6,0,8,10,11,9,5,2] [] [] t170749 = true := by
  decide +kernel
def t170748 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170748_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,10,11,9,5,2] [12] [] t170748 = true := by
  decide +kernel
def t170747 : CertTree := (.branch false t193533 [(2,t193534)])
theorem t170747_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,10,12,9,5,2] [] [] t170747 = true := by
  dsimp only [t170747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193533_ok,t193534_ok]
  decide +kernel
def t170746 : CertTree := (.conflictDup 0 3 8 11)
theorem t170746_ok : checkTreeNode 12 85 13 [1,3,12,6,11,8,10,0,9,5,2] [] [] t170746 = true := by
  decide +kernel
def t170745 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170745_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,10,0,9,5,2] [12] [] t170745 = true := by
  decide +kernel
def t170744 : CertTree := (.conflictDup 6 8 8 11)
theorem t170744_ok : checkTreeNode 12 85 13 [1,3,11,6,0,8,10,9,12,5,2] [] [] t170744 = true := by
  decide +kernel
def t170743 : CertTree := (.conflictDup 3 5 5 7)
theorem t170743_ok : checkTreeNode 12 85 13 [1,3,11,6,12,8,10,9,0,5,2] [] [] t170743 = true := by
  decide +kernel
def t170742 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t170742_ok : checkTreeNode 12 85 13 [1,3,11,6,0,8,10,9,0,5,2] [12] [] t170742 = true := by
  decide +kernel
def t170741 : CertTree := (.conflictDup 5 7 8 11)
theorem t170741_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,11,9,12,5,2] [] [] t170741 = true := by
  decide +kernel
def t170740 : CertTree := (.conflictDup 2 5 5 8)
theorem t170740_ok : checkTreeNode 12 85 13 [1,3,12,6,10,8,11,9,0,5,2] [] [] t170740 = true := by
  decide +kernel
def t170739 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170739_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,11,9,0,5,2] [12] [] t170739 = true := by
  decide +kernel
def t170738 : CertTree := (.conflictDup 2 4 8 10)
theorem t170738_ok : checkTreeNode 12 85 13 [1,3,11,6,10,8,0,9,12,5,2] [] [] t170738 = true := by
  decide +kernel
def t170737 : CertTree := (.conflictDup 0 4 6 8)
theorem t170737_ok : checkTreeNode 12 85 13 [1,3,11,6,10,8,12,9,0,5,2] [] [] t170737 = true := by
  decide +kernel
def t170736 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170736_ok : checkTreeNode 12 85 13 [1,3,11,6,10,8,0,9,0,5,2] [12] [] t170736 = true := by
  decide +kernel
def t170735 : CertTree := (.conflictDup 3 5 8 11)
theorem t170735_ok : checkTreeNode 12 85 13 [1,3,0,6,12,8,9,10,11,5,2] [] [] t170735 = true := by
  decide +kernel
def t170734 : CertTree := (.conflictDup 2 4 8 11)
theorem t170734_ok : checkTreeNode 12 85 13 [1,3,12,6,0,8,9,10,11,5,2] [] [] t170734 = true := by
  decide +kernel
def t170733 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170733_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,9,10,11,5,2] [12] [] t170733 = true := by
  decide +kernel
def t170732 : CertTree := (.conflictDup 5 7 8 10)
theorem t170732_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,9,11,12,5,2] [] [] t170732 = true := by
  decide +kernel
def t170731 : CertTree := (.conflictDup 2 5 5 8)
theorem t170731_ok : checkTreeNode 12 85 13 [1,3,12,6,10,8,9,11,0,5,2] [] [] t170731 = true := by
  decide +kernel
def t170730 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170730_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,9,11,0,5,2] [12] [] t170730 = true := by
  decide +kernel
def t170729 : CertTree := (.branch false t193531 [(2,t193532)])
theorem t170729_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,12,10,11,5,2] [] [] t170729 = true := by
  dsimp only [t170729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193531_ok,t193532_ok]
  decide +kernel
def t170728 : CertTree := (.conflictDup 2 4 8 11)
theorem t170728_ok : checkTreeNode 12 85 13 [1,3,12,6,9,8,0,10,11,5,2] [] [] t170728 = true := by
  decide +kernel
def t170727 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170727_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,0,10,11,5,2] [12] [] t170727 = true := by
  decide +kernel
def t170726 : CertTree := (.conflictDup 5 7 8 11)
theorem t170726_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,11,10,12,5,2] [] [] t170726 = true := by
  decide +kernel
def t170725 : CertTree := (.conflictDup 1 4 6 8)
theorem t170725_ok : checkTreeNode 12 85 13 [1,3,12,6,9,8,11,10,0,5,2] [] [] t170725 = true := by
  decide +kernel
def t170724 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170724_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,11,10,0,5,2] [12] [] t170724 = true := by
  decide +kernel
def t170723 : CertTree := (.conflictDup 4 6 8 10)
theorem t170723_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,10,11,12,5,2] [] [] t170723 = true := by
  decide +kernel
def t170722 : CertTree := (.conflictDup 1 4 6 8)
theorem t170722_ok : checkTreeNode 12 85 13 [1,3,12,6,9,8,10,11,0,5,2] [] [] t170722 = true := by
  decide +kernel
def t170721 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170721_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,10,11,0,5,2] [12] [] t170721 = true := by
  decide +kernel
def t170720 : CertTree := (.conflictDup 3 6 7 11)
theorem t170720_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,11,9,10,5,2] [] [] t170720 = true := by
  decide +kernel
def t170719 : CertTree := (.conflictDup 1 3 8 10)
theorem t170719_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,11,9,10,5,2] [] [] t170719 = true := by
  decide +kernel
def t170718 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170718_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,11,9,10,5,2] [12] [] t170718 = true := by
  decide +kernel
def t170717 : CertTree := (.conflictDup 4 6 7 9)
theorem t170717_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,10,9,11,5,2] [] [] t170717 = true := by
  decide +kernel
def t170716 : CertTree := (.conflictDup 2 4 8 11)
theorem t170716_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,10,9,11,5,2] [] [] t170716 = true := by
  decide +kernel
def t170715 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170715_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,10,9,11,5,2] [12] [] t170715 = true := by
  decide +kernel
def t170714 : CertTree := (.conflictDup 5 7 7 9)
theorem t170714_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,11,9,12,5,2] [] [] t170714 = true := by
  decide +kernel
def t170713 : CertTree := (.conflictDup 0 5 5 8)
theorem t170713_ok : checkTreeNode 12 85 13 [1,3,12,6,8,10,11,9,0,5,2] [] [] t170713 = true := by
  decide +kernel
def t170712 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170712_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,11,9,0,5,2] [12] [] t170712 = true := by
  decide +kernel
def t170711 : CertTree := (.conflictDup 3 6 7 10)
theorem t170711_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,9,11,10,5,2] [] [] t170711 = true := by
  decide +kernel
def t170710 : CertTree := (.conflictDup 1 3 8 10)
theorem t170710_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,9,11,10,5,2] [] [] t170710 = true := by
  decide +kernel
def t170709 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170709_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,9,11,10,5,2] [12] [] t170709 = true := by
  decide +kernel
def t170708 : CertTree := (.branch false t193529 [(2,t193530)])
theorem t170708_ok : checkTreeNode 12 85 13 [1,3,0,6,8,11,9,12,10,5,2] [] [] t170708 = true := by
  dsimp only [t170708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193529_ok,t193530_ok]
  decide +kernel
def t170707 : CertTree := (.conflictDup 1 3 8 10)
theorem t170707_ok : checkTreeNode 12 85 13 [1,3,12,6,8,11,9,0,10,5,2] [] [] t170707 = true := by
  decide +kernel
def t170706 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170706_ok : checkTreeNode 12 85 13 [1,3,0,6,8,11,9,0,10,5,2] [12] [] t170706 = true := by
  decide +kernel
def t170705 : CertTree := (.conflictDup 3 6 7 10)
theorem t170705_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,9,10,11,5,2] [] [] t170705 = true := by
  decide +kernel
def t170704 : CertTree := (.conflictDup 2 4 8 11)
theorem t170704_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,9,10,11,5,2] [] [] t170704 = true := by
  decide +kernel
def t170703 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170703_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,9,10,11,5,2] [12] [] t170703 = true := by
  decide +kernel
def t170702 : CertTree := (.conflictDup 5 7 8 11)
theorem t170702_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,9,11,12,5,2] [] [] t170702 = true := by
  decide +kernel
def t170701 : CertTree := (.conflictDup 0 5 5 8)
theorem t170701_ok : checkTreeNode 12 85 13 [1,3,12,6,8,10,9,11,0,5,2] [] [] t170701 = true := by
  decide +kernel
def t170700 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170700_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,9,11,0,5,2] [12] [] t170700 = true := by
  decide +kernel
def t170699 : CertTree := (.conflictDup 5 7 7 9)
theorem t170699_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,12,10,11,5,2] [] [] t170699 = true := by
  decide +kernel
def t170698 : CertTree := (.conflictDup 2 4 8 11)
theorem t170698_ok : checkTreeNode 12 85 13 [1,3,12,6,8,9,0,10,11,5,2] [] [] t170698 = true := by
  decide +kernel
def t170697 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170697_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,0,10,11,5,2] [12] [] t170697 = true := by
  decide +kernel
def t170696 : CertTree := (.conflictDup 4 6 8 10)
theorem t170696_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,11,10,12,5,2] [] [] t170696 = true := by
  decide +kernel
def t170695 : CertTree := (.conflictDup 1 4 6 8)
theorem t170695_ok : checkTreeNode 12 85 13 [1,3,12,6,8,9,11,10,0,5,2] [] [] t170695 = true := by
  decide +kernel
def t170694 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170694_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,11,10,0,5,2] [12] [] t170694 = true := by
  decide +kernel
def t170693 : CertTree := (.conflictDup 3 6 7 9)
theorem t170693_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,10,12,11,5,2] [] [] t170693 = true := by
  decide +kernel
def t170692 : CertTree := (.conflictDup 2 4 8 11)
theorem t170692_ok : checkTreeNode 12 85 13 [1,3,12,6,8,9,10,0,11,5,2] [] [] t170692 = true := by
  decide +kernel
def t170691 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170691_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,10,0,11,5,2] [12] [] t170691 = true := by
  decide +kernel
def t170690 : CertTree := (.conflictDup 5 7 8 11)
theorem t170690_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,10,11,12,5,2] [] [] t170690 = true := by
  decide +kernel
def t170689 : CertTree := (.conflictDup 1 4 6 8)
theorem t170689_ok : checkTreeNode 12 85 13 [1,3,12,6,8,9,10,11,0,5,2] [] [] t170689 = true := by
  decide +kernel
def t170688 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170688_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,10,11,0,5,2] [12] [] t170688 = true := by
  decide +kernel
def t135708 : CertTree := (.conflictDup 5 7 7 9)
theorem t135708_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,8,10,9,5,2] [] [] t135708 = true := by
  decide +kernel
def t135707 : CertTree := (.branch false t170763 [(2,t170764),(5,t170765)])
theorem t135707_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,8,10,9,5,2] [] [] t135707 = true := by
  dsimp only [t135707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170763_ok,t170764_ok,t170765_ok]
  decide +kernel
def t135706 : CertTree := (.conflictDup 1 3 8 10)
theorem t135706_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,8,10,9,5,2] [] [] t135706 = true := by
  decide +kernel
def t135705 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135705_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,8,10,9,5,2] [11] [] t135705 = true := by
  decide +kernel
def t135704 : CertTree := (.branch false t170760 [(2,t170761),(4,t170762)])
theorem t135704_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,11,9,5,2] [] [] t135704 = true := by
  dsimp only [t135704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170760_ok,t170761_ok,t170762_ok]
  decide +kernel
def t135703 : CertTree := (.branch false t170757 [(2,t170758),(7,t170759)])
theorem t135703_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,8,0,9,5,2] [] [] t135703 = true := by
  dsimp only [t135703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170757_ok,t170758_ok,t170759_ok]
  decide +kernel
def t135702 : CertTree := (.conflictDup 1 3 8 10)
theorem t135702_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,8,0,9,5,2] [] [] t135702 = true := by
  decide +kernel
def t135701 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135701_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,0,9,5,2] [11] [] t135701 = true := by
  decide +kernel
def t135700 : CertTree := (.conflictDup 5 7 8 11)
theorem t135700_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,9,11,5,2] [] [] t135700 = true := by
  decide +kernel
def t135699 : CertTree := (.conflictDup 3 5 6 8)
theorem t135699_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,8,9,0,5,2] [] [] t135699 = true := by
  decide +kernel
def t135698 : CertTree := (.conflictDup 2 4 6 8)
theorem t135698_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,8,9,0,5,2] [] [] t135698 = true := by
  decide +kernel
def t135697 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135697_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,9,0,5,2] [11] [] t135697 = true := by
  decide +kernel
def t135696 : CertTree := (.conflictDup 3 5 8 10)
theorem t135696_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,9,11,5,2] [] [] t135696 = true := by
  decide +kernel
def t135695 : CertTree := (.branch false t170754 [(2,t170755),(8,t170756)])
theorem t135695_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,8,9,0,5,2] [] [] t135695 = true := by
  dsimp only [t135695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170754_ok,t170755_ok,t170756_ok]
  decide +kernel
def t135694 : CertTree := (.conflictDup 2 4 6 8)
theorem t135694_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,8,9,0,5,2] [] [] t135694 = true := by
  decide +kernel
def t135693 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135693_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,9,0,5,2] [11] [] t135693 = true := by
  decide +kernel
def t135692 : CertTree := (.conflictDup 2 4 8 10)
theorem t135692_ok : checkTreeNode 12 85 12 [1,3,10,6,0,0,8,9,11,5,2] [] [] t135692 = true := by
  decide +kernel
def t135691 : CertTree := (.conflictDup 1 4 5 7)
theorem t135691_ok : checkTreeNode 12 85 12 [1,3,10,6,0,11,8,9,0,5,2] [] [] t135691 = true := by
  decide +kernel
def t135690 : CertTree := (.conflictDup 3 5 6 8)
theorem t135690_ok : checkTreeNode 12 85 12 [1,3,10,6,11,0,8,9,0,5,2] [] [] t135690 = true := by
  decide +kernel
def t135689 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t135689_ok : checkTreeNode 12 85 12 [1,3,10,6,0,0,8,9,0,5,2] [11] [] t135689 = true := by
  decide +kernel
def t135688 : CertTree := (.conflictDup 6 8 8 11)
theorem t135688_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,8,10,11,5,2] [] [] t135688 = true := by
  decide +kernel
def t135687 : CertTree := (.conflictDup 3 5 5 7)
theorem t135687_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,8,10,0,5,2] [] [] t135687 = true := by
  decide +kernel
def t135686 : CertTree := (.conflictDup 2 4 5 7)
theorem t135686_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,8,10,0,5,2] [] [] t135686 = true := by
  decide +kernel
def t135685 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135685_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,8,10,0,5,2] [11] [] t135685 = true := by
  decide +kernel
def t135684 : CertTree := (.conflictDup 3 5 8 10)
theorem t135684_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,8,0,11,5,2] [] [] t135684 = true := by
  decide +kernel
def t135683 : CertTree := (.conflictDup 4 6 6 8)
theorem t135683_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,8,11,0,5,2] [] [] t135683 = true := by
  decide +kernel
def t135682 : CertTree := (.conflictDup 2 4 5 7)
theorem t135682_ok : checkTreeNode 12 85 12 [1,3,11,6,10,9,8,0,0,5,2] [] [] t135682 = true := by
  decide +kernel
def t135681 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135681_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,8,0,0,5,2] [11] [] t135681 = true := by
  decide +kernel
def t135680 : CertTree := (.conflictDup 6 8 8 11)
theorem t135680_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,8,10,11,5,2] [] [] t135680 = true := by
  decide +kernel
def t135679 : CertTree := (.branch false t170751 [(2,t170752),(8,t170753)])
theorem t135679_ok : checkTreeNode 12 85 12 [1,3,0,6,9,11,8,10,0,5,2] [] [] t135679 = true := by
  dsimp only [t135679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170751_ok,t170752_ok,t170753_ok]
  decide +kernel
def t135678 : CertTree := (.conflictDup 0 3 3 5)
theorem t135678_ok : checkTreeNode 12 85 12 [1,3,11,6,9,0,8,10,0,5,2] [] [] t135678 = true := by
  decide +kernel
def t135677 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135677_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,8,10,0,5,2] [11] [] t135677 = true := by
  decide +kernel
def t135676 : CertTree := (.conflictDup 5 7 8 11)
theorem t135676_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,8,0,11,5,2] [] [] t135676 = true := by
  decide +kernel
def t135675 : CertTree := (.conflictDup 4 6 6 8)
theorem t135675_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,8,11,0,5,2] [] [] t135675 = true := by
  decide +kernel
def t135674 : CertTree := (.conflictDup 0 3 3 5)
theorem t135674_ok : checkTreeNode 12 85 12 [1,3,11,6,9,10,8,0,0,5,2] [] [] t135674 = true := by
  decide +kernel
def t135673 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135673_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,8,0,0,5,2] [11] [] t135673 = true := by
  decide +kernel
def t135672 : CertTree := (.conflictDup 5 7 7 9)
theorem t135672_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,11,10,9,5,2] [] [] t135672 = true := by
  decide +kernel
def t135671 : CertTree := (.conflictDup 4 6 7 9)
theorem t135671_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,0,10,9,5,2] [] [] t135671 = true := by
  decide +kernel
def t135670 : CertTree := (.conflictDup 1 3 8 10)
theorem t135670_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,0,10,9,5,2] [] [] t135670 = true := by
  decide +kernel
def t135669 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135669_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,0,10,9,5,2] [11] [] t135669 = true := by
  decide +kernel
def t135668 : CertTree := (.branch false t170748 [(2,t170749),(4,t170750)])
theorem t135668_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,11,9,5,2] [] [] t135668 = true := by
  dsimp only [t135668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170748_ok,t170749_ok,t170750_ok]
  decide +kernel
def t135667 : CertTree := (.branch false t170745 [(2,t170746),(7,t170747)])
theorem t135667_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,10,0,9,5,2] [] [] t135667 = true := by
  dsimp only [t135667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170745_ok,t170746_ok,t170747_ok]
  decide +kernel
def t135666 : CertTree := (.conflictDup 1 3 8 10)
theorem t135666_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,10,0,9,5,2] [] [] t135666 = true := by
  decide +kernel
def t135665 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135665_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,0,9,5,2] [11] [] t135665 = true := by
  decide +kernel
def t135664 : CertTree := (.conflictDup 5 7 7 9)
theorem t135664_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,11,9,10,5,2] [] [] t135664 = true := by
  decide +kernel
def t135663 : CertTree := (.conflictDup 3 5 8 11)
theorem t135663_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,0,9,10,5,2] [] [] t135663 = true := by
  decide +kernel
def t135662 : CertTree := (.conflictDup 2 4 8 11)
theorem t135662_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,0,9,10,5,2] [] [] t135662 = true := by
  decide +kernel
def t135661 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135661_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,0,9,10,5,2] [11] [] t135661 = true := by
  decide +kernel
def t135660 : CertTree := (.conflictDup 5 7 8 11)
theorem t135660_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,9,11,5,2] [] [] t135660 = true := by
  decide +kernel
def t135659 : CertTree := (.conflictDup 4 6 6 8)
theorem t135659_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,10,9,0,5,2] [] [] t135659 = true := by
  decide +kernel
def t135658 : CertTree := (.branch false t170742 [(4,t170743),(8,t170744)])
theorem t135658_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,10,9,0,5,2] [] [] t135658 = true := by
  dsimp only [t135658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170742_ok,t170743_ok,t170744_ok]
  decide +kernel
def t135657 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135657_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,9,0,5,2] [11] [] t135657 = true := by
  decide +kernel
def t135656 : CertTree := (.conflictDup 4 6 8 11)
theorem t135656_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,9,11,5,2] [] [] t135656 = true := by
  decide +kernel
def t135655 : CertTree := (.branch false t170739 [(2,t170740),(8,t170741)])
theorem t135655_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,11,9,0,5,2] [] [] t135655 = true := by
  dsimp only [t135655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170739_ok,t170740_ok,t170741_ok]
  decide +kernel
def t135654 : CertTree := (.branch false t170736 [(6,t170737),(8,t170738)])
theorem t135654_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,0,9,0,5,2] [] [] t135654 = true := by
  dsimp only [t135654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170736_ok,t170737_ok,t170738_ok]
  decide +kernel
def t135653 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135653_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,9,0,5,2] [11] [] t135653 = true := by
  decide +kernel
def t135652 : CertTree := (.conflictDup 2 4 8 10)
theorem t135652_ok : checkTreeNode 12 85 12 [1,3,10,6,0,8,0,9,11,5,2] [] [] t135652 = true := by
  decide +kernel
def t135651 : CertTree := (.conflictDup 0 4 6 8)
theorem t135651_ok : checkTreeNode 12 85 12 [1,3,10,6,0,8,11,9,0,5,2] [] [] t135651 = true := by
  decide +kernel
def t135650 : CertTree := (.conflictDup 1 4 4 6)
theorem t135650_ok : checkTreeNode 12 85 12 [1,3,10,6,11,8,0,9,0,5,2] [] [] t135650 = true := by
  decide +kernel
def t135649 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135649_ok : checkTreeNode 12 85 12 [1,3,10,6,0,8,0,9,0,5,2] [11] [] t135649 = true := by
  decide +kernel
def t135648 : CertTree := (.branch false t170733 [(2,t170734),(4,t170735)])
theorem t135648_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,9,10,11,5,2] [] [] t135648 = true := by
  dsimp only [t135648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170733_ok,t170734_ok,t170735_ok]
  decide +kernel
def t135647 : CertTree := (.conflictDup 4 6 6 8)
theorem t135647_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,9,10,0,5,2] [] [] t135647 = true := by
  decide +kernel
def t135646 : CertTree := (.conflictDup 2 4 5 7)
theorem t135646_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,9,10,0,5,2] [] [] t135646 = true := by
  decide +kernel
def t135645 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135645_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,9,10,0,5,2] [11] [] t135645 = true := by
  decide +kernel
def t135644 : CertTree := (.conflictDup 4 6 8 11)
theorem t135644_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,9,0,11,5,2] [] [] t135644 = true := by
  decide +kernel
def t135643 : CertTree := (.branch false t170730 [(2,t170731),(8,t170732)])
theorem t135643_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,9,11,0,5,2] [] [] t135643 = true := by
  dsimp only [t135643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170730_ok,t170731_ok,t170732_ok]
  decide +kernel
def t135642 : CertTree := (.conflictDup 2 4 5 7)
theorem t135642_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,9,0,0,5,2] [] [] t135642 = true := by
  decide +kernel
def t135641 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135641_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,9,0,0,5,2] [11] [] t135641 = true := by
  decide +kernel
def t135640 : CertTree := (.branch false t170727 [(2,t170728),(6,t170729)])
theorem t135640_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,0,10,11,5,2] [] [] t135640 = true := by
  dsimp only [t135640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170727_ok,t170728_ok,t170729_ok]
  decide +kernel
def t135639 : CertTree := (.branch false t170724 [(2,t170725),(8,t170726)])
theorem t135639_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,11,10,0,5,2] [] [] t135639 = true := by
  dsimp only [t135639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170724_ok,t170725_ok,t170726_ok]
  decide +kernel
def t135638 : CertTree := (.conflictDup 2 4 4 6)
theorem t135638_ok : checkTreeNode 12 85 12 [1,3,11,6,9,8,0,10,0,5,2] [] [] t135638 = true := by
  decide +kernel
def t135637 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135637_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,0,10,0,5,2] [11] [] t135637 = true := by
  decide +kernel
def t135636 : CertTree := (.conflictDup 5 7 8 11)
theorem t135636_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,10,0,11,5,2] [] [] t135636 = true := by
  decide +kernel
def t135635 : CertTree := (.branch false t170721 [(2,t170722),(8,t170723)])
theorem t135635_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,10,11,0,5,2] [] [] t135635 = true := by
  dsimp only [t135635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170721_ok,t170722_ok,t170723_ok]
  decide +kernel
def t135634 : CertTree := (.conflictDup 2 4 4 6)
theorem t135634_ok : checkTreeNode 12 85 12 [1,3,11,6,9,8,10,0,0,5,2] [] [] t135634 = true := by
  decide +kernel
def t135633 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135633_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,10,0,0,5,2] [11] [] t135633 = true := by
  decide +kernel
def t135632 : CertTree := (.branch false t170718 [(2,t170719),(5,t170720)])
theorem t135632_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,11,9,10,5,2] [] [] t135632 = true := by
  dsimp only [t135632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170718_ok,t170719_ok,t170720_ok]
  decide +kernel
def t135631 : CertTree := (.conflictDup 4 6 7 9)
theorem t135631_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,0,9,10,5,2] [] [] t135631 = true := by
  decide +kernel
def t135630 : CertTree := (.conflictDup 2 4 8 11)
theorem t135630_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,0,9,10,5,2] [] [] t135630 = true := by
  decide +kernel
def t135629 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135629_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,0,9,10,5,2] [11] [] t135629 = true := by
  decide +kernel
def t135628 : CertTree := (.branch false t170715 [(2,t170716),(5,t170717)])
theorem t135628_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,10,9,11,5,2] [] [] t135628 = true := by
  dsimp only [t135628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170715_ok,t170716_ok,t170717_ok]
  decide +kernel
def t135627 : CertTree := (.conflictDup 4 6 6 8)
theorem t135627_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,10,9,0,5,2] [] [] t135627 = true := by
  decide +kernel
def t135626 : CertTree := (.conflictDup 1 3 3 5)
theorem t135626_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,10,9,0,5,2] [] [] t135626 = true := by
  decide +kernel
def t135625 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135625_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,10,9,0,5,2] [11] [] t135625 = true := by
  decide +kernel
def t135624 : CertTree := (.conflictDup 4 6 8 11)
theorem t135624_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,0,9,11,5,2] [] [] t135624 = true := by
  decide +kernel
def t135623 : CertTree := (.branch false t170712 [(2,t170713),(8,t170714)])
theorem t135623_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,11,9,0,5,2] [] [] t135623 = true := by
  dsimp only [t135623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170712_ok,t170713_ok,t170714_ok]
  decide +kernel
def t135622 : CertTree := (.conflictDup 1 3 3 5)
theorem t135622_ok : checkTreeNode 12 85 12 [1,3,11,6,8,10,0,9,0,5,2] [] [] t135622 = true := by
  decide +kernel
def t135621 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135621_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,0,9,0,5,2] [11] [] t135621 = true := by
  decide +kernel
def t135620 : CertTree := (.branch false t170709 [(2,t170710),(5,t170711)])
theorem t135620_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,9,11,10,5,2] [] [] t135620 = true := by
  dsimp only [t135620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170709_ok,t170710_ok,t170711_ok]
  decide +kernel
def t135619 : CertTree := (.branch false t170706 [(2,t170707),(7,t170708)])
theorem t135619_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,9,0,10,5,2] [] [] t135619 = true := by
  dsimp only [t135619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170706_ok,t170707_ok,t170708_ok]
  decide +kernel
def t135618 : CertTree := (.conflictDup 2 4 8 11)
theorem t135618_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,9,0,10,5,2] [] [] t135618 = true := by
  decide +kernel
def t135617 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135617_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,9,0,10,5,2] [11] [] t135617 = true := by
  decide +kernel
def t135616 : CertTree := (.branch false t170703 [(2,t170704),(5,t170705)])
theorem t135616_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,9,10,11,5,2] [] [] t135616 = true := by
  dsimp only [t135616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170703_ok,t170704_ok,t170705_ok]
  decide +kernel
def t135615 : CertTree := (.conflictDup 4 6 6 8)
theorem t135615_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,9,10,0,5,2] [] [] t135615 = true := by
  decide +kernel
def t135614 : CertTree := (.conflictDup 1 3 3 5)
theorem t135614_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,9,10,0,5,2] [] [] t135614 = true := by
  decide +kernel
def t135613 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135613_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,9,10,0,5,2] [11] [] t135613 = true := by
  decide +kernel
def t135612 : CertTree := (.conflictDup 4 6 8 11)
theorem t135612_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,9,0,11,5,2] [] [] t135612 = true := by
  decide +kernel
def t135611 : CertTree := (.branch false t170700 [(2,t170701),(8,t170702)])
theorem t135611_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,9,11,0,5,2] [] [] t135611 = true := by
  dsimp only [t135611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170700_ok,t170701_ok,t170702_ok]
  decide +kernel
def t135610 : CertTree := (.conflictDup 1 3 3 5)
theorem t135610_ok : checkTreeNode 12 85 12 [1,3,11,6,8,10,9,0,0,5,2] [] [] t135610 = true := by
  decide +kernel
def t135609 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135609_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,9,0,0,5,2] [11] [] t135609 = true := by
  decide +kernel
def t135608 : CertTree := (.branch false t170697 [(2,t170698),(6,t170699)])
theorem t135608_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,0,10,11,5,2] [] [] t135608 = true := by
  dsimp only [t135608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170697_ok,t170698_ok,t170699_ok]
  decide +kernel
def t135607 : CertTree := (.branch false t170694 [(2,t170695),(8,t170696)])
theorem t135607_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,11,10,0,5,2] [] [] t135607 = true := by
  dsimp only [t135607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170694_ok,t170695_ok,t170696_ok]
  decide +kernel
def t135606 : CertTree := (.conflictDup 2 4 4 6)
theorem t135606_ok : checkTreeNode 12 85 12 [1,3,11,6,8,9,0,10,0,5,2] [] [] t135606 = true := by
  decide +kernel
def t135605 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135605_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,0,10,0,5,2] [11] [] t135605 = true := by
  decide +kernel
def t135604 : CertTree := (.branch false t170691 [(2,t170692),(7,t170693)])
theorem t135604_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,10,0,11,5,2] [] [] t135604 = true := by
  dsimp only [t135604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170691_ok,t170692_ok,t170693_ok]
  decide +kernel
def t135603 : CertTree := (.branch false t170688 [(2,t170689),(8,t170690)])
theorem t135603_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,10,11,0,5,2] [] [] t135603 = true := by
  dsimp only [t135603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170688_ok,t170689_ok,t170690_ok]
  decide +kernel
def t135602 : CertTree := (.conflictDup 2 4 4 6)
theorem t135602_ok : checkTreeNode 12 85 12 [1,3,11,6,8,9,10,0,0,5,2] [] [] t135602 = true := by
  decide +kernel
def t135601 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135601_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,10,0,0,5,2] [11] [] t135601 = true := by
  decide +kernel
def t97568 : CertTree := (.branch false t135705 [(2,t135706),(4,t135707),(5,t135708)])
theorem t97568_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,10,9,5,2] [] [] t97568 = true := by
  dsimp only [t97568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135705_ok,t135706_ok,t135707_ok,t135708_ok]
  decide +kernel
def t97567 : CertTree := (.branch false t135701 [(2,t135702),(4,t135703),(7,t135704)])
theorem t97567_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,8,0,9,5,2] [] [] t97567 = true := by
  dsimp only [t97567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135701_ok,t135702_ok,t135703_ok,t135704_ok]
  decide +kernel
def t97566 : CertTree := (.conflictDup 3 5 8 11)
theorem t97566_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,8,0,9,5,2] [] [] t97566 = true := by
  decide +kernel
def t97565 : CertTree := (.conflictDup 2 4 8 11)
theorem t97565_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,8,0,9,5,2] [] [] t97565 = true := by
  decide +kernel
def t97564 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t97564_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,0,9,5,2] [10] [] t97564 = true := by
  decide +kernel
def t97563 : CertTree := (.conflictDup 6 8 8 11)
theorem t97563_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,9,10,5,2] [] [] t97563 = true := by
  decide +kernel
def t97562 : CertTree := (.branch false t135697 [(2,t135698),(4,t135699),(8,t135700)])
theorem t97562_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,8,9,0,5,2] [] [] t97562 = true := by
  dsimp only [t97562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135697_ok,t135698_ok,t135699_ok,t135700_ok]
  decide +kernel
def t97561 : CertTree := (.branch false t135693 [(2,t135694),(5,t135695),(8,t135696)])
theorem t97561_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,8,9,0,5,2] [] [] t97561 = true := by
  dsimp only [t97561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135693_ok,t135694_ok,t135695_ok,t135696_ok]
  decide +kernel
def t97560 : CertTree := (.branch false t135689 [(4,t135690),(5,t135691),(8,t135692)])
theorem t97560_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,8,9,0,5,2] [] [] t97560 = true := by
  dsimp only [t97560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135689_ok,t135690_ok,t135691_ok,t135692_ok]
  decide +kernel
def t97559 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97559_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,9,0,5,2] [10] [] t97559 = true := by
  decide +kernel
def t97558 : CertTree := (.conflictDup 5 7 8 11)
theorem t97558_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,8,0,10,5,2] [] [] t97558 = true := by
  decide +kernel
def t97557 : CertTree := (.branch false t135685 [(2,t135686),(4,t135687),(8,t135688)])
theorem t97557_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,8,10,0,5,2] [] [] t97557 = true := by
  dsimp only [t97557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135685_ok,t135686_ok,t135687_ok,t135688_ok]
  decide +kernel
def t97556 : CertTree := (.branch false t135681 [(2,t135682),(7,t135683),(8,t135684)])
theorem t97556_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,8,0,0,5,2] [] [] t97556 = true := by
  dsimp only [t97556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135681_ok,t135682_ok,t135683_ok,t135684_ok]
  decide +kernel
def t97555 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t97555_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,8,0,0,5,2] [] [] t97555 = true := by
  decide +kernel
def t97554 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97554_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,8,0,0,5,2] [10] [] t97554 = true := by
  decide +kernel
def t97553 : CertTree := (.conflictDup 3 5 8 10)
theorem t97553_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,8,0,10,5,2] [] [] t97553 = true := by
  decide +kernel
def t97552 : CertTree := (.branch false t135677 [(2,t135678),(5,t135679),(8,t135680)])
theorem t97552_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,8,10,0,5,2] [] [] t97552 = true := by
  dsimp only [t97552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135677_ok,t135678_ok,t135679_ok,t135680_ok]
  decide +kernel
def t97551 : CertTree := (.branch false t135673 [(2,t135674),(7,t135675),(8,t135676)])
theorem t97551_ok : checkTreeNode 12 85 11 [1,3,0,6,9,10,8,0,0,5,2] [] [] t97551 = true := by
  dsimp only [t97551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135673_ok,t135674_ok,t135675_ok,t135676_ok]
  decide +kernel
def t97550 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t97550_ok : checkTreeNode 12 85 11 [1,3,10,6,9,0,8,0,0,5,2] [] [] t97550 = true := by
  decide +kernel
def t97549 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97549_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,8,0,0,5,2] [10] [] t97549 = true := by
  decide +kernel
def t97548 : CertTree := (.branch false t135669 [(2,t135670),(4,t135671),(6,t135672)])
theorem t97548_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,10,9,5,2] [] [] t97548 = true := by
  dsimp only [t97548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135669_ok,t135670_ok,t135671_ok,t135672_ok]
  decide +kernel
def t97547 : CertTree := (.branch false t135665 [(2,t135666),(4,t135667),(7,t135668)])
theorem t97547_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,0,9,5,2] [] [] t97547 = true := by
  dsimp only [t97547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135665_ok,t135666_ok,t135667_ok,t135668_ok]
  decide +kernel
def t97546 : CertTree := (.conflictDup 3 5 8 11)
theorem t97546_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,0,9,5,2] [] [] t97546 = true := by
  decide +kernel
def t97545 : CertTree := (.conflictDup 2 4 8 11)
theorem t97545_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,0,9,5,2] [] [] t97545 = true := by
  decide +kernel
def t97544 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t97544_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,0,9,5,2] [10] [] t97544 = true := by
  decide +kernel
def t97543 : CertTree := (.branch false t135661 [(2,t135662),(4,t135663),(6,t135664)])
theorem t97543_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,9,10,5,2] [] [] t97543 = true := by
  dsimp only [t97543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135661_ok,t135662_ok,t135663_ok,t135664_ok]
  decide +kernel
def t97542 : CertTree := (.branch false t135657 [(2,t135658),(4,t135659),(8,t135660)])
theorem t97542_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,9,0,5,2] [] [] t97542 = true := by
  dsimp only [t97542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135657_ok,t135658_ok,t135659_ok,t135660_ok]
  decide +kernel
def t97541 : CertTree := (.branch false t135653 [(2,t135654),(6,t135655),(8,t135656)])
theorem t97541_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,9,0,5,2] [] [] t97541 = true := by
  dsimp only [t97541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135653_ok,t135654_ok,t135655_ok,t135656_ok]
  decide +kernel
def t97540 : CertTree := (.branch false t135649 [(4,t135650),(6,t135651),(8,t135652)])
theorem t97540_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,9,0,5,2] [] [] t97540 = true := by
  dsimp only [t97540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135649_ok,t135650_ok,t135651_ok,t135652_ok]
  decide +kernel
def t97539 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97539_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,9,0,5,2] [10] [] t97539 = true := by
  decide +kernel
def t97538 : CertTree := (.conflictDup 5 7 8 11)
theorem t97538_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,9,0,10,5,2] [] [] t97538 = true := by
  decide +kernel
def t97537 : CertTree := (.branch false t135645 [(2,t135646),(4,t135647),(8,t135648)])
theorem t97537_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,9,10,0,5,2] [] [] t97537 = true := by
  dsimp only [t97537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135645_ok,t135646_ok,t135647_ok,t135648_ok]
  decide +kernel
def t97536 : CertTree := (.branch false t135641 [(2,t135642),(7,t135643),(8,t135644)])
theorem t97536_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,9,0,0,5,2] [] [] t97536 = true := by
  dsimp only [t97536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135641_ok,t135642_ok,t135643_ok,t135644_ok]
  decide +kernel
def t97535 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t97535_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,9,0,0,5,2] [] [] t97535 = true := by
  decide +kernel
def t97534 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97534_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,9,0,0,5,2] [10] [] t97534 = true := by
  decide +kernel
def t97533 : CertTree := (.conflictDup 4 6 8 11)
theorem t97533_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,0,10,5,2] [] [] t97533 = true := by
  decide +kernel
def t97532 : CertTree := (.branch false t135637 [(2,t135638),(6,t135639),(8,t135640)])
theorem t97532_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,10,0,5,2] [] [] t97532 = true := by
  dsimp only [t97532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135637_ok,t135638_ok,t135639_ok,t135640_ok]
  decide +kernel
def t97531 : CertTree := (.branch false t135633 [(2,t135634),(7,t135635),(8,t135636)])
theorem t97531_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,10,0,0,5,2] [] [] t97531 = true := by
  dsimp only [t97531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135633_ok,t135634_ok,t135635_ok,t135636_ok]
  decide +kernel
def t97530 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t97530_ok : checkTreeNode 12 85 11 [1,3,10,6,9,8,0,0,0,5,2] [] [] t97530 = true := by
  decide +kernel
def t97529 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t97529_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,0,0,5,2] [10] [] t97529 = true := by
  decide +kernel
def t97528 : CertTree := (.branch false t135629 [(2,t135630),(5,t135631),(6,t135632)])
theorem t97528_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,9,10,5,2] [] [] t97528 = true := by
  dsimp only [t97528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135629_ok,t135630_ok,t135631_ok,t135632_ok]
  decide +kernel
def t97527 : CertTree := (.branch false t135625 [(2,t135626),(5,t135627),(8,t135628)])
theorem t97527_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,10,9,0,5,2] [] [] t97527 = true := by
  dsimp only [t97527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135625_ok,t135626_ok,t135627_ok,t135628_ok]
  decide +kernel
def t97526 : CertTree := (.branch false t135621 [(2,t135622),(6,t135623),(8,t135624)])
theorem t97526_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,0,9,0,5,2] [] [] t97526 = true := by
  dsimp only [t97526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135621_ok,t135622_ok,t135623_ok,t135624_ok]
  decide +kernel
def t97525 : CertTree := (.conflictDup 0 3 3 5)
theorem t97525_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,0,9,0,5,2] [] [] t97525 = true := by
  decide +kernel
def t97524 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97524_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,9,0,5,2] [10] [] t97524 = true := by
  decide +kernel
def t97523 : CertTree := (.branch false t135617 [(2,t135618),(5,t135619),(7,t135620)])
theorem t97523_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,9,0,10,5,2] [] [] t97523 = true := by
  dsimp only [t97523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135617_ok,t135618_ok,t135619_ok,t135620_ok]
  decide +kernel
def t97522 : CertTree := (.branch false t135613 [(2,t135614),(5,t135615),(8,t135616)])
theorem t97522_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,9,10,0,5,2] [] [] t97522 = true := by
  dsimp only [t97522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135613_ok,t135614_ok,t135615_ok,t135616_ok]
  decide +kernel
def t97521 : CertTree := (.branch false t135609 [(2,t135610),(7,t135611),(8,t135612)])
theorem t97521_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,9,0,0,5,2] [] [] t97521 = true := by
  dsimp only [t97521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135609_ok,t135610_ok,t135611_ok,t135612_ok]
  decide +kernel
def t97520 : CertTree := (.conflictDup 0 3 3 5)
theorem t97520_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,9,0,0,5,2] [] [] t97520 = true := by
  decide +kernel
def t97519 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97519_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,9,0,0,5,2] [10] [] t97519 = true := by
  decide +kernel
def t97518 : CertTree := (.conflictDup 4 6 8 11)
theorem t97518_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,0,10,5,2] [] [] t97518 = true := by
  decide +kernel
def t97517 : CertTree := (.branch false t135605 [(2,t135606),(6,t135607),(8,t135608)])
theorem t97517_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,10,0,5,2] [] [] t97517 = true := by
  dsimp only [t97517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135605_ok,t135606_ok,t135607_ok,t135608_ok]
  decide +kernel
def t97516 : CertTree := (.branch false t135601 [(2,t135602),(7,t135603),(8,t135604)])
theorem t97516_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,10,0,0,5,2] [] [] t97516 = true := by
  dsimp only [t97516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135601_ok,t135602_ok,t135603_ok,t135604_ok]
  decide +kernel
def t97515 : CertTree := (.conflictDup 0 3 3 5)
theorem t97515_ok : checkTreeNode 12 85 11 [1,3,10,6,8,9,0,0,0,5,2] [] [] t97515 = true := by
  decide +kernel
def t97514 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t97514_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,0,0,5,2] [10] [] t97514 = true := by
  decide +kernel
def t59905 : CertTree := (.branch false t97564 [(2,t97565),(4,t97566),(5,t97567),(7,t97568)])
theorem t59905_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,0,9,5,2] [] [] t59905 = true := by
  dsimp only [t59905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97564_ok,t97565_ok,t97566_ok,t97567_ok,t97568_ok]
  decide +kernel
def t59904 : CertTree := (.branch false t97559 [(2,t97560),(4,t97561),(5,t97562),(8,t97563)])
theorem t59904_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,9,0,5,2] [] [] t59904 = true := by
  dsimp only [t59904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97559_ok,t97560_ok,t97561_ok,t97562_ok,t97563_ok]
  decide +kernel
def t59903 : CertTree := (.branch false t97554 [(2,t97555),(4,t97556),(7,t97557),(8,t97558)])
theorem t59903_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,8,0,0,5,2] [] [] t59903 = true := by
  dsimp only [t59903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97554_ok,t97555_ok,t97556_ok,t97557_ok,t97558_ok]
  decide +kernel
def t59902 : CertTree := (.branch false t97549 [(2,t97550),(5,t97551),(7,t97552),(8,t97553)])
theorem t59902_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,8,0,0,5,2] [] [] t59902 = true := by
  dsimp only [t59902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97549_ok,t97550_ok,t97551_ok,t97552_ok,t97553_ok]
  decide +kernel
def t59901 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t59901_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,8,0,0,5,2] [] [] t59901 = true := by
  decide +kernel
def t59900 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t59900_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,0,0,5,2] [9] [] t59900 = true := by
  decide +kernel
def t59899 : CertTree := (.branch false t97544 [(2,t97545),(4,t97546),(6,t97547),(7,t97548)])
theorem t59899_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,0,9,5,2] [] [] t59899 = true := by
  dsimp only [t59899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97544_ok,t97545_ok,t97546_ok,t97547_ok,t97548_ok]
  decide +kernel
def t59898 : CertTree := (.branch false t97539 [(2,t97540),(4,t97541),(6,t97542),(8,t97543)])
theorem t59898_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,9,0,5,2] [] [] t59898 = true := by
  dsimp only [t59898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97539_ok,t97540_ok,t97541_ok,t97542_ok,t97543_ok]
  decide +kernel
def t59897 : CertTree := (.branch false t97534 [(2,t97535),(4,t97536),(7,t97537),(8,t97538)])
theorem t59897_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,9,0,0,5,2] [] [] t59897 = true := by
  dsimp only [t59897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97534_ok,t97535_ok,t97536_ok,t97537_ok,t97538_ok]
  decide +kernel
def t59896 : CertTree := (.branch false t97529 [(2,t97530),(6,t97531),(7,t97532),(8,t97533)])
theorem t59896_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,0,0,0,5,2] [] [] t59896 = true := by
  dsimp only [t59896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97529_ok,t97530_ok,t97531_ok,t97532_ok,t97533_ok]
  decide +kernel
def t59895 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t59895_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,0,0,0,5,2] [] [] t59895 = true := by
  decide +kernel
def t59894 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t59894_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,0,0,5,2] [9] [] t59894 = true := by
  decide +kernel
def t59893 : CertTree := (.conflictDup 3 5 8 10)
theorem t59893_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,0,9,5,2] [] [] t59893 = true := by
  decide +kernel
def t59892 : CertTree := (.branch false t97524 [(2,t97525),(5,t97526),(6,t97527),(8,t97528)])
theorem t59892_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,9,0,5,2] [] [] t59892 = true := by
  dsimp only [t59892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97524_ok,t97525_ok,t97526_ok,t97527_ok,t97528_ok]
  decide +kernel
def t59891 : CertTree := (.branch false t97519 [(2,t97520),(5,t97521),(7,t97522),(8,t97523)])
theorem t59891_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,9,0,0,5,2] [] [] t59891 = true := by
  dsimp only [t59891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97519_ok,t97520_ok,t97521_ok,t97522_ok,t97523_ok]
  decide +kernel
def t59890 : CertTree := (.branch false t97514 [(2,t97515),(6,t97516),(7,t97517),(8,t97518)])
theorem t59890_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,0,0,0,5,2] [] [] t59890 = true := by
  dsimp only [t59890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97514_ok,t97515_ok,t97516_ok,t97517_ok,t97518_ok]
  decide +kernel
def t59889 : CertTree := (.dual 6 [(1,p 0x175d14473143188)] [])
theorem t59889_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,0,0,0,5,2] [] [] t59889 = true := by
  decide +kernel
def t59888 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t59888_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,0,0,5,2] [9] [] t59888 = true := by
  decide +kernel
def t31675 : CertTree := (.branch false t59900 [(2,t59901),(4,t59902),(5,t59903),(7,t59904),(8,t59905)])
theorem t31675_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,0,0,5,2] [] [] t31675 = true := by
  dsimp only [t31675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59900_ok,t59901_ok,t59902_ok,t59903_ok,t59904_ok,t59905_ok]
  decide +kernel
def t31674 : CertTree := (.branch false t59894 [(2,t59895),(4,t59896),(6,t59897),(7,t59898),(8,t59899)])
theorem t31674_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,0,0,5,2] [] [] t31674 = true := by
  dsimp only [t31674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59894_ok,t59895_ok,t59896_ok,t59897_ok,t59898_ok,t59899_ok]
  decide +kernel
def t31673 : CertTree := (.branch false t59888 [(2,t59889),(5,t59890),(6,t59891),(7,t59892),(8,t59893)])
theorem t31673_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,0,0,5,2] [] [] t31673 = true := by
  dsimp only [t31673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59888_ok,t59889_ok,t59890_ok,t59891_ok,t59892_ok,t59893_ok]
  decide +kernel
end Pure12L85
