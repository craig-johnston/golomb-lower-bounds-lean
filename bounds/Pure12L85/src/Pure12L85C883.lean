import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210823 : CertTree := (.conflictDup 0 3 8 11)
theorem t210823_ok : checkTreeNode 12 85 17 [2,1,16,8,6,7,11,12,10,5,4] [] [] t210823 = true := by
  decide +kernel
def t210822 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210822_ok : checkTreeNode 12 85 17 [2,1,0,8,6,7,11,12,10,5,4] [16] [] t210822 = true := by
  decide +kernel
def t209960 : CertTree := (.branch false t210822 [(2,t210823)])
theorem t209960_ok : checkTreeNode 12 85 16 [2,1,0,8,6,7,11,12,10,5,4] [] [] t209960 = true := by
  dsimp only [t209960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210822_ok,t210823_ok]
  decide +kernel
def t209959 : CertTree := (.conflictDup 1 3 8 10)
theorem t209959_ok : checkTreeNode 12 85 16 [2,1,15,7,6,8,10,12,11,5,4] [] [] t209959 = true := by
  decide +kernel
def t209958 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209958_ok : checkTreeNode 12 85 16 [2,1,0,7,6,8,10,12,11,5,4] [15] [] t209958 = true := by
  decide +kernel
def t207108 : CertTree := (.conflictDup 0 3 8 10)
theorem t207108_ok : checkTreeNode 12 85 15 [2,1,14,10,6,7,11,8,12,5,4] [] [] t207108 = true := by
  decide +kernel
def t207107 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207107_ok : checkTreeNode 12 85 15 [2,1,0,10,6,7,11,8,12,5,4] [14] [] t207107 = true := by
  decide +kernel
def t207106 : CertTree := (.advance 8 10 t209960)
theorem t207106_ok : checkTreeNode 12 85 15 [2,1,0,8,6,7,11,12,10,5,4] [] [] t207106 = true := by
  dsimp only [t207106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209960_ok]
  decide +kernel
def t207105 : CertTree := (.branch false t209958 [(2,t209959)])
theorem t207105_ok : checkTreeNode 12 85 15 [2,1,0,7,6,8,10,12,11,5,4] [] [] t207105 = true := by
  dsimp only [t207105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209958_ok,t209959_ok]
  decide +kernel
def t198979 : CertTree := (.conflictDup 1 4 8 11)
theorem t198979_ok : checkTreeNode 12 85 14 [2,1,11,10,6,0,7,8,13,5,4] [] [] t198979 = true := by
  decide +kernel
def t198978 : CertTree := (.conflictDup 1 5 5 8)
theorem t198978_ok : checkTreeNode 12 85 14 [2,1,11,10,6,13,7,8,0,5,4] [] [] t198978 = true := by
  decide +kernel
def t198977 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198977_ok : checkTreeNode 12 85 14 [2,1,11,10,6,0,7,8,0,5,4] [13] [] t198977 = true := by
  decide +kernel
def t198976 : CertTree := (.branch false t207107 [(2,t207108)])
theorem t198976_ok : checkTreeNode 12 85 14 [2,1,0,10,6,7,11,8,12,5,4] [] [] t198976 = true := by
  dsimp only [t198976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207107_ok,t207108_ok]
  decide +kernel
def t198975 : CertTree := (.advance 3 5 t207106)
theorem t198975_ok : checkTreeNode 12 85 14 [2,1,0,8,6,7,11,12,10,5,4] [] [] t198975 = true := by
  dsimp only [t198975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207106_ok]
  decide +kernel
def t198974 : CertTree := (.advance 4 6 t207105)
theorem t198974_ok : checkTreeNode 12 85 14 [2,1,0,7,6,8,10,12,11,5,4] [] [] t198974 = true := by
  dsimp only [t198974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207105_ok]
  decide +kernel
def t180772 : CertTree := (.conflictDup 3 6 7 11)
theorem t180772_ok : checkTreeNode 12 85 13 [2,1,0,10,6,12,7,11,8,5,4] [] [] t180772 = true := by
  decide +kernel
def t180771 : CertTree := (.conflictDup 1 3 8 10)
theorem t180771_ok : checkTreeNode 12 85 13 [2,1,12,10,6,0,7,11,8,5,4] [] [] t180771 = true := by
  decide +kernel
def t180770 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180770_ok : checkTreeNode 12 85 13 [2,1,0,10,6,0,7,11,8,5,4] [12] [] t180770 = true := by
  decide +kernel
def t180769 : CertTree := (.conflictDup 4 6 8 10)
theorem t180769_ok : checkTreeNode 12 85 13 [2,1,0,10,6,11,7,8,12,5,4] [] [] t180769 = true := by
  decide +kernel
def t180768 : CertTree := (.conflictDup 0 3 6 8)
theorem t180768_ok : checkTreeNode 12 85 13 [2,1,12,10,6,11,7,8,0,5,4] [] [] t180768 = true := by
  decide +kernel
def t180767 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180767_ok : checkTreeNode 12 85 13 [2,1,0,10,6,11,7,8,0,5,4] [12] [] t180767 = true := by
  decide +kernel
def t180766 : CertTree := (.branch false t198977 [(5,t198978),(8,t198979)])
theorem t180766_ok : checkTreeNode 12 85 13 [2,1,11,10,6,0,7,8,0,5,4] [] [] t180766 = true := by
  dsimp only [t180766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198977_ok,t198978_ok,t198979_ok]
  decide +kernel
def t180765 : CertTree := (.conflictDup 4 7 8 11)
theorem t180765_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,7,11,12,5,4] [] [] t180765 = true := by
  decide +kernel
def t180764 : CertTree := (.conflictDup 0 3 5 7)
theorem t180764_ok : checkTreeNode 12 85 13 [2,1,12,10,6,8,7,11,0,5,4] [] [] t180764 = true := by
  decide +kernel
def t180763 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180763_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,7,11,0,5,4] [12] [] t180763 = true := by
  decide +kernel
def t180762 : CertTree := (.conflictDup 5 7 8 11)
theorem t180762_ok : checkTreeNode 12 85 13 [2,1,0,8,6,12,7,11,10,5,4] [] [] t180762 = true := by
  decide +kernel
def t180761 : CertTree := (.conflictDup 0 3 8 10)
theorem t180761_ok : checkTreeNode 12 85 13 [2,1,12,8,6,0,7,11,10,5,4] [] [] t180761 = true := by
  decide +kernel
def t180760 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180760_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,7,11,10,5,4] [12] [] t180760 = true := by
  decide +kernel
def t180759 : CertTree := (.conflictDup 6 8 8 11)
theorem t180759_ok : checkTreeNode 12 85 13 [2,1,0,8,6,11,7,12,10,5,4] [] [] t180759 = true := by
  decide +kernel
def t180758 : CertTree := (.conflictDup 0 3 8 10)
theorem t180758_ok : checkTreeNode 12 85 13 [2,1,12,8,6,11,7,0,10,5,4] [] [] t180758 = true := by
  decide +kernel
def t180757 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180757_ok : checkTreeNode 12 85 13 [2,1,0,8,6,11,7,0,10,5,4] [12] [] t180757 = true := by
  decide +kernel
def t180756 : CertTree := (.conflictDup 3 6 7 10)
theorem t180756_ok : checkTreeNode 12 85 13 [2,1,0,8,6,12,7,10,11,5,4] [] [] t180756 = true := by
  decide +kernel
def t180755 : CertTree := (.conflictDup 2 4 8 11)
theorem t180755_ok : checkTreeNode 12 85 13 [2,1,12,8,6,0,7,10,11,5,4] [] [] t180755 = true := by
  decide +kernel
def t180754 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180754_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,7,10,11,5,4] [12] [] t180754 = true := by
  decide +kernel
def t180753 : CertTree := (.conflictDup 5 7 8 10)
theorem t180753_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,7,11,12,5,4] [] [] t180753 = true := by
  decide +kernel
def t180752 : CertTree := (.conflictDup 0 4 4 7)
theorem t180752_ok : checkTreeNode 12 85 13 [2,1,12,8,6,10,7,11,0,5,4] [] [] t180752 = true := by
  decide +kernel
def t180751 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180751_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,7,11,0,5,4] [12] [] t180751 = true := by
  decide +kernel
def t180750 : CertTree := (.conflictDup 5 7 8 11)
theorem t180750_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,12,8,10,5,4] [] [] t180750 = true := by
  decide +kernel
def t180749 : CertTree := (.conflictDup 0 3 8 10)
theorem t180749_ok : checkTreeNode 12 85 13 [2,1,12,11,6,7,0,8,10,5,4] [] [] t180749 = true := by
  decide +kernel
def t180748 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180748_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,0,8,10,5,4] [12] [] t180748 = true := by
  decide +kernel
def t180747 : CertTree := (.conflictDup 3 5 6 8)
theorem t180747_ok : checkTreeNode 12 85 13 [2,1,0,12,6,7,10,8,11,5,4] [] [] t180747 = true := by
  decide +kernel
def t180746 : CertTree := (.conflictDup 1 3 4 6)
theorem t180746_ok : checkTreeNode 12 85 13 [2,1,12,0,6,7,10,8,11,5,4] [] [] t180746 = true := by
  decide +kernel
def t180745 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t180745_ok : checkTreeNode 12 85 13 [2,1,0,0,6,7,10,8,11,5,4] [12] [] t180745 = true := by
  decide +kernel
def t180744 : CertTree := (.advance 4 6 t198976)
theorem t180744_ok : checkTreeNode 12 85 13 [2,1,0,10,6,7,11,8,12,5,4] [] [] t180744 = true := by
  dsimp only [t180744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198976_ok]
  decide +kernel
def t180743 : CertTree := (.conflictDup 1 3 4 6)
theorem t180743_ok : checkTreeNode 12 85 13 [2,1,12,10,6,7,11,8,0,5,4] [] [] t180743 = true := by
  decide +kernel
def t180742 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180742_ok : checkTreeNode 12 85 13 [2,1,0,10,6,7,11,8,0,5,4] [12] [] t180742 = true := by
  decide +kernel
def t180741 : CertTree := (.conflictDup 4 7 8 11)
theorem t180741_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,8,10,12,5,4] [] [] t180741 = true := by
  decide +kernel
def t180740 : CertTree := (.conflictDup 0 3 5 7)
theorem t180740_ok : checkTreeNode 12 85 13 [2,1,12,11,6,7,8,10,0,5,4] [] [] t180740 = true := by
  decide +kernel
def t180739 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180739_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,8,10,0,5,4] [12] [] t180739 = true := by
  decide +kernel
def t180738 : CertTree := (.conflictDup 4 7 8 11)
theorem t180738_ok : checkTreeNode 12 85 13 [2,1,0,10,6,7,8,11,12,5,4] [] [] t180738 = true := by
  decide +kernel
def t180737 : CertTree := (.conflictDup 0 3 5 7)
theorem t180737_ok : checkTreeNode 12 85 13 [2,1,12,10,6,7,8,11,0,5,4] [] [] t180737 = true := by
  decide +kernel
def t180736 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180736_ok : checkTreeNode 12 85 13 [2,1,0,10,6,7,8,11,0,5,4] [12] [] t180736 = true := by
  decide +kernel
def t180735 : CertTree := (.advance 4 6 t198975)
theorem t180735_ok : checkTreeNode 12 85 13 [2,1,0,8,6,7,11,12,10,5,4] [] [] t180735 = true := by
  dsimp only [t180735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198975_ok]
  decide +kernel
def t180734 : CertTree := (.conflictDup 0 3 8 10)
theorem t180734_ok : checkTreeNode 12 85 13 [2,1,12,8,6,7,11,0,10,5,4] [] [] t180734 = true := by
  decide +kernel
def t180733 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180733_ok : checkTreeNode 12 85 13 [2,1,0,8,6,7,11,0,10,5,4] [12] [] t180733 = true := by
  decide +kernel
def t180732 : CertTree := (.conflictDup 4 7 7 9)
theorem t180732_ok : checkTreeNode 12 85 13 [2,1,0,8,6,7,10,12,11,5,4] [] [] t180732 = true := by
  decide +kernel
def t180731 : CertTree := (.conflictDup 2 4 8 11)
theorem t180731_ok : checkTreeNode 12 85 13 [2,1,12,8,6,7,10,0,11,5,4] [] [] t180731 = true := by
  decide +kernel
def t180730 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180730_ok : checkTreeNode 12 85 13 [2,1,0,8,6,7,10,0,11,5,4] [12] [] t180730 = true := by
  decide +kernel
def t180729 : CertTree := (.conflictDup 5 7 7 10)
theorem t180729_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,12,8,10,5,4] [] [] t180729 = true := by
  decide +kernel
def t180728 : CertTree := (.conflictDup 2 4 8 11)
theorem t180728_ok : checkTreeNode 12 85 13 [2,1,12,7,6,11,0,8,10,5,4] [] [] t180728 = true := by
  decide +kernel
def t180727 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180727_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,0,8,10,5,4] [12] [] t180727 = true := by
  decide +kernel
def t180726 : CertTree := (.conflictDup 4 7 7 11)
theorem t180726_ok : checkTreeNode 12 85 13 [2,1,0,7,6,12,10,8,11,5,4] [] [] t180726 = true := by
  decide +kernel
def t180725 : CertTree := (.conflictDup 1 4 8 11)
theorem t180725_ok : checkTreeNode 12 85 13 [2,1,12,7,6,0,10,8,11,5,4] [] [] t180725 = true := by
  decide +kernel
def t180724 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180724_ok : checkTreeNode 12 85 13 [2,1,0,7,6,0,10,8,11,5,4] [12] [] t180724 = true := by
  decide +kernel
def t180723 : CertTree := (.conflictDup 5 7 8 11)
theorem t180723_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,10,8,12,5,4] [] [] t180723 = true := by
  decide +kernel
def t180722 : CertTree := (.conflictDup 1 3 3 5)
theorem t180722_ok : checkTreeNode 12 85 13 [2,1,12,7,6,11,10,8,0,5,4] [] [] t180722 = true := by
  decide +kernel
def t180721 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180721_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,10,8,0,5,4] [12] [] t180721 = true := by
  decide +kernel
def t180720 : CertTree := (.conflictDup 5 7 8 11)
theorem t180720_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,11,8,12,5,4] [] [] t180720 = true := by
  decide +kernel
def t180719 : CertTree := (.conflictDup 2 4 6 8)
theorem t180719_ok : checkTreeNode 12 85 13 [2,1,12,7,6,10,11,8,0,5,4] [] [] t180719 = true := by
  decide +kernel
def t180718 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180718_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,11,8,0,5,4] [12] [] t180718 = true := by
  decide +kernel
def t180717 : CertTree := (.conflictDup 5 7 8 11)
theorem t180717_ok : checkTreeNode 12 85 13 [2,1,0,7,6,12,8,10,11,5,4] [] [] t180717 = true := by
  decide +kernel
def t180716 : CertTree := (.conflictDup 1 4 8 11)
theorem t180716_ok : checkTreeNode 12 85 13 [2,1,12,7,6,0,8,10,11,5,4] [] [] t180716 = true := by
  decide +kernel
def t180715 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180715_ok : checkTreeNode 12 85 13 [2,1,0,7,6,0,8,10,11,5,4] [12] [] t180715 = true := by
  decide +kernel
def t180714 : CertTree := (.conflictDup 4 6 8 10)
theorem t180714_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,8,10,12,5,4] [] [] t180714 = true := by
  decide +kernel
def t180713 : CertTree := (.conflictDup 2 4 5 7)
theorem t180713_ok : checkTreeNode 12 85 13 [2,1,12,7,6,11,8,10,0,5,4] [] [] t180713 = true := by
  decide +kernel
def t180712 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180712_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,8,10,0,5,4] [12] [] t180712 = true := by
  decide +kernel
def t180711 : CertTree := (.conflictDup 3 6 7 9)
theorem t180711_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,8,11,12,5,4] [] [] t180711 = true := by
  decide +kernel
def t180710 : CertTree := (.conflictDup 2 4 6 8)
theorem t180710_ok : checkTreeNode 12 85 13 [2,1,12,7,6,10,8,11,0,5,4] [] [] t180710 = true := by
  decide +kernel
def t180709 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180709_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,8,11,0,5,4] [12] [] t180709 = true := by
  decide +kernel
def t180708 : CertTree := (.advance 3 5 t198974)
theorem t180708_ok : checkTreeNode 12 85 13 [2,1,0,7,6,8,10,12,11,5,4] [] [] t180708 = true := by
  dsimp only [t180708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198974_ok]
  decide +kernel
def t180707 : CertTree := (.conflictDup 1 4 8 11)
theorem t180707_ok : checkTreeNode 12 85 13 [2,1,12,7,6,8,10,0,11,5,4] [] [] t180707 = true := by
  decide +kernel
def t180706 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180706_ok : checkTreeNode 12 85 13 [2,1,0,7,6,8,10,0,11,5,4] [12] [] t180706 = true := by
  decide +kernel
def t149473 : CertTree := (.branch false t180770 [(2,t180771),(5,t180772)])
theorem t149473_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,7,11,8,5,4] [] [] t149473 = true := by
  dsimp only [t149473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180770_ok,t180771_ok,t180772_ok]
  decide +kernel
def t149472 : CertTree := (.conflictDup 4 6 8 11)
theorem t149472_ok : checkTreeNode 12 85 12 [2,1,0,10,6,11,7,0,8,5,4] [] [] t149472 = true := by
  decide +kernel
def t149471 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t149471_ok : checkTreeNode 12 85 12 [2,1,11,10,6,0,7,0,8,5,4] [] [] t149471 = true := by
  decide +kernel
def t149470 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149470_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,7,0,8,5,4] [11] [] t149470 = true := by
  decide +kernel
def t149469 : CertTree := (.conflictDup 4 6 8 10)
theorem t149469_ok : checkTreeNode 12 85 12 [2,1,0,0,6,10,7,8,11,5,4] [] [] t149469 = true := by
  decide +kernel
def t149468 : CertTree := (.conflictDup 3 5 5 7)
theorem t149468_ok : checkTreeNode 12 85 12 [2,1,0,11,6,10,7,8,0,5,4] [] [] t149468 = true := by
  decide +kernel
def t149467 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t149467_ok : checkTreeNode 12 85 12 [2,1,11,0,6,10,7,8,0,5,4] [] [] t149467 = true := by
  decide +kernel
def t149466 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149466_ok : checkTreeNode 12 85 12 [2,1,0,0,6,10,7,8,0,5,4] [11] [] t149466 = true := by
  decide +kernel
def t149465 : CertTree := (.conflictDup 3 5 8 10)
theorem t149465_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,7,8,11,5,4] [] [] t149465 = true := by
  decide +kernel
def t149464 : CertTree := (.branch false t180767 [(2,t180768),(8,t180769)])
theorem t149464_ok : checkTreeNode 12 85 12 [2,1,0,10,6,11,7,8,0,5,4] [] [] t149464 = true := by
  dsimp only [t149464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180767_ok,t180768_ok,t180769_ok]
  decide +kernel
def t149463 : CertTree := (.advance 1 3 t180766)
theorem t149463_ok : checkTreeNode 12 85 12 [2,1,11,10,6,0,7,8,0,5,4] [] [] t149463 = true := by
  dsimp only [t149463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180766_ok]
  decide +kernel
def t149462 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149462_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,7,8,0,5,4] [11] [] t149462 = true := by
  decide +kernel
def t149461 : CertTree := (.conflictDup 4 7 7 9)
theorem t149461_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,7,10,11,5,4] [] [] t149461 = true := by
  decide +kernel
def t149460 : CertTree := (.conflictDup 3 5 6 8)
theorem t149460_ok : checkTreeNode 12 85 12 [2,1,0,11,6,8,7,10,0,5,4] [] [] t149460 = true := by
  decide +kernel
def t149459 : CertTree := (.conflictDup 0 3 4 6)
theorem t149459_ok : checkTreeNode 12 85 12 [2,1,11,0,6,8,7,10,0,5,4] [] [] t149459 = true := by
  decide +kernel
def t149458 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149458_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,7,10,0,5,4] [11] [] t149458 = true := by
  decide +kernel
def t149457 : CertTree := (.conflictDup 3 5 8 10)
theorem t149457_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,7,0,11,5,4] [] [] t149457 = true := by
  decide +kernel
def t149456 : CertTree := (.branch false t180763 [(2,t180764),(8,t180765)])
theorem t149456_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,7,11,0,5,4] [] [] t149456 = true := by
  dsimp only [t149456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180763_ok,t180764_ok,t180765_ok]
  decide +kernel
def t149455 : CertTree := (.conflictDup 2 4 4 7)
theorem t149455_ok : checkTreeNode 12 85 12 [2,1,11,10,6,8,7,0,0,5,4] [] [] t149455 = true := by
  decide +kernel
def t149454 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149454_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,7,0,0,5,4] [11] [] t149454 = true := by
  decide +kernel
def t149453 : CertTree := (.branch false t180760 [(2,t180761),(5,t180762)])
theorem t149453_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,7,11,10,5,4] [] [] t149453 = true := by
  dsimp only [t149453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180760_ok,t180761_ok,t180762_ok]
  decide +kernel
def t149452 : CertTree := (.branch false t180757 [(2,t180758),(7,t180759)])
theorem t149452_ok : checkTreeNode 12 85 12 [2,1,0,8,6,11,7,0,10,5,4] [] [] t149452 = true := by
  dsimp only [t149452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180757_ok,t180758_ok,t180759_ok]
  decide +kernel
def t149451 : CertTree := (.conflictDup 2 4 8 11)
theorem t149451_ok : checkTreeNode 12 85 12 [2,1,11,8,6,0,7,0,10,5,4] [] [] t149451 = true := by
  decide +kernel
def t149450 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149450_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,7,0,10,5,4] [11] [] t149450 = true := by
  decide +kernel
def t149449 : CertTree := (.branch false t180754 [(2,t180755),(5,t180756)])
theorem t149449_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,7,10,11,5,4] [] [] t149449 = true := by
  dsimp only [t149449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180754_ok,t180755_ok,t180756_ok]
  decide +kernel
def t149448 : CertTree := (.conflictDup 4 6 6 8)
theorem t149448_ok : checkTreeNode 12 85 12 [2,1,0,8,6,11,7,10,0,5,4] [] [] t149448 = true := by
  decide +kernel
def t149447 : CertTree := (.conflictDup 0 3 3 5)
theorem t149447_ok : checkTreeNode 12 85 12 [2,1,11,8,6,0,7,10,0,5,4] [] [] t149447 = true := by
  decide +kernel
def t149446 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149446_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,7,10,0,5,4] [11] [] t149446 = true := by
  decide +kernel
def t149445 : CertTree := (.conflictDup 4 6 8 10)
theorem t149445_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,7,0,11,5,4] [] [] t149445 = true := by
  decide +kernel
def t149444 : CertTree := (.branch false t180751 [(2,t180752),(8,t180753)])
theorem t149444_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,7,11,0,5,4] [] [] t149444 = true := by
  dsimp only [t149444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180751_ok,t180752_ok,t180753_ok]
  decide +kernel
def t149443 : CertTree := (.conflictDup 0 3 3 5)
theorem t149443_ok : checkTreeNode 12 85 12 [2,1,11,8,6,10,7,0,0,5,4] [] [] t149443 = true := by
  decide +kernel
def t149442 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149442_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,7,0,0,5,4] [11] [] t149442 = true := by
  decide +kernel
def t149441 : CertTree := (.conflictDup 6 8 8 11)
theorem t149441_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,11,8,10,5,4] [] [] t149441 = true := by
  decide +kernel
def t149440 : CertTree := (.branch false t180748 [(2,t180749),(6,t180750)])
theorem t149440_ok : checkTreeNode 12 85 12 [2,1,0,11,6,7,0,8,10,5,4] [] [] t149440 = true := by
  dsimp only [t149440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180748_ok,t180749_ok,t180750_ok]
  decide +kernel
def t149439 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t149439_ok : checkTreeNode 12 85 12 [2,1,11,0,6,7,0,8,10,5,4] [] [] t149439 = true := by
  decide +kernel
def t149438 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149438_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,0,8,10,5,4] [11] [] t149438 = true := by
  decide +kernel
def t149437 : CertTree := (.branch false t180745 [(2,t180746),(3,t180747)])
theorem t149437_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,10,8,11,5,4] [] [] t149437 = true := by
  dsimp only [t149437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180745_ok,t180746_ok,t180747_ok]
  decide +kernel
def t149436 : CertTree := (.conflictDup 3 5 5 7)
theorem t149436_ok : checkTreeNode 12 85 12 [2,1,0,11,6,7,10,8,0,5,4] [] [] t149436 = true := by
  decide +kernel
def t149435 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t149435_ok : checkTreeNode 12 85 12 [2,1,11,0,6,7,10,8,0,5,4] [] [] t149435 = true := by
  decide +kernel
def t149434 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149434_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,10,8,0,5,4] [11] [] t149434 = true := by
  decide +kernel
def t149433 : CertTree := (.conflictDup 3 5 8 10)
theorem t149433_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,0,8,11,5,4] [] [] t149433 = true := by
  decide +kernel
def t149432 : CertTree := (.branch false t180742 [(2,t180743),(8,t180744)])
theorem t149432_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,11,8,0,5,4] [] [] t149432 = true := by
  dsimp only [t149432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180742_ok,t180743_ok,t180744_ok]
  decide +kernel
def t149431 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t149431_ok : checkTreeNode 12 85 12 [2,1,11,10,6,7,0,8,0,5,4] [] [] t149431 = true := by
  decide +kernel
def t149430 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149430_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,0,8,0,5,4] [11] [] t149430 = true := by
  decide +kernel
def t149429 : CertTree := (.conflictDup 4 7 7 9)
theorem t149429_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,8,10,11,5,4] [] [] t149429 = true := by
  decide +kernel
def t149428 : CertTree := (.branch false t180739 [(2,t180740),(8,t180741)])
theorem t149428_ok : checkTreeNode 12 85 12 [2,1,0,11,6,7,8,10,0,5,4] [] [] t149428 = true := by
  dsimp only [t149428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180739_ok,t180740_ok,t180741_ok]
  decide +kernel
def t149427 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t149427_ok : checkTreeNode 12 85 12 [2,1,11,0,6,7,8,10,0,5,4] [] [] t149427 = true := by
  decide +kernel
def t149426 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149426_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,8,10,0,5,4] [11] [] t149426 = true := by
  decide +kernel
def t149425 : CertTree := (.conflictDup 3 5 8 10)
theorem t149425_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,8,0,11,5,4] [] [] t149425 = true := by
  decide +kernel
def t149424 : CertTree := (.branch false t180736 [(2,t180737),(8,t180738)])
theorem t149424_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,8,11,0,5,4] [] [] t149424 = true := by
  dsimp only [t149424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180736_ok,t180737_ok,t180738_ok]
  decide +kernel
def t149423 : CertTree := (.conflictDup 2 4 4 7)
theorem t149423_ok : checkTreeNode 12 85 12 [2,1,11,10,6,7,8,0,0,5,4] [] [] t149423 = true := by
  decide +kernel
def t149422 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149422_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,8,0,0,5,4] [11] [] t149422 = true := by
  decide +kernel
def t149421 : CertTree := (.conflictDup 3 6 7 9)
theorem t149421_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,0,11,10,5,4] [] [] t149421 = true := by
  decide +kernel
def t149420 : CertTree := (.branch false t180733 [(2,t180734),(7,t180735)])
theorem t149420_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,11,0,10,5,4] [] [] t149420 = true := by
  dsimp only [t149420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180733_ok,t180734_ok,t180735_ok]
  decide +kernel
def t149419 : CertTree := (.conflictDup 2 4 8 11)
theorem t149419_ok : checkTreeNode 12 85 12 [2,1,11,8,6,7,0,0,10,5,4] [] [] t149419 = true := by
  decide +kernel
def t149418 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t149418_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,0,0,10,5,4] [11] [] t149418 = true := by
  decide +kernel
def t149417 : CertTree := (.conflictDup 3 6 7 9)
theorem t149417_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,0,10,11,5,4] [] [] t149417 = true := by
  decide +kernel
def t149416 : CertTree := (.conflictDup 3 6 6 8)
theorem t149416_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,11,10,0,5,4] [] [] t149416 = true := by
  decide +kernel
def t149415 : CertTree := (.conflictDup 0 3 3 5)
theorem t149415_ok : checkTreeNode 12 85 12 [2,1,11,8,6,7,0,10,0,5,4] [] [] t149415 = true := by
  decide +kernel
def t149414 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149414_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,0,10,0,5,4] [11] [] t149414 = true := by
  decide +kernel
def t149413 : CertTree := (.branch false t180730 [(2,t180731),(7,t180732)])
theorem t149413_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,10,0,11,5,4] [] [] t149413 = true := by
  dsimp only [t149413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180730_ok,t180731_ok,t180732_ok]
  decide +kernel
def t149412 : CertTree := (.conflictDup 3 6 6 8)
theorem t149412_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,10,11,0,5,4] [] [] t149412 = true := by
  decide +kernel
def t149411 : CertTree := (.conflictDup 0 3 3 5)
theorem t149411_ok : checkTreeNode 12 85 12 [2,1,11,8,6,7,10,0,0,5,4] [] [] t149411 = true := by
  decide +kernel
def t149410 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149410_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,10,0,0,5,4] [11] [] t149410 = true := by
  decide +kernel
def t149409 : CertTree := (.conflictDup 6 8 8 11)
theorem t149409_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,11,8,10,5,4] [] [] t149409 = true := by
  decide +kernel
def t149408 : CertTree := (.branch false t180727 [(2,t180728),(6,t180729)])
theorem t149408_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,0,8,10,5,4] [] [] t149408 = true := by
  dsimp only [t149408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180727_ok,t180728_ok,t180729_ok]
  decide +kernel
def t149407 : CertTree := (.conflictDup 1 4 8 11)
theorem t149407_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,0,8,10,5,4] [] [] t149407 = true := by
  decide +kernel
def t149406 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149406_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,0,8,10,5,4] [11] [] t149406 = true := by
  decide +kernel
def t149405 : CertTree := (.branch false t180724 [(2,t180725),(5,t180726)])
theorem t149405_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,10,8,11,5,4] [] [] t149405 = true := by
  dsimp only [t149405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180724_ok,t180725_ok,t180726_ok]
  decide +kernel
def t149404 : CertTree := (.branch false t180721 [(2,t180722),(8,t180723)])
theorem t149404_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,10,8,0,5,4] [] [] t149404 = true := by
  dsimp only [t149404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180721_ok,t180722_ok,t180723_ok]
  decide +kernel
def t149403 : CertTree := (.conflictDup 2 4 6 8)
theorem t149403_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,10,8,0,5,4] [] [] t149403 = true := by
  decide +kernel
def t149402 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149402_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,10,8,0,5,4] [11] [] t149402 = true := by
  decide +kernel
def t149401 : CertTree := (.conflictDup 4 6 8 10)
theorem t149401_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,0,8,11,5,4] [] [] t149401 = true := by
  decide +kernel
def t149400 : CertTree := (.branch false t180718 [(2,t180719),(8,t180720)])
theorem t149400_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,11,8,0,5,4] [] [] t149400 = true := by
  dsimp only [t149400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180718_ok,t180719_ok,t180720_ok]
  decide +kernel
def t149399 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t149399_ok : checkTreeNode 12 85 12 [2,1,11,7,6,10,0,8,0,5,4] [] [] t149399 = true := by
  decide +kernel
def t149398 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149398_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,0,8,0,5,4] [11] [] t149398 = true := by
  decide +kernel
def t149397 : CertTree := (.conflictDup 6 8 8 11)
theorem t149397_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,8,11,10,5,4] [] [] t149397 = true := by
  decide +kernel
def t149396 : CertTree := (.conflictDup 5 7 8 11)
theorem t149396_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,8,0,10,5,4] [] [] t149396 = true := by
  decide +kernel
def t149395 : CertTree := (.conflictDup 1 4 8 11)
theorem t149395_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,8,0,10,5,4] [] [] t149395 = true := by
  decide +kernel
def t149394 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149394_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,8,0,10,5,4] [11] [] t149394 = true := by
  decide +kernel
def t149393 : CertTree := (.branch false t180715 [(2,t180716),(5,t180717)])
theorem t149393_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,8,10,11,5,4] [] [] t149393 = true := by
  dsimp only [t149393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180715_ok,t180716_ok,t180717_ok]
  decide +kernel
def t149392 : CertTree := (.branch false t180712 [(2,t180713),(8,t180714)])
theorem t149392_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,8,10,0,5,4] [] [] t149392 = true := by
  dsimp only [t149392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180712_ok,t180713_ok,t180714_ok]
  decide +kernel
def t149391 : CertTree := (.conflictDup 2 4 6 8)
theorem t149391_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,8,10,0,5,4] [] [] t149391 = true := by
  decide +kernel
def t149390 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149390_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,8,10,0,5,4] [11] [] t149390 = true := by
  decide +kernel
def t149389 : CertTree := (.conflictDup 4 6 8 10)
theorem t149389_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,8,0,11,5,4] [] [] t149389 = true := by
  decide +kernel
def t149388 : CertTree := (.branch false t180709 [(2,t180710),(8,t180711)])
theorem t149388_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,8,11,0,5,4] [] [] t149388 = true := by
  dsimp only [t149388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180709_ok,t180710_ok,t180711_ok]
  decide +kernel
def t149387 : CertTree := (.conflictDup 2 4 5 7)
theorem t149387_ok : checkTreeNode 12 85 12 [2,1,11,7,6,10,8,0,0,5,4] [] [] t149387 = true := by
  decide +kernel
def t149386 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149386_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,8,0,0,5,4] [11] [] t149386 = true := by
  decide +kernel
def t149385 : CertTree := (.conflictDup 3 6 7 9)
theorem t149385_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,0,11,10,5,4] [] [] t149385 = true := by
  decide +kernel
def t149384 : CertTree := (.conflictDup 5 7 8 11)
theorem t149384_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,11,0,10,5,4] [] [] t149384 = true := by
  decide +kernel
def t149383 : CertTree := (.conflictDup 1 4 8 11)
theorem t149383_ok : checkTreeNode 12 85 12 [2,1,11,7,6,8,0,0,10,5,4] [] [] t149383 = true := by
  decide +kernel
def t149382 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t149382_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,0,0,10,5,4] [11] [] t149382 = true := by
  decide +kernel
def t149381 : CertTree := (.conflictDup 3 6 7 9)
theorem t149381_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,0,10,11,5,4] [] [] t149381 = true := by
  decide +kernel
def t149380 : CertTree := (.conflictDup 3 6 6 8)
theorem t149380_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,11,10,0,5,4] [] [] t149380 = true := by
  decide +kernel
def t149379 : CertTree := (.conflictDup 0 3 4 6)
theorem t149379_ok : checkTreeNode 12 85 12 [2,1,11,7,6,8,0,10,0,5,4] [] [] t149379 = true := by
  decide +kernel
def t149378 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149378_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,0,10,0,5,4] [11] [] t149378 = true := by
  decide +kernel
def t149377 : CertTree := (.branch false t180706 [(2,t180707),(7,t180708)])
theorem t149377_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,10,0,11,5,4] [] [] t149377 = true := by
  dsimp only [t149377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180706_ok,t180707_ok,t180708_ok]
  decide +kernel
def t149376 : CertTree := (.conflictDup 3 6 6 8)
theorem t149376_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,10,11,0,5,4] [] [] t149376 = true := by
  decide +kernel
def t149375 : CertTree := (.conflictDup 2 4 5 7)
theorem t149375_ok : checkTreeNode 12 85 12 [2,1,11,7,6,8,10,0,0,5,4] [] [] t149375 = true := by
  decide +kernel
def t149374 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149374_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,10,0,0,5,4] [11] [] t149374 = true := by
  decide +kernel
def t110261 : CertTree := (.conflictDup 6 8 8 11)
theorem t110261_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,7,10,8,5,4] [] [] t110261 = true := by
  decide +kernel
def t110260 : CertTree := (.conflictDup 5 7 8 11)
theorem t110260_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,7,0,8,5,4] [] [] t110260 = true := by
  decide +kernel
def t110259 : CertTree := (.branch false t149470 [(2,t149471),(5,t149472),(7,t149473)])
theorem t110259_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,7,0,8,5,4] [] [] t110259 = true := by
  dsimp only [t110259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149470_ok,t149471_ok,t149472_ok,t149473_ok]
  decide +kernel
def t110258 : CertTree := (.conflictDup 0 3 8 10)
theorem t110258_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,7,0,8,5,4] [] [] t110258 = true := by
  decide +kernel
def t110257 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110257_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,7,0,8,5,4] [10] [] t110257 = true := by
  decide +kernel
def t110256 : CertTree := (.conflictDup 6 8 8 10)
theorem t110256_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,7,8,10,5,4] [] [] t110256 = true := by
  decide +kernel
def t110255 : CertTree := (.branch false t149466 [(2,t149467),(3,t149468),(8,t149469)])
theorem t110255_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,7,8,0,5,4] [] [] t110255 = true := by
  dsimp only [t110255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149466_ok,t149467_ok,t149468_ok,t149469_ok]
  decide +kernel
def t110254 : CertTree := (.branch false t149462 [(2,t149463),(5,t149464),(8,t149465)])
theorem t110254_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,7,8,0,5,4] [] [] t110254 = true := by
  dsimp only [t110254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149462_ok,t149463_ok,t149464_ok,t149465_ok]
  decide +kernel
def t110253 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t110253_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,7,8,0,5,4] [] [] t110253 = true := by
  decide +kernel
def t110252 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110252_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,7,8,0,5,4] [10] [] t110252 = true := by
  decide +kernel
def t110251 : CertTree := (.conflictDup 5 7 8 10)
theorem t110251_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,7,0,10,5,4] [] [] t110251 = true := by
  decide +kernel
def t110250 : CertTree := (.branch false t149458 [(2,t149459),(3,t149460),(8,t149461)])
theorem t110250_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,7,10,0,5,4] [] [] t110250 = true := by
  dsimp only [t110250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149458_ok,t149459_ok,t149460_ok,t149461_ok]
  decide +kernel
def t110249 : CertTree := (.branch false t149454 [(2,t149455),(7,t149456),(8,t149457)])
theorem t110249_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,7,0,0,5,4] [] [] t110249 = true := by
  dsimp only [t110249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149454_ok,t149455_ok,t149456_ok,t149457_ok]
  decide +kernel
def t110248 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t110248_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,7,0,0,5,4] [] [] t110248 = true := by
  decide +kernel
def t110247 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110247_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,7,0,0,5,4] [10] [] t110247 = true := by
  decide +kernel
def t110246 : CertTree := (.branch false t149450 [(2,t149451),(5,t149452),(7,t149453)])
theorem t110246_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,7,0,10,5,4] [] [] t110246 = true := by
  dsimp only [t110246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149450_ok,t149451_ok,t149452_ok,t149453_ok]
  decide +kernel
def t110245 : CertTree := (.branch false t149446 [(2,t149447),(5,t149448),(8,t149449)])
theorem t110245_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,7,10,0,5,4] [] [] t110245 = true := by
  dsimp only [t110245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149446_ok,t149447_ok,t149448_ok,t149449_ok]
  decide +kernel
def t110244 : CertTree := (.branch false t149442 [(2,t149443),(7,t149444),(8,t149445)])
theorem t110244_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,7,0,0,5,4] [] [] t110244 = true := by
  dsimp only [t110244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149442_ok,t149443_ok,t149444_ok,t149445_ok]
  decide +kernel
def t110243 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t110243_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,7,0,0,5,4] [] [] t110243 = true := by
  decide +kernel
def t110242 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110242_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,7,0,0,5,4] [10] [] t110242 = true := by
  decide +kernel
def t110241 : CertTree := (.branch false t149438 [(2,t149439),(3,t149440),(6,t149441)])
theorem t110241_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,0,8,10,5,4] [] [] t110241 = true := by
  dsimp only [t110241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149438_ok,t149439_ok,t149440_ok,t149441_ok]
  decide +kernel
def t110240 : CertTree := (.branch false t149434 [(2,t149435),(3,t149436),(8,t149437)])
theorem t110240_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,10,8,0,5,4] [] [] t110240 = true := by
  dsimp only [t110240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149434_ok,t149435_ok,t149436_ok,t149437_ok]
  decide +kernel
def t110239 : CertTree := (.branch false t149430 [(2,t149431),(6,t149432),(8,t149433)])
theorem t110239_ok : checkTreeNode 12 85 11 [2,1,0,10,6,7,0,8,0,5,4] [] [] t110239 = true := by
  dsimp only [t110239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149430_ok,t149431_ok,t149432_ok,t149433_ok]
  decide +kernel
def t110238 : CertTree := (.conflictDup 0 3 4 6)
theorem t110238_ok : checkTreeNode 12 85 11 [2,1,10,0,6,7,0,8,0,5,4] [] [] t110238 = true := by
  decide +kernel
def t110237 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110237_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,0,8,0,5,4] [10] [] t110237 = true := by
  decide +kernel
def t110236 : CertTree := (.conflictDup 5 7 8 10)
theorem t110236_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,8,0,10,5,4] [] [] t110236 = true := by
  decide +kernel
def t110235 : CertTree := (.branch false t149426 [(2,t149427),(3,t149428),(8,t149429)])
theorem t110235_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,8,10,0,5,4] [] [] t110235 = true := by
  dsimp only [t110235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149426_ok,t149427_ok,t149428_ok,t149429_ok]
  decide +kernel
def t110234 : CertTree := (.branch false t149422 [(2,t149423),(7,t149424),(8,t149425)])
theorem t110234_ok : checkTreeNode 12 85 11 [2,1,0,10,6,7,8,0,0,5,4] [] [] t110234 = true := by
  dsimp only [t110234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149422_ok,t149423_ok,t149424_ok,t149425_ok]
  decide +kernel
def t110233 : CertTree := (.conflictDup 0 3 4 6)
theorem t110233_ok : checkTreeNode 12 85 11 [2,1,10,0,6,7,8,0,0,5,4] [] [] t110233 = true := by
  decide +kernel
def t110232 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110232_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,8,0,0,5,4] [10] [] t110232 = true := by
  decide +kernel
def t110231 : CertTree := (.branch false t149418 [(2,t149419),(6,t149420),(7,t149421)])
theorem t110231_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,0,0,10,5,4] [] [] t110231 = true := by
  dsimp only [t110231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149418_ok,t149419_ok,t149420_ok,t149421_ok]
  decide +kernel
def t110230 : CertTree := (.branch false t149414 [(2,t149415),(6,t149416),(8,t149417)])
theorem t110230_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,0,10,0,5,4] [] [] t110230 = true := by
  dsimp only [t110230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149414_ok,t149415_ok,t149416_ok,t149417_ok]
  decide +kernel
def t110229 : CertTree := (.branch false t149410 [(2,t149411),(7,t149412),(8,t149413)])
theorem t110229_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,10,0,0,5,4] [] [] t110229 = true := by
  dsimp only [t110229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149410_ok,t149411_ok,t149412_ok,t149413_ok]
  decide +kernel
def t110228 : CertTree := (.conflictDup 0 3 4 6)
theorem t110228_ok : checkTreeNode 12 85 11 [2,1,10,8,6,7,0,0,0,5,4] [] [] t110228 = true := by
  decide +kernel
def t110227 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110227_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,0,0,0,5,4] [10] [] t110227 = true := by
  decide +kernel
def t110226 : CertTree := (.branch false t149406 [(2,t149407),(5,t149408),(6,t149409)])
theorem t110226_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,0,8,10,5,4] [] [] t110226 = true := by
  dsimp only [t110226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149406_ok,t149407_ok,t149408_ok,t149409_ok]
  decide +kernel
def t110225 : CertTree := (.branch false t149402 [(2,t149403),(5,t149404),(8,t149405)])
theorem t110225_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,10,8,0,5,4] [] [] t110225 = true := by
  dsimp only [t110225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149402_ok,t149403_ok,t149404_ok,t149405_ok]
  decide +kernel
def t110224 : CertTree := (.branch false t149398 [(2,t149399),(6,t149400),(8,t149401)])
theorem t110224_ok : checkTreeNode 12 85 11 [2,1,0,7,6,10,0,8,0,5,4] [] [] t110224 = true := by
  dsimp only [t110224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149398_ok,t149399_ok,t149400_ok,t149401_ok]
  decide +kernel
def t110223 : CertTree := (.conflictDup 0 3 3 5)
theorem t110223_ok : checkTreeNode 12 85 11 [2,1,10,7,6,0,0,8,0,5,4] [] [] t110223 = true := by
  decide +kernel
def t110222 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110222_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,0,8,0,5,4] [10] [] t110222 = true := by
  decide +kernel
def t110221 : CertTree := (.branch false t149394 [(2,t149395),(5,t149396),(7,t149397)])
theorem t110221_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,8,0,10,5,4] [] [] t110221 = true := by
  dsimp only [t110221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149394_ok,t149395_ok,t149396_ok,t149397_ok]
  decide +kernel
def t110220 : CertTree := (.branch false t149390 [(2,t149391),(5,t149392),(8,t149393)])
theorem t110220_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,8,10,0,5,4] [] [] t110220 = true := by
  dsimp only [t110220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149390_ok,t149391_ok,t149392_ok,t149393_ok]
  decide +kernel
def t110219 : CertTree := (.branch false t149386 [(2,t149387),(7,t149388),(8,t149389)])
theorem t110219_ok : checkTreeNode 12 85 11 [2,1,0,7,6,10,8,0,0,5,4] [] [] t110219 = true := by
  dsimp only [t110219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149386_ok,t149387_ok,t149388_ok,t149389_ok]
  decide +kernel
def t110218 : CertTree := (.conflictDup 0 3 3 5)
theorem t110218_ok : checkTreeNode 12 85 11 [2,1,10,7,6,0,8,0,0,5,4] [] [] t110218 = true := by
  decide +kernel
def t110217 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110217_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,8,0,0,5,4] [10] [] t110217 = true := by
  decide +kernel
def t110216 : CertTree := (.branch false t149382 [(2,t149383),(6,t149384),(7,t149385)])
theorem t110216_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,0,0,10,5,4] [] [] t110216 = true := by
  dsimp only [t110216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149382_ok,t149383_ok,t149384_ok,t149385_ok]
  decide +kernel
def t110215 : CertTree := (.branch false t149378 [(2,t149379),(6,t149380),(8,t149381)])
theorem t110215_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,0,10,0,5,4] [] [] t110215 = true := by
  dsimp only [t110215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149378_ok,t149379_ok,t149380_ok,t149381_ok]
  decide +kernel
def t110214 : CertTree := (.branch false t149374 [(2,t149375),(7,t149376),(8,t149377)])
theorem t110214_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,10,0,0,5,4] [] [] t110214 = true := by
  dsimp only [t110214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149374_ok,t149375_ok,t149376_ok,t149377_ok]
  decide +kernel
def t110213 : CertTree := (.conflictDup 0 3 3 5)
theorem t110213_ok : checkTreeNode 12 85 11 [2,1,10,7,6,8,0,0,0,5,4] [] [] t110213 = true := by
  decide +kernel
def t110212 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110212_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,0,0,0,5,4] [10] [] t110212 = true := by
  decide +kernel
def t72412 : CertTree := (.branch false t110257 [(2,t110258),(3,t110259),(5,t110260),(7,t110261)])
theorem t72412_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,7,0,8,5,4] [] [] t72412 = true := by
  dsimp only [t72412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110257_ok,t110258_ok,t110259_ok,t110260_ok,t110261_ok]
  decide +kernel
def t72411 : CertTree := (.branch false t110252 [(2,t110253),(3,t110254),(5,t110255),(8,t110256)])
theorem t72411_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,7,8,0,5,4] [] [] t72411 = true := by
  dsimp only [t72411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110252_ok,t110253_ok,t110254_ok,t110255_ok,t110256_ok]
  decide +kernel
def t72410 : CertTree := (.branch false t110247 [(2,t110248),(3,t110249),(7,t110250),(8,t110251)])
theorem t72410_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,7,0,0,5,4] [] [] t72410 = true := by
  dsimp only [t72410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110247_ok,t110248_ok,t110249_ok,t110250_ok,t110251_ok]
  decide +kernel
def t72409 : CertTree := (.branch false t110242 [(2,t110243),(5,t110244),(7,t110245),(8,t110246)])
theorem t72409_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,7,0,0,5,4] [] [] t72409 = true := by
  dsimp only [t72409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110242_ok,t110243_ok,t110244_ok,t110245_ok,t110246_ok]
  decide +kernel
def t72408 : CertTree := (.branch false t110237 [(2,t110238),(3,t110239),(6,t110240),(8,t110241)])
theorem t72408_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,0,8,0,5,4] [] [] t72408 = true := by
  dsimp only [t72408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110237_ok,t110238_ok,t110239_ok,t110240_ok,t110241_ok]
  decide +kernel
def t72407 : CertTree := (.branch false t110232 [(2,t110233),(3,t110234),(7,t110235),(8,t110236)])
theorem t72407_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,8,0,0,5,4] [] [] t72407 = true := by
  dsimp only [t72407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110232_ok,t110233_ok,t110234_ok,t110235_ok,t110236_ok]
  decide +kernel
def t72406 : CertTree := (.branch false t110227 [(2,t110228),(6,t110229),(7,t110230),(8,t110231)])
theorem t72406_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,0,0,0,5,4] [] [] t72406 = true := by
  dsimp only [t72406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110227_ok,t110228_ok,t110229_ok,t110230_ok,t110231_ok]
  decide +kernel
def t72405 : CertTree := (.branch false t110222 [(2,t110223),(5,t110224),(6,t110225),(8,t110226)])
theorem t72405_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,0,8,0,5,4] [] [] t72405 = true := by
  dsimp only [t72405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110222_ok,t110223_ok,t110224_ok,t110225_ok,t110226_ok]
  decide +kernel
def t72404 : CertTree := (.branch false t110217 [(2,t110218),(5,t110219),(7,t110220),(8,t110221)])
theorem t72404_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,8,0,0,5,4] [] [] t72404 = true := by
  dsimp only [t72404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110217_ok,t110218_ok,t110219_ok,t110220_ok,t110221_ok]
  decide +kernel
def t72403 : CertTree := (.branch false t110212 [(2,t110213),(6,t110214),(7,t110215),(8,t110216)])
theorem t72403_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,0,0,0,5,4] [] [] t72403 = true := by
  dsimp only [t72403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110212_ok,t110213_ok,t110214_ok,t110215_ok,t110216_ok]
  decide +kernel
def t38883 : CertTree := (.advance 9 11 t72412)
theorem t38883_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,0,8,5,4] [] [] t38883 = true := by
  dsimp only [t38883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72412_ok]
  decide +kernel
def t38882 : CertTree := (.advance 9 11 t72411)
theorem t38882_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,8,0,5,4] [] [] t38882 = true := by
  dsimp only [t38882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72411_ok]
  decide +kernel
def t38881 : CertTree := (.advance 9 11 t72410)
theorem t38881_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,7,0,0,5,4] [] [] t38881 = true := by
  dsimp only [t38881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72410_ok]
  decide +kernel
def t38880 : CertTree := (.advance 9 11 t72409)
theorem t38880_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,7,0,0,5,4] [] [] t38880 = true := by
  dsimp only [t38880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72409_ok]
  decide +kernel
def t38879 : CertTree := (.conflictDup 1 3 9 11)
theorem t38879_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,7,0,0,5,4] [] [] t38879 = true := by
  decide +kernel
def t38878 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t38878_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,0,0,5,4] [8] [] t38878 = true := by
  decide +kernel
def t38877 : CertTree := (.conflictDup 4 6 8 10)
theorem t38877_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,0,8,5,4] [] [] t38877 = true := by
  decide +kernel
def t38876 : CertTree := (.advance 9 11 t72408)
theorem t38876_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,8,0,5,4] [] [] t38876 = true := by
  dsimp only [t38876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72408_ok]
  decide +kernel
def t38875 : CertTree := (.advance 9 11 t72407)
theorem t38875_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,8,0,0,5,4] [] [] t38875 = true := by
  dsimp only [t38875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72407_ok]
  decide +kernel
def t38874 : CertTree := (.advance 9 11 t72406)
theorem t38874_ok : checkTreeNode 12 85 9 [2,1,0,8,6,7,0,0,0,5,4] [] [] t38874 = true := by
  dsimp only [t38874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72406_ok]
  decide +kernel
def t38873 : CertTree := (.conflictDup 1 3 9 11)
theorem t38873_ok : checkTreeNode 12 85 9 [2,1,8,0,6,7,0,0,0,5,4] [] [] t38873 = true := by
  decide +kernel
def t38872 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t38872_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,0,0,5,4] [8] [] t38872 = true := by
  decide +kernel
def t38871 : CertTree := (.conflictDup 3 5 8 10)
theorem t38871_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,0,8,5,4] [] [] t38871 = true := by
  decide +kernel
def t38870 : CertTree := (.advance 9 11 t72405)
theorem t38870_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,8,0,5,4] [] [] t38870 = true := by
  dsimp only [t38870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72405_ok]
  decide +kernel
def t38869 : CertTree := (.advance 9 11 t72404)
theorem t38869_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,8,0,0,5,4] [] [] t38869 = true := by
  dsimp only [t38869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72404_ok]
  decide +kernel
def t38868 : CertTree := (.advance 9 11 t72403)
theorem t38868_ok : checkTreeNode 12 85 9 [2,1,0,7,6,8,0,0,0,5,4] [] [] t38868 = true := by
  dsimp only [t38868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72403_ok]
  decide +kernel
def t38867 : CertTree := (.conflictDup 1 3 9 11)
theorem t38867_ok : checkTreeNode 12 85 9 [2,1,8,7,6,0,0,0,0,5,4] [] [] t38867 = true := by
  decide +kernel
def t38866 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t38866_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,0,0,5,4] [8] [] t38866 = true := by
  decide +kernel
def t19306 : CertTree := (.branch false t38878 [(2,t38879),(3,t38880),(5,t38881),(7,t38882),(8,t38883)])
theorem t19306_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,7,0,0,5,4] [] [] t19306 = true := by
  dsimp only [t19306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38878_ok,t38879_ok,t38880_ok,t38881_ok,t38882_ok,t38883_ok]
  decide +kernel
def t19305 : CertTree := (.branch false t38872 [(2,t38873),(3,t38874),(6,t38875),(7,t38876),(8,t38877)])
theorem t19305_ok : checkTreeNode 12 85 8 [2,1,0,0,6,7,0,0,0,5,4] [] [] t19305 = true := by
  dsimp only [t19305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38872_ok,t38873_ok,t38874_ok,t38875_ok,t38876_ok,t38877_ok]
  decide +kernel
def t19304 : CertTree := (.branch false t38866 [(2,t38867),(5,t38868),(6,t38869),(7,t38870),(8,t38871)])
theorem t19304_ok : checkTreeNode 12 85 8 [2,1,0,7,6,0,0,0,0,5,4] [] [] t19304 = true := by
  dsimp only [t19304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38866_ok,t38867_ok,t38868_ok,t38869_ok,t38870_ok,t38871_ok]
  decide +kernel
end Pure12L85
