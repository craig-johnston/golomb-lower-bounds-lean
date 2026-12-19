import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204897 : CertTree := (.conflictDup 2 4 8 11)
theorem t204897_ok : checkTreeNode 12 85 15 [1,4,14,3,6,13,12,11,7,8,2] [] [] t204897 = true := by
  decide +kernel
def t204896 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204896_ok : checkTreeNode 12 85 15 [1,4,0,3,6,13,12,11,7,8,2] [14] [] t204896 = true := by
  decide +kernel
def t204895 : CertTree := (.conflictDup 2 4 8 11)
theorem t204895_ok : checkTreeNode 12 85 15 [1,4,14,3,6,12,11,13,7,8,2] [] [] t204895 = true := by
  decide +kernel
def t204894 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204894_ok : checkTreeNode 12 85 15 [1,4,0,3,6,12,11,13,7,8,2] [14] [] t204894 = true := by
  decide +kernel
def t204893 : CertTree := (.conflictDup 2 5 8 11)
theorem t204893_ok : checkTreeNode 12 85 15 [1,4,14,3,6,11,7,12,13,8,2] [] [] t204893 = true := by
  decide +kernel
def t204892 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204892_ok : checkTreeNode 12 85 15 [1,4,0,3,6,11,7,12,13,8,2] [14] [] t204892 = true := by
  decide +kernel
def t193816 : CertTree := (.branch false t204896 [(2,t204897)])
theorem t193816_ok : checkTreeNode 12 85 14 [1,4,0,3,6,13,12,11,7,8,2] [] [] t193816 = true := by
  dsimp only [t193816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204896_ok,t204897_ok]
  decide +kernel
def t193815 : CertTree := (.conflictDup 1 3 8 11)
theorem t193815_ok : checkTreeNode 12 85 14 [1,4,13,3,6,0,12,11,7,8,2] [] [] t193815 = true := by
  decide +kernel
def t193814 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193814_ok : checkTreeNode 12 85 14 [1,4,0,3,6,0,12,11,7,8,2] [13] [] t193814 = true := by
  decide +kernel
def t193813 : CertTree := (.conflictDup 4 6 7 9)
theorem t193813_ok : checkTreeNode 12 85 14 [1,4,0,3,6,13,11,12,7,8,2] [] [] t193813 = true := by
  decide +kernel
def t193812 : CertTree := (.conflictDup 1 3 8 11)
theorem t193812_ok : checkTreeNode 12 85 14 [1,4,13,3,6,0,11,12,7,8,2] [] [] t193812 = true := by
  decide +kernel
def t193811 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193811_ok : checkTreeNode 12 85 14 [1,4,0,3,6,0,11,12,7,8,2] [13] [] t193811 = true := by
  decide +kernel
def t193810 : CertTree := (.branch false t204894 [(2,t204895)])
theorem t193810_ok : checkTreeNode 12 85 14 [1,4,0,3,6,12,11,13,7,8,2] [] [] t193810 = true := by
  dsimp only [t193810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204894_ok,t204895_ok]
  decide +kernel
def t193809 : CertTree := (.conflictDup 1 3 8 11)
theorem t193809_ok : checkTreeNode 12 85 14 [1,4,13,3,6,12,11,0,7,8,2] [] [] t193809 = true := by
  decide +kernel
def t193808 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193808_ok : checkTreeNode 12 85 14 [1,4,0,3,6,12,11,0,7,8,2] [13] [] t193808 = true := by
  decide +kernel
def t193807 : CertTree := (.conflictDup 3 6 8 11)
theorem t193807_ok : checkTreeNode 12 85 14 [1,4,0,3,6,13,11,7,12,8,2] [] [] t193807 = true := by
  decide +kernel
def t193806 : CertTree := (.conflictDup 2 5 8 11)
theorem t193806_ok : checkTreeNode 12 85 14 [1,4,13,3,6,0,11,7,12,8,2] [] [] t193806 = true := by
  decide +kernel
def t193805 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193805_ok : checkTreeNode 12 85 14 [1,4,0,3,6,0,11,7,12,8,2] [13] [] t193805 = true := by
  decide +kernel
def t193804 : CertTree := (.conflictDup 5 7 8 11)
theorem t193804_ok : checkTreeNode 12 85 14 [1,4,0,3,6,11,12,7,13,8,2] [] [] t193804 = true := by
  decide +kernel
def t193803 : CertTree := (.conflictDup 1 3 4 6)
theorem t193803_ok : checkTreeNode 12 85 14 [1,4,13,3,6,11,12,7,0,8,2] [] [] t193803 = true := by
  decide +kernel
def t193802 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193802_ok : checkTreeNode 12 85 14 [1,4,0,3,6,11,12,7,0,8,2] [13] [] t193802 = true := by
  decide +kernel
def t193801 : CertTree := (.conflictDup 3 6 8 11)
theorem t193801_ok : checkTreeNode 12 85 14 [1,4,0,3,6,13,7,11,12,8,2] [] [] t193801 = true := by
  decide +kernel
def t193800 : CertTree := (.conflictDup 2 5 8 11)
theorem t193800_ok : checkTreeNode 12 85 14 [1,4,13,3,6,0,7,11,12,8,2] [] [] t193800 = true := by
  decide +kernel
def t193799 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193799_ok : checkTreeNode 12 85 14 [1,4,0,3,6,0,7,11,12,8,2] [13] [] t193799 = true := by
  decide +kernel
def t193798 : CertTree := (.branch false t204892 [(2,t204893)])
theorem t193798_ok : checkTreeNode 12 85 14 [1,4,0,3,6,11,7,12,13,8,2] [] [] t193798 = true := by
  dsimp only [t193798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204892_ok,t204893_ok]
  decide +kernel
def t193797 : CertTree := (.conflictDup 0 3 5 7)
theorem t193797_ok : checkTreeNode 12 85 14 [1,4,13,3,6,11,7,12,0,8,2] [] [] t193797 = true := by
  decide +kernel
def t193796 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193796_ok : checkTreeNode 12 85 14 [1,4,0,3,6,11,7,12,0,8,2] [13] [] t193796 = true := by
  decide +kernel
def t171769 : CertTree := (.branch false t193814 [(2,t193815),(5,t193816)])
theorem t171769_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,12,11,7,8,2] [] [] t171769 = true := by
  dsimp only [t171769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193814_ok,t193815_ok,t193816_ok]
  decide +kernel
def t171768 : CertTree := (.conflictDup 4 6 7 9)
theorem t171768_ok : checkTreeNode 12 85 13 [1,4,0,3,6,12,0,11,7,8,2] [] [] t171768 = true := by
  decide +kernel
def t171767 : CertTree := (.conflictDup 0 3 8 11)
theorem t171767_ok : checkTreeNode 12 85 13 [1,4,12,3,6,0,0,11,7,8,2] [] [] t171767 = true := by
  decide +kernel
def t171766 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171766_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,0,11,7,8,2] [12] [] t171766 = true := by
  decide +kernel
def t171765 : CertTree := (.branch false t193811 [(2,t193812),(5,t193813)])
theorem t171765_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,11,12,7,8,2] [] [] t171765 = true := by
  dsimp only [t171765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193811_ok,t193812_ok,t193813_ok]
  decide +kernel
def t171764 : CertTree := (.branch false t193808 [(2,t193809),(7,t193810)])
theorem t171764_ok : checkTreeNode 12 85 13 [1,4,0,3,6,12,11,0,7,8,2] [] [] t171764 = true := by
  dsimp only [t171764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193808_ok,t193809_ok,t193810_ok]
  decide +kernel
def t171763 : CertTree := (.conflictDup 0 3 8 11)
theorem t171763_ok : checkTreeNode 12 85 13 [1,4,12,3,6,0,11,0,7,8,2] [] [] t171763 = true := by
  decide +kernel
def t171762 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t171762_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,11,0,7,8,2] [12] [] t171762 = true := by
  decide +kernel
def t171761 : CertTree := (.conflictDup 6 8 8 11)
theorem t171761_ok : checkTreeNode 12 85 13 [1,4,0,3,6,10,12,8,7,11,2] [] [] t171761 = true := by
  decide +kernel
def t171760 : CertTree := (.conflictDup 0 4 8 11)
theorem t171760_ok : checkTreeNode 12 85 13 [1,4,12,3,6,10,0,8,7,11,2] [] [] t171760 = true := by
  decide +kernel
def t171759 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171759_ok : checkTreeNode 12 85 13 [1,4,0,3,6,10,0,8,7,11,2] [12] [] t171759 = true := by
  decide +kernel
def t171758 : CertTree := (.conflictDup 6 8 8 10)
theorem t171758_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,12,7,11,8,2] [] [] t171758 = true := by
  decide +kernel
def t171757 : CertTree := (.conflictDup 3 6 8 11)
theorem t171757_ok : checkTreeNode 12 85 13 [1,4,0,3,6,12,0,7,11,8,2] [] [] t171757 = true := by
  decide +kernel
def t171756 : CertTree := (.conflictDup 2 5 8 11)
theorem t171756_ok : checkTreeNode 12 85 13 [1,4,12,3,6,0,0,7,11,8,2] [] [] t171756 = true := by
  decide +kernel
def t171755 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171755_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,0,7,11,8,2] [12] [] t171755 = true := by
  decide +kernel
def t171754 : CertTree := (.branch false t193805 [(2,t193806),(5,t193807)])
theorem t171754_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,11,7,12,8,2] [] [] t171754 = true := by
  dsimp only [t171754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193805_ok,t193806_ok,t193807_ok]
  decide +kernel
def t171753 : CertTree := (.conflictDup 4 6 6 8)
theorem t171753_ok : checkTreeNode 12 85 13 [1,4,0,3,6,12,11,7,0,8,2] [] [] t171753 = true := by
  decide +kernel
def t171752 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171752_ok : checkTreeNode 12 85 13 [1,4,12,3,6,0,11,7,0,8,2] [] [] t171752 = true := by
  decide +kernel
def t171751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t171751_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,11,7,0,8,2] [12] [] t171751 = true := by
  decide +kernel
def t171750 : CertTree := (.conflictDup 3 6 8 10)
theorem t171750_ok : checkTreeNode 12 85 13 [1,4,0,3,6,11,0,7,12,8,2] [] [] t171750 = true := by
  decide +kernel
def t171749 : CertTree := (.branch false t193802 [(2,t193803),(8,t193804)])
theorem t171749_ok : checkTreeNode 12 85 13 [1,4,0,3,6,11,12,7,0,8,2] [] [] t171749 = true := by
  dsimp only [t171749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193802_ok,t193803_ok,t193804_ok]
  decide +kernel
def t171748 : CertTree := (.conflictDup 0 3 4 6)
theorem t171748_ok : checkTreeNode 12 85 13 [1,4,12,3,6,11,0,7,0,8,2] [] [] t171748 = true := by
  decide +kernel
def t171747 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171747_ok : checkTreeNode 12 85 13 [1,4,0,3,6,11,0,7,0,8,2] [12] [] t171747 = true := by
  decide +kernel
def t171746 : CertTree := (.conflictDup 3 6 8 11)
theorem t171746_ok : checkTreeNode 12 85 13 [1,4,0,3,6,12,10,7,8,11,2] [] [] t171746 = true := by
  decide +kernel
def t171745 : CertTree := (.conflictDup 2 5 8 11)
theorem t171745_ok : checkTreeNode 12 85 13 [1,4,12,3,6,0,10,7,8,11,2] [] [] t171745 = true := by
  decide +kernel
def t171744 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171744_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,10,7,8,11,2] [12] [] t171744 = true := by
  decide +kernel
def t171743 : CertTree := (.conflictDup 6 8 8 10)
theorem t171743_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,7,12,11,8,2] [] [] t171743 = true := by
  decide +kernel
def t171742 : CertTree := (.conflictDup 3 6 8 11)
theorem t171742_ok : checkTreeNode 12 85 13 [1,4,0,3,6,12,7,0,11,8,2] [] [] t171742 = true := by
  decide +kernel
def t171741 : CertTree := (.conflictDup 2 5 8 11)
theorem t171741_ok : checkTreeNode 12 85 13 [1,4,12,3,6,0,7,0,11,8,2] [] [] t171741 = true := by
  decide +kernel
def t171740 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t171740_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,7,0,11,8,2] [12] [] t171740 = true := by
  decide +kernel
def t171739 : CertTree := (.branch false t193799 [(2,t193800),(5,t193801)])
theorem t171739_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,7,11,12,8,2] [] [] t171739 = true := by
  dsimp only [t171739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193799_ok,t193800_ok,t193801_ok]
  decide +kernel
def t171738 : CertTree := (.conflictDup 4 6 6 8)
theorem t171738_ok : checkTreeNode 12 85 13 [1,4,0,3,6,12,7,11,0,8,2] [] [] t171738 = true := by
  decide +kernel
def t171737 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171737_ok : checkTreeNode 12 85 13 [1,4,12,3,6,0,7,11,0,8,2] [] [] t171737 = true := by
  decide +kernel
def t171736 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t171736_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,7,11,0,8,2] [12] [] t171736 = true := by
  decide +kernel
def t171735 : CertTree := (.conflictDup 3 6 8 10)
theorem t171735_ok : checkTreeNode 12 85 13 [1,4,0,3,6,11,7,0,12,8,2] [] [] t171735 = true := by
  decide +kernel
def t171734 : CertTree := (.branch false t193796 [(2,t193797),(8,t193798)])
theorem t171734_ok : checkTreeNode 12 85 13 [1,4,0,3,6,11,7,12,0,8,2] [] [] t171734 = true := by
  dsimp only [t171734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193796_ok,t193797_ok,t193798_ok]
  decide +kernel
def t171733 : CertTree := (.conflictDup 0 3 4 6)
theorem t171733_ok : checkTreeNode 12 85 13 [1,4,12,3,6,11,7,0,0,8,2] [] [] t171733 = true := by
  decide +kernel
def t171732 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t171732_ok : checkTreeNode 12 85 13 [1,4,0,3,6,11,7,0,0,8,2] [12] [] t171732 = true := by
  decide +kernel
def t171731 : CertTree := (.conflictDup 3 6 8 11)
theorem t171731_ok : checkTreeNode 12 85 13 [1,4,0,3,6,12,7,10,8,11,2] [] [] t171731 = true := by
  decide +kernel
def t171730 : CertTree := (.conflictDup 2 5 8 11)
theorem t171730_ok : checkTreeNode 12 85 13 [1,4,12,3,6,0,7,10,8,11,2] [] [] t171730 = true := by
  decide +kernel
def t171729 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171729_ok : checkTreeNode 12 85 13 [1,4,0,3,6,0,7,10,8,11,2] [12] [] t171729 = true := by
  decide +kernel
def t137044 : CertTree := (.branch false t171766 [(2,t171767),(5,t171768),(6,t171769)])
theorem t137044_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,0,11,7,8,2] [] [] t137044 = true := by
  dsimp only [t137044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171766_ok,t171767_ok,t171768_ok,t171769_ok]
  decide +kernel
def t137043 : CertTree := (.branch false t171762 [(2,t171763),(5,t171764),(7,t171765)])
theorem t137043_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,11,0,7,8,2] [] [] t137043 = true := by
  dsimp only [t137043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171762_ok,t171763_ok,t171764_ok,t171765_ok]
  decide +kernel
def t137042 : CertTree := (.conflictDup 4 6 8 11)
theorem t137042_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,0,0,7,8,2] [] [] t137042 = true := by
  decide +kernel
def t137041 : CertTree := (.conflictDup 1 3 8 10)
theorem t137041_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,0,0,7,8,2] [] [] t137041 = true := by
  decide +kernel
def t137040 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t137040_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,0,0,7,8,2] [11] [] t137040 = true := by
  decide +kernel
def t137039 : CertTree := (.conflictDup 6 8 8 11)
theorem t137039_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,11,8,7,10,2] [] [] t137039 = true := by
  decide +kernel
def t137038 : CertTree := (.conflictDup 4 6 8 10)
theorem t137038_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,0,8,7,10,2] [] [] t137038 = true := by
  decide +kernel
def t137037 : CertTree := (.conflictDup 0 4 8 11)
theorem t137037_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,0,8,7,10,2] [] [] t137037 = true := by
  decide +kernel
def t137036 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137036_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,0,8,7,10,2] [11] [] t137036 = true := by
  decide +kernel
def t137035 : CertTree := (.conflictDup 6 8 8 10)
theorem t137035_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,10,8,7,11,2] [] [] t137035 = true := by
  decide +kernel
def t137034 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t137034_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,10,8,7,0,2] [] [] t137034 = true := by
  decide +kernel
def t137033 : CertTree := (.conflictDup 1 3 7 9)
theorem t137033_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,10,8,7,0,2] [] [] t137033 = true := by
  decide +kernel
def t137032 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t137032_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,10,8,7,0,2] [11] [] t137032 = true := by
  decide +kernel
def t137031 : CertTree := (.branch false t171759 [(2,t171760),(6,t171761)])
theorem t137031_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,0,8,7,11,2] [] [] t137031 = true := by
  dsimp only [t137031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171759_ok,t171760_ok,t171761_ok]
  decide +kernel
def t137030 : CertTree := (.conflictDup 3 6 6 8)
theorem t137030_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,11,8,7,0,2] [] [] t137030 = true := by
  decide +kernel
def t137029 : CertTree := (.conflictDup 1 3 7 9)
theorem t137029_ok : checkTreeNode 12 85 12 [1,4,11,3,6,10,0,8,7,0,2] [] [] t137029 = true := by
  decide +kernel
def t137028 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t137028_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,0,8,7,0,2] [11] [] t137028 = true := by
  decide +kernel
def t137027 : CertTree := (.conflictDup 6 8 8 11)
theorem t137027_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,8,11,7,10,2] [] [] t137027 = true := by
  decide +kernel
def t137026 : CertTree := (.conflictDup 5 7 8 11)
theorem t137026_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,8,0,7,10,2] [] [] t137026 = true := by
  decide +kernel
def t137025 : CertTree := (.conflictDup 0 4 8 11)
theorem t137025_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,8,0,7,10,2] [] [] t137025 = true := by
  decide +kernel
def t137024 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137024_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,8,0,7,10,2] [11] [] t137024 = true := by
  decide +kernel
def t137023 : CertTree := (.conflictDup 6 8 8 10)
theorem t137023_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,8,10,7,11,2] [] [] t137023 = true := by
  decide +kernel
def t137022 : CertTree := (.conflictDup 4 6 7 9)
theorem t137022_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,8,10,7,0,2] [] [] t137022 = true := by
  decide +kernel
def t137021 : CertTree := (.conflictDup 0 5 6 9)
theorem t137021_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,8,10,7,0,2] [] [] t137021 = true := by
  decide +kernel
def t137020 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t137020_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,8,10,7,0,2] [11] [] t137020 = true := by
  decide +kernel
def t137019 : CertTree := (.conflictDup 5 7 8 10)
theorem t137019_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,8,0,7,11,2] [] [] t137019 = true := by
  decide +kernel
def t137018 : CertTree := (.conflictDup 5 7 7 9)
theorem t137018_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,8,11,7,0,2] [] [] t137018 = true := by
  decide +kernel
def t137017 : CertTree := (.conflictDup 1 4 5 7)
theorem t137017_ok : checkTreeNode 12 85 12 [1,4,11,3,6,10,8,0,7,0,2] [] [] t137017 = true := by
  decide +kernel
def t137016 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137016_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,8,0,7,0,2] [11] [] t137016 = true := by
  decide +kernel
def t137015 : CertTree := (.conflictDup 5 7 8 10)
theorem t137015_ok : checkTreeNode 12 85 12 [1,4,0,3,6,8,10,0,7,11,2] [] [] t137015 = true := by
  decide +kernel
def t137014 : CertTree := (.conflictDup 5 7 7 9)
theorem t137014_ok : checkTreeNode 12 85 12 [1,4,0,3,6,8,10,11,7,0,2] [] [] t137014 = true := by
  decide +kernel
def t137013 : CertTree := (.conflictDup 1 4 5 7)
theorem t137013_ok : checkTreeNode 12 85 12 [1,4,11,3,6,8,10,0,7,0,2] [] [] t137013 = true := by
  decide +kernel
def t137012 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137012_ok : checkTreeNode 12 85 12 [1,4,0,3,6,8,10,0,7,0,2] [11] [] t137012 = true := by
  decide +kernel
def t137011 : CertTree := (.branch false t171755 [(2,t171756),(5,t171757),(6,t171758)])
theorem t137011_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,0,7,11,8,2] [] [] t137011 = true := by
  dsimp only [t137011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171755_ok,t171756_ok,t171757_ok,t171758_ok]
  decide +kernel
def t137010 : CertTree := (.branch false t171751 [(2,t171752),(5,t171753),(8,t171754)])
theorem t137010_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,11,7,0,8,2] [] [] t137010 = true := by
  dsimp only [t137010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171751_ok,t171752_ok,t171753_ok,t171754_ok]
  decide +kernel
def t137009 : CertTree := (.branch false t171747 [(2,t171748),(6,t171749),(8,t171750)])
theorem t137009_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,0,7,0,8,2] [] [] t137009 = true := by
  dsimp only [t137009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171747_ok,t171748_ok,t171749_ok,t171750_ok]
  decide +kernel
def t137008 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t137008_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,0,7,0,8,2] [] [] t137008 = true := by
  decide +kernel
def t137007 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137007_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,0,7,0,8,2] [11] [] t137007 = true := by
  decide +kernel
def t137006 : CertTree := (.conflictDup 6 8 8 10)
theorem t137006_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,11,7,8,10,2] [] [] t137006 = true := by
  decide +kernel
def t137005 : CertTree := (.conflictDup 3 6 8 11)
theorem t137005_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,0,7,8,10,2] [] [] t137005 = true := by
  decide +kernel
def t137004 : CertTree := (.conflictDup 2 5 8 11)
theorem t137004_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,0,7,8,10,2] [] [] t137004 = true := by
  decide +kernel
def t137003 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137003_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,0,7,8,10,2] [11] [] t137003 = true := by
  decide +kernel
def t137002 : CertTree := (.branch false t171744 [(2,t171745),(5,t171746)])
theorem t137002_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,10,7,8,11,2] [] [] t137002 = true := by
  dsimp only [t137002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171744_ok,t171745_ok,t171746_ok]
  decide +kernel
def t137001 : CertTree := (.conflictDup 4 6 6 8)
theorem t137001_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,10,7,8,0,2] [] [] t137001 = true := by
  decide +kernel
def t137000 : CertTree := (.conflictDup 1 3 7 9)
theorem t137000_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,10,7,8,0,2] [] [] t137000 = true := by
  decide +kernel
def t136999 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t136999_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,10,7,8,0,2] [11] [] t136999 = true := by
  decide +kernel
def t136998 : CertTree := (.conflictDup 3 6 8 10)
theorem t136998_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,0,7,8,11,2] [] [] t136998 = true := by
  decide +kernel
def t136997 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t136997_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,11,7,8,0,2] [] [] t136997 = true := by
  decide +kernel
def t136996 : CertTree := (.conflictDup 1 3 7 9)
theorem t136996_ok : checkTreeNode 12 85 12 [1,4,11,3,6,10,0,7,8,0,2] [] [] t136996 = true := by
  decide +kernel
def t136995 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t136995_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,0,7,8,0,2] [11] [] t136995 = true := by
  decide +kernel
def t136994 : CertTree := (.branch false t171740 [(2,t171741),(5,t171742),(7,t171743)])
theorem t136994_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,7,0,11,8,2] [] [] t136994 = true := by
  dsimp only [t136994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171740_ok,t171741_ok,t171742_ok,t171743_ok]
  decide +kernel
def t136993 : CertTree := (.branch false t171736 [(2,t171737),(5,t171738),(8,t171739)])
theorem t136993_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,7,11,0,8,2] [] [] t136993 = true := by
  dsimp only [t136993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171736_ok,t171737_ok,t171738_ok,t171739_ok]
  decide +kernel
def t136992 : CertTree := (.branch false t171732 [(2,t171733),(7,t171734),(8,t171735)])
theorem t136992_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,7,0,0,8,2] [] [] t136992 = true := by
  dsimp only [t136992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171732_ok,t171733_ok,t171734_ok,t171735_ok]
  decide +kernel
def t136991 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t136991_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,7,0,0,8,2] [] [] t136991 = true := by
  decide +kernel
def t136990 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t136990_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,7,0,0,8,2] [11] [] t136990 = true := by
  decide +kernel
def t136989 : CertTree := (.conflictDup 6 8 8 10)
theorem t136989_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,7,11,8,10,2] [] [] t136989 = true := by
  decide +kernel
def t136988 : CertTree := (.conflictDup 3 6 8 11)
theorem t136988_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,7,0,8,10,2] [] [] t136988 = true := by
  decide +kernel
def t136987 : CertTree := (.conflictDup 2 5 8 11)
theorem t136987_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,7,0,8,10,2] [] [] t136987 = true := by
  decide +kernel
def t136986 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t136986_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,7,0,8,10,2] [11] [] t136986 = true := by
  decide +kernel
def t136985 : CertTree := (.branch false t171729 [(2,t171730),(5,t171731)])
theorem t136985_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,7,10,8,11,2] [] [] t136985 = true := by
  dsimp only [t136985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171729_ok,t171730_ok,t171731_ok]
  decide +kernel
def t136984 : CertTree := (.conflictDup 5 7 7 9)
theorem t136984_ok : checkTreeNode 12 85 12 [1,4,0,3,6,11,7,10,8,0,2] [] [] t136984 = true := by
  decide +kernel
def t136983 : CertTree := (.conflictDup 1 4 7 9)
theorem t136983_ok : checkTreeNode 12 85 12 [1,4,11,3,6,0,7,10,8,0,2] [] [] t136983 = true := by
  decide +kernel
def t136982 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t136982_ok : checkTreeNode 12 85 12 [1,4,0,3,6,0,7,10,8,0,2] [11] [] t136982 = true := by
  decide +kernel
def t136981 : CertTree := (.conflictDup 3 6 8 10)
theorem t136981_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,7,0,8,11,2] [] [] t136981 = true := by
  decide +kernel
def t136980 : CertTree := (.conflictDup 3 6 7 9)
theorem t136980_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,7,11,8,0,2] [] [] t136980 = true := by
  decide +kernel
def t136979 : CertTree := (.conflictDup 0 3 4 6)
theorem t136979_ok : checkTreeNode 12 85 12 [1,4,11,3,6,10,7,0,8,0,2] [] [] t136979 = true := by
  decide +kernel
def t136978 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t136978_ok : checkTreeNode 12 85 12 [1,4,0,3,6,10,7,0,8,0,2] [11] [] t136978 = true := by
  decide +kernel
def t98548 : CertTree := (.branch false t137040 [(2,t137041),(5,t137042),(6,t137043),(7,t137044)])
theorem t98548_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,0,0,7,8,2] [] [] t98548 = true := by
  dsimp only [t98548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137040_ok,t137041_ok,t137042_ok,t137043_ok,t137044_ok]
  decide +kernel
def t98547 : CertTree := (.branch false t137036 [(2,t137037),(5,t137038),(6,t137039)])
theorem t98547_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,0,8,7,10,2] [] [] t98547 = true := by
  dsimp only [t98547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137036_ok,t137037_ok,t137038_ok,t137039_ok]
  decide +kernel
def t98546 : CertTree := (.branch false t137032 [(2,t137033),(5,t137034),(9,t137035)])
theorem t98546_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,10,8,7,0,2] [] [] t98546 = true := by
  dsimp only [t98546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137032_ok,t137033_ok,t137034_ok,t137035_ok]
  decide +kernel
def t98545 : CertTree := (.branch false t137028 [(2,t137029),(6,t137030),(9,t137031)])
theorem t98545_ok : checkTreeNode 12 85 11 [1,4,0,3,6,10,0,8,7,0,2] [] [] t98545 = true := by
  dsimp only [t98545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137028_ok,t137029_ok,t137030_ok,t137031_ok]
  decide +kernel
def t98544 : CertTree := (.conflictDup 0 3 7 9)
theorem t98544_ok : checkTreeNode 12 85 11 [1,4,10,3,6,0,0,8,7,0,2] [] [] t98544 = true := by
  decide +kernel
def t98543 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t98543_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,0,8,7,0,2] [10] [] t98543 = true := by
  decide +kernel
def t98542 : CertTree := (.branch false t137024 [(2,t137025),(5,t137026),(7,t137027)])
theorem t98542_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,8,0,7,10,2] [] [] t98542 = true := by
  dsimp only [t98542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137024_ok,t137025_ok,t137026_ok,t137027_ok]
  decide +kernel
def t98541 : CertTree := (.branch false t137020 [(2,t137021),(5,t137022),(9,t137023)])
theorem t98541_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,8,10,7,0,2] [] [] t98541 = true := by
  dsimp only [t98541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137020_ok,t137021_ok,t137022_ok,t137023_ok]
  decide +kernel
def t98540 : CertTree := (.branch false t137016 [(2,t137017),(7,t137018),(9,t137019)])
theorem t98540_ok : checkTreeNode 12 85 11 [1,4,0,3,6,10,8,0,7,0,2] [] [] t98540 = true := by
  dsimp only [t98540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137016_ok,t137017_ok,t137018_ok,t137019_ok]
  decide +kernel
def t98539 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t98539_ok : checkTreeNode 12 85 11 [1,4,10,3,6,0,8,0,7,0,2] [] [] t98539 = true := by
  decide +kernel
def t98538 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t98538_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,8,0,7,0,2] [10] [] t98538 = true := by
  decide +kernel
def t98537 : CertTree := (.conflictDup 3 6 8 10)
theorem t98537_ok : checkTreeNode 12 85 11 [1,4,0,3,6,8,0,0,7,10,2] [] [] t98537 = true := by
  decide +kernel
def t98536 : CertTree := (.conflictDup 3 6 7 9)
theorem t98536_ok : checkTreeNode 12 85 11 [1,4,0,3,6,8,0,10,7,0,2] [] [] t98536 = true := by
  decide +kernel
def t98535 : CertTree := (.branch false t137012 [(2,t137013),(7,t137014),(9,t137015)])
theorem t98535_ok : checkTreeNode 12 85 11 [1,4,0,3,6,8,10,0,7,0,2] [] [] t98535 = true := by
  dsimp only [t98535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137012_ok,t137013_ok,t137014_ok,t137015_ok]
  decide +kernel
def t98534 : CertTree := (.conflictDup 1 3 4 6)
theorem t98534_ok : checkTreeNode 12 85 11 [1,4,10,3,6,8,0,0,7,0,2] [] [] t98534 = true := by
  decide +kernel
def t98533 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t98533_ok : checkTreeNode 12 85 11 [1,4,0,3,6,8,0,0,7,0,2] [10] [] t98533 = true := by
  decide +kernel
def t98532 : CertTree := (.branch false t137007 [(2,t137008),(5,t137009),(6,t137010),(8,t137011)])
theorem t98532_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,0,7,0,8,2] [] [] t98532 = true := by
  dsimp only [t98532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137007_ok,t137008_ok,t137009_ok,t137010_ok,t137011_ok]
  decide +kernel
def t98531 : CertTree := (.branch false t137003 [(2,t137004),(5,t137005),(6,t137006)])
theorem t98531_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,0,7,8,10,2] [] [] t98531 = true := by
  dsimp only [t98531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137003_ok,t137004_ok,t137005_ok,t137006_ok]
  decide +kernel
def t98530 : CertTree := (.branch false t136999 [(2,t137000),(5,t137001),(9,t137002)])
theorem t98530_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,10,7,8,0,2] [] [] t98530 = true := by
  dsimp only [t98530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136999_ok,t137000_ok,t137001_ok,t137002_ok]
  decide +kernel
def t98529 : CertTree := (.branch false t136995 [(2,t136996),(6,t136997),(9,t136998)])
theorem t98529_ok : checkTreeNode 12 85 11 [1,4,0,3,6,10,0,7,8,0,2] [] [] t98529 = true := by
  dsimp only [t98529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136995_ok,t136996_ok,t136997_ok,t136998_ok]
  decide +kernel
def t98528 : CertTree := (.conflictDup 0 3 7 9)
theorem t98528_ok : checkTreeNode 12 85 11 [1,4,10,3,6,0,0,7,8,0,2] [] [] t98528 = true := by
  decide +kernel
def t98527 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t98527_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,0,7,8,0,2] [10] [] t98527 = true := by
  decide +kernel
def t98526 : CertTree := (.branch false t136990 [(2,t136991),(5,t136992),(7,t136993),(8,t136994)])
theorem t98526_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,7,0,0,8,2] [] [] t98526 = true := by
  dsimp only [t98526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136990_ok,t136991_ok,t136992_ok,t136993_ok,t136994_ok]
  decide +kernel
def t98525 : CertTree := (.branch false t136986 [(2,t136987),(5,t136988),(7,t136989)])
theorem t98525_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,7,0,8,10,2] [] [] t98525 = true := by
  dsimp only [t98525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136986_ok,t136987_ok,t136988_ok,t136989_ok]
  decide +kernel
def t98524 : CertTree := (.branch false t136982 [(2,t136983),(5,t136984),(9,t136985)])
theorem t98524_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,7,10,8,0,2] [] [] t98524 = true := by
  dsimp only [t98524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136982_ok,t136983_ok,t136984_ok,t136985_ok]
  decide +kernel
def t98523 : CertTree := (.branch false t136978 [(2,t136979),(7,t136980),(9,t136981)])
theorem t98523_ok : checkTreeNode 12 85 11 [1,4,0,3,6,10,7,0,8,0,2] [] [] t98523 = true := by
  dsimp only [t98523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136978_ok,t136979_ok,t136980_ok,t136981_ok]
  decide +kernel
def t98522 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t98522_ok : checkTreeNode 12 85 11 [1,4,10,3,6,0,7,0,8,0,2] [] [] t98522 = true := by
  decide +kernel
def t98521 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t98521_ok : checkTreeNode 12 85 11 [1,4,0,3,6,0,7,0,8,0,2] [10] [] t98521 = true := by
  decide +kernel
def t60679 : CertTree := (.advance 9 11 t98548)
theorem t60679_ok : checkTreeNode 12 85 10 [1,4,0,3,6,0,0,0,7,8,2] [] [] t60679 = true := by
  dsimp only [t60679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98548_ok]
  decide +kernel
def t60678 : CertTree := (.branch false t98543 [(2,t98544),(5,t98545),(6,t98546),(9,t98547)])
theorem t60678_ok : checkTreeNode 12 85 10 [1,4,0,3,6,0,0,8,7,0,2] [] [] t60678 = true := by
  dsimp only [t60678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98543_ok,t98544_ok,t98545_ok,t98546_ok,t98547_ok]
  decide +kernel
def t60677 : CertTree := (.branch false t98538 [(2,t98539),(5,t98540),(7,t98541),(9,t98542)])
theorem t60677_ok : checkTreeNode 12 85 10 [1,4,0,3,6,0,8,0,7,0,2] [] [] t60677 = true := by
  dsimp only [t60677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98538_ok,t98539_ok,t98540_ok,t98541_ok,t98542_ok]
  decide +kernel
def t60676 : CertTree := (.branch false t98533 [(2,t98534),(6,t98535),(7,t98536),(9,t98537)])
theorem t60676_ok : checkTreeNode 12 85 10 [1,4,0,3,6,8,0,0,7,0,2] [] [] t60676 = true := by
  dsimp only [t60676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98533_ok,t98534_ok,t98535_ok,t98536_ok,t98537_ok]
  decide +kernel
def t60675 : CertTree := (.advance 9 11 t98532)
theorem t60675_ok : checkTreeNode 12 85 10 [1,4,0,3,6,0,0,7,0,8,2] [] [] t60675 = true := by
  dsimp only [t60675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98532_ok]
  decide +kernel
def t60674 : CertTree := (.branch false t98527 [(2,t98528),(5,t98529),(6,t98530),(9,t98531)])
theorem t60674_ok : checkTreeNode 12 85 10 [1,4,0,3,6,0,0,7,8,0,2] [] [] t60674 = true := by
  dsimp only [t60674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98527_ok,t98528_ok,t98529_ok,t98530_ok,t98531_ok]
  decide +kernel
def t60673 : CertTree := (.advance 9 11 t98526)
theorem t60673_ok : checkTreeNode 12 85 10 [1,4,0,3,6,0,7,0,0,8,2] [] [] t60673 = true := by
  dsimp only [t60673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98526_ok]
  decide +kernel
def t60672 : CertTree := (.branch false t98521 [(2,t98522),(5,t98523),(7,t98524),(9,t98525)])
theorem t60672_ok : checkTreeNode 12 85 10 [1,4,0,3,6,0,7,0,8,0,2] [] [] t60672 = true := by
  dsimp only [t60672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98521_ok,t98522_ok,t98523_ok,t98524_ok,t98525_ok]
  decide +kernel
def t32229 : CertTree := (.advance 3 5 t60679)
theorem t32229_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,0,0,7,8,2] [] [] t32229 = true := by
  dsimp only [t32229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60679_ok]
  decide +kernel
def t32228 : CertTree := (.advance 3 5 t60678)
theorem t32228_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,0,8,7,0,2] [] [] t32228 = true := by
  dsimp only [t32228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60678_ok]
  decide +kernel
def t32227 : CertTree := (.advance 3 5 t60677)
theorem t32227_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,8,0,7,0,2] [] [] t32227 = true := by
  dsimp only [t32227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60677_ok]
  decide +kernel
def t32226 : CertTree := (.advance 3 5 t60676)
theorem t32226_ok : checkTreeNode 12 85 9 [1,4,0,3,6,8,0,0,7,0,2] [] [] t32226 = true := by
  dsimp only [t32226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60676_ok]
  decide +kernel
def t32225 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t32225_ok : checkTreeNode 12 85 9 [1,4,8,3,6,0,0,0,7,0,2] [] [] t32225 = true := by
  decide +kernel
def t32224 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t32224_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,0,0,7,0,2] [8] [] t32224 = true := by
  decide +kernel
def t32223 : CertTree := (.advance 3 5 t60675)
theorem t32223_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,0,7,0,8,2] [] [] t32223 = true := by
  dsimp only [t32223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60675_ok]
  decide +kernel
def t32222 : CertTree := (.advance 3 5 t60674)
theorem t32222_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,0,7,8,0,2] [] [] t32222 = true := by
  dsimp only [t32222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60674_ok]
  decide +kernel
def t32221 : CertTree := (.dual 10000 [(556,p 0x175cb4a05a4e4c831441882c518828c2),(555,p 0x175cb4a0524e44831439882c518828c2),(1667,p 0x5294)] [])
theorem t32221_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,8,7,0,0,2] [] [] t32221 = true := by
  decide +kernel
def t32220 : CertTree := (.dual 9999 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t32220_ok : checkTreeNode 12 85 9 [1,4,0,3,6,8,0,7,0,0,2] [] [] t32220 = true := by
  decide +kernel
def t32219 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t32219_ok : checkTreeNode 12 85 9 [1,4,8,3,6,0,0,7,0,0,2] [] [] t32219 = true := by
  decide +kernel
def t32218 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t32218_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,0,7,0,0,2] [8] [] t32218 = true := by
  decide +kernel
def t32217 : CertTree := (.advance 3 5 t60673)
theorem t32217_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,7,0,0,8,2] [] [] t32217 = true := by
  dsimp only [t32217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60673_ok]
  decide +kernel
def t32216 : CertTree := (.advance 3 5 t60672)
theorem t32216_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,7,0,8,0,2] [] [] t32216 = true := by
  dsimp only [t32216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60672_ok]
  decide +kernel
def t32215 : CertTree := (.dual 10000 [(556,p 0x175cb4a05a4e4c831441882c518828c2),(555,p 0x175cb4a0524e44831439882c518828c2),(1667,p 0x5294)] [])
theorem t32215_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,7,8,0,0,2] [] [] t32215 = true := by
  decide +kernel
def t32214 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32214_ok : checkTreeNode 12 85 9 [1,4,0,3,6,8,7,0,0,0,2] [] [] t32214 = true := by
  decide +kernel
def t32213 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t32213_ok : checkTreeNode 12 85 9 [1,4,8,3,6,0,7,0,0,0,2] [] [] t32213 = true := by
  decide +kernel
def t32212 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t32212_ok : checkTreeNode 12 85 9 [1,4,0,3,6,0,7,0,0,0,2] [8] [] t32212 = true := by
  decide +kernel
def t16151 : CertTree := (.conflictDup 3 5 9 11)
theorem t16151_ok : checkTreeNode 12 85 8 [1,4,0,3,6,0,0,0,0,7,2] [] [] t16151 = true := by
  decide +kernel
def t16150 : CertTree := (.branch false t32224 [(2,t32225),(5,t32226),(6,t32227),(7,t32228),(9,t32229)])
theorem t16150_ok : checkTreeNode 12 85 8 [1,4,0,3,6,0,0,0,7,0,2] [] [] t16150 = true := by
  dsimp only [t16150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32224_ok,t32225_ok,t32226_ok,t32227_ok,t32228_ok,t32229_ok]
  decide +kernel
def t16149 : CertTree := (.branch false t32218 [(2,t32219),(5,t32220),(6,t32221),(8,t32222),(9,t32223)])
theorem t16149_ok : checkTreeNode 12 85 8 [1,4,0,3,6,0,0,7,0,0,2] [] [] t16149 = true := by
  dsimp only [t16149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32218_ok,t32219_ok,t32220_ok,t32221_ok,t32222_ok,t32223_ok]
  decide +kernel
def t16148 : CertTree := (.branch false t32212 [(2,t32213),(5,t32214),(7,t32215),(8,t32216),(9,t32217)])
theorem t16148_ok : checkTreeNode 12 85 8 [1,4,0,3,6,0,7,0,0,0,2] [] [] t16148 = true := by
  dsimp only [t16148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32212_ok,t32213_ok,t32214_ok,t32215_ok,t32216_ok,t32217_ok]
  decide +kernel
def t16147 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t16147_ok : checkTreeNode 12 85 8 [1,4,0,3,6,7,0,0,0,0,2] [] [] t16147 = true := by
  decide +kernel
def t16146 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t16146_ok : checkTreeNode 12 85 8 [1,4,7,3,6,0,0,0,0,0,2] [] [] t16146 = true := by
  decide +kernel
def t16145 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t16145_ok : checkTreeNode 12 85 8 [1,4,0,3,6,0,0,0,0,0,2] [7] [] t16145 = true := by
  decide +kernel
def t7441 : CertTree := (.branch false t16145 [(2,t16146),(5,t16147),(6,t16148),(7,t16149),(8,t16150),(9,t16151)])
theorem t7441_ok : checkTreeNode 12 85 7 [1,4,0,3,6,0,0,0,0,0,2] [] [] t7441 = true := by
  dsimp only [t7441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16145_ok,t16146_ok,t16147_ok,t16148_ok,t16149_ok,t16150_ok,t16151_ok]
  decide +kernel
end Pure12L85
