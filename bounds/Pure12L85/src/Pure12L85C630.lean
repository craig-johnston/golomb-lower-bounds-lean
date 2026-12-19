import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207043 : CertTree := (.conflictDup 6 8 8 11)
theorem t207043_ok : checkTreeNode 12 85 15 [2,1,0,10,9,8,4,14,7,6,5] [] [] t207043 = true := by
  decide +kernel
def t207042 : CertTree := (.conflictDup 0 3 4 6)
theorem t207042_ok : checkTreeNode 12 85 15 [2,1,14,10,9,8,4,0,7,6,5] [] [] t207042 = true := by
  decide +kernel
def t207041 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207041_ok : checkTreeNode 12 85 15 [2,1,0,10,9,8,4,0,7,6,5] [14] [] t207041 = true := by
  decide +kernel
def t198582 : CertTree := (.branch false t207041 [(2,t207042),(7,t207043)])
theorem t198582_ok : checkTreeNode 12 85 14 [2,1,0,10,9,8,4,0,7,6,5] [] [] t198582 = true := by
  dsimp only [t198582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207041_ok,t207042_ok,t207043_ok]
  decide +kernel
def t198581 : CertTree := (.conflictDup 4 7 7 9)
theorem t198581_ok : checkTreeNode 12 85 14 [2,1,0,7,10,8,4,13,9,6,5] [] [] t198581 = true := by
  decide +kernel
def t198580 : CertTree := (.conflictDup 2 4 8 11)
theorem t198580_ok : checkTreeNode 12 85 14 [2,1,13,7,10,8,4,0,9,6,5] [] [] t198580 = true := by
  decide +kernel
def t198579 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198579_ok : checkTreeNode 12 85 14 [2,1,0,7,10,8,4,0,9,6,5] [13] [] t198579 = true := by
  decide +kernel
def t179627 : CertTree := (.advance 8 10 t198582)
theorem t179627_ok : checkTreeNode 12 85 13 [2,1,0,10,9,8,4,0,7,6,5] [] [] t179627 = true := by
  dsimp only [t179627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198582_ok]
  decide +kernel
def t179626 : CertTree := (.conflictDup 4 6 7 9)
theorem t179626_ok : checkTreeNode 12 85 13 [2,1,0,8,9,10,4,12,7,6,5] [] [] t179626 = true := by
  decide +kernel
def t179625 : CertTree := (.conflictDup 1 3 8 10)
theorem t179625_ok : checkTreeNode 12 85 13 [2,1,12,8,9,10,4,0,7,6,5] [] [] t179625 = true := by
  decide +kernel
def t179624 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179624_ok : checkTreeNode 12 85 13 [2,1,0,8,9,10,4,0,7,6,5] [12] [] t179624 = true := by
  decide +kernel
def t179623 : CertTree := (.conflictDup 3 6 7 10)
theorem t179623_ok : checkTreeNode 12 85 13 [2,1,0,10,7,9,4,12,8,6,5] [] [] t179623 = true := by
  decide +kernel
def t179622 : CertTree := (.conflictDup 1 3 5 7)
theorem t179622_ok : checkTreeNode 12 85 13 [2,1,12,10,7,9,4,0,8,6,5] [] [] t179622 = true := by
  decide +kernel
def t179621 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179621_ok : checkTreeNode 12 85 13 [2,1,0,10,7,9,4,0,8,6,5] [12] [] t179621 = true := by
  decide +kernel
def t179620 : CertTree := (.branch false t198579 [(2,t198580),(7,t198581)])
theorem t179620_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,4,0,9,6,5] [] [] t179620 = true := by
  dsimp only [t179620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198579_ok,t198580_ok,t198581_ok]
  decide +kernel
def t147265 : CertTree := (.advance 5 7 t179627)
theorem t147265_ok : checkTreeNode 12 85 12 [2,1,0,10,9,8,4,0,7,6,5] [] [] t147265 = true := by
  dsimp only [t147265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179627_ok]
  decide +kernel
def t147264 : CertTree := (.branch false t179624 [(2,t179625),(7,t179626)])
theorem t147264_ok : checkTreeNode 12 85 12 [2,1,0,8,9,10,4,0,7,6,5] [] [] t147264 = true := by
  dsimp only [t147264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179624_ok,t179625_ok,t179626_ok]
  decide +kernel
def t147263 : CertTree := (.branch false t179621 [(2,t179622),(7,t179623)])
theorem t147263_ok : checkTreeNode 12 85 12 [2,1,0,10,7,9,4,0,8,6,5] [] [] t147263 = true := by
  dsimp only [t147263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179621_ok,t179622_ok,t179623_ok]
  decide +kernel
def t147262 : CertTree := (.advance 5 7 t179620)
theorem t147262_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,4,0,9,6,5] [] [] t147262 = true := by
  dsimp only [t147262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179620_ok]
  decide +kernel
def t147261 : CertTree := (.conflictDup 3 5 7 9)
theorem t147261_ok : checkTreeNode 12 85 12 [2,1,0,8,9,10,4,11,6,7,5] [] [] t147261 = true := by
  decide +kernel
def t147260 : CertTree := (.conflictDup 1 3 9 11)
theorem t147260_ok : checkTreeNode 12 85 12 [2,1,11,8,9,10,4,0,6,7,5] [] [] t147260 = true := by
  decide +kernel
def t147259 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t147259_ok : checkTreeNode 12 85 12 [2,1,0,8,9,10,4,0,6,7,5] [11] [] t147259 = true := by
  decide +kernel
def t107802 : CertTree := (.conflictDup 4 6 7 9)
theorem t107802_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,4,10,7,6,5] [] [] t107802 = true := by
  decide +kernel
def t107801 : CertTree := (.advance 9 11 t147265)
theorem t107801_ok : checkTreeNode 12 85 11 [2,1,0,10,9,8,4,0,7,6,5] [] [] t107801 = true := by
  dsimp only [t107801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147265_ok]
  decide +kernel
def t107800 : CertTree := (.conflictDup 1 3 9 11)
theorem t107800_ok : checkTreeNode 12 85 11 [2,1,10,0,9,8,4,0,7,6,5] [] [] t107800 = true := by
  decide +kernel
def t107799 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107799_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,4,0,7,6,5] [10] [] t107799 = true := by
  decide +kernel
def t107798 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107798_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,4,10,7,6,5] [] [] t107798 = true := by
  decide +kernel
def t107797 : CertTree := (.conflictDup 4 6 8 11)
theorem t107797_ok : checkTreeNode 12 85 11 [2,1,0,9,10,8,4,0,7,6,5] [] [] t107797 = true := by
  decide +kernel
def t107796 : CertTree := (.conflictDup 1 3 9 11)
theorem t107796_ok : checkTreeNode 12 85 11 [2,1,10,9,0,8,4,0,7,6,5] [] [] t107796 = true := by
  decide +kernel
def t107795 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107795_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,4,0,7,6,5] [10] [] t107795 = true := by
  decide +kernel
def t107794 : CertTree := (.conflictDup 3 5 7 9)
theorem t107794_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,4,10,7,6,5] [] [] t107794 = true := by
  decide +kernel
def t107793 : CertTree := (.conflictDup 4 6 8 11)
theorem t107793_ok : checkTreeNode 12 85 11 [2,1,0,9,8,10,4,0,7,6,5] [] [] t107793 = true := by
  decide +kernel
def t107792 : CertTree := (.conflictDup 1 3 9 11)
theorem t107792_ok : checkTreeNode 12 85 11 [2,1,10,9,8,0,4,0,7,6,5] [] [] t107792 = true := by
  decide +kernel
def t107791 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107791_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,4,0,7,6,5] [10] [] t107791 = true := by
  decide +kernel
def t107790 : CertTree := (.conflictDup 3 5 7 9)
theorem t107790_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,4,10,7,6,5] [] [] t107790 = true := by
  decide +kernel
def t107789 : CertTree := (.advance 9 11 t147264)
theorem t107789_ok : checkTreeNode 12 85 11 [2,1,0,8,9,10,4,0,7,6,5] [] [] t107789 = true := by
  dsimp only [t107789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147264_ok]
  decide +kernel
def t107788 : CertTree := (.conflictDup 1 3 9 11)
theorem t107788_ok : checkTreeNode 12 85 11 [2,1,10,8,9,0,4,0,7,6,5] [] [] t107788 = true := by
  decide +kernel
def t107787 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107787_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,4,0,7,6,5] [10] [] t107787 = true := by
  decide +kernel
def t107786 : CertTree := (.conflictDup 6 8 8 10)
theorem t107786_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,4,10,8,6,5] [] [] t107786 = true := by
  decide +kernel
def t107785 : CertTree := (.advance 9 11 t147263)
theorem t107785_ok : checkTreeNode 12 85 11 [2,1,0,10,7,9,4,0,8,6,5] [] [] t107785 = true := by
  dsimp only [t107785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147263_ok]
  decide +kernel
def t107784 : CertTree := (.conflictDup 1 3 9 11)
theorem t107784_ok : checkTreeNode 12 85 11 [2,1,10,0,7,9,4,0,8,6,5] [] [] t107784 = true := by
  decide +kernel
def t107783 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107783_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,4,0,8,6,5] [10] [] t107783 = true := by
  decide +kernel
def t107782 : CertTree := (.conflictDup 6 8 8 10)
theorem t107782_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,4,10,8,6,5] [] [] t107782 = true := by
  decide +kernel
def t107781 : CertTree := (.conflictDup 5 7 8 10)
theorem t107781_ok : checkTreeNode 12 85 11 [2,1,0,9,7,10,4,0,8,6,5] [] [] t107781 = true := by
  decide +kernel
def t107780 : CertTree := (.conflictDup 1 3 9 11)
theorem t107780_ok : checkTreeNode 12 85 11 [2,1,10,9,7,0,4,0,8,6,5] [] [] t107780 = true := by
  decide +kernel
def t107779 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107779_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,4,0,8,6,5] [10] [] t107779 = true := by
  decide +kernel
def t107778 : CertTree := (.conflictDup 5 8 8 11)
theorem t107778_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,4,8,10,6,5] [] [] t107778 = true := by
  decide +kernel
def t107777 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107777_ok : checkTreeNode 12 85 11 [2,1,0,10,7,9,4,8,0,6,5] [] [] t107777 = true := by
  decide +kernel
def t107776 : CertTree := (.conflictDup 1 3 9 11)
theorem t107776_ok : checkTreeNode 12 85 11 [2,1,10,0,7,9,4,8,0,6,5] [] [] t107776 = true := by
  decide +kernel
def t107775 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107775_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,4,8,0,6,5] [10] [] t107775 = true := by
  decide +kernel
def t107774 : CertTree := (.conflictDup 5 8 8 11)
theorem t107774_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,4,9,10,6,5] [] [] t107774 = true := by
  decide +kernel
def t107773 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107773_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,4,9,0,6,5] [] [] t107773 = true := by
  decide +kernel
def t107772 : CertTree := (.conflictDup 1 3 9 11)
theorem t107772_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,4,9,0,6,5] [] [] t107772 = true := by
  decide +kernel
def t107771 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107771_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,4,9,0,6,5] [10] [] t107771 = true := by
  decide +kernel
def t107770 : CertTree := (.conflictDup 3 5 8 10)
theorem t107770_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,4,0,10,6,5] [] [] t107770 = true := by
  decide +kernel
def t107769 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107769_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,4,10,0,6,5] [] [] t107769 = true := by
  decide +kernel
def t107768 : CertTree := (.conflictDup 1 3 9 11)
theorem t107768_ok : checkTreeNode 12 85 11 [2,1,10,9,7,8,4,0,0,6,5] [] [] t107768 = true := by
  decide +kernel
def t107767 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107767_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,4,0,0,6,5] [10] [] t107767 = true := by
  decide +kernel
def t107766 : CertTree := (.conflictDup 4 6 8 10)
theorem t107766_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,4,0,10,6,5] [] [] t107766 = true := by
  decide +kernel
def t107765 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107765_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,4,10,0,6,5] [] [] t107765 = true := by
  decide +kernel
def t107764 : CertTree := (.conflictDup 1 3 9 11)
theorem t107764_ok : checkTreeNode 12 85 11 [2,1,10,8,7,9,4,0,0,6,5] [] [] t107764 = true := by
  decide +kernel
def t107763 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107763_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,4,0,0,6,5] [10] [] t107763 = true := by
  decide +kernel
def t107762 : CertTree := (.conflictDup 6 8 8 10)
theorem t107762_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,4,10,8,6,5] [] [] t107762 = true := by
  decide +kernel
def t107761 : CertTree := (.conflictDup 4 6 8 11)
theorem t107761_ok : checkTreeNode 12 85 11 [2,1,0,7,10,9,4,0,8,6,5] [] [] t107761 = true := by
  decide +kernel
def t107760 : CertTree := (.conflictDup 1 3 9 11)
theorem t107760_ok : checkTreeNode 12 85 11 [2,1,10,7,0,9,4,0,8,6,5] [] [] t107760 = true := by
  decide +kernel
def t107759 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107759_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,4,0,8,6,5] [10] [] t107759 = true := by
  decide +kernel
def t107758 : CertTree := (.conflictDup 6 8 8 10)
theorem t107758_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,4,10,8,6,5] [] [] t107758 = true := by
  decide +kernel
def t107757 : CertTree := (.conflictDup 4 6 8 11)
theorem t107757_ok : checkTreeNode 12 85 11 [2,1,0,7,9,10,4,0,8,6,5] [] [] t107757 = true := by
  decide +kernel
def t107756 : CertTree := (.conflictDup 1 3 9 11)
theorem t107756_ok : checkTreeNode 12 85 11 [2,1,10,7,9,0,4,0,8,6,5] [] [] t107756 = true := by
  decide +kernel
def t107755 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107755_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,4,0,8,6,5] [10] [] t107755 = true := by
  decide +kernel
def t107754 : CertTree := (.conflictDup 5 8 8 11)
theorem t107754_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,4,8,10,6,5] [] [] t107754 = true := by
  decide +kernel
def t107753 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107753_ok : checkTreeNode 12 85 11 [2,1,0,7,10,9,4,8,0,6,5] [] [] t107753 = true := by
  decide +kernel
def t107752 : CertTree := (.conflictDup 1 3 9 11)
theorem t107752_ok : checkTreeNode 12 85 11 [2,1,10,7,0,9,4,8,0,6,5] [] [] t107752 = true := by
  decide +kernel
def t107751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107751_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,4,8,0,6,5] [10] [] t107751 = true := by
  decide +kernel
def t107750 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t107750_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,4,10,9,6,5] [] [] t107750 = true := by
  decide +kernel
def t107749 : CertTree := (.advance 9 11 t147262)
theorem t107749_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,4,0,9,6,5] [] [] t107749 = true := by
  dsimp only [t107749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147262_ok]
  decide +kernel
def t107748 : CertTree := (.conflictDup 1 3 9 11)
theorem t107748_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,4,0,9,6,5] [] [] t107748 = true := by
  decide +kernel
def t107747 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107747_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,4,0,9,6,5] [10] [] t107747 = true := by
  decide +kernel
def t107746 : CertTree := (.conflictDup 5 8 8 11)
theorem t107746_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,4,9,10,6,5] [] [] t107746 = true := by
  decide +kernel
def t107745 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107745_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,4,9,0,6,5] [] [] t107745 = true := by
  decide +kernel
def t107744 : CertTree := (.conflictDup 1 3 9 11)
theorem t107744_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,4,9,0,6,5] [] [] t107744 = true := by
  decide +kernel
def t107743 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107743_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,4,9,0,6,5] [10] [] t107743 = true := by
  decide +kernel
def t107742 : CertTree := (.conflictDup 4 7 8 11)
theorem t107742_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,4,0,10,6,5] [] [] t107742 = true := by
  decide +kernel
def t107741 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107741_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,4,10,0,6,5] [] [] t107741 = true := by
  decide +kernel
def t107740 : CertTree := (.conflictDup 1 3 9 11)
theorem t107740_ok : checkTreeNode 12 85 11 [2,1,10,7,9,8,4,0,0,6,5] [] [] t107740 = true := by
  decide +kernel
def t107739 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107739_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,4,0,0,6,5] [10] [] t107739 = true := by
  decide +kernel
def t107738 : CertTree := (.conflictDup 4 7 8 11)
theorem t107738_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,4,0,10,6,5] [] [] t107738 = true := by
  decide +kernel
def t107737 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107737_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,4,10,0,6,5] [] [] t107737 = true := by
  decide +kernel
def t107736 : CertTree := (.conflictDup 1 3 9 11)
theorem t107736_ok : checkTreeNode 12 85 11 [2,1,10,7,8,9,4,0,0,6,5] [] [] t107736 = true := by
  decide +kernel
def t107735 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107735_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,4,0,0,6,5] [10] [] t107735 = true := by
  decide +kernel
def t107734 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t107734_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,4,10,6,7,5] [] [] t107734 = true := by
  decide +kernel
def t107733 : CertTree := (.conflictDup 4 6 8 11)
theorem t107733_ok : checkTreeNode 12 85 11 [2,1,0,9,8,10,4,0,6,7,5] [] [] t107733 = true := by
  decide +kernel
def t107732 : CertTree := (.conflictDup 0 3 8 10)
theorem t107732_ok : checkTreeNode 12 85 11 [2,1,10,9,8,0,4,0,6,7,5] [] [] t107732 = true := by
  decide +kernel
def t107731 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107731_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,4,0,6,7,5] [10] [] t107731 = true := by
  decide +kernel
def t107730 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t107730_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,4,10,6,7,5] [] [] t107730 = true := by
  decide +kernel
def t107729 : CertTree := (.branch false t147259 [(2,t147260),(7,t147261)])
theorem t107729_ok : checkTreeNode 12 85 11 [2,1,0,8,9,10,4,0,6,7,5] [] [] t107729 = true := by
  dsimp only [t107729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147259_ok,t147260_ok,t147261_ok]
  decide +kernel
def t107728 : CertTree := (.conflictDup 2 4 8 11)
theorem t107728_ok : checkTreeNode 12 85 11 [2,1,10,8,9,0,4,0,6,7,5] [] [] t107728 = true := by
  decide +kernel
def t107727 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107727_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,4,0,6,7,5] [10] [] t107727 = true := by
  decide +kernel
def t107726 : CertTree := (.conflictDup 6 8 8 10)
theorem t107726_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,4,10,6,8,5] [] [] t107726 = true := by
  decide +kernel
def t107725 : CertTree := (.conflictDup 3 5 8 11)
theorem t107725_ok : checkTreeNode 12 85 11 [2,1,0,10,9,7,4,0,6,8,5] [] [] t107725 = true := by
  decide +kernel
def t107724 : CertTree := (.conflictDup 0 3 9 11)
theorem t107724_ok : checkTreeNode 12 85 11 [2,1,10,0,9,7,4,0,6,8,5] [] [] t107724 = true := by
  decide +kernel
def t107723 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107723_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,4,0,6,8,5] [10] [] t107723 = true := by
  decide +kernel
def t107722 : CertTree := (.conflictDup 6 8 8 10)
theorem t107722_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,4,10,6,8,5] [] [] t107722 = true := by
  decide +kernel
def t107721 : CertTree := (.conflictDup 3 5 8 11)
theorem t107721_ok : checkTreeNode 12 85 11 [2,1,0,9,10,7,4,0,6,8,5] [] [] t107721 = true := by
  decide +kernel
def t107720 : CertTree := (.conflictDup 0 3 9 11)
theorem t107720_ok : checkTreeNode 12 85 11 [2,1,10,9,0,7,4,0,6,8,5] [] [] t107720 = true := by
  decide +kernel
def t107719 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107719_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,4,0,6,8,5] [10] [] t107719 = true := by
  decide +kernel
def t107718 : CertTree := (.conflictDup 6 8 8 10)
theorem t107718_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,4,10,6,8,5] [] [] t107718 = true := by
  decide +kernel
def t107717 : CertTree := (.conflictDup 5 7 8 10)
theorem t107717_ok : checkTreeNode 12 85 11 [2,1,0,9,7,10,4,0,6,8,5] [] [] t107717 = true := by
  decide +kernel
def t107716 : CertTree := (.conflictDup 0 3 9 11)
theorem t107716_ok : checkTreeNode 12 85 11 [2,1,10,9,7,0,4,0,6,8,5] [] [] t107716 = true := by
  decide +kernel
def t107715 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107715_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,4,0,6,8,5] [10] [] t107715 = true := by
  decide +kernel
def t107714 : CertTree := (.conflictDup 6 8 8 10)
theorem t107714_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,4,10,6,8,5] [] [] t107714 = true := by
  decide +kernel
def t107713 : CertTree := (.conflictDup 4 6 8 11)
theorem t107713_ok : checkTreeNode 12 85 11 [2,1,0,7,9,10,4,0,6,8,5] [] [] t107713 = true := by
  decide +kernel
def t107712 : CertTree := (.conflictDup 0 3 9 11)
theorem t107712_ok : checkTreeNode 12 85 11 [2,1,10,7,9,0,4,0,6,8,5] [] [] t107712 = true := by
  decide +kernel
def t107711 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107711_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,4,0,6,8,5] [10] [] t107711 = true := by
  decide +kernel
def t69815 : CertTree := (.conflictDup 6 8 8 10)
theorem t69815_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,4,9,7,6,5] [] [] t69815 = true := by
  decide +kernel
def t69814 : CertTree := (.branch false t107799 [(2,t107800),(3,t107801),(7,t107802)])
theorem t69814_ok : checkTreeNode 12 85 10 [2,1,0,0,9,8,4,0,7,6,5] [] [] t69814 = true := by
  dsimp only [t69814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107799_ok,t107800_ok,t107801_ok,t107802_ok]
  decide +kernel
def t69813 : CertTree := (.branch false t107795 [(2,t107796),(4,t107797),(7,t107798)])
theorem t69813_ok : checkTreeNode 12 85 10 [2,1,0,9,0,8,4,0,7,6,5] [] [] t69813 = true := by
  dsimp only [t69813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107795_ok,t107796_ok,t107797_ok,t107798_ok]
  decide +kernel
def t69812 : CertTree := (.conflictDup 0 3 5 7)
theorem t69812_ok : checkTreeNode 12 85 10 [2,1,9,0,0,8,4,0,7,6,5] [] [] t69812 = true := by
  decide +kernel
def t69811 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t69811_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,4,0,7,6,5] [9] [] t69811 = true := by
  decide +kernel
def t69810 : CertTree := (.conflictDup 6 8 8 10)
theorem t69810_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,4,9,7,6,5] [] [] t69810 = true := by
  decide +kernel
def t69809 : CertTree := (.conflictDup 5 7 8 10)
theorem t69809_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,4,0,7,6,5] [] [] t69809 = true := by
  decide +kernel
def t69808 : CertTree := (.branch false t107791 [(2,t107792),(5,t107793),(7,t107794)])
theorem t69808_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,4,0,7,6,5] [] [] t69808 = true := by
  dsimp only [t69808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107791_ok,t107792_ok,t107793_ok,t107794_ok]
  decide +kernel
def t69807 : CertTree := (.dual 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] [])
theorem t69807_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,4,0,7,6,5] [] [] t69807 = true := by
  decide +kernel
def t69806 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69806_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,4,0,7,6,5] [9] [] t69806 = true := by
  decide +kernel
def t69805 : CertTree := (.conflictDup 6 8 8 10)
theorem t69805_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,4,9,7,6,5] [] [] t69805 = true := by
  decide +kernel
def t69804 : CertTree := (.conflictDup 5 7 8 10)
theorem t69804_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,4,0,7,6,5] [] [] t69804 = true := by
  decide +kernel
def t69803 : CertTree := (.branch false t107787 [(2,t107788),(5,t107789),(7,t107790)])
theorem t69803_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,4,0,7,6,5] [] [] t69803 = true := by
  dsimp only [t69803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107787_ok,t107788_ok,t107789_ok,t107790_ok]
  decide +kernel
def t69802 : CertTree := (.conflictDup 1 4 8 11)
theorem t69802_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,4,0,7,6,5] [] [] t69802 = true := by
  decide +kernel
def t69801 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69801_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,4,0,7,6,5] [9] [] t69801 = true := by
  decide +kernel
def t69800 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t69800_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,4,9,8,6,5] [] [] t69800 = true := by
  decide +kernel
def t69799 : CertTree := (.branch false t107783 [(2,t107784),(3,t107785),(7,t107786)])
theorem t69799_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,4,0,8,6,5] [] [] t69799 = true := by
  dsimp only [t69799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107783_ok,t107784_ok,t107785_ok,t107786_ok]
  decide +kernel
def t69798 : CertTree := (.branch false t107779 [(2,t107780),(5,t107781),(7,t107782)])
theorem t69798_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,4,0,8,6,5] [] [] t69798 = true := by
  dsimp only [t69798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107779_ok,t107780_ok,t107781_ok,t107782_ok]
  decide +kernel
def t69797 : CertTree := (.dual 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] [])
theorem t69797_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,4,0,8,6,5] [] [] t69797 = true := by
  decide +kernel
def t69796 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69796_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,4,0,8,6,5] [9] [] t69796 = true := by
  decide +kernel
def t69795 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t69795_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,4,8,9,6,5] [] [] t69795 = true := by
  decide +kernel
def t69794 : CertTree := (.branch false t107775 [(2,t107776),(3,t107777),(8,t107778)])
theorem t69794_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,4,8,0,6,5] [] [] t69794 = true := by
  dsimp only [t69794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107775_ok,t107776_ok,t107777_ok,t107778_ok]
  decide +kernel
def t69793 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69793_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,4,8,0,6,5] [] [] t69793 = true := by
  decide +kernel
def t69792 : CertTree := (.conflictDup 0 3 6 8)
theorem t69792_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,4,8,0,6,5] [] [] t69792 = true := by
  decide +kernel
def t69791 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69791_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,4,8,0,6,5] [9] [] t69791 = true := by
  decide +kernel
def t69790 : CertTree := (.conflictDup 4 6 8 10)
theorem t69790_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,0,9,6,5] [] [] t69790 = true := by
  decide +kernel
def t69789 : CertTree := (.branch false t107771 [(2,t107772),(3,t107773),(8,t107774)])
theorem t69789_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,9,0,6,5] [] [] t69789 = true := by
  dsimp only [t69789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107771_ok,t107772_ok,t107773_ok,t107774_ok]
  decide +kernel
def t69788 : CertTree := (.branch false t107767 [(2,t107768),(7,t107769),(8,t107770)])
theorem t69788_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,4,0,0,6,5] [] [] t69788 = true := by
  dsimp only [t69788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107767_ok,t107768_ok,t107769_ok,t107770_ok]
  decide +kernel
def t69787 : CertTree := (.conflictDup 0 3 5 7)
theorem t69787_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,4,0,0,6,5] [] [] t69787 = true := by
  decide +kernel
def t69786 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t69786_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,0,0,6,5] [9] [] t69786 = true := by
  decide +kernel
def t69785 : CertTree := (.conflictDup 3 5 8 10)
theorem t69785_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,4,0,9,6,5] [] [] t69785 = true := by
  decide +kernel
def t69784 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69784_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,4,9,0,6,5] [] [] t69784 = true := by
  decide +kernel
def t69783 : CertTree := (.branch false t107763 [(2,t107764),(7,t107765),(8,t107766)])
theorem t69783_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,4,0,0,6,5] [] [] t69783 = true := by
  dsimp only [t69783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107763_ok,t107764_ok,t107765_ok,t107766_ok]
  decide +kernel
def t69782 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t69782_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,4,0,0,6,5] [] [] t69782 = true := by
  decide +kernel
def t69781 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t69781_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,4,0,0,6,5] [9] [] t69781 = true := by
  decide +kernel
def t69780 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t69780_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,4,9,8,6,5] [] [] t69780 = true := by
  decide +kernel
def t69779 : CertTree := (.branch false t107759 [(2,t107760),(4,t107761),(7,t107762)])
theorem t69779_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,4,0,8,6,5] [] [] t69779 = true := by
  dsimp only [t69779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107759_ok,t107760_ok,t107761_ok,t107762_ok]
  decide +kernel
def t69778 : CertTree := (.branch false t107755 [(2,t107756),(5,t107757),(7,t107758)])
theorem t69778_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,4,0,8,6,5] [] [] t69778 = true := by
  dsimp only [t69778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107755_ok,t107756_ok,t107757_ok,t107758_ok]
  decide +kernel
def t69777 : CertTree := (.conflictDup 0 4 8 11)
theorem t69777_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,4,0,8,6,5] [] [] t69777 = true := by
  decide +kernel
def t69776 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69776_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,4,0,8,6,5] [9] [] t69776 = true := by
  decide +kernel
def t69775 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t69775_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,4,8,9,6,5] [] [] t69775 = true := by
  decide +kernel
def t69774 : CertTree := (.branch false t107751 [(2,t107752),(4,t107753),(8,t107754)])
theorem t69774_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,4,8,0,6,5] [] [] t69774 = true := by
  dsimp only [t69774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107751_ok,t107752_ok,t107753_ok,t107754_ok]
  decide +kernel
def t69773 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69773_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,4,8,0,6,5] [] [] t69773 = true := by
  decide +kernel
def t69772 : CertTree := (.conflictDup 0 3 6 8)
theorem t69772_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,4,8,0,6,5] [] [] t69772 = true := by
  decide +kernel
def t69771 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t69771_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,4,8,0,6,5] [9] [] t69771 = true := by
  decide +kernel
def t69770 : CertTree := (.branch false t107747 [(2,t107748),(4,t107749),(7,t107750)])
theorem t69770_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,4,0,9,6,5] [] [] t69770 = true := by
  dsimp only [t69770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107747_ok,t107748_ok,t107749_ok,t107750_ok]
  decide +kernel
def t69769 : CertTree := (.branch false t107743 [(2,t107744),(4,t107745),(8,t107746)])
theorem t69769_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,4,9,0,6,5] [] [] t69769 = true := by
  dsimp only [t69769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107743_ok,t107744_ok,t107745_ok,t107746_ok]
  decide +kernel
def t69768 : CertTree := (.branch false t107739 [(2,t107740),(7,t107741),(8,t107742)])
theorem t69768_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,4,0,0,6,5] [] [] t69768 = true := by
  dsimp only [t69768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107739_ok,t107740_ok,t107741_ok,t107742_ok]
  decide +kernel
def t69767 : CertTree := (.conflictDup 0 3 5 7)
theorem t69767_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,4,0,0,6,5] [] [] t69767 = true := by
  decide +kernel
def t69766 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69766_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,4,0,0,6,5] [9] [] t69766 = true := by
  decide +kernel
def t69765 : CertTree := (.conflictDup 3 5 8 10)
theorem t69765_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,4,0,9,6,5] [] [] t69765 = true := by
  decide +kernel
def t69764 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69764_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,4,9,0,6,5] [] [] t69764 = true := by
  decide +kernel
def t69763 : CertTree := (.branch false t107735 [(2,t107736),(7,t107737),(8,t107738)])
theorem t69763_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,4,0,0,6,5] [] [] t69763 = true := by
  dsimp only [t69763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107735_ok,t107736_ok,t107737_ok,t107738_ok]
  decide +kernel
def t69762 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t69762_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,4,0,0,6,5] [] [] t69762 = true := by
  decide +kernel
def t69761 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t69761_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,4,0,0,6,5] [9] [] t69761 = true := by
  decide +kernel
def t69760 : CertTree := (.conflictDup 6 8 8 10)
theorem t69760_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,4,9,6,7,5] [] [] t69760 = true := by
  decide +kernel
def t69759 : CertTree := (.conflictDup 5 7 8 10)
theorem t69759_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,4,0,6,7,5] [] [] t69759 = true := by
  decide +kernel
def t69758 : CertTree := (.branch false t107731 [(2,t107732),(5,t107733),(7,t107734)])
theorem t69758_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,4,0,6,7,5] [] [] t69758 = true := by
  dsimp only [t69758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107731_ok,t107732_ok,t107733_ok,t107734_ok]
  decide +kernel
def t69757 : CertTree := (.conflictDup 0 3 9 11)
theorem t69757_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,4,0,6,7,5] [] [] t69757 = true := by
  decide +kernel
def t69756 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69756_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,4,0,6,7,5] [9] [] t69756 = true := by
  decide +kernel
def t69755 : CertTree := (.conflictDup 6 8 8 10)
theorem t69755_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,4,9,6,7,5] [] [] t69755 = true := by
  decide +kernel
def t69754 : CertTree := (.conflictDup 5 7 8 10)
theorem t69754_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,4,0,6,7,5] [] [] t69754 = true := by
  decide +kernel
def t69753 : CertTree := (.branch false t107727 [(2,t107728),(5,t107729),(7,t107730)])
theorem t69753_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,4,0,6,7,5] [] [] t69753 = true := by
  dsimp only [t69753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107727_ok,t107728_ok,t107729_ok,t107730_ok]
  decide +kernel
def t69752 : CertTree := (.conflictDup 0 3 9 11)
theorem t69752_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,4,0,6,7,5] [] [] t69752 = true := by
  decide +kernel
def t69751 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69751_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,4,0,6,7,5] [9] [] t69751 = true := by
  decide +kernel
def t69750 : CertTree := (.conflictDup 6 8 9 11)
theorem t69750_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,4,9,6,8,5] [] [] t69750 = true := by
  decide +kernel
def t69749 : CertTree := (.branch false t107723 [(2,t107724),(3,t107725),(7,t107726)])
theorem t69749_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,4,0,6,8,5] [] [] t69749 = true := by
  dsimp only [t69749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107723_ok,t107724_ok,t107725_ok,t107726_ok]
  decide +kernel
def t69748 : CertTree := (.branch false t107719 [(2,t107720),(4,t107721),(7,t107722)])
theorem t69748_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,4,0,6,8,5] [] [] t69748 = true := by
  dsimp only [t69748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107719_ok,t107720_ok,t107721_ok,t107722_ok]
  decide +kernel
def t69747 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e68a41842082102),(3,p 0x162108),(1,p 0x294a)] [])
theorem t69747_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,4,0,6,8,5] [] [] t69747 = true := by
  decide +kernel
def t69746 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t69746_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,4,0,6,8,5] [9] [] t69746 = true := by
  decide +kernel
def t69745 : CertTree := (.conflictDup 4 6 8 10)
theorem t69745_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,4,0,6,9,5] [] [] t69745 = true := by
  decide +kernel
def t69744 : CertTree := (.conflictDup 4 6 7 9)
theorem t69744_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,4,9,6,0,5] [] [] t69744 = true := by
  decide +kernel
def t69743 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2),(3462,p 0x5294)] [])
theorem t69743_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,4,0,6,0,5] [] [] t69743 = true := by
  decide +kernel
def t69742 : CertTree := (.dual 9998 [(714,p 0xb96a4972d0712830841478c41852082902),(2143,p 0x16a5084202108)] [])
theorem t69742_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,4,0,6,0,5] [] [] t69742 = true := by
  decide +kernel
def t69741 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t69741_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,4,0,6,0,5] [9] [] t69741 = true := by
  decide +kernel
def t69740 : CertTree := (.conflictDup 6 8 9 11)
theorem t69740_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,4,9,6,8,5] [] [] t69740 = true := by
  decide +kernel
def t69739 : CertTree := (.conflictDup 5 7 9 11)
theorem t69739_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,4,0,6,8,5] [] [] t69739 = true := by
  decide +kernel
def t69738 : CertTree := (.branch false t107715 [(2,t107716),(5,t107717),(7,t107718)])
theorem t69738_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,4,0,6,8,5] [] [] t69738 = true := by
  dsimp only [t69738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107715_ok,t107716_ok,t107717_ok,t107718_ok]
  decide +kernel
def t69737 : CertTree := (.dual 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] [])
theorem t69737_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,4,0,6,8,5] [] [] t69737 = true := by
  decide +kernel
def t69736 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69736_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,4,0,6,8,5] [9] [] t69736 = true := by
  decide +kernel
def t69735 : CertTree := (.conflictDup 4 6 8 10)
theorem t69735_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,0,6,9,5] [] [] t69735 = true := by
  decide +kernel
def t69734 : CertTree := (.conflictDup 4 6 7 9)
theorem t69734_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,9,6,0,5] [] [] t69734 = true := by
  decide +kernel
def t69733 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2),(3462,p 0x5294)] [])
theorem t69733_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,4,0,6,0,5] [] [] t69733 = true := by
  decide +kernel
def t69732 : CertTree := (.conflictDup 0 3 5 7)
theorem t69732_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,4,0,6,0,5] [] [] t69732 = true := by
  decide +kernel
def t69731 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t69731_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,0,6,0,5] [9] [] t69731 = true := by
  decide +kernel
def t69730 : CertTree := (.conflictDup 6 8 9 11)
theorem t69730_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,4,9,6,8,5] [] [] t69730 = true := by
  decide +kernel
def t69729 : CertTree := (.conflictDup 5 7 9 11)
theorem t69729_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,4,0,6,8,5] [] [] t69729 = true := by
  decide +kernel
def t69728 : CertTree := (.branch false t107711 [(2,t107712),(5,t107713),(7,t107714)])
theorem t69728_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,4,0,6,8,5] [] [] t69728 = true := by
  dsimp only [t69728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107711_ok,t107712_ok,t107713_ok,t107714_ok]
  decide +kernel
def t69727 : CertTree := (.conflictDup 0 4 8 11)
theorem t69727_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,4,0,6,8,5] [] [] t69727 = true := by
  decide +kernel
def t69726 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69726_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,4,0,6,8,5] [9] [] t69726 = true := by
  decide +kernel
def t37401 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t37401_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,8,7,6,5] [] [] t37401 = true := by
  decide +kernel
def t37400 : CertTree := (.branch false t69811 [(2,t69812),(3,t69813),(4,t69814),(7,t69815)])
theorem t37400_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,4,0,7,6,5] [] [] t37400 = true := by
  dsimp only [t37400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69811_ok,t69812_ok,t69813_ok,t69814_ok,t69815_ok]
  decide +kernel
def t37399 : CertTree := (.branch false t69806 [(2,t69807),(3,t69808),(5,t69809),(7,t69810)])
theorem t37399_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,4,0,7,6,5] [] [] t37399 = true := by
  dsimp only [t37399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69806_ok,t69807_ok,t69808_ok,t69809_ok,t69810_ok]
  decide +kernel
def t37398 : CertTree := (.branch false t69801 [(2,t69802),(4,t69803),(5,t69804),(7,t69805)])
theorem t37398_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,4,0,7,6,5] [] [] t37398 = true := by
  dsimp only [t37398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69801_ok,t69802_ok,t69803_ok,t69804_ok,t69805_ok]
  decide +kernel
def t37397 : CertTree := (.conflictDup 0 3 9 11)
theorem t37397_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,4,0,7,6,5] [] [] t37397 = true := by
  decide +kernel
def t37396 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37396_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,0,7,6,5] [8] [] t37396 = true := by
  decide +kernel
def t37395 : CertTree := (.branch false t69796 [(2,t69797),(3,t69798),(5,t69799),(7,t69800)])
theorem t37395_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,0,8,6,5] [] [] t37395 = true := by
  dsimp only [t37395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69796_ok,t69797_ok,t69798_ok,t69799_ok,t69800_ok]
  decide +kernel
def t37394 : CertTree := (.branch false t69791 [(2,t69792),(3,t69793),(5,t69794),(8,t69795)])
theorem t37394_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,8,0,6,5] [] [] t37394 = true := by
  dsimp only [t37394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69791_ok,t69792_ok,t69793_ok,t69794_ok,t69795_ok]
  decide +kernel
def t37393 : CertTree := (.branch false t69786 [(2,t69787),(3,t69788),(7,t69789),(8,t69790)])
theorem t37393_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,4,0,0,6,5] [] [] t37393 = true := by
  dsimp only [t37393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69786_ok,t69787_ok,t69788_ok,t69789_ok,t69790_ok]
  decide +kernel
def t37392 : CertTree := (.branch false t69781 [(2,t69782),(5,t69783),(7,t69784),(8,t69785)])
theorem t37392_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,4,0,0,6,5] [] [] t37392 = true := by
  dsimp only [t37392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69781_ok,t69782_ok,t69783_ok,t69784_ok,t69785_ok]
  decide +kernel
def t37391 : CertTree := (.conflictDup 0 3 9 11)
theorem t37391_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,4,0,0,6,5] [] [] t37391 = true := by
  decide +kernel
def t37390 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37390_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,0,0,6,5] [8] [] t37390 = true := by
  decide +kernel
def t37389 : CertTree := (.branch false t69776 [(2,t69777),(4,t69778),(5,t69779),(7,t69780)])
theorem t37389_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,0,8,6,5] [] [] t37389 = true := by
  dsimp only [t37389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69776_ok,t69777_ok,t69778_ok,t69779_ok,t69780_ok]
  decide +kernel
def t37388 : CertTree := (.branch false t69771 [(2,t69772),(4,t69773),(5,t69774),(8,t69775)])
theorem t37388_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,8,0,6,5] [] [] t37388 = true := by
  dsimp only [t37388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69771_ok,t69772_ok,t69773_ok,t69774_ok,t69775_ok]
  decide +kernel
def t37387 : CertTree := (.branch false t69766 [(2,t69767),(4,t69768),(7,t69769),(8,t69770)])
theorem t37387_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,4,0,0,6,5] [] [] t37387 = true := by
  dsimp only [t37387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69766_ok,t69767_ok,t69768_ok,t69769_ok,t69770_ok]
  decide +kernel
def t37386 : CertTree := (.branch false t69761 [(2,t69762),(5,t69763),(7,t69764),(8,t69765)])
theorem t37386_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,4,0,0,6,5] [] [] t37386 = true := by
  dsimp only [t37386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69761_ok,t69762_ok,t69763_ok,t69764_ok,t69765_ok]
  decide +kernel
def t37385 : CertTree := (.conflictDup 0 3 9 11)
theorem t37385_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,4,0,0,6,5] [] [] t37385 = true := by
  decide +kernel
def t37384 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37384_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,0,0,6,5] [8] [] t37384 = true := by
  decide +kernel
def t37383 : CertTree := (.conflictDup 6 8 9 11)
theorem t37383_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,8,6,7,5] [] [] t37383 = true := by
  decide +kernel
def t37382 : CertTree := (.conflictDup 5 7 9 11)
theorem t37382_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,4,0,6,7,5] [] [] t37382 = true := by
  decide +kernel
def t37381 : CertTree := (.branch false t69756 [(2,t69757),(3,t69758),(5,t69759),(7,t69760)])
theorem t37381_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,4,0,6,7,5] [] [] t37381 = true := by
  dsimp only [t37381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69756_ok,t69757_ok,t69758_ok,t69759_ok,t69760_ok]
  decide +kernel
def t37380 : CertTree := (.branch false t69751 [(2,t69752),(4,t69753),(5,t69754),(7,t69755)])
theorem t37380_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,4,0,6,7,5] [] [] t37380 = true := by
  dsimp only [t37380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69751_ok,t69752_ok,t69753_ok,t69754_ok,t69755_ok]
  decide +kernel
def t37379 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t37379_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,4,0,6,7,5] [] [] t37379 = true := by
  decide +kernel
def t37378 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37378_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,0,6,7,5] [8] [] t37378 = true := by
  decide +kernel
def t37377 : CertTree := (.branch false t69746 [(2,t69747),(3,t69748),(4,t69749),(7,t69750)])
theorem t37377_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,4,0,6,8,5] [] [] t37377 = true := by
  dsimp only [t37377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69746_ok,t69747_ok,t69748_ok,t69749_ok,t69750_ok]
  decide +kernel
def t37376 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t37376_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,4,8,6,0,5] [] [] t37376 = true := by
  decide +kernel
def t37375 : CertTree := (.branch false t69741 [(2,t69742),(3,t69743),(7,t69744),(9,t69745)])
theorem t37375_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,4,0,6,0,5] [] [] t37375 = true := by
  dsimp only [t37375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69741_ok,t69742_ok,t69743_ok,t69744_ok,t69745_ok]
  decide +kernel
def t37374 : CertTree := (.dual 10002 [(833,p 0x172d492a4a0e25061e394824418820c2),(834,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t37374_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,4,0,6,0,5] [] [] t37374 = true := by
  decide +kernel
def t37373 : CertTree := (.conflictDup 0 3 5 7)
theorem t37373_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,4,0,6,0,5] [] [] t37373 = true := by
  decide +kernel
def t37372 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t37372_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,4,0,6,0,5] [8] [] t37372 = true := by
  decide +kernel
def t37371 : CertTree := (.branch false t69736 [(2,t69737),(3,t69738),(5,t69739),(7,t69740)])
theorem t37371_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,0,6,8,5] [] [] t37371 = true := by
  dsimp only [t37371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69736_ok,t69737_ok,t69738_ok,t69739_ok,t69740_ok]
  decide +kernel
def t37370 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t37370_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,8,6,0,5] [] [] t37370 = true := by
  decide +kernel
def t37369 : CertTree := (.branch false t69731 [(2,t69732),(3,t69733),(7,t69734),(9,t69735)])
theorem t37369_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,4,0,6,0,5] [] [] t37369 = true := by
  dsimp only [t37369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69731_ok,t69732_ok,t69733_ok,t69734_ok,t69735_ok]
  decide +kernel
def t37368 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t37368_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,4,0,6,0,5] [] [] t37368 = true := by
  decide +kernel
def t37367 : CertTree := (.dual 16 [(3,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c73142108)] [])
theorem t37367_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,4,0,6,0,5] [] [] t37367 = true := by
  decide +kernel
def t37366 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t37366_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,0,6,0,5] [8] [] t37366 = true := by
  decide +kernel
def t37365 : CertTree := (.branch false t69726 [(2,t69727),(4,t69728),(5,t69729),(7,t69730)])
theorem t37365_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,0,6,8,5] [] [] t37365 = true := by
  dsimp only [t37365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69726_ok,t69727_ok,t69728_ok,t69729_ok,t69730_ok]
  decide +kernel
def t37364 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t37364_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,8,6,0,5] [] [] t37364 = true := by
  decide +kernel
def t37363 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t37363_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,4,0,6,0,5] [] [] t37363 = true := by
  decide +kernel
def t37362 : CertTree := (.dual 10003 [(769,p 0x172d492e5a0e4c8314398834518828c2),(257,p 0x172d492a4a0e44731439882c518828c2),(512,p 0xa528318c)] [])
theorem t37362_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,4,0,6,0,5] [] [] t37362 = true := by
  decide +kernel
def t37361 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t37361_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,4,0,6,0,5] [] [] t37361 = true := by
  decide +kernel
def t37360 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t37360_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,0,6,0,5] [8] [] t37360 = true := by
  decide +kernel
def t18818 : CertTree := (.branch false t37396 [(2,t37397),(3,t37398),(4,t37399),(5,t37400),(7,t37401)])
theorem t18818_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,7,6,5] [] [] t18818 = true := by
  dsimp only [t18818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37396_ok,t37397_ok,t37398_ok,t37399_ok,t37400_ok,t37401_ok]
  decide +kernel
def t18817 : CertTree := (.conflictDup 6 8 9 11)
theorem t18817_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,7,0,6,5] [] [] t18817 = true := by
  decide +kernel
def t18816 : CertTree := (.conflictDup 5 7 9 11)
theorem t18816_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,4,0,0,6,5] [] [] t18816 = true := by
  decide +kernel
def t18815 : CertTree := (.branch false t37390 [(2,t37391),(3,t37392),(5,t37393),(7,t37394),(8,t37395)])
theorem t18815_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,4,0,0,6,5] [] [] t18815 = true := by
  dsimp only [t18815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37390_ok,t37391_ok,t37392_ok,t37393_ok,t37394_ok,t37395_ok]
  decide +kernel
def t18814 : CertTree := (.branch false t37384 [(2,t37385),(4,t37386),(5,t37387),(7,t37388),(8,t37389)])
theorem t18814_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,4,0,0,6,5] [] [] t18814 = true := by
  dsimp only [t18814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37384_ok,t37385_ok,t37386_ok,t37387_ok,t37388_ok,t37389_ok]
  decide +kernel
def t18813 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t18813_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,4,0,0,6,5] [] [] t18813 = true := by
  decide +kernel
def t18812 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t18812_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,0,6,5] [7] [] t18812 = true := by
  decide +kernel
def t18811 : CertTree := (.branch false t37378 [(2,t37379),(3,t37380),(4,t37381),(5,t37382),(7,t37383)])
theorem t18811_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,6,7,5] [] [] t18811 = true := by
  dsimp only [t18811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37378_ok,t37379_ok,t37380_ok,t37381_ok,t37382_ok,t37383_ok]
  decide +kernel
def t18810 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t18810_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,7,6,0,5] [] [] t18810 = true := by
  decide +kernel
def t18809 : CertTree := (.branch false t37372 [(2,t37373),(3,t37374),(4,t37375),(7,t37376),(9,t37377)])
theorem t18809_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,4,0,6,0,5] [] [] t18809 = true := by
  dsimp only [t18809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37372_ok,t37373_ok,t37374_ok,t37375_ok,t37376_ok,t37377_ok]
  decide +kernel
def t18808 : CertTree := (.branch false t37366 [(2,t37367),(3,t37368),(5,t37369),(7,t37370),(9,t37371)])
theorem t18808_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,4,0,6,0,5] [] [] t18808 = true := by
  dsimp only [t18808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37366_ok,t37367_ok,t37368_ok,t37369_ok,t37370_ok,t37371_ok]
  decide +kernel
def t18807 : CertTree := (.branch false t37360 [(2,t37361),(4,t37362),(5,t37363),(7,t37364),(9,t37365)])
theorem t18807_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,4,0,6,0,5] [] [] t18807 = true := by
  dsimp only [t18807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37360_ok,t37361_ok,t37362_ok,t37363_ok,t37364_ok,t37365_ok]
  decide +kernel
def t18806 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79a58841842082102),(833,p 0xb96a49325071e6922106),(2500,p 0x1a294a),(833,p 0x294a)] [])
theorem t18806_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,4,0,6,0,5] [] [] t18806 = true := by
  decide +kernel
def t18805 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t18805_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,6,0,5] [7] [] t18805 = true := by
  decide +kernel
def t8757 : CertTree := (.dual 10000 [(833,p 0x5d72d282a8a268a41852082902),(417,p 0x5d72d282a8a268841842082102),(1250,p 0xa528318c)] [])
theorem t8757_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,0,4,0,0,5] [] [] t8757 = true := by
  decide +kernel
def t8756 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t8756_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,4,0,0,5] [6] [] t8756 = true := by
  decide +kernel
def t8747 : CertTree := (.branch false t18812 [(2,t18813),(3,t18814),(4,t18815),(5,t18816),(7,t18817),(8,t18818)])
theorem t8747_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,0,6,5] [] [] t8747 = true := by
  dsimp only [t8747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18812_ok,t18813_ok,t18814_ok,t18815_ok,t18816_ok,t18817_ok,t18818_ok]
  decide +kernel
def t8746 : CertTree := (.branch false t18805 [(2,t18806),(3,t18807),(4,t18808),(5,t18809),(7,t18810),(9,t18811)])
theorem t8746_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,6,0,5] [] [] t8746 = true := by
  dsimp only [t8746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18805_ok,t18806_ok,t18807_ok,t18808_ok,t18809_ok,t18810_ok,t18811_ok]
  decide +kernel
end Pure12L85
