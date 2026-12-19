import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209187 : CertTree := (.conflictDup 1 3 8 10)
theorem t209187_ok : checkTreeNode 12 85 16 [1,4,15,3,8,6,10,13,12,7,2] [] [] t209187 = true := by
  decide +kernel
def t209186 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209186_ok : checkTreeNode 12 85 16 [1,4,0,3,8,6,10,13,12,7,2] [15] [] t209186 = true := by
  decide +kernel
def t209185 : CertTree := (.conflictDup 1 3 8 11)
theorem t209185_ok : checkTreeNode 12 85 16 [1,4,15,3,7,6,12,14,8,9,2] [] [] t209185 = true := by
  decide +kernel
def t209184 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209184_ok : checkTreeNode 12 85 16 [1,4,0,3,7,6,12,14,8,9,2] [15] [] t209184 = true := by
  decide +kernel
def t204907 : CertTree := (.branch false t209186 [(2,t209187)])
theorem t204907_ok : checkTreeNode 12 85 15 [1,4,0,3,8,6,10,13,12,7,2] [] [] t204907 = true := by
  dsimp only [t204907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209186_ok,t209187_ok]
  decide +kernel
def t204906 : CertTree := (.conflictDup 6 8 8 11)
theorem t204906_ok : checkTreeNode 12 85 15 [1,4,0,3,9,6,7,14,11,8,2] [] [] t204906 = true := by
  decide +kernel
def t204905 : CertTree := (.conflictDup 1 4 8 11)
theorem t204905_ok : checkTreeNode 12 85 15 [1,4,14,3,9,6,7,0,11,8,2] [] [] t204905 = true := by
  decide +kernel
def t204904 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204904_ok : checkTreeNode 12 85 15 [1,4,0,3,9,6,7,0,11,8,2] [14] [] t204904 = true := by
  decide +kernel
def t204903 : CertTree := (.conflictDup 5 7 7 9)
theorem t204903_ok : checkTreeNode 12 85 15 [1,4,0,3,7,6,14,12,8,9,2] [] [] t204903 = true := by
  decide +kernel
def t204902 : CertTree := (.conflictDup 0 3 8 11)
theorem t204902_ok : checkTreeNode 12 85 15 [1,4,14,3,7,6,0,12,8,9,2] [] [] t204902 = true := by
  decide +kernel
def t204901 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204901_ok : checkTreeNode 12 85 15 [1,4,0,3,7,6,0,12,8,9,2] [14] [] t204901 = true := by
  decide +kernel
def t204900 : CertTree := (.branch false t209184 [(2,t209185)])
theorem t204900_ok : checkTreeNode 12 85 15 [1,4,0,3,7,6,12,14,8,9,2] [] [] t204900 = true := by
  dsimp only [t204900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209184_ok,t209185_ok]
  decide +kernel
def t204899 : CertTree := (.conflictDup 0 3 8 11)
theorem t204899_ok : checkTreeNode 12 85 15 [1,4,14,3,7,6,12,0,8,9,2] [] [] t204899 = true := by
  decide +kernel
def t204898 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204898_ok : checkTreeNode 12 85 15 [1,4,0,3,7,6,12,0,8,9,2] [14] [] t204898 = true := by
  decide +kernel
def t193834 : CertTree := (.conflictDup 5 7 8 10)
theorem t193834_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,13,10,12,7,2] [] [] t193834 = true := by
  decide +kernel
def t193833 : CertTree := (.conflictDup 0 4 8 11)
theorem t193833_ok : checkTreeNode 12 85 14 [1,4,13,3,8,6,0,10,12,7,2] [] [] t193833 = true := by
  decide +kernel
def t193832 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193832_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,0,10,12,7,2] [13] [] t193832 = true := by
  decide +kernel
def t193831 : CertTree := (.conflictDup 6 8 8 11)
theorem t193831_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,12,10,13,7,2] [] [] t193831 = true := by
  decide +kernel
def t193830 : CertTree := (.conflictDup 1 5 5 8)
theorem t193830_ok : checkTreeNode 12 85 14 [1,4,13,3,8,6,12,10,0,7,2] [] [] t193830 = true := by
  decide +kernel
def t193829 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193829_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,12,10,0,7,2] [13] [] t193829 = true := by
  decide +kernel
def t193828 : CertTree := (.advance 4 6 t204907)
theorem t193828_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,10,13,12,7,2] [] [] t193828 = true := by
  dsimp only [t193828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204907_ok]
  decide +kernel
def t193827 : CertTree := (.conflictDup 0 4 8 11)
theorem t193827_ok : checkTreeNode 12 85 14 [1,4,13,3,8,6,10,0,12,7,2] [] [] t193827 = true := by
  decide +kernel
def t193826 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193826_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,10,0,12,7,2] [13] [] t193826 = true := by
  decide +kernel
def t193825 : CertTree := (.conflictDup 6 8 8 11)
theorem t193825_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,10,12,13,7,2] [] [] t193825 = true := by
  decide +kernel
def t193824 : CertTree := (.conflictDup 1 5 5 8)
theorem t193824_ok : checkTreeNode 12 85 14 [1,4,13,3,8,6,10,12,0,7,2] [] [] t193824 = true := by
  decide +kernel
def t193823 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193823_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,10,12,0,7,2] [13] [] t193823 = true := by
  decide +kernel
def t193822 : CertTree := (.conflictDup 5 7 8 10)
theorem t193822_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,13,7,9,10,2] [] [] t193822 = true := by
  decide +kernel
def t193821 : CertTree := (.conflictDup 0 4 8 11)
theorem t193821_ok : checkTreeNode 12 85 14 [1,4,13,3,8,6,0,7,9,10,2] [] [] t193821 = true := by
  decide +kernel
def t193820 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193820_ok : checkTreeNode 12 85 14 [1,4,0,3,8,6,0,7,9,10,2] [13] [] t193820 = true := by
  decide +kernel
def t193819 : CertTree := (.branch false t204904 [(2,t204905),(7,t204906)])
theorem t193819_ok : checkTreeNode 12 85 14 [1,4,0,3,9,6,7,0,11,8,2] [] [] t193819 = true := by
  dsimp only [t193819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204904_ok,t204905_ok,t204906_ok]
  decide +kernel
def t193818 : CertTree := (.branch false t204901 [(2,t204902),(6,t204903)])
theorem t193818_ok : checkTreeNode 12 85 14 [1,4,0,3,7,6,0,12,8,9,2] [] [] t193818 = true := by
  dsimp only [t193818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204901_ok,t204902_ok,t204903_ok]
  decide +kernel
def t193817 : CertTree := (.branch false t204898 [(2,t204899),(7,t204900)])
theorem t193817_ok : checkTreeNode 12 85 14 [1,4,0,3,7,6,12,0,8,9,2] [] [] t193817 = true := by
  dsimp only [t193817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204898_ok,t204899_ok,t204900_ok]
  decide +kernel
def t171810 : CertTree := (.conflictDup 3 5 8 10)
theorem t171810_ok : checkTreeNode 12 85 13 [1,4,0,3,12,6,10,11,8,7,2] [] [] t171810 = true := by
  decide +kernel
def t171809 : CertTree := (.conflictDup 0 3 8 11)
theorem t171809_ok : checkTreeNode 12 85 13 [1,4,12,3,0,6,10,11,8,7,2] [] [] t171809 = true := by
  decide +kernel
def t171808 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171808_ok : checkTreeNode 12 85 13 [1,4,0,3,0,6,10,11,8,7,2] [12] [] t171808 = true := by
  decide +kernel
def t171807 : CertTree := (.conflictDup 4 7 7 10)
theorem t171807_ok : checkTreeNode 12 85 13 [1,4,0,3,11,6,10,8,12,7,2] [] [] t171807 = true := by
  decide +kernel
def t171806 : CertTree := (.conflictDup 1 3 5 7)
theorem t171806_ok : checkTreeNode 12 85 13 [1,4,12,3,11,6,10,8,0,7,2] [] [] t171806 = true := by
  decide +kernel
def t171805 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171805_ok : checkTreeNode 12 85 13 [1,4,0,3,11,6,10,8,0,7,2] [12] [] t171805 = true := by
  decide +kernel
def t171804 : CertTree := (.conflictDup 6 8 8 11)
theorem t171804_ok : checkTreeNode 12 85 13 [1,4,0,3,10,6,8,12,11,7,2] [] [] t171804 = true := by
  decide +kernel
def t171803 : CertTree := (.conflictDup 0 4 8 11)
theorem t171803_ok : checkTreeNode 12 85 13 [1,4,12,3,10,6,8,0,11,7,2] [] [] t171803 = true := by
  decide +kernel
def t171802 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171802_ok : checkTreeNode 12 85 13 [1,4,0,3,10,6,8,0,11,7,2] [12] [] t171802 = true := by
  decide +kernel
def t171801 : CertTree := (.branch false t193832 [(2,t193833),(6,t193834)])
theorem t171801_ok : checkTreeNode 12 85 13 [1,4,0,3,8,6,0,10,12,7,2] [] [] t171801 = true := by
  dsimp only [t171801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193832_ok,t193833_ok,t193834_ok]
  decide +kernel
def t171800 : CertTree := (.branch false t193829 [(2,t193830),(8,t193831)])
theorem t171800_ok : checkTreeNode 12 85 13 [1,4,0,3,8,6,12,10,0,7,2] [] [] t171800 = true := by
  dsimp only [t171800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193829_ok,t193830_ok,t193831_ok]
  decide +kernel
def t171799 : CertTree := (.conflictDup 0 3 3 6)
theorem t171799_ok : checkTreeNode 12 85 13 [1,4,12,3,8,6,0,10,0,7,2] [] [] t171799 = true := by
  decide +kernel
def t171798 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171798_ok : checkTreeNode 12 85 13 [1,4,0,3,8,6,0,10,0,7,2] [12] [] t171798 = true := by
  decide +kernel
def t171797 : CertTree := (.branch false t193826 [(2,t193827),(7,t193828)])
theorem t171797_ok : checkTreeNode 12 85 13 [1,4,0,3,8,6,10,0,12,7,2] [] [] t171797 = true := by
  dsimp only [t171797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193826_ok,t193827_ok,t193828_ok]
  decide +kernel
def t171796 : CertTree := (.branch false t193823 [(2,t193824),(8,t193825)])
theorem t171796_ok : checkTreeNode 12 85 13 [1,4,0,3,8,6,10,12,0,7,2] [] [] t171796 = true := by
  dsimp only [t171796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193823_ok,t193824_ok,t193825_ok]
  decide +kernel
def t171795 : CertTree := (.conflictDup 1 3 5 7)
theorem t171795_ok : checkTreeNode 12 85 13 [1,4,12,3,8,6,10,0,0,7,2] [] [] t171795 = true := by
  decide +kernel
def t171794 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t171794_ok : checkTreeNode 12 85 13 [1,4,0,3,8,6,10,0,0,7,2] [12] [] t171794 = true := by
  decide +kernel
def t171793 : CertTree := (.conflictDup 3 6 8 11)
theorem t171793_ok : checkTreeNode 12 85 13 [1,4,0,3,12,6,9,7,11,8,2] [] [] t171793 = true := by
  decide +kernel
def t171792 : CertTree := (.conflictDup 1 4 8 10)
theorem t171792_ok : checkTreeNode 12 85 13 [1,4,12,3,0,6,9,7,11,8,2] [] [] t171792 = true := by
  decide +kernel
def t171791 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171791_ok : checkTreeNode 12 85 13 [1,4,0,3,0,6,9,7,11,8,2] [12] [] t171791 = true := by
  decide +kernel
def t171790 : CertTree := (.conflictDup 5 8 8 11)
theorem t171790_ok : checkTreeNode 12 85 13 [1,4,0,3,11,6,9,7,12,8,2] [] [] t171790 = true := by
  decide +kernel
def t171789 : CertTree := (.conflictDup 1 3 6 8)
theorem t171789_ok : checkTreeNode 12 85 13 [1,4,12,3,11,6,9,7,0,8,2] [] [] t171789 = true := by
  decide +kernel
def t171788 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171788_ok : checkTreeNode 12 85 13 [1,4,0,3,11,6,9,7,0,8,2] [12] [] t171788 = true := by
  decide +kernel
def t171787 : CertTree := (.conflictDup 5 8 8 10)
theorem t171787_ok : checkTreeNode 12 85 13 [1,4,0,3,10,6,8,7,12,9,2] [] [] t171787 = true := by
  decide +kernel
def t171786 : CertTree := (.conflictDup 2 4 6 8)
theorem t171786_ok : checkTreeNode 12 85 13 [1,4,12,3,10,6,8,7,0,9,2] [] [] t171786 = true := by
  decide +kernel
def t171785 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171785_ok : checkTreeNode 12 85 13 [1,4,0,3,10,6,8,7,0,9,2] [12] [] t171785 = true := by
  decide +kernel
def t171784 : CertTree := (.branch false t193820 [(2,t193821),(6,t193822)])
theorem t171784_ok : checkTreeNode 12 85 13 [1,4,0,3,8,6,0,7,9,10,2] [] [] t171784 = true := by
  dsimp only [t171784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193820_ok,t193821_ok,t193822_ok]
  decide +kernel
def t171783 : CertTree := (.conflictDup 3 7 7 10)
theorem t171783_ok : checkTreeNode 12 85 13 [1,4,0,3,12,6,7,11,9,8,2] [] [] t171783 = true := by
  decide +kernel
def t171782 : CertTree := (.conflictDup 1 4 8 11)
theorem t171782_ok : checkTreeNode 12 85 13 [1,4,12,3,0,6,7,11,9,8,2] [] [] t171782 = true := by
  decide +kernel
def t171781 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171781_ok : checkTreeNode 12 85 13 [1,4,0,3,0,6,7,11,9,8,2] [12] [] t171781 = true := by
  decide +kernel
def t171780 : CertTree := (.conflictDup 3 6 8 11)
theorem t171780_ok : checkTreeNode 12 85 13 [1,4,0,3,12,6,7,9,11,8,2] [] [] t171780 = true := by
  decide +kernel
def t171779 : CertTree := (.conflictDup 1 4 8 10)
theorem t171779_ok : checkTreeNode 12 85 13 [1,4,12,3,0,6,7,9,11,8,2] [] [] t171779 = true := by
  decide +kernel
def t171778 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171778_ok : checkTreeNode 12 85 13 [1,4,0,3,0,6,7,9,11,8,2] [12] [] t171778 = true := by
  decide +kernel
def t171777 : CertTree := (.conflictDup 5 8 8 11)
theorem t171777_ok : checkTreeNode 12 85 13 [1,4,0,3,11,6,7,9,12,8,2] [] [] t171777 = true := by
  decide +kernel
def t171776 : CertTree := (.conflictDup 1 3 6 8)
theorem t171776_ok : checkTreeNode 12 85 13 [1,4,12,3,11,6,7,9,0,8,2] [] [] t171776 = true := by
  decide +kernel
def t171775 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171775_ok : checkTreeNode 12 85 13 [1,4,0,3,11,6,7,9,0,8,2] [12] [] t171775 = true := by
  decide +kernel
def t171774 : CertTree := (.advance 5 7 t193819)
theorem t171774_ok : checkTreeNode 12 85 13 [1,4,0,3,9,6,7,0,11,8,2] [] [] t171774 = true := by
  dsimp only [t171774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193819_ok]
  decide +kernel
def t171773 : CertTree := (.advance 4 6 t193818)
theorem t171773_ok : checkTreeNode 12 85 13 [1,4,0,3,7,6,0,12,8,9,2] [] [] t171773 = true := by
  dsimp only [t171773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193818_ok]
  decide +kernel
def t171772 : CertTree := (.advance 4 6 t193817)
theorem t171772_ok : checkTreeNode 12 85 13 [1,4,0,3,7,6,12,0,8,9,2] [] [] t171772 = true := by
  dsimp only [t171772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193817_ok]
  decide +kernel
def t171771 : CertTree := (.conflictDup 1 4 8 11)
theorem t171771_ok : checkTreeNode 12 85 13 [1,4,12,3,7,6,0,0,8,9,2] [] [] t171771 = true := by
  decide +kernel
def t171770 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t171770_ok : checkTreeNode 12 85 13 [1,4,0,3,7,6,0,0,8,9,2] [12] [] t171770 = true := by
  decide +kernel
def t137116 : CertTree := (.conflictDup 5 7 8 11)
theorem t137116_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,11,10,8,7,2] [] [] t137116 = true := by
  decide +kernel
def t137115 : CertTree := (.conflictDup 4 6 8 11)
theorem t137115_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,0,10,8,7,2] [] [] t137115 = true := by
  decide +kernel
def t137114 : CertTree := (.conflictDup 1 3 8 10)
theorem t137114_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,0,10,8,7,2] [] [] t137114 = true := by
  decide +kernel
def t137113 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137113_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,0,10,8,7,2] [11] [] t137113 = true := by
  decide +kernel
def t137112 : CertTree := (.branch false t171808 [(2,t171809),(4,t171810)])
theorem t137112_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,10,11,8,7,2] [] [] t137112 = true := by
  dsimp only [t137112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171808_ok,t171809_ok,t171810_ok]
  decide +kernel
def t137111 : CertTree := (.conflictDup 4 6 8 11)
theorem t137111_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,10,0,8,7,2] [] [] t137111 = true := by
  decide +kernel
def t137110 : CertTree := (.conflictDup 1 3 8 10)
theorem t137110_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,10,0,8,7,2] [] [] t137110 = true := by
  decide +kernel
def t137109 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137109_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,10,0,8,7,2] [11] [] t137109 = true := by
  decide +kernel
def t137108 : CertTree := (.conflictDup 3 6 7 9)
theorem t137108_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,0,11,8,7,2] [] [] t137108 = true := by
  decide +kernel
def t137107 : CertTree := (.conflictDup 5 7 8 11)
theorem t137107_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,11,0,8,7,2] [] [] t137107 = true := by
  decide +kernel
def t137106 : CertTree := (.conflictDup 1 3 8 10)
theorem t137106_ok : checkTreeNode 12 85 12 [1,4,11,3,10,6,0,0,8,7,2] [] [] t137106 = true := by
  decide +kernel
def t137105 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t137105_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,0,0,8,7,2] [11] [] t137105 = true := by
  decide +kernel
def t137104 : CertTree := (.conflictDup 6 8 8 11)
theorem t137104_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,11,8,10,7,2] [] [] t137104 = true := by
  decide +kernel
def t137103 : CertTree := (.conflictDup 4 6 8 10)
theorem t137103_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,0,8,10,7,2] [] [] t137103 = true := by
  decide +kernel
def t137102 : CertTree := (.conflictDup 0 4 8 11)
theorem t137102_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,0,8,10,7,2] [] [] t137102 = true := by
  decide +kernel
def t137101 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137101_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,0,8,10,7,2] [11] [] t137101 = true := by
  decide +kernel
def t137100 : CertTree := (.conflictDup 6 8 8 10)
theorem t137100_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,10,8,11,7,2] [] [] t137100 = true := by
  decide +kernel
def t137099 : CertTree := (.branch false t171805 [(2,t171806),(8,t171807)])
theorem t137099_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,10,8,0,7,2] [] [] t137099 = true := by
  dsimp only [t137099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171805_ok,t171806_ok,t171807_ok]
  decide +kernel
def t137098 : CertTree := (.conflictDup 1 4 6 8)
theorem t137098_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,10,8,0,7,2] [] [] t137098 = true := by
  decide +kernel
def t137097 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137097_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,10,8,0,7,2] [11] [] t137097 = true := by
  decide +kernel
def t137096 : CertTree := (.conflictDup 3 6 7 9)
theorem t137096_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,0,8,11,7,2] [] [] t137096 = true := by
  decide +kernel
def t137095 : CertTree := (.conflictDup 3 6 6 8)
theorem t137095_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,11,8,0,7,2] [] [] t137095 = true := by
  decide +kernel
def t137094 : CertTree := (.conflictDup 0 3 4 6)
theorem t137094_ok : checkTreeNode 12 85 12 [1,4,11,3,10,6,0,8,0,7,2] [] [] t137094 = true := by
  decide +kernel
def t137093 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137093_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,0,8,0,7,2] [11] [] t137093 = true := by
  decide +kernel
def t137092 : CertTree := (.conflictDup 6 8 8 11)
theorem t137092_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,8,11,10,7,2] [] [] t137092 = true := by
  decide +kernel
def t137091 : CertTree := (.conflictDup 4 6 8 10)
theorem t137091_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,8,0,10,7,2] [] [] t137091 = true := by
  decide +kernel
def t137090 : CertTree := (.conflictDup 0 4 8 11)
theorem t137090_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,8,0,10,7,2] [] [] t137090 = true := by
  decide +kernel
def t137089 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137089_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,8,0,10,7,2] [11] [] t137089 = true := by
  decide +kernel
def t137088 : CertTree := (.conflictDup 6 8 8 10)
theorem t137088_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,8,10,11,7,2] [] [] t137088 = true := by
  decide +kernel
def t137087 : CertTree := (.conflictDup 3 5 5 7)
theorem t137087_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,8,10,0,7,2] [] [] t137087 = true := by
  decide +kernel
def t137086 : CertTree := (.conflictDup 1 4 6 8)
theorem t137086_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,8,10,0,7,2] [] [] t137086 = true := by
  decide +kernel
def t137085 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137085_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,8,10,0,7,2] [11] [] t137085 = true := by
  decide +kernel
def t137084 : CertTree := (.branch false t171802 [(2,t171803),(7,t171804)])
theorem t137084_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,8,0,11,7,2] [] [] t137084 = true := by
  dsimp only [t137084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171802_ok,t171803_ok,t171804_ok]
  decide +kernel
def t137083 : CertTree := (.conflictDup 3 6 6 8)
theorem t137083_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,8,11,0,7,2] [] [] t137083 = true := by
  decide +kernel
def t137082 : CertTree := (.conflictDup 2 4 5 7)
theorem t137082_ok : checkTreeNode 12 85 12 [1,4,11,3,10,6,8,0,0,7,2] [] [] t137082 = true := by
  decide +kernel
def t137081 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137081_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,8,0,0,7,2] [11] [] t137081 = true := by
  decide +kernel
def t137080 : CertTree := (.branch false t171798 [(2,t171799),(6,t171800),(8,t171801)])
theorem t137080_ok : checkTreeNode 12 85 12 [1,4,0,3,8,6,0,10,0,7,2] [] [] t137080 = true := by
  dsimp only [t137080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171798_ok,t171799_ok,t171800_ok,t171801_ok]
  decide +kernel
def t137079 : CertTree := (.branch false t171794 [(2,t171795),(7,t171796),(8,t171797)])
theorem t137079_ok : checkTreeNode 12 85 12 [1,4,0,3,8,6,10,0,0,7,2] [] [] t137079 = true := by
  dsimp only [t137079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171794_ok,t171795_ok,t171796_ok,t171797_ok]
  decide +kernel
def t137078 : CertTree := (.conflictDup 5 7 8 11)
theorem t137078_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,11,9,7,8,2] [] [] t137078 = true := by
  decide +kernel
def t137077 : CertTree := (.conflictDup 4 6 8 11)
theorem t137077_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,0,9,7,8,2] [] [] t137077 = true := by
  decide +kernel
def t137076 : CertTree := (.conflictDup 1 3 8 10)
theorem t137076_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,0,9,7,8,2] [] [] t137076 = true := by
  decide +kernel
def t137075 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137075_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,0,9,7,8,2] [11] [] t137075 = true := by
  decide +kernel
def t137074 : CertTree := (.conflictDup 5 7 8 10)
theorem t137074_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,11,7,9,8,2] [] [] t137074 = true := by
  decide +kernel
def t137073 : CertTree := (.conflictDup 4 6 8 10)
theorem t137073_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,0,7,9,8,2] [] [] t137073 = true := by
  decide +kernel
def t137072 : CertTree := (.conflictDup 0 4 8 11)
theorem t137072_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,0,7,9,8,2] [] [] t137072 = true := by
  decide +kernel
def t137071 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137071_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,0,7,9,8,2] [11] [] t137071 = true := by
  decide +kernel
def t137070 : CertTree := (.branch false t171791 [(2,t171792),(4,t171793)])
theorem t137070_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,9,7,11,8,2] [] [] t137070 = true := by
  dsimp only [t137070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171791_ok,t171792_ok,t171793_ok]
  decide +kernel
def t137069 : CertTree := (.branch false t171788 [(2,t171789),(8,t171790)])
theorem t137069_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,9,7,0,8,2] [] [] t137069 = true := by
  dsimp only [t137069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171788_ok,t171789_ok,t171790_ok]
  decide +kernel
def t137068 : CertTree := (.conflictDup 0 3 6 8)
theorem t137068_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,9,7,0,8,2] [] [] t137068 = true := by
  decide +kernel
def t137067 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137067_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,9,7,0,8,2] [11] [] t137067 = true := by
  decide +kernel
def t137066 : CertTree := (.conflictDup 3 6 7 9)
theorem t137066_ok : checkTreeNode 12 85 12 [1,4,0,3,9,6,0,7,11,8,2] [] [] t137066 = true := by
  decide +kernel
def t137065 : CertTree := (.conflictDup 3 6 6 8)
theorem t137065_ok : checkTreeNode 12 85 12 [1,4,0,3,9,6,11,7,0,8,2] [] [] t137065 = true := by
  decide +kernel
def t137064 : CertTree := (.conflictDup 1 3 4 6)
theorem t137064_ok : checkTreeNode 12 85 12 [1,4,11,3,9,6,0,7,0,8,2] [] [] t137064 = true := by
  decide +kernel
def t137063 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137063_ok : checkTreeNode 12 85 12 [1,4,0,3,9,6,0,7,0,8,2] [11] [] t137063 = true := by
  decide +kernel
def t137062 : CertTree := (.branch false t171785 [(2,t171786),(8,t171787)])
theorem t137062_ok : checkTreeNode 12 85 12 [1,4,0,3,10,6,8,7,0,9,2] [] [] t137062 = true := by
  dsimp only [t137062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171785_ok,t171786_ok,t171787_ok]
  decide +kernel
def t137061 : CertTree := (.advance 9 11 t171784)
theorem t137061_ok : checkTreeNode 12 85 12 [1,4,0,3,8,6,0,7,9,10,2] [] [] t137061 = true := by
  dsimp only [t137061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171784_ok]
  decide +kernel
def t137060 : CertTree := (.branch false t171781 [(2,t171782),(4,t171783)])
theorem t137060_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,7,11,9,8,2] [] [] t137060 = true := by
  dsimp only [t137060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171781_ok,t171782_ok,t171783_ok]
  decide +kernel
def t137059 : CertTree := (.conflictDup 4 6 8 10)
theorem t137059_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,7,0,9,8,2] [] [] t137059 = true := by
  decide +kernel
def t137058 : CertTree := (.conflictDup 0 4 8 11)
theorem t137058_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,7,0,9,8,2] [] [] t137058 = true := by
  decide +kernel
def t137057 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137057_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,7,0,9,8,2] [11] [] t137057 = true := by
  decide +kernel
def t137056 : CertTree := (.branch false t171778 [(2,t171779),(4,t171780)])
theorem t137056_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,7,9,11,8,2] [] [] t137056 = true := by
  dsimp only [t137056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171778_ok,t171779_ok,t171780_ok]
  decide +kernel
def t137055 : CertTree := (.branch false t171775 [(2,t171776),(8,t171777)])
theorem t137055_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,7,9,0,8,2] [] [] t137055 = true := by
  dsimp only [t137055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171775_ok,t171776_ok,t171777_ok]
  decide +kernel
def t137054 : CertTree := (.conflictDup 0 3 6 8)
theorem t137054_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,7,9,0,8,2] [] [] t137054 = true := by
  decide +kernel
def t137053 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137053_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,7,9,0,8,2] [11] [] t137053 = true := by
  decide +kernel
def t137052 : CertTree := (.advance 3 5 t171774)
theorem t137052_ok : checkTreeNode 12 85 12 [1,4,0,3,9,6,7,0,11,8,2] [] [] t137052 = true := by
  dsimp only [t137052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171774_ok]
  decide +kernel
def t137051 : CertTree := (.conflictDup 3 6 6 8)
theorem t137051_ok : checkTreeNode 12 85 12 [1,4,0,3,9,6,7,11,0,8,2] [] [] t137051 = true := by
  decide +kernel
def t137050 : CertTree := (.conflictDup 1 3 4 6)
theorem t137050_ok : checkTreeNode 12 85 12 [1,4,11,3,9,6,7,0,0,8,2] [] [] t137050 = true := by
  decide +kernel
def t137049 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137049_ok : checkTreeNode 12 85 12 [1,4,0,3,9,6,7,0,0,8,2] [11] [] t137049 = true := by
  decide +kernel
def t137048 : CertTree := (.conflictDup 3 6 8 11)
theorem t137048_ok : checkTreeNode 12 85 12 [1,4,0,3,11,6,7,9,8,10,2] [] [] t137048 = true := by
  decide +kernel
def t137047 : CertTree := (.conflictDup 1 4 8 10)
theorem t137047_ok : checkTreeNode 12 85 12 [1,4,11,3,0,6,7,9,8,10,2] [] [] t137047 = true := by
  decide +kernel
def t137046 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t137046_ok : checkTreeNode 12 85 12 [1,4,0,3,0,6,7,9,8,10,2] [11] [] t137046 = true := by
  decide +kernel
def t137045 : CertTree := (.branch false t171770 [(2,t171771),(6,t171772),(7,t171773)])
theorem t137045_ok : checkTreeNode 12 85 12 [1,4,0,3,7,6,0,0,8,9,2] [] [] t137045 = true := by
  dsimp only [t137045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171770_ok,t171771_ok,t171772_ok,t171773_ok]
  decide +kernel
def t98640 : CertTree := (.branch false t137113 [(2,t137114),(4,t137115),(6,t137116)])
theorem t98640_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,0,10,8,7,2] [] [] t98640 = true := by
  dsimp only [t98640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137113_ok,t137114_ok,t137115_ok,t137116_ok]
  decide +kernel
def t98639 : CertTree := (.branch false t137109 [(2,t137110),(4,t137111),(7,t137112)])
theorem t98639_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,10,0,8,7,2] [] [] t98639 = true := by
  dsimp only [t98639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137109_ok,t137110_ok,t137111_ok,t137112_ok]
  decide +kernel
def t98638 : CertTree := (.branch false t137105 [(2,t137106),(6,t137107),(7,t137108)])
theorem t98638_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,0,0,8,7,2] [] [] t98638 = true := by
  dsimp only [t98638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137105_ok,t137106_ok,t137107_ok,t137108_ok]
  decide +kernel
def t98637 : CertTree := (.conflictDup 1 4 8 11)
theorem t98637_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,0,0,8,7,2] [] [] t98637 = true := by
  decide +kernel
def t98636 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t98636_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,0,0,8,7,2] [10] [] t98636 = true := by
  decide +kernel
def t98635 : CertTree := (.branch false t137101 [(2,t137102),(4,t137103),(6,t137104)])
theorem t98635_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,0,8,10,7,2] [] [] t98635 = true := by
  dsimp only [t98635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137101_ok,t137102_ok,t137103_ok,t137104_ok]
  decide +kernel
def t98634 : CertTree := (.branch false t137097 [(2,t137098),(4,t137099),(8,t137100)])
theorem t98634_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,10,8,0,7,2] [] [] t98634 = true := by
  dsimp only [t98634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137097_ok,t137098_ok,t137099_ok,t137100_ok]
  decide +kernel
def t98633 : CertTree := (.branch false t137093 [(2,t137094),(6,t137095),(8,t137096)])
theorem t98633_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,0,8,0,7,2] [] [] t98633 = true := by
  dsimp only [t98633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137093_ok,t137094_ok,t137095_ok,t137096_ok]
  decide +kernel
def t98632 : CertTree := (.dual 8 [(1,p 0x1725282241cc3462902946),(1,p 0xb9294111ce61a2948)] [])
theorem t98632_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,0,8,0,7,2] [] [] t98632 = true := by
  decide +kernel
def t98631 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98631_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,0,8,0,7,2] [10] [] t98631 = true := by
  decide +kernel
def t98630 : CertTree := (.branch false t137089 [(2,t137090),(4,t137091),(7,t137092)])
theorem t98630_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,0,10,7,2] [] [] t98630 = true := by
  dsimp only [t98630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137089_ok,t137090_ok,t137091_ok,t137092_ok]
  decide +kernel
def t98629 : CertTree := (.branch false t137085 [(2,t137086),(4,t137087),(8,t137088)])
theorem t98629_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,10,0,7,2] [] [] t98629 = true := by
  dsimp only [t98629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137085_ok,t137086_ok,t137087_ok,t137088_ok]
  decide +kernel
def t98628 : CertTree := (.branch false t137081 [(2,t137082),(7,t137083),(8,t137084)])
theorem t98628_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,8,0,0,7,2] [] [] t98628 = true := by
  dsimp only [t98628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137081_ok,t137082_ok,t137083_ok,t137084_ok]
  decide +kernel
def t98627 : CertTree := (.conflictDup 1 3 5 7)
theorem t98627_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,8,0,0,7,2] [] [] t98627 = true := by
  decide +kernel
def t98626 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98626_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,0,0,7,2] [10] [] t98626 = true := by
  decide +kernel
def t98625 : CertTree := (.conflictDup 3 6 8 10)
theorem t98625_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,0,0,10,7,2] [] [] t98625 = true := by
  decide +kernel
def t98624 : CertTree := (.advance 3 5 t137080)
theorem t98624_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,0,10,0,7,2] [] [] t98624 = true := by
  dsimp only [t98624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137080_ok]
  decide +kernel
def t98623 : CertTree := (.advance 3 5 t137079)
theorem t98623_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,10,0,0,7,2] [] [] t98623 = true := by
  dsimp only [t98623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137079_ok]
  decide +kernel
def t98622 : CertTree := (.conflictDup 1 3 4 6)
theorem t98622_ok : checkTreeNode 12 85 11 [1,4,10,3,8,6,0,0,0,7,2] [] [] t98622 = true := by
  decide +kernel
def t98621 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t98621_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,0,0,0,7,2] [10] [] t98621 = true := by
  decide +kernel
def t98620 : CertTree := (.branch false t137075 [(2,t137076),(4,t137077),(6,t137078)])
theorem t98620_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,0,9,7,8,2] [] [] t98620 = true := by
  dsimp only [t98620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137075_ok,t137076_ok,t137077_ok,t137078_ok]
  decide +kernel
def t98619 : CertTree := (.conflictDup 6 8 8 11)
theorem t98619_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,10,8,7,9,2] [] [] t98619 = true := by
  decide +kernel
def t98618 : CertTree := (.conflictDup 4 6 8 10)
theorem t98618_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,0,8,7,9,2] [] [] t98618 = true := by
  decide +kernel
def t98617 : CertTree := (.conflictDup 0 4 8 11)
theorem t98617_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,0,8,7,9,2] [] [] t98617 = true := by
  decide +kernel
def t98616 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98616_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,0,8,7,9,2] [10] [] t98616 = true := by
  decide +kernel
def t98615 : CertTree := (.conflictDup 6 8 8 11)
theorem t98615_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,10,7,9,2] [] [] t98615 = true := by
  decide +kernel
def t98614 : CertTree := (.conflictDup 4 6 8 10)
theorem t98614_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,8,0,7,9,2] [] [] t98614 = true := by
  decide +kernel
def t98613 : CertTree := (.conflictDup 0 4 8 11)
theorem t98613_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,8,0,7,9,2] [] [] t98613 = true := by
  decide +kernel
def t98612 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98612_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,0,7,9,2] [10] [] t98612 = true := by
  decide +kernel
def t98611 : CertTree := (.conflictDup 6 8 8 10)
theorem t98611_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,9,7,10,2] [] [] t98611 = true := by
  decide +kernel
def t98610 : CertTree := (.conflictDup 4 6 7 9)
theorem t98610_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,8,9,7,0,2] [] [] t98610 = true := by
  decide +kernel
def t98609 : CertTree := (.conflictDup 1 4 6 8)
theorem t98609_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,8,9,7,0,2] [] [] t98609 = true := by
  decide +kernel
def t98608 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98608_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,9,7,0,2] [10] [] t98608 = true := by
  decide +kernel
def t98607 : CertTree := (.conflictDup 3 5 9 11)
theorem t98607_ok : checkTreeNode 12 85 11 [1,4,0,3,9,6,8,0,7,10,2] [] [] t98607 = true := by
  decide +kernel
def t98606 : CertTree := (.conflictDup 3 6 6 8)
theorem t98606_ok : checkTreeNode 12 85 11 [1,4,0,3,9,6,8,10,7,0,2] [] [] t98606 = true := by
  decide +kernel
def t98605 : CertTree := (.conflictDup 1 3 5 7)
theorem t98605_ok : checkTreeNode 12 85 11 [1,4,10,3,9,6,8,0,7,0,2] [] [] t98605 = true := by
  decide +kernel
def t98604 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98604_ok : checkTreeNode 12 85 11 [1,4,0,3,9,6,8,0,7,0,2] [10] [] t98604 = true := by
  decide +kernel
def t98603 : CertTree := (.conflictDup 3 6 8 10)
theorem t98603_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,0,9,7,10,2] [] [] t98603 = true := by
  decide +kernel
def t98602 : CertTree := (.conflictDup 5 7 7 9)
theorem t98602_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,10,9,7,0,2] [] [] t98602 = true := by
  decide +kernel
def t98601 : CertTree := (.conflictDup 1 3 4 6)
theorem t98601_ok : checkTreeNode 12 85 11 [1,4,10,3,8,6,0,9,7,0,2] [] [] t98601 = true := by
  decide +kernel
def t98600 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98600_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,0,9,7,0,2] [10] [] t98600 = true := by
  decide +kernel
def t98599 : CertTree := (.conflictDup 3 6 8 10)
theorem t98599_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,9,0,7,10,2] [] [] t98599 = true := by
  decide +kernel
def t98598 : CertTree := (.conflictDup 3 6 7 9)
theorem t98598_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,9,10,7,0,2] [] [] t98598 = true := by
  decide +kernel
def t98597 : CertTree := (.conflictDup 0 3 5 7)
theorem t98597_ok : checkTreeNode 12 85 11 [1,4,10,3,8,6,9,0,7,0,2] [] [] t98597 = true := by
  decide +kernel
def t98596 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98596_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,9,0,7,0,2] [10] [] t98596 = true := by
  decide +kernel
def t98595 : CertTree := (.branch false t137071 [(2,t137072),(4,t137073),(6,t137074)])
theorem t98595_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,0,7,9,8,2] [] [] t98595 = true := by
  dsimp only [t98595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137071_ok,t137072_ok,t137073_ok,t137074_ok]
  decide +kernel
def t98594 : CertTree := (.branch false t137067 [(2,t137068),(4,t137069),(8,t137070)])
theorem t98594_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,9,7,0,8,2] [] [] t98594 = true := by
  dsimp only [t98594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137067_ok,t137068_ok,t137069_ok,t137070_ok]
  decide +kernel
def t98593 : CertTree := (.branch false t137063 [(2,t137064),(6,t137065),(8,t137066)])
theorem t98593_ok : checkTreeNode 12 85 11 [1,4,0,3,9,6,0,7,0,8,2] [] [] t98593 = true := by
  dsimp only [t98593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137063_ok,t137064_ok,t137065_ok,t137066_ok]
  decide +kernel
def t98592 : CertTree := (.conflictDup 6 8 8 10)
theorem t98592_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,10,7,8,9,2] [] [] t98592 = true := by
  decide +kernel
def t98591 : CertTree := (.conflictDup 3 6 8 11)
theorem t98591_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,0,7,8,9,2] [] [] t98591 = true := by
  decide +kernel
def t98590 : CertTree := (.conflictDup 1 4 8 10)
theorem t98590_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,0,7,8,9,2] [] [] t98590 = true := by
  decide +kernel
def t98589 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98589_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,0,7,8,9,2] [10] [] t98589 = true := by
  decide +kernel
def t98588 : CertTree := (.conflictDup 5 8 8 11)
theorem t98588_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,7,10,9,2] [] [] t98588 = true := by
  decide +kernel
def t98587 : CertTree := (.advance 9 11 t137062)
theorem t98587_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,8,7,0,9,2] [] [] t98587 = true := by
  dsimp only [t98587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137062_ok]
  decide +kernel
def t98586 : CertTree := (.conflictDup 0 3 6 8)
theorem t98586_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,8,7,0,9,2] [] [] t98586 = true := by
  decide +kernel
def t98585 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t98585_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,7,0,9,2] [10] [] t98585 = true := by
  decide +kernel
def t98584 : CertTree := (.conflictDup 5 8 8 11)
theorem t98584_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,7,9,10,2] [] [] t98584 = true := by
  decide +kernel
def t98583 : CertTree := (.conflictDup 4 6 7 9)
theorem t98583_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,8,7,9,0,2] [] [] t98583 = true := by
  decide +kernel
def t98582 : CertTree := (.conflictDup 0 3 6 8)
theorem t98582_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,8,7,9,0,2] [] [] t98582 = true := by
  decide +kernel
def t98581 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98581_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,8,7,9,0,2] [10] [] t98581 = true := by
  decide +kernel
def t98580 : CertTree := (.advance 3 5 t137061)
theorem t98580_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,0,7,9,10,2] [] [] t98580 = true := by
  dsimp only [t98580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137061_ok]
  decide +kernel
def t98579 : CertTree := (.conflictDup 5 7 7 9)
theorem t98579_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,10,7,9,0,2] [] [] t98579 = true := by
  decide +kernel
def t98578 : CertTree := (.conflictDup 1 3 4 6)
theorem t98578_ok : checkTreeNode 12 85 11 [1,4,10,3,8,6,0,7,9,0,2] [] [] t98578 = true := by
  decide +kernel
def t98577 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98577_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,0,7,9,0,2] [10] [] t98577 = true := by
  decide +kernel
def t98576 : CertTree := (.branch false t137057 [(2,t137058),(4,t137059),(7,t137060)])
theorem t98576_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,0,9,8,2] [] [] t98576 = true := by
  dsimp only [t98576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137057_ok,t137058_ok,t137059_ok,t137060_ok]
  decide +kernel
def t98575 : CertTree := (.branch false t137053 [(2,t137054),(4,t137055),(8,t137056)])
theorem t98575_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,9,0,8,2] [] [] t98575 = true := by
  dsimp only [t98575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137053_ok,t137054_ok,t137055_ok,t137056_ok]
  decide +kernel
def t98574 : CertTree := (.branch false t137049 [(2,t137050),(7,t137051),(8,t137052)])
theorem t98574_ok : checkTreeNode 12 85 11 [1,4,0,3,9,6,7,0,0,8,2] [] [] t98574 = true := by
  dsimp only [t98574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137049_ok,t137050_ok,t137051_ok,t137052_ok]
  decide +kernel
def t98573 : CertTree := (.conflictDup 6 8 8 10)
theorem t98573_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,10,8,9,2] [] [] t98573 = true := by
  decide +kernel
def t98572 : CertTree := (.conflictDup 3 6 8 11)
theorem t98572_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,7,0,8,9,2] [] [] t98572 = true := by
  decide +kernel
def t98571 : CertTree := (.conflictDup 1 4 8 10)
theorem t98571_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,7,0,8,9,2] [] [] t98571 = true := by
  decide +kernel
def t98570 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98570_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,0,8,9,2] [10] [] t98570 = true := by
  decide +kernel
def t98569 : CertTree := (.branch false t137046 [(2,t137047),(4,t137048)])
theorem t98569_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,9,8,10,2] [] [] t98569 = true := by
  dsimp only [t98569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137046_ok,t137047_ok,t137048_ok]
  decide +kernel
def t98568 : CertTree := (.conflictDup 4 6 6 8)
theorem t98568_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,7,9,8,0,2] [] [] t98568 = true := by
  decide +kernel
def t98567 : CertTree := (.conflictDup 1 4 7 9)
theorem t98567_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,7,9,8,0,2] [] [] t98567 = true := by
  decide +kernel
def t98566 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98566_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,9,8,0,2] [10] [] t98566 = true := by
  decide +kernel
def t98565 : CertTree := (.conflictDup 3 5 9 11)
theorem t98565_ok : checkTreeNode 12 85 11 [1,4,0,3,9,6,7,0,8,10,2] [] [] t98565 = true := by
  decide +kernel
def t98564 : CertTree := (.conflictDup 3 6 7 9)
theorem t98564_ok : checkTreeNode 12 85 11 [1,4,0,3,9,6,7,10,8,0,2] [] [] t98564 = true := by
  decide +kernel
def t98563 : CertTree := (.conflictDup 2 4 5 7)
theorem t98563_ok : checkTreeNode 12 85 11 [1,4,10,3,9,6,7,0,8,0,2] [] [] t98563 = true := by
  decide +kernel
def t98562 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98562_ok : checkTreeNode 12 85 11 [1,4,0,3,9,6,7,0,8,0,2] [10] [] t98562 = true := by
  decide +kernel
def t98561 : CertTree := (.conflictDup 5 8 8 11)
theorem t98561_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,8,10,9,2] [] [] t98561 = true := by
  decide +kernel
def t98560 : CertTree := (.conflictDup 3 5 5 7)
theorem t98560_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,7,8,0,9,2] [] [] t98560 = true := by
  decide +kernel
def t98559 : CertTree := (.conflictDup 0 3 6 8)
theorem t98559_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,7,8,0,9,2] [] [] t98559 = true := by
  decide +kernel
def t98558 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t98558_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,8,0,9,2] [10] [] t98558 = true := by
  decide +kernel
def t98557 : CertTree := (.conflictDup 5 8 8 11)
theorem t98557_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,8,9,10,2] [] [] t98557 = true := by
  decide +kernel
def t98556 : CertTree := (.conflictDup 3 5 5 7)
theorem t98556_ok : checkTreeNode 12 85 11 [1,4,0,3,10,6,7,8,9,0,2] [] [] t98556 = true := by
  decide +kernel
def t98555 : CertTree := (.conflictDup 1 4 7 9)
theorem t98555_ok : checkTreeNode 12 85 11 [1,4,10,3,0,6,7,8,9,0,2] [] [] t98555 = true := by
  decide +kernel
def t98554 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98554_ok : checkTreeNode 12 85 11 [1,4,0,3,0,6,7,8,9,0,2] [10] [] t98554 = true := by
  decide +kernel
def t98553 : CertTree := (.conflictDup 4 7 8 11)
theorem t98553_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,7,0,9,10,2] [] [] t98553 = true := by
  decide +kernel
def t98552 : CertTree := (.conflictDup 3 6 6 8)
theorem t98552_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,7,10,9,0,2] [] [] t98552 = true := by
  decide +kernel
def t98551 : CertTree := (.conflictDup 2 4 5 7)
theorem t98551_ok : checkTreeNode 12 85 11 [1,4,10,3,8,6,7,0,9,0,2] [] [] t98551 = true := by
  decide +kernel
def t98550 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98550_ok : checkTreeNode 12 85 11 [1,4,0,3,8,6,7,0,9,0,2] [10] [] t98550 = true := by
  decide +kernel
def t98549 : CertTree := (.advance 9 11 t137045)
theorem t98549_ok : checkTreeNode 12 85 11 [1,4,0,3,7,6,0,0,8,9,2] [] [] t98549 = true := by
  dsimp only [t98549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137045_ok]
  decide +kernel
def t60748 : CertTree := (.branch false t98636 [(2,t98637),(4,t98638),(6,t98639),(7,t98640)])
theorem t60748_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,0,8,7,2] [] [] t60748 = true := by
  dsimp only [t60748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98636_ok,t98637_ok,t98638_ok,t98639_ok,t98640_ok]
  decide +kernel
def t60747 : CertTree := (.branch false t98631 [(2,t98632),(4,t98633),(6,t98634),(8,t98635)])
theorem t60747_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,8,0,7,2] [] [] t60747 = true := by
  dsimp only [t60747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98631_ok,t98632_ok,t98633_ok,t98634_ok,t98635_ok]
  decide +kernel
def t60746 : CertTree := (.branch false t98626 [(2,t98627),(4,t98628),(7,t98629),(8,t98630)])
theorem t60746_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,8,0,0,7,2] [] [] t60746 = true := by
  dsimp only [t60746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98626_ok,t98627_ok,t98628_ok,t98629_ok,t98630_ok]
  decide +kernel
def t60745 : CertTree := (.branch false t98621 [(2,t98622),(6,t98623),(7,t98624),(8,t98625)])
theorem t60745_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,0,0,0,7,2] [] [] t60745 = true := by
  dsimp only [t60745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98621_ok,t98622_ok,t98623_ok,t98624_ok,t98625_ok]
  decide +kernel
def t60744 : CertTree := (.advance 9 11 t98620)
theorem t60744_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,9,7,8,2] [] [] t60744 = true := by
  dsimp only [t60744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98620_ok]
  decide +kernel
def t60743 : CertTree := (.conflictDup 5 7 8 10)
theorem t60743_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,9,0,7,8,2] [] [] t60743 = true := by
  decide +kernel
def t60742 : CertTree := (.conflictDup 4 6 8 10)
theorem t60742_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,0,0,7,8,2] [] [] t60742 = true := by
  decide +kernel
def t60741 : CertTree := (.conflictDup 0 4 8 11)
theorem t60741_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,0,0,7,8,2] [] [] t60741 = true := by
  decide +kernel
def t60740 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t60740_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,0,7,8,2] [9] [] t60740 = true := by
  decide +kernel
def t60739 : CertTree := (.branch false t98616 [(2,t98617),(4,t98618),(6,t98619)])
theorem t60739_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,8,7,9,2] [] [] t60739 = true := by
  dsimp only [t60739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98616_ok,t98617_ok,t98618_ok,t98619_ok]
  decide +kernel
def t60738 : CertTree := (.conflictDup 5 7 7 9)
theorem t60738_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,9,8,7,0,2] [] [] t60738 = true := by
  decide +kernel
def t60737 : CertTree := (.conflictDup 4 6 7 9)
theorem t60737_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,0,8,7,0,2] [] [] t60737 = true := by
  decide +kernel
def t60736 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t60736_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,0,8,7,0,2] [] [] t60736 = true := by
  decide +kernel
def t60735 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t60735_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,8,7,0,2] [9] [] t60735 = true := by
  decide +kernel
def t60734 : CertTree := (.branch false t98612 [(2,t98613),(4,t98614),(7,t98615)])
theorem t60734_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,8,0,7,9,2] [] [] t60734 = true := by
  dsimp only [t60734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98612_ok,t98613_ok,t98614_ok,t98615_ok]
  decide +kernel
def t60733 : CertTree := (.branch false t98608 [(2,t98609),(4,t98610),(9,t98611)])
theorem t60733_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,8,9,7,0,2] [] [] t60733 = true := by
  dsimp only [t60733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98608_ok,t98609_ok,t98610_ok,t98611_ok]
  decide +kernel
def t60732 : CertTree := (.branch false t98604 [(2,t98605),(7,t98606),(9,t98607)])
theorem t60732_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,8,0,7,0,2] [] [] t60732 = true := by
  dsimp only [t60732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98604_ok,t98605_ok,t98606_ok,t98607_ok]
  decide +kernel
def t60731 : CertTree := (.conflictDup 0 3 5 7)
theorem t60731_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,8,0,7,0,2] [] [] t60731 = true := by
  decide +kernel
def t60730 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t60730_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,8,0,7,0,2] [9] [] t60730 = true := by
  decide +kernel
def t60729 : CertTree := (.conflictDup 3 5 9 11)
theorem t60729_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,0,0,7,9,2] [] [] t60729 = true := by
  decide +kernel
def t60728 : CertTree := (.branch false t98600 [(2,t98601),(6,t98602),(9,t98603)])
theorem t60728_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,0,9,7,0,2] [] [] t60728 = true := by
  dsimp only [t60728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98600_ok,t98601_ok,t98602_ok,t98603_ok]
  decide +kernel
def t60727 : CertTree := (.branch false t98596 [(2,t98597),(7,t98598),(9,t98599)])
theorem t60727_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,9,0,7,0,2] [] [] t60727 = true := by
  dsimp only [t60727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98596_ok,t98597_ok,t98598_ok,t98599_ok]
  decide +kernel
def t60726 : CertTree := (.conflictDup 0 3 4 6)
theorem t60726_ok : checkTreeNode 12 85 10 [1,4,9,3,8,6,0,0,7,0,2] [] [] t60726 = true := by
  decide +kernel
def t60725 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t60725_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,0,0,7,0,2] [9] [] t60725 = true := by
  decide +kernel
def t60724 : CertTree := (.advance 9 11 t98595)
theorem t60724_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,7,9,8,2] [] [] t60724 = true := by
  dsimp only [t60724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98595_ok]
  decide +kernel
def t60723 : CertTree := (.advance 9 11 t98594)
theorem t60723_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,9,7,0,8,2] [] [] t60723 = true := by
  dsimp only [t60723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98594_ok]
  decide +kernel
def t60722 : CertTree := (.advance 9 11 t98593)
theorem t60722_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,0,7,0,8,2] [] [] t60722 = true := by
  dsimp only [t60722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98593_ok]
  decide +kernel
def t60721 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t60721_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,0,7,0,8,2] [] [] t60721 = true := by
  decide +kernel
def t60720 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60720_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,7,0,8,2] [9] [] t60720 = true := by
  decide +kernel
def t60719 : CertTree := (.branch false t98589 [(2,t98590),(4,t98591),(6,t98592)])
theorem t60719_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,7,8,9,2] [] [] t60719 = true := by
  dsimp only [t60719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98589_ok,t98590_ok,t98591_ok,t98592_ok]
  decide +kernel
def t60718 : CertTree := (.conflictDup 5 7 7 9)
theorem t60718_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,9,7,8,0,2] [] [] t60718 = true := by
  decide +kernel
def t60717 : CertTree := (.conflictDup 4 6 7 9)
theorem t60717_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,0,7,8,0,2] [] [] t60717 = true := by
  decide +kernel
def t60716 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t60716_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,0,7,8,0,2] [] [] t60716 = true := by
  decide +kernel
def t60715 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t60715_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,0,7,8,0,2] [9] [] t60715 = true := by
  decide +kernel
def t60714 : CertTree := (.branch false t98585 [(2,t98586),(4,t98587),(8,t98588)])
theorem t60714_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,8,7,0,9,2] [] [] t60714 = true := by
  dsimp only [t60714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98585_ok,t98586_ok,t98587_ok,t98588_ok]
  decide +kernel
def t60713 : CertTree := (.branch false t98581 [(2,t98582),(4,t98583),(9,t98584)])
theorem t60713_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,8,7,9,0,2] [] [] t60713 = true := by
  dsimp only [t60713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98581_ok,t98582_ok,t98583_ok,t98584_ok]
  decide +kernel
def t60712 : CertTree := (.conflictDup 4 6 6 8)
theorem t60712_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,8,7,0,0,2] [] [] t60712 = true := by
  decide +kernel
def t60711 : CertTree := (.conflictDup 0 3 5 7)
theorem t60711_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,8,7,0,0,2] [] [] t60711 = true := by
  decide +kernel
def t60710 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t60710_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,8,7,0,0,2] [9] [] t60710 = true := by
  decide +kernel
def t60709 : CertTree := (.conflictDup 3 5 9 11)
theorem t60709_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,0,7,0,9,2] [] [] t60709 = true := by
  decide +kernel
def t60708 : CertTree := (.branch false t98577 [(2,t98578),(6,t98579),(9,t98580)])
theorem t60708_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,0,7,9,0,2] [] [] t60708 = true := by
  dsimp only [t60708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98577_ok,t98578_ok,t98579_ok,t98580_ok]
  decide +kernel
def t60707 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t60707_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,9,7,0,0,2] [] [] t60707 = true := by
  decide +kernel
def t60706 : CertTree := (.conflictDup 0 3 4 6)
theorem t60706_ok : checkTreeNode 12 85 10 [1,4,9,3,8,6,0,7,0,0,2] [] [] t60706 = true := by
  decide +kernel
def t60705 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t60705_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,0,7,0,0,2] [9] [] t60705 = true := by
  decide +kernel
def t60704 : CertTree := (.advance 9 11 t98576)
theorem t60704_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,0,9,8,2] [] [] t60704 = true := by
  dsimp only [t60704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98576_ok]
  decide +kernel
def t60703 : CertTree := (.advance 9 11 t98575)
theorem t60703_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,9,0,8,2] [] [] t60703 = true := by
  dsimp only [t60703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98575_ok]
  decide +kernel
def t60702 : CertTree := (.advance 9 11 t98574)
theorem t60702_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,7,0,0,8,2] [] [] t60702 = true := by
  dsimp only [t60702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98574_ok]
  decide +kernel
def t60701 : CertTree := (.conflictDup 1 3 5 7)
theorem t60701_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,7,0,0,8,2] [] [] t60701 = true := by
  decide +kernel
def t60700 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t60700_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,0,0,8,2] [9] [] t60700 = true := by
  decide +kernel
def t60699 : CertTree := (.branch false t98570 [(2,t98571),(4,t98572),(7,t98573)])
theorem t60699_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,0,8,9,2] [] [] t60699 = true := by
  dsimp only [t60699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98570_ok,t98571_ok,t98572_ok,t98573_ok]
  decide +kernel
def t60698 : CertTree := (.branch false t98566 [(2,t98567),(4,t98568),(9,t98569)])
theorem t60698_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,9,8,0,2] [] [] t60698 = true := by
  dsimp only [t60698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98566_ok,t98567_ok,t98568_ok,t98569_ok]
  decide +kernel
def t60697 : CertTree := (.branch false t98562 [(2,t98563),(7,t98564),(9,t98565)])
theorem t60697_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,7,0,8,0,2] [] [] t60697 = true := by
  dsimp only [t60697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98562_ok,t98563_ok,t98564_ok,t98565_ok]
  decide +kernel
def t60696 : CertTree := (.conflictDup 1 3 5 7)
theorem t60696_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,7,0,8,0,2] [] [] t60696 = true := by
  decide +kernel
def t60695 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t60695_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,0,8,0,2] [9] [] t60695 = true := by
  decide +kernel
def t60694 : CertTree := (.branch false t98558 [(2,t98559),(4,t98560),(8,t98561)])
theorem t60694_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,8,0,9,2] [] [] t60694 = true := by
  dsimp only [t60694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98558_ok,t98559_ok,t98560_ok,t98561_ok]
  decide +kernel
def t60693 : CertTree := (.branch false t98554 [(2,t98555),(4,t98556),(9,t98557)])
theorem t60693_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,8,9,0,2] [] [] t60693 = true := by
  dsimp only [t60693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98554_ok,t98555_ok,t98556_ok,t98557_ok]
  decide +kernel
def t60692 : CertTree := (.conflictDup 4 6 6 8)
theorem t60692_ok : checkTreeNode 12 85 10 [1,4,0,3,9,6,7,8,0,0,2] [] [] t60692 = true := by
  decide +kernel
def t60691 : CertTree := (.conflictDup 1 3 5 7)
theorem t60691_ok : checkTreeNode 12 85 10 [1,4,9,3,0,6,7,8,0,0,2] [] [] t60691 = true := by
  decide +kernel
def t60690 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t60690_ok : checkTreeNode 12 85 10 [1,4,0,3,0,6,7,8,0,0,2] [9] [] t60690 = true := by
  decide +kernel
def t60689 : CertTree := (.conflictDup 3 5 9 11)
theorem t60689_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,7,0,0,9,2] [] [] t60689 = true := by
  decide +kernel
def t60688 : CertTree := (.branch false t98550 [(2,t98551),(7,t98552),(9,t98553)])
theorem t60688_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,7,0,9,0,2] [] [] t60688 = true := by
  dsimp only [t60688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98550_ok,t98551_ok,t98552_ok,t98553_ok]
  decide +kernel
def t60687 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t60687_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,7,9,0,0,2] [] [] t60687 = true := by
  decide +kernel
def t60686 : CertTree := (.conflictDup 1 3 5 7)
theorem t60686_ok : checkTreeNode 12 85 10 [1,4,9,3,8,6,7,0,0,0,2] [] [] t60686 = true := by
  decide +kernel
def t60685 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t60685_ok : checkTreeNode 12 85 10 [1,4,0,3,8,6,7,0,0,0,2] [9] [] t60685 = true := by
  decide +kernel
def t60684 : CertTree := (.advance 3 5 t98549)
theorem t60684_ok : checkTreeNode 12 85 10 [1,4,0,3,7,6,0,0,8,9,2] [] [] t60684 = true := by
  dsimp only [t60684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98549_ok]
  decide +kernel
def t60683 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b92730939441c834618830c2),(416,p 0xb96a48b520a92730839441c834618830c2),(3750,p 0x5294)] [])
theorem t60683_ok : checkTreeNode 12 85 10 [1,4,0,3,7,6,0,9,8,0,2] [] [] t60683 = true := by
  decide +kernel
def t60682 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941442083c618830c2),(3846,p 0x5294)] [])
theorem t60682_ok : checkTreeNode 12 85 10 [1,4,0,3,7,6,9,0,8,0,2] [] [] t60682 = true := by
  decide +kernel
def t60681 : CertTree := (.conflictDup 1 3 4 6)
theorem t60681_ok : checkTreeNode 12 85 10 [1,4,9,3,7,6,0,0,8,0,2] [] [] t60681 = true := by
  decide +kernel
def t60680 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t60680_ok : checkTreeNode 12 85 10 [1,4,0,3,7,6,0,0,8,0,2] [9] [] t60680 = true := by
  decide +kernel
def t32259 : CertTree := (.advance 9 11 t60748)
theorem t32259_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,0,8,7,2] [] [] t32259 = true := by
  dsimp only [t32259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60748_ok]
  decide +kernel
def t32258 : CertTree := (.advance 9 11 t60747)
theorem t32258_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,8,0,7,2] [] [] t32258 = true := by
  dsimp only [t32258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60747_ok]
  decide +kernel
def t32257 : CertTree := (.advance 9 11 t60746)
theorem t32257_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,8,0,0,7,2] [] [] t32257 = true := by
  dsimp only [t32257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60746_ok]
  decide +kernel
def t32256 : CertTree := (.advance 9 11 t60745)
theorem t32256_ok : checkTreeNode 12 85 9 [1,4,0,3,8,6,0,0,0,7,2] [] [] t32256 = true := by
  dsimp only [t32256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60745_ok]
  decide +kernel
def t32255 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t32255_ok : checkTreeNode 12 85 9 [1,4,8,3,0,6,0,0,0,7,2] [] [] t32255 = true := by
  decide +kernel
def t32254 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t32254_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,0,0,7,2] [8] [] t32254 = true := by
  decide +kernel
def t32253 : CertTree := (.branch false t60740 [(2,t60741),(4,t60742),(6,t60743),(7,t60744)])
theorem t32253_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,0,7,8,2] [] [] t32253 = true := by
  dsimp only [t32253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60740_ok,t60741_ok,t60742_ok,t60743_ok,t60744_ok]
  decide +kernel
def t32252 : CertTree := (.branch false t60735 [(2,t60736),(4,t60737),(6,t60738),(9,t60739)])
theorem t32252_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,8,7,0,2] [] [] t32252 = true := by
  dsimp only [t32252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60735_ok,t60736_ok,t60737_ok,t60738_ok,t60739_ok]
  decide +kernel
def t32251 : CertTree := (.branch false t60730 [(2,t60731),(4,t60732),(7,t60733),(9,t60734)])
theorem t32251_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,8,0,7,0,2] [] [] t32251 = true := by
  dsimp only [t32251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60730_ok,t60731_ok,t60732_ok,t60733_ok,t60734_ok]
  decide +kernel
def t32250 : CertTree := (.branch false t60725 [(2,t60726),(6,t60727),(7,t60728),(9,t60729)])
theorem t32250_ok : checkTreeNode 12 85 9 [1,4,0,3,8,6,0,0,7,0,2] [] [] t32250 = true := by
  dsimp only [t32250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60725_ok,t60726_ok,t60727_ok,t60728_ok,t60729_ok]
  decide +kernel
def t32249 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t32249_ok : checkTreeNode 12 85 9 [1,4,8,3,0,6,0,0,7,0,2] [] [] t32249 = true := by
  decide +kernel
def t32248 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t32248_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,0,7,0,2] [8] [] t32248 = true := by
  decide +kernel
def t32247 : CertTree := (.branch false t60720 [(2,t60721),(4,t60722),(6,t60723),(8,t60724)])
theorem t32247_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,7,0,8,2] [] [] t32247 = true := by
  dsimp only [t32247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60720_ok,t60721_ok,t60722_ok,t60723_ok,t60724_ok]
  decide +kernel
def t32246 : CertTree := (.branch false t60715 [(2,t60716),(4,t60717),(6,t60718),(9,t60719)])
theorem t32246_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,7,8,0,2] [] [] t32246 = true := by
  dsimp only [t32246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60715_ok,t60716_ok,t60717_ok,t60718_ok,t60719_ok]
  decide +kernel
def t32245 : CertTree := (.branch false t60710 [(2,t60711),(4,t60712),(8,t60713),(9,t60714)])
theorem t32245_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,8,7,0,0,2] [] [] t32245 = true := by
  dsimp only [t32245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60710_ok,t60711_ok,t60712_ok,t60713_ok,t60714_ok]
  decide +kernel
def t32244 : CertTree := (.branch false t60705 [(2,t60706),(6,t60707),(8,t60708),(9,t60709)])
theorem t32244_ok : checkTreeNode 12 85 9 [1,4,0,3,8,6,0,7,0,0,2] [] [] t32244 = true := by
  dsimp only [t32244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60705_ok,t60706_ok,t60707_ok,t60708_ok,t60709_ok]
  decide +kernel
def t32243 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t32243_ok : checkTreeNode 12 85 9 [1,4,8,3,0,6,0,7,0,0,2] [] [] t32243 = true := by
  decide +kernel
def t32242 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t32242_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,7,0,0,2] [8] [] t32242 = true := by
  decide +kernel
def t32241 : CertTree := (.branch false t60700 [(2,t60701),(4,t60702),(7,t60703),(8,t60704)])
theorem t32241_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,7,0,0,8,2] [] [] t32241 = true := by
  dsimp only [t32241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60700_ok,t60701_ok,t60702_ok,t60703_ok,t60704_ok]
  decide +kernel
def t32240 : CertTree := (.branch false t60695 [(2,t60696),(4,t60697),(7,t60698),(9,t60699)])
theorem t32240_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,7,0,8,0,2] [] [] t32240 = true := by
  dsimp only [t32240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60695_ok,t60696_ok,t60697_ok,t60698_ok,t60699_ok]
  decide +kernel
def t32239 : CertTree := (.branch false t60690 [(2,t60691),(4,t60692),(8,t60693),(9,t60694)])
theorem t32239_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,7,8,0,0,2] [] [] t32239 = true := by
  dsimp only [t32239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60690_ok,t60691_ok,t60692_ok,t60693_ok,t60694_ok]
  decide +kernel
def t32238 : CertTree := (.branch false t60685 [(2,t60686),(7,t60687),(8,t60688),(9,t60689)])
theorem t32238_ok : checkTreeNode 12 85 9 [1,4,0,3,8,6,7,0,0,0,2] [] [] t32238 = true := by
  dsimp only [t32238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60685_ok,t60686_ok,t60687_ok,t60688_ok,t60689_ok]
  decide +kernel
def t32237 : CertTree := (.conflictDup 0 3 5 7)
theorem t32237_ok : checkTreeNode 12 85 9 [1,4,8,3,0,6,7,0,0,0,2] [] [] t32237 = true := by
  decide +kernel
def t32236 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t32236_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,7,0,0,0,2] [8] [] t32236 = true := by
  decide +kernel
def t32235 : CertTree := (.conflictDup 3 5 9 11)
theorem t32235_ok : checkTreeNode 12 85 9 [1,4,0,3,7,6,0,0,0,8,2] [] [] t32235 = true := by
  decide +kernel
def t32234 : CertTree := (.branch false t60680 [(2,t60681),(6,t60682),(7,t60683),(9,t60684)])
theorem t32234_ok : checkTreeNode 12 85 9 [1,4,0,3,7,6,0,0,8,0,2] [] [] t32234 = true := by
  dsimp only [t32234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60680_ok,t60681_ok,t60682_ok,t60683_ok,t60684_ok]
  decide +kernel
def t32233 : CertTree := (.dual 9999 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t32233_ok : checkTreeNode 12 85 9 [1,4,0,3,7,6,0,8,0,0,2] [] [] t32233 = true := by
  decide +kernel
def t32232 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32232_ok : checkTreeNode 12 85 9 [1,4,0,3,7,6,8,0,0,0,2] [] [] t32232 = true := by
  decide +kernel
def t32231 : CertTree := (.conflictDup 0 3 4 6)
theorem t32231_ok : checkTreeNode 12 85 9 [1,4,8,3,7,6,0,0,0,0,2] [] [] t32231 = true := by
  decide +kernel
def t32230 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t32230_ok : checkTreeNode 12 85 9 [1,4,0,3,7,6,0,0,0,0,2] [8] [] t32230 = true := by
  decide +kernel
def t16158 : CertTree := (.branch false t32254 [(2,t32255),(4,t32256),(6,t32257),(7,t32258),(8,t32259)])
theorem t16158_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,0,0,0,7,2] [] [] t16158 = true := by
  dsimp only [t16158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32254_ok,t32255_ok,t32256_ok,t32257_ok,t32258_ok,t32259_ok]
  decide +kernel
def t16157 : CertTree := (.branch false t32248 [(2,t32249),(4,t32250),(6,t32251),(7,t32252),(9,t32253)])
theorem t16157_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,0,0,7,0,2] [] [] t16157 = true := by
  dsimp only [t16157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32248_ok,t32249_ok,t32250_ok,t32251_ok,t32252_ok,t32253_ok]
  decide +kernel
def t16156 : CertTree := (.branch false t32242 [(2,t32243),(4,t32244),(6,t32245),(8,t32246),(9,t32247)])
theorem t16156_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,0,7,0,0,2] [] [] t16156 = true := by
  dsimp only [t16156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32242_ok,t32243_ok,t32244_ok,t32245_ok,t32246_ok,t32247_ok]
  decide +kernel
def t16155 : CertTree := (.branch false t32236 [(2,t32237),(4,t32238),(7,t32239),(8,t32240),(9,t32241)])
theorem t16155_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,7,0,0,0,2] [] [] t16155 = true := by
  dsimp only [t16155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32236_ok,t32237_ok,t32238_ok,t32239_ok,t32240_ok,t32241_ok]
  decide +kernel
def t16154 : CertTree := (.branch false t32230 [(2,t32231),(6,t32232),(7,t32233),(8,t32234),(9,t32235)])
theorem t16154_ok : checkTreeNode 12 85 8 [1,4,0,3,7,6,0,0,0,0,2] [] [] t16154 = true := by
  dsimp only [t16154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32230_ok,t32231_ok,t32232_ok,t32233_ok,t32234_ok,t32235_ok]
  decide +kernel
def t16153 : CertTree := (.dual 8 [(1,p 0xbae9a641cc3462902946),(1,p 0x5d74511ce61a2948)] [])
theorem t16153_ok : checkTreeNode 12 85 8 [1,4,7,3,0,6,0,0,0,0,2] [] [] t16153 = true := by
  decide +kernel
def t16152 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t16152_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,0,0,0,0,2] [7] [] t16152 = true := by
  decide +kernel
def t7442 : CertTree := (.branch false t16152 [(2,t16153),(4,t16154),(6,t16155),(7,t16156),(8,t16157),(9,t16158)])
theorem t7442_ok : checkTreeNode 12 85 7 [1,4,0,3,0,6,0,0,0,0,2] [] [] t7442 = true := by
  dsimp only [t7442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16152_ok,t16153_ok,t16154_ok,t16155_ok,t16156_ok,t16157_ok,t16158_ok]
  decide +kernel
end Pure12L85
