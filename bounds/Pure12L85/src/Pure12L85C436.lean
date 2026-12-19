import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201669 : CertTree := (.conflictDup 6 8 8 11)
theorem t201669_ok : checkTreeNode 12 85 15 [1,2,0,10,9,8,4,14,7,6,5] [] [] t201669 = true := by
  decide +kernel
def t201668 : CertTree := (.conflictDup 0 3 4 6)
theorem t201668_ok : checkTreeNode 12 85 15 [1,2,14,10,9,8,4,0,7,6,5] [] [] t201668 = true := by
  decide +kernel
def t201667 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201667_ok : checkTreeNode 12 85 15 [1,2,0,10,9,8,4,0,7,6,5] [14] [] t201667 = true := by
  decide +kernel
def t201666 : CertTree := (.conflictDup 4 7 8 10)
theorem t201666_ok : checkTreeNode 12 85 15 [1,2,0,10,7,9,4,8,14,6,5] [] [] t201666 = true := by
  decide +kernel
def t201665 : CertTree := (.conflictDup 1 3 4 6)
theorem t201665_ok : checkTreeNode 12 85 15 [1,2,14,10,7,9,4,8,0,6,5] [] [] t201665 = true := by
  decide +kernel
def t201664 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201664_ok : checkTreeNode 12 85 15 [1,2,0,10,7,9,4,8,0,6,5] [14] [] t201664 = true := by
  decide +kernel
def t201663 : CertTree := (.conflictDup 3 6 8 11)
theorem t201663_ok : checkTreeNode 12 85 15 [1,2,0,10,7,8,4,9,14,6,5] [] [] t201663 = true := by
  decide +kernel
def t201662 : CertTree := (.conflictDup 0 3 3 5)
theorem t201662_ok : checkTreeNode 12 85 15 [1,2,14,10,7,8,4,9,0,6,5] [] [] t201662 = true := by
  decide +kernel
def t201661 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201661_ok : checkTreeNode 12 85 15 [1,2,0,10,7,8,4,9,0,6,5] [14] [] t201661 = true := by
  decide +kernel
def t201660 : CertTree := (.conflictDup 3 6 6 9)
theorem t201660_ok : checkTreeNode 12 85 15 [1,2,0,7,10,9,4,8,14,6,5] [] [] t201660 = true := by
  decide +kernel
def t201659 : CertTree := (.conflictDup 2 4 5 8)
theorem t201659_ok : checkTreeNode 12 85 15 [1,2,14,7,10,9,4,8,0,6,5] [] [] t201659 = true := by
  decide +kernel
def t201658 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201658_ok : checkTreeNode 12 85 15 [1,2,0,7,10,9,4,8,0,6,5] [14] [] t201658 = true := by
  decide +kernel
def t201657 : CertTree := (.conflictDup 3 6 8 11)
theorem t201657_ok : checkTreeNode 12 85 15 [1,2,0,7,10,8,4,9,14,6,5] [] [] t201657 = true := by
  decide +kernel
def t201656 : CertTree := (.conflictDup 2 4 5 8)
theorem t201656_ok : checkTreeNode 12 85 15 [1,2,14,7,10,8,4,9,0,6,5] [] [] t201656 = true := by
  decide +kernel
def t201655 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201655_ok : checkTreeNode 12 85 15 [1,2,0,7,10,8,4,9,0,6,5] [14] [] t201655 = true := by
  decide +kernel
def t186642 : CertTree := (.branch false t201667 [(2,t201668),(7,t201669)])
theorem t186642_ok : checkTreeNode 12 85 14 [1,2,0,10,9,8,4,0,7,6,5] [] [] t186642 = true := by
  dsimp only [t186642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201667_ok,t201668_ok,t201669_ok]
  decide +kernel
def t186641 : CertTree := (.branch false t201664 [(2,t201665),(8,t201666)])
theorem t186641_ok : checkTreeNode 12 85 14 [1,2,0,10,7,9,4,8,0,6,5] [] [] t186641 = true := by
  dsimp only [t186641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201664_ok,t201665_ok,t201666_ok]
  decide +kernel
def t186640 : CertTree := (.branch false t201661 [(2,t201662),(8,t201663)])
theorem t186640_ok : checkTreeNode 12 85 14 [1,2,0,10,7,8,4,9,0,6,5] [] [] t186640 = true := by
  dsimp only [t186640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201661_ok,t201662_ok,t201663_ok]
  decide +kernel
def t186639 : CertTree := (.conflictDup 3 6 8 11)
theorem t186639_ok : checkTreeNode 12 85 14 [1,2,0,9,7,8,4,10,13,6,5] [] [] t186639 = true := by
  decide +kernel
def t186638 : CertTree := (.conflictDup 2 4 5 8)
theorem t186638_ok : checkTreeNode 12 85 14 [1,2,13,9,7,8,4,10,0,6,5] [] [] t186638 = true := by
  decide +kernel
def t186637 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186637_ok : checkTreeNode 12 85 14 [1,2,0,9,7,8,4,10,0,6,5] [13] [] t186637 = true := by
  decide +kernel
def t186636 : CertTree := (.branch false t201658 [(2,t201659),(8,t201660)])
theorem t186636_ok : checkTreeNode 12 85 14 [1,2,0,7,10,9,4,8,0,6,5] [] [] t186636 = true := by
  dsimp only [t186636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201658_ok,t201659_ok,t201660_ok]
  decide +kernel
def t186635 : CertTree := (.conflictDup 4 7 7 9)
theorem t186635_ok : checkTreeNode 12 85 14 [1,2,0,7,10,8,4,13,9,6,5] [] [] t186635 = true := by
  decide +kernel
def t186634 : CertTree := (.conflictDup 2 4 8 11)
theorem t186634_ok : checkTreeNode 12 85 14 [1,2,13,7,10,8,4,0,9,6,5] [] [] t186634 = true := by
  decide +kernel
def t186633 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186633_ok : checkTreeNode 12 85 14 [1,2,0,7,10,8,4,0,9,6,5] [13] [] t186633 = true := by
  decide +kernel
def t186632 : CertTree := (.branch false t201655 [(2,t201656),(8,t201657)])
theorem t186632_ok : checkTreeNode 12 85 14 [1,2,0,7,10,8,4,9,0,6,5] [] [] t186632 = true := by
  dsimp only [t186632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201655_ok,t201656_ok,t201657_ok]
  decide +kernel
def t186631 : CertTree := (.conflictDup 3 6 8 11)
theorem t186631_ok : checkTreeNode 12 85 14 [1,2,0,7,9,8,4,10,13,6,5] [] [] t186631 = true := by
  decide +kernel
def t186630 : CertTree := (.conflictDup 1 4 5 8)
theorem t186630_ok : checkTreeNode 12 85 14 [1,2,13,7,9,8,4,10,0,6,5] [] [] t186630 = true := by
  decide +kernel
def t186629 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186629_ok : checkTreeNode 12 85 14 [1,2,0,7,9,8,4,10,0,6,5] [13] [] t186629 = true := by
  decide +kernel
def t157823 : CertTree := (.advance 8 10 t186642)
theorem t157823_ok : checkTreeNode 12 85 13 [1,2,0,10,9,8,4,0,7,6,5] [] [] t157823 = true := by
  dsimp only [t157823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186642_ok]
  decide +kernel
def t157822 : CertTree := (.conflictDup 4 6 7 9)
theorem t157822_ok : checkTreeNode 12 85 13 [1,2,0,8,9,10,4,12,7,6,5] [] [] t157822 = true := by
  decide +kernel
def t157821 : CertTree := (.conflictDup 1 3 5 7)
theorem t157821_ok : checkTreeNode 12 85 13 [1,2,12,8,9,10,4,0,7,6,5] [] [] t157821 = true := by
  decide +kernel
def t157820 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157820_ok : checkTreeNode 12 85 13 [1,2,0,8,9,10,4,0,7,6,5] [12] [] t157820 = true := by
  decide +kernel
def t157819 : CertTree := (.conflictDup 3 6 7 10)
theorem t157819_ok : checkTreeNode 12 85 13 [1,2,0,10,7,9,4,12,8,6,5] [] [] t157819 = true := by
  decide +kernel
def t157818 : CertTree := (.conflictDup 1 3 8 10)
theorem t157818_ok : checkTreeNode 12 85 13 [1,2,12,10,7,9,4,0,8,6,5] [] [] t157818 = true := by
  decide +kernel
def t157817 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157817_ok : checkTreeNode 12 85 13 [1,2,0,10,7,9,4,0,8,6,5] [12] [] t157817 = true := by
  decide +kernel
def t157816 : CertTree := (.advance 5 7 t186641)
theorem t157816_ok : checkTreeNode 12 85 13 [1,2,0,10,7,9,4,8,0,6,5] [] [] t157816 = true := by
  dsimp only [t157816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186641_ok]
  decide +kernel
def t157815 : CertTree := (.advance 6 8 t186640)
theorem t157815_ok : checkTreeNode 12 85 13 [1,2,0,10,7,8,4,9,0,6,5] [] [] t157815 = true := by
  dsimp only [t157815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186640_ok]
  decide +kernel
def t157814 : CertTree := (.branch false t186637 [(2,t186638),(8,t186639)])
theorem t157814_ok : checkTreeNode 12 85 13 [1,2,0,9,7,8,4,10,0,6,5] [] [] t157814 = true := by
  dsimp only [t157814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186637_ok,t186638_ok,t186639_ok]
  decide +kernel
def t157813 : CertTree := (.conflictDup 5 8 8 11)
theorem t157813_ok : checkTreeNode 12 85 13 [1,2,0,8,7,9,4,10,12,6,5] [] [] t157813 = true := by
  decide +kernel
def t157812 : CertTree := (.conflictDup 1 3 6 8)
theorem t157812_ok : checkTreeNode 12 85 13 [1,2,12,8,7,9,4,10,0,6,5] [] [] t157812 = true := by
  decide +kernel
def t157811 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157811_ok : checkTreeNode 12 85 13 [1,2,0,8,7,9,4,10,0,6,5] [12] [] t157811 = true := by
  decide +kernel
def t157810 : CertTree := (.advance 5 7 t186636)
theorem t157810_ok : checkTreeNode 12 85 13 [1,2,0,7,10,9,4,8,0,6,5] [] [] t157810 = true := by
  dsimp only [t157810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186636_ok]
  decide +kernel
def t157809 : CertTree := (.branch false t186633 [(2,t186634),(7,t186635)])
theorem t157809_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,4,0,9,6,5] [] [] t157809 = true := by
  dsimp only [t157809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186633_ok,t186634_ok,t186635_ok]
  decide +kernel
def t157808 : CertTree := (.advance 6 8 t186632)
theorem t157808_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,4,9,0,6,5] [] [] t157808 = true := by
  dsimp only [t157808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186632_ok]
  decide +kernel
def t157807 : CertTree := (.branch false t186629 [(2,t186630),(8,t186631)])
theorem t157807_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,4,10,0,6,5] [] [] t157807 = true := by
  dsimp only [t157807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186629_ok,t186630_ok,t186631_ok]
  decide +kernel
def t157806 : CertTree := (.conflictDup 5 8 8 11)
theorem t157806_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,4,10,12,6,5] [] [] t157806 = true := by
  decide +kernel
def t157805 : CertTree := (.conflictDup 1 3 6 8)
theorem t157805_ok : checkTreeNode 12 85 13 [1,2,12,7,8,9,4,10,0,6,5] [] [] t157805 = true := by
  decide +kernel
def t157804 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157804_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,4,10,0,6,5] [12] [] t157804 = true := by
  decide +kernel
def t117990 : CertTree := (.conflictDup 5 7 8 11)
theorem t117990_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,11,4,9,7,5] [] [] t117990 = true := by
  decide +kernel
def t117989 : CertTree := (.conflictDup 2 5 7 11)
theorem t117989_ok : checkTreeNode 12 85 12 [1,2,11,6,8,10,0,4,9,7,5] [] [] t117989 = true := by
  decide +kernel
def t117988 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t117988_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,4,9,7,5] [11] [] t117988 = true := by
  decide +kernel
def t117985 : CertTree := (.advance 5 7 t157823)
theorem t117985_ok : checkTreeNode 12 85 12 [1,2,0,10,9,8,4,0,7,6,5] [] [] t117985 = true := by
  dsimp only [t117985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157823_ok]
  decide +kernel
def t117984 : CertTree := (.branch false t157820 [(2,t157821),(7,t157822)])
theorem t117984_ok : checkTreeNode 12 85 12 [1,2,0,8,9,10,4,0,7,6,5] [] [] t117984 = true := by
  dsimp only [t117984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157820_ok,t157821_ok,t157822_ok]
  decide +kernel
def t117983 : CertTree := (.branch false t157817 [(2,t157818),(7,t157819)])
theorem t117983_ok : checkTreeNode 12 85 12 [1,2,0,10,7,9,4,0,8,6,5] [] [] t117983 = true := by
  dsimp only [t117983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157817_ok,t157818_ok,t157819_ok]
  decide +kernel
def t117982 : CertTree := (.advance 6 8 t157816)
theorem t117982_ok : checkTreeNode 12 85 12 [1,2,0,10,7,9,4,8,0,6,5] [] [] t117982 = true := by
  dsimp only [t117982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157816_ok]
  decide +kernel
def t117981 : CertTree := (.advance 5 7 t157815)
theorem t117981_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,4,9,0,6,5] [] [] t117981 = true := by
  dsimp only [t117981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157815_ok]
  decide +kernel
def t117980 : CertTree := (.advance 5 7 t157814)
theorem t117980_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,4,10,0,6,5] [] [] t117980 = true := by
  dsimp only [t117980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157814_ok]
  decide +kernel
def t117979 : CertTree := (.branch false t157811 [(2,t157812),(8,t157813)])
theorem t117979_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,4,10,0,6,5] [] [] t117979 = true := by
  dsimp only [t117979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157811_ok,t157812_ok,t157813_ok]
  decide +kernel
def t117978 : CertTree := (.advance 6 8 t157810)
theorem t117978_ok : checkTreeNode 12 85 12 [1,2,0,7,10,9,4,8,0,6,5] [] [] t117978 = true := by
  dsimp only [t117978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157810_ok]
  decide +kernel
def t117977 : CertTree := (.advance 5 7 t157809)
theorem t117977_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,4,0,9,6,5] [] [] t117977 = true := by
  dsimp only [t117977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157809_ok]
  decide +kernel
def t117976 : CertTree := (.advance 5 7 t157808)
theorem t117976_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,4,9,0,6,5] [] [] t117976 = true := by
  dsimp only [t117976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157808_ok]
  decide +kernel
def t117975 : CertTree := (.advance 5 7 t157807)
theorem t117975_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,4,10,0,6,5] [] [] t117975 = true := by
  dsimp only [t117975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157807_ok]
  decide +kernel
def t117974 : CertTree := (.branch false t157804 [(2,t157805),(8,t157806)])
theorem t117974_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,4,10,0,6,5] [] [] t117974 = true := by
  dsimp only [t117974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157804_ok,t157805_ok,t157806_ok]
  decide +kernel
def t80214 : CertTree := (.conflictDup 5 7 8 10)
theorem t80214_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,9,4,10,7,5] [] [] t80214 = true := by
  decide +kernel
def t80213 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80213_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,9,4,0,7,5] [] [] t80213 = true := by
  decide +kernel
def t80212 : CertTree := (.conflictDup 1 3 9 11)
theorem t80212_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,9,4,0,7,5] [] [] t80212 = true := by
  decide +kernel
def t80211 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80211_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,9,4,0,7,5] [10] [] t80211 = true := by
  decide +kernel
def t80210 : CertTree := (.conflictDup 4 6 8 10)
theorem t80210_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,4,10,7,5] [] [] t80210 = true := by
  decide +kernel
def t80209 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80209_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,10,4,0,7,5] [] [] t80209 = true := by
  decide +kernel
def t80208 : CertTree := (.conflictDup 1 3 9 11)
theorem t80208_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,0,4,0,7,5] [] [] t80208 = true := by
  decide +kernel
def t80207 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80207_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,4,0,7,5] [10] [] t80207 = true := by
  decide +kernel
def t80206 : CertTree := (.conflictDup 3 5 6 8)
theorem t80206_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,10,4,9,7,5] [] [] t80206 = true := by
  decide +kernel
def t80205 : CertTree := (.branch false t117988 [(2,t117989),(6,t117990)])
theorem t80205_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,0,4,9,7,5] [] [] t80205 = true := by
  dsimp only [t80205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117988_ok,t117989_ok,t117990_ok]
  decide +kernel
def t80204 : CertTree := (.conflictDup 1 3 9 11)
theorem t80204_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,0,4,9,7,5] [] [] t80204 = true := by
  decide +kernel
def t80203 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t80203_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,4,9,7,5] [10] [] t80203 = true := by
  decide +kernel
def t80202 : CertTree := (.conflictDup 4 6 8 10)
theorem t80202_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,4,10,7,5] [] [] t80202 = true := by
  decide +kernel
def t80201 : CertTree := (.conflictDup 3 5 6 8)
theorem t80201_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,10,4,0,7,5] [] [] t80201 = true := by
  decide +kernel
def t80200 : CertTree := (.conflictDup 1 3 9 11)
theorem t80200_ok : checkTreeNode 12 85 11 [1,2,10,6,8,9,0,4,0,7,5] [] [] t80200 = true := by
  decide +kernel
def t80199 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80199_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,4,0,7,5] [10] [] t80199 = true := by
  decide +kernel
def t80198 : CertTree := (.conflictDup 3 6 7 10)
theorem t80198_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,4,10,8,5] [] [] t80198 = true := by
  decide +kernel
def t80197 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80197_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,10,4,0,8,5] [] [] t80197 = true := by
  decide +kernel
def t80196 : CertTree := (.conflictDup 0 3 9 11)
theorem t80196_ok : checkTreeNode 12 85 11 [1,2,10,6,9,7,0,4,0,8,5] [] [] t80196 = true := by
  decide +kernel
def t80195 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80195_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,4,0,8,5] [10] [] t80195 = true := by
  decide +kernel
def t80126 : CertTree := (.conflictDup 4 6 7 9)
theorem t80126_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,4,10,7,6,5] [] [] t80126 = true := by
  decide +kernel
def t80125 : CertTree := (.advance 9 11 t117985)
theorem t80125_ok : checkTreeNode 12 85 11 [1,2,0,10,9,8,4,0,7,6,5] [] [] t80125 = true := by
  dsimp only [t80125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117985_ok]
  decide +kernel
def t80124 : CertTree := (.conflictDup 0 3 8 10)
theorem t80124_ok : checkTreeNode 12 85 11 [1,2,10,0,9,8,4,0,7,6,5] [] [] t80124 = true := by
  decide +kernel
def t80123 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80123_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,4,0,7,6,5] [10] [] t80123 = true := by
  decide +kernel
def t80122 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80122_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,4,10,7,6,5] [] [] t80122 = true := by
  decide +kernel
def t80121 : CertTree := (.conflictDup 4 6 8 11)
theorem t80121_ok : checkTreeNode 12 85 11 [1,2,0,9,10,8,4,0,7,6,5] [] [] t80121 = true := by
  decide +kernel
def t80120 : CertTree := (.conflictDup 0 3 8 10)
theorem t80120_ok : checkTreeNode 12 85 11 [1,2,10,9,0,8,4,0,7,6,5] [] [] t80120 = true := by
  decide +kernel
def t80119 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80119_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,4,0,7,6,5] [10] [] t80119 = true := by
  decide +kernel
def t80118 : CertTree := (.conflictDup 3 5 7 9)
theorem t80118_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,10,7,6,5] [] [] t80118 = true := by
  decide +kernel
def t80117 : CertTree := (.conflictDup 4 6 8 11)
theorem t80117_ok : checkTreeNode 12 85 11 [1,2,0,9,8,10,4,0,7,6,5] [] [] t80117 = true := by
  decide +kernel
def t80116 : CertTree := (.conflictDup 0 3 8 10)
theorem t80116_ok : checkTreeNode 12 85 11 [1,2,10,9,8,0,4,0,7,6,5] [] [] t80116 = true := by
  decide +kernel
def t80115 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80115_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,0,7,6,5] [10] [] t80115 = true := by
  decide +kernel
def t80114 : CertTree := (.conflictDup 3 5 7 9)
theorem t80114_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,10,7,6,5] [] [] t80114 = true := by
  decide +kernel
def t80113 : CertTree := (.advance 9 11 t117984)
theorem t80113_ok : checkTreeNode 12 85 11 [1,2,0,8,9,10,4,0,7,6,5] [] [] t80113 = true := by
  dsimp only [t80113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117984_ok]
  decide +kernel
def t80112 : CertTree := (.conflictDup 2 4 8 11)
theorem t80112_ok : checkTreeNode 12 85 11 [1,2,10,8,9,0,4,0,7,6,5] [] [] t80112 = true := by
  decide +kernel
def t80111 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80111_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,0,7,6,5] [10] [] t80111 = true := by
  decide +kernel
def t80110 : CertTree := (.conflictDup 6 8 8 10)
theorem t80110_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,4,10,8,6,5] [] [] t80110 = true := by
  decide +kernel
def t80109 : CertTree := (.advance 9 11 t117983)
theorem t80109_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,4,0,8,6,5] [] [] t80109 = true := by
  dsimp only [t80109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117983_ok]
  decide +kernel
def t80108 : CertTree := (.conflictDup 0 3 5 7)
theorem t80108_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,4,0,8,6,5] [] [] t80108 = true := by
  decide +kernel
def t80107 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80107_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,4,0,8,6,5] [10] [] t80107 = true := by
  decide +kernel
def t80106 : CertTree := (.conflictDup 6 8 8 10)
theorem t80106_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,4,10,8,6,5] [] [] t80106 = true := by
  decide +kernel
def t80105 : CertTree := (.conflictDup 5 7 8 10)
theorem t80105_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,4,0,8,6,5] [] [] t80105 = true := by
  decide +kernel
def t80104 : CertTree := (.conflictDup 2 4 8 11)
theorem t80104_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,4,0,8,6,5] [] [] t80104 = true := by
  decide +kernel
def t80103 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80103_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,4,0,8,6,5] [10] [] t80103 = true := by
  decide +kernel
def t80102 : CertTree := (.conflictDup 5 8 8 11)
theorem t80102_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,4,8,10,6,5] [] [] t80102 = true := by
  decide +kernel
def t80101 : CertTree := (.advance 9 11 t117982)
theorem t80101_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,4,8,0,6,5] [] [] t80101 = true := by
  dsimp only [t80101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117982_ok]
  decide +kernel
def t80100 : CertTree := (.conflictDup 1 3 6 8)
theorem t80100_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,4,8,0,6,5] [] [] t80100 = true := by
  decide +kernel
def t80099 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80099_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,4,8,0,6,5] [10] [] t80099 = true := by
  decide +kernel
def t80098 : CertTree := (.conflictDup 5 8 8 11)
theorem t80098_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,4,9,10,6,5] [] [] t80098 = true := by
  decide +kernel
def t80097 : CertTree := (.advance 9 11 t117981)
theorem t80097_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,4,9,0,6,5] [] [] t80097 = true := by
  dsimp only [t80097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117981_ok]
  decide +kernel
def t80096 : CertTree := (.conflictDup 0 3 6 8)
theorem t80096_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,4,9,0,6,5] [] [] t80096 = true := by
  decide +kernel
def t80095 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80095_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,4,9,0,6,5] [10] [] t80095 = true := by
  decide +kernel
def t80094 : CertTree := (.conflictDup 3 5 8 10)
theorem t80094_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,4,0,10,6,5] [] [] t80094 = true := by
  decide +kernel
def t80093 : CertTree := (.advance 9 11 t117980)
theorem t80093_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,4,10,0,6,5] [] [] t80093 = true := by
  dsimp only [t80093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117980_ok]
  decide +kernel
def t80092 : CertTree := (.conflictDup 1 3 5 7)
theorem t80092_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,4,0,0,6,5] [] [] t80092 = true := by
  decide +kernel
def t80091 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t80091_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,4,0,0,6,5] [10] [] t80091 = true := by
  decide +kernel
def t80090 : CertTree := (.conflictDup 4 6 8 10)
theorem t80090_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,4,0,10,6,5] [] [] t80090 = true := by
  decide +kernel
def t80089 : CertTree := (.advance 9 11 t117979)
theorem t80089_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,4,10,0,6,5] [] [] t80089 = true := by
  dsimp only [t80089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117979_ok]
  decide +kernel
def t80088 : CertTree := (.conflictDup 0 3 5 7)
theorem t80088_ok : checkTreeNode 12 85 11 [1,2,10,8,7,9,4,0,0,6,5] [] [] t80088 = true := by
  decide +kernel
def t80087 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t80087_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,4,0,0,6,5] [10] [] t80087 = true := by
  decide +kernel
def t80086 : CertTree := (.conflictDup 6 8 8 10)
theorem t80086_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,4,10,8,6,5] [] [] t80086 = true := by
  decide +kernel
def t80085 : CertTree := (.conflictDup 4 6 8 11)
theorem t80085_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,4,0,8,6,5] [] [] t80085 = true := by
  decide +kernel
def t80084 : CertTree := (.conflictDup 1 4 8 11)
theorem t80084_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,4,0,8,6,5] [] [] t80084 = true := by
  decide +kernel
def t80083 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80083_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,4,0,8,6,5] [10] [] t80083 = true := by
  decide +kernel
def t80082 : CertTree := (.conflictDup 6 8 8 10)
theorem t80082_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,4,10,8,6,5] [] [] t80082 = true := by
  decide +kernel
def t80081 : CertTree := (.conflictDup 4 6 8 11)
theorem t80081_ok : checkTreeNode 12 85 11 [1,2,0,7,9,10,4,0,8,6,5] [] [] t80081 = true := by
  decide +kernel
def t80080 : CertTree := (.conflictDup 1 4 8 11)
theorem t80080_ok : checkTreeNode 12 85 11 [1,2,10,7,9,0,4,0,8,6,5] [] [] t80080 = true := by
  decide +kernel
def t80079 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80079_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,4,0,8,6,5] [10] [] t80079 = true := by
  decide +kernel
def t80078 : CertTree := (.conflictDup 5 8 8 11)
theorem t80078_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,4,8,10,6,5] [] [] t80078 = true := by
  decide +kernel
def t80077 : CertTree := (.advance 9 11 t117978)
theorem t80077_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,4,8,0,6,5] [] [] t80077 = true := by
  dsimp only [t80077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117978_ok]
  decide +kernel
def t80076 : CertTree := (.conflictDup 1 3 6 8)
theorem t80076_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,4,8,0,6,5] [] [] t80076 = true := by
  decide +kernel
def t80075 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80075_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,4,8,0,6,5] [10] [] t80075 = true := by
  decide +kernel
def t80074 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t80074_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,10,9,6,5] [] [] t80074 = true := by
  decide +kernel
def t80073 : CertTree := (.advance 9 11 t117977)
theorem t80073_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,4,0,9,6,5] [] [] t80073 = true := by
  dsimp only [t80073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117977_ok]
  decide +kernel
def t80072 : CertTree := (.conflictDup 0 4 8 11)
theorem t80072_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,4,0,9,6,5] [] [] t80072 = true := by
  decide +kernel
def t80071 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80071_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,0,9,6,5] [10] [] t80071 = true := by
  decide +kernel
def t80070 : CertTree := (.conflictDup 5 8 8 11)
theorem t80070_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,9,10,6,5] [] [] t80070 = true := by
  decide +kernel
def t80069 : CertTree := (.advance 9 11 t117976)
theorem t80069_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,4,9,0,6,5] [] [] t80069 = true := by
  dsimp only [t80069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117976_ok]
  decide +kernel
def t80068 : CertTree := (.conflictDup 0 3 6 8)
theorem t80068_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,4,9,0,6,5] [] [] t80068 = true := by
  decide +kernel
def t80067 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80067_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,9,0,6,5] [10] [] t80067 = true := by
  decide +kernel
def t80066 : CertTree := (.conflictDup 4 7 8 11)
theorem t80066_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,4,0,10,6,5] [] [] t80066 = true := by
  decide +kernel
def t80065 : CertTree := (.advance 9 11 t117975)
theorem t80065_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,4,10,0,6,5] [] [] t80065 = true := by
  dsimp only [t80065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117975_ok]
  decide +kernel
def t80064 : CertTree := (.conflictDup 1 3 5 7)
theorem t80064_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,4,0,0,6,5] [] [] t80064 = true := by
  decide +kernel
def t80063 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t80063_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,4,0,0,6,5] [10] [] t80063 = true := by
  decide +kernel
def t80062 : CertTree := (.conflictDup 4 7 8 11)
theorem t80062_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,4,0,10,6,5] [] [] t80062 = true := by
  decide +kernel
def t80061 : CertTree := (.advance 9 11 t117974)
theorem t80061_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,4,10,0,6,5] [] [] t80061 = true := by
  dsimp only [t80061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117974_ok]
  decide +kernel
def t80060 : CertTree := (.conflictDup 0 3 5 7)
theorem t80060_ok : checkTreeNode 12 85 11 [1,2,10,7,8,9,4,0,0,6,5] [] [] t80060 = true := by
  decide +kernel
def t80059 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t80059_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,4,0,0,6,5] [10] [] t80059 = true := by
  decide +kernel
def t44366 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44366_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,4,9,7,5] [] [] t44366 = true := by
  decide +kernel
def t44365 : CertTree := (.branch false t80211 [(2,t80212),(4,t80213),(8,t80214)])
theorem t44365_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,9,4,0,7,5] [] [] t44365 = true := by
  dsimp only [t44365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80211_ok,t80212_ok,t80213_ok,t80214_ok]
  decide +kernel
def t44364 : CertTree := (.branch false t80207 [(2,t80208),(6,t80209),(8,t80210)])
theorem t44364_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,0,4,0,7,5] [] [] t44364 = true := by
  dsimp only [t44364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80207_ok,t80208_ok,t80209_ok,t80210_ok]
  decide +kernel
def t44363 : CertTree := (.conflictDup 0 3 9 11)
theorem t44363_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,0,4,0,7,5] [] [] t44363 = true := by
  decide +kernel
def t44362 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44362_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,4,0,7,5] [9] [] t44362 = true := by
  decide +kernel
def t44361 : CertTree := (.branch false t80203 [(2,t80204),(5,t80205),(6,t80206)])
theorem t44361_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,4,9,7,5] [] [] t44361 = true := by
  dsimp only [t44361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80203_ok,t80204_ok,t80205_ok,t80206_ok]
  decide +kernel
def t44360 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44360_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,9,4,0,7,5] [] [] t44360 = true := by
  decide +kernel
def t44359 : CertTree := (.branch false t80199 [(2,t80200),(6,t80201),(8,t80202)])
theorem t44359_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,0,4,0,7,5] [] [] t44359 = true := by
  dsimp only [t44359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80199_ok,t80200_ok,t80201_ok,t80202_ok]
  decide +kernel
def t44358 : CertTree := (.conflictDup 0 3 9 11)
theorem t44358_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,0,4,0,7,5] [] [] t44358 = true := by
  decide +kernel
def t44357 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44357_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,4,0,7,5] [9] [] t44357 = true := by
  decide +kernel
def t44356 : CertTree := (.conflictDup 7 9 9 11)
theorem t44356_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,4,9,8,5] [] [] t44356 = true := by
  decide +kernel
def t44355 : CertTree := (.conflictDup 6 8 9 11)
theorem t44355_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,9,4,0,8,5] [] [] t44355 = true := by
  decide +kernel
def t44354 : CertTree := (.branch false t80195 [(2,t80196),(6,t80197),(8,t80198)])
theorem t44354_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,0,4,0,8,5] [] [] t44354 = true := by
  dsimp only [t44354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80195_ok,t80196_ok,t80197_ok,t80198_ok]
  decide +kernel
def t44353 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e3148),(714,p 0x992941120e61a3148)] [])
theorem t44353_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,0,4,0,8,5] [] [] t44353 = true := by
  decide +kernel
def t44352 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44352_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,4,0,8,5] [9] [] t44352 = true := by
  decide +kernel
def t44291 : CertTree := (.conflictDup 6 8 8 10)
theorem t44291_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,4,9,7,6,5] [] [] t44291 = true := by
  decide +kernel
def t44290 : CertTree := (.branch false t80123 [(2,t80124),(3,t80125),(7,t80126)])
theorem t44290_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,4,0,7,6,5] [] [] t44290 = true := by
  dsimp only [t44290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80123_ok,t80124_ok,t80125_ok,t80126_ok]
  decide +kernel
def t44289 : CertTree := (.branch false t80119 [(2,t80120),(4,t80121),(7,t80122)])
theorem t44289_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,4,0,7,6,5] [] [] t44289 = true := by
  dsimp only [t44289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80119_ok,t80120_ok,t80121_ok,t80122_ok]
  decide +kernel
def t44288 : CertTree := (.conflictDup 1 3 9 11)
theorem t44288_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,4,0,7,6,5] [] [] t44288 = true := by
  decide +kernel
def t44287 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t44287_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,4,0,7,6,5] [9] [] t44287 = true := by
  decide +kernel
def t44286 : CertTree := (.conflictDup 6 8 8 10)
theorem t44286_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,9,7,6,5] [] [] t44286 = true := by
  decide +kernel
def t44285 : CertTree := (.conflictDup 5 7 8 10)
theorem t44285_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,4,0,7,6,5] [] [] t44285 = true := by
  decide +kernel
def t44284 : CertTree := (.branch false t80115 [(2,t80116),(5,t80117),(7,t80118)])
theorem t44284_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,4,0,7,6,5] [] [] t44284 = true := by
  dsimp only [t44284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80115_ok,t80116_ok,t80117_ok,t80118_ok]
  decide +kernel
def t44283 : CertTree := (.conflictDup 1 3 9 11)
theorem t44283_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,4,0,7,6,5] [] [] t44283 = true := by
  decide +kernel
def t44282 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44282_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,0,7,6,5] [9] [] t44282 = true := by
  decide +kernel
def t44281 : CertTree := (.conflictDup 6 8 8 10)
theorem t44281_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,9,7,6,5] [] [] t44281 = true := by
  decide +kernel
def t44280 : CertTree := (.conflictDup 5 7 8 10)
theorem t44280_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,4,0,7,6,5] [] [] t44280 = true := by
  decide +kernel
def t44279 : CertTree := (.branch false t80111 [(2,t80112),(5,t80113),(7,t80114)])
theorem t44279_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,4,0,7,6,5] [] [] t44279 = true := by
  dsimp only [t44279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80111_ok,t80112_ok,t80113_ok,t80114_ok]
  decide +kernel
def t44278 : CertTree := (.conflictDup 1 3 9 11)
theorem t44278_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,4,0,7,6,5] [] [] t44278 = true := by
  decide +kernel
def t44277 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44277_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,0,7,6,5] [9] [] t44277 = true := by
  decide +kernel
def t44276 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t44276_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,9,8,6,5] [] [] t44276 = true := by
  decide +kernel
def t44275 : CertTree := (.branch false t80107 [(2,t80108),(3,t80109),(7,t80110)])
theorem t44275_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,4,0,8,6,5] [] [] t44275 = true := by
  dsimp only [t44275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80107_ok,t80108_ok,t80109_ok,t80110_ok]
  decide +kernel
def t44274 : CertTree := (.branch false t80103 [(2,t80104),(5,t80105),(7,t80106)])
theorem t44274_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,4,0,8,6,5] [] [] t44274 = true := by
  dsimp only [t44274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80103_ok,t80104_ok,t80105_ok,t80106_ok]
  decide +kernel
def t44273 : CertTree := (.conflictDup 1 3 9 11)
theorem t44273_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,4,0,8,6,5] [] [] t44273 = true := by
  decide +kernel
def t44272 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44272_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,0,8,6,5] [9] [] t44272 = true := by
  decide +kernel
def t44271 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t44271_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,8,9,6,5] [] [] t44271 = true := by
  decide +kernel
def t44270 : CertTree := (.branch false t80099 [(2,t80100),(3,t80101),(8,t80102)])
theorem t44270_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,4,8,0,6,5] [] [] t44270 = true := by
  dsimp only [t44270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80099_ok,t80100_ok,t80101_ok,t80102_ok]
  decide +kernel
def t44269 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44269_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,4,8,0,6,5] [] [] t44269 = true := by
  decide +kernel
def t44268 : CertTree := (.conflictDup 1 3 9 11)
theorem t44268_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,4,8,0,6,5] [] [] t44268 = true := by
  decide +kernel
def t44267 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44267_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,8,0,6,5] [9] [] t44267 = true := by
  decide +kernel
def t44266 : CertTree := (.conflictDup 4 6 8 10)
theorem t44266_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,0,9,6,5] [] [] t44266 = true := by
  decide +kernel
def t44265 : CertTree := (.branch false t80095 [(2,t80096),(3,t80097),(8,t80098)])
theorem t44265_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,9,0,6,5] [] [] t44265 = true := by
  dsimp only [t44265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80095_ok,t80096_ok,t80097_ok,t80098_ok]
  decide +kernel
def t44264 : CertTree := (.branch false t80091 [(2,t80092),(7,t80093),(8,t80094)])
theorem t44264_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,4,0,0,6,5] [] [] t44264 = true := by
  dsimp only [t44264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80091_ok,t80092_ok,t80093_ok,t80094_ok]
  decide +kernel
def t44263 : CertTree := (.conflictDup 1 3 9 11)
theorem t44263_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,4,0,0,6,5] [] [] t44263 = true := by
  decide +kernel
def t44262 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t44262_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,0,0,6,5] [9] [] t44262 = true := by
  decide +kernel
def t44261 : CertTree := (.conflictDup 3 5 8 10)
theorem t44261_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,0,9,6,5] [] [] t44261 = true := by
  decide +kernel
def t44260 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44260_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,9,0,6,5] [] [] t44260 = true := by
  decide +kernel
def t44259 : CertTree := (.branch false t80087 [(2,t80088),(7,t80089),(8,t80090)])
theorem t44259_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,4,0,0,6,5] [] [] t44259 = true := by
  dsimp only [t44259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80087_ok,t80088_ok,t80089_ok,t80090_ok]
  decide +kernel
def t44258 : CertTree := (.conflictDup 1 3 9 11)
theorem t44258_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,4,0,0,6,5] [] [] t44258 = true := by
  decide +kernel
def t44257 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44257_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,0,0,6,5] [9] [] t44257 = true := by
  decide +kernel
def t44256 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t44256_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,9,8,6,5] [] [] t44256 = true := by
  decide +kernel
def t44255 : CertTree := (.branch false t80083 [(2,t80084),(4,t80085),(7,t80086)])
theorem t44255_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,4,0,8,6,5] [] [] t44255 = true := by
  dsimp only [t44255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80083_ok,t80084_ok,t80085_ok,t80086_ok]
  decide +kernel
def t44254 : CertTree := (.branch false t80079 [(2,t80080),(5,t80081),(7,t80082)])
theorem t44254_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,4,0,8,6,5] [] [] t44254 = true := by
  dsimp only [t44254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80079_ok,t80080_ok,t80081_ok,t80082_ok]
  decide +kernel
def t44253 : CertTree := (.conflictDup 1 3 9 11)
theorem t44253_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,4,0,8,6,5] [] [] t44253 = true := by
  decide +kernel
def t44252 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44252_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,0,8,6,5] [9] [] t44252 = true := by
  decide +kernel
def t44251 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t44251_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,8,9,6,5] [] [] t44251 = true := by
  decide +kernel
def t44250 : CertTree := (.branch false t80075 [(2,t80076),(4,t80077),(8,t80078)])
theorem t44250_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,4,8,0,6,5] [] [] t44250 = true := by
  dsimp only [t44250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80075_ok,t80076_ok,t80077_ok,t80078_ok]
  decide +kernel
def t44249 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44249_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,4,8,0,6,5] [] [] t44249 = true := by
  decide +kernel
def t44248 : CertTree := (.conflictDup 1 3 9 11)
theorem t44248_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,4,8,0,6,5] [] [] t44248 = true := by
  decide +kernel
def t44247 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44247_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,8,0,6,5] [9] [] t44247 = true := by
  decide +kernel
def t44246 : CertTree := (.branch false t80071 [(2,t80072),(4,t80073),(7,t80074)])
theorem t44246_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,0,9,6,5] [] [] t44246 = true := by
  dsimp only [t44246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80071_ok,t80072_ok,t80073_ok,t80074_ok]
  decide +kernel
def t44245 : CertTree := (.branch false t80067 [(2,t80068),(4,t80069),(8,t80070)])
theorem t44245_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,9,0,6,5] [] [] t44245 = true := by
  dsimp only [t44245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80067_ok,t80068_ok,t80069_ok,t80070_ok]
  decide +kernel
def t44244 : CertTree := (.branch false t80063 [(2,t80064),(7,t80065),(8,t80066)])
theorem t44244_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,4,0,0,6,5] [] [] t44244 = true := by
  dsimp only [t44244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80063_ok,t80064_ok,t80065_ok,t80066_ok]
  decide +kernel
def t44243 : CertTree := (.conflictDup 1 3 9 11)
theorem t44243_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,4,0,0,6,5] [] [] t44243 = true := by
  decide +kernel
def t44242 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44242_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,0,0,6,5] [9] [] t44242 = true := by
  decide +kernel
def t44241 : CertTree := (.conflictDup 3 5 8 10)
theorem t44241_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,0,9,6,5] [] [] t44241 = true := by
  decide +kernel
def t44240 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44240_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,9,0,6,5] [] [] t44240 = true := by
  decide +kernel
def t44239 : CertTree := (.branch false t80059 [(2,t80060),(7,t80061),(8,t80062)])
theorem t44239_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,4,0,0,6,5] [] [] t44239 = true := by
  dsimp only [t44239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80059_ok,t80060_ok,t80061_ok,t80062_ok]
  decide +kernel
def t44238 : CertTree := (.conflictDup 1 3 9 11)
theorem t44238_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,4,0,0,6,5] [] [] t44238 = true := by
  decide +kernel
def t44237 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44237_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,0,0,6,5] [9] [] t44237 = true := by
  decide +kernel
def t22436 : CertTree := (.conflictDup 7 9 9 11)
theorem t22436_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,4,8,7,5] [] [] t22436 = true := by
  decide +kernel
def t22435 : CertTree := (.conflictDup 6 8 9 11)
theorem t22435_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,4,0,7,5] [] [] t22435 = true := by
  decide +kernel
def t22434 : CertTree := (.branch false t44362 [(2,t44363),(4,t44364),(6,t44365),(8,t44366)])
theorem t22434_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,4,0,7,5] [] [] t22434 = true := by
  dsimp only [t22434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44362_ok,t44363_ok,t44364_ok,t44365_ok,t44366_ok]
  decide +kernel
def t22433 : CertTree := (.branch false t44357 [(2,t44358),(5,t44359),(6,t44360),(8,t44361)])
theorem t22433_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,4,0,7,5] [] [] t22433 = true := by
  dsimp only [t22433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44357_ok,t44358_ok,t44359_ok,t44360_ok,t44361_ok]
  decide +kernel
def t22432 : CertTree := (.dual 10000 [(64,p 0xb96941344f18a40c51852882942),(1019,p 0x2e5a504d13c62902946),(63,p 0x2e4a504d13c62902946),(128,p 0x1725282289e2948),(382,p 0x2d292279a2948),(446,p 0x94a479a314a),(382,p 0x79a294a)] [])
theorem t22432_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,4,0,7,5] [] [] t22432 = true := by
  decide +kernel
def t22431 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t22431_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,4,0,7,5] [8] [] t22431 = true := by
  decide +kernel
def t22430 : CertTree := (.branch false t44352 [(2,t44353),(4,t44354),(6,t44355),(8,t44356)])
theorem t22430_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,4,0,8,5] [] [] t22430 = true := by
  dsimp only [t22430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44352_ok,t44353_ok,t44354_ok,t44355_ok,t44356_ok]
  decide +kernel
def t22429 : CertTree := (.dual 4999 [(52,p 0x172d4916a41728e626414834618830c2),(52,p 0x172d4916a41524e622394834618830c2),(625,p 0x172d4916a41320e61e314824418820c2),(417,p 0xa528294a)] [])
theorem t22429_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,4,8,0,5] [] [] t22429 = true := by
  decide +kernel
def t22428 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22428_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,8,4,0,0,5] [] [] t22428 = true := by
  decide +kernel
def t22427 : CertTree := (.dual 10 [(1,p 0x175cb4a0a92730839439c834518828c2),(1,p 0x2a4a52)] [])
theorem t22427_ok : checkTreeNode 12 85 9 [1,2,0,6,8,7,0,4,0,0,5] [] [] t22427 = true := by
  decide +kernel
def t22426 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t22426_ok : checkTreeNode 12 85 9 [1,2,8,6,0,7,0,4,0,0,5] [] [] t22426 = true := by
  decide +kernel
def t22425 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t22425_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,4,0,0,5] [8] [] t22425 = true := by
  decide +kernel
def t22388 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t22388_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,8,7,6,5] [] [] t22388 = true := by
  decide +kernel
def t22387 : CertTree := (.branch false t44287 [(2,t44288),(3,t44289),(4,t44290),(7,t44291)])
theorem t22387_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,4,0,7,6,5] [] [] t22387 = true := by
  dsimp only [t22387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44287_ok,t44288_ok,t44289_ok,t44290_ok,t44291_ok]
  decide +kernel
def t22386 : CertTree := (.branch false t44282 [(2,t44283),(3,t44284),(5,t44285),(7,t44286)])
theorem t22386_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,4,0,7,6,5] [] [] t22386 = true := by
  dsimp only [t22386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44282_ok,t44283_ok,t44284_ok,t44285_ok,t44286_ok]
  decide +kernel
def t22385 : CertTree := (.branch false t44277 [(2,t44278),(4,t44279),(5,t44280),(7,t44281)])
theorem t22385_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,4,0,7,6,5] [] [] t22385 = true := by
  dsimp only [t22385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44277_ok,t44278_ok,t44279_ok,t44280_ok,t44281_ok]
  decide +kernel
def t22384 : CertTree := (.conflictDup 0 3 9 11)
theorem t22384_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,4,0,7,6,5] [] [] t22384 = true := by
  decide +kernel
def t22383 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22383_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,0,7,6,5] [8] [] t22383 = true := by
  decide +kernel
def t22382 : CertTree := (.branch false t44272 [(2,t44273),(3,t44274),(5,t44275),(7,t44276)])
theorem t22382_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,0,8,6,5] [] [] t22382 = true := by
  dsimp only [t22382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44272_ok,t44273_ok,t44274_ok,t44275_ok,t44276_ok]
  decide +kernel
def t22381 : CertTree := (.branch false t44267 [(2,t44268),(3,t44269),(5,t44270),(8,t44271)])
theorem t22381_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,8,0,6,5] [] [] t22381 = true := by
  dsimp only [t22381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44267_ok,t44268_ok,t44269_ok,t44270_ok,t44271_ok]
  decide +kernel
def t22380 : CertTree := (.branch false t44262 [(2,t44263),(3,t44264),(7,t44265),(8,t44266)])
theorem t22380_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,4,0,0,6,5] [] [] t22380 = true := by
  dsimp only [t22380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44262_ok,t44263_ok,t44264_ok,t44265_ok,t44266_ok]
  decide +kernel
def t22379 : CertTree := (.branch false t44257 [(2,t44258),(5,t44259),(7,t44260),(8,t44261)])
theorem t22379_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,4,0,0,6,5] [] [] t22379 = true := by
  dsimp only [t22379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44257_ok,t44258_ok,t44259_ok,t44260_ok,t44261_ok]
  decide +kernel
def t22378 : CertTree := (.conflictDup 0 3 9 11)
theorem t22378_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,4,0,0,6,5] [] [] t22378 = true := by
  decide +kernel
def t22377 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22377_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,0,0,6,5] [8] [] t22377 = true := by
  decide +kernel
def t22376 : CertTree := (.branch false t44252 [(2,t44253),(4,t44254),(5,t44255),(7,t44256)])
theorem t22376_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,0,8,6,5] [] [] t22376 = true := by
  dsimp only [t22376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44252_ok,t44253_ok,t44254_ok,t44255_ok,t44256_ok]
  decide +kernel
def t22375 : CertTree := (.branch false t44247 [(2,t44248),(4,t44249),(5,t44250),(8,t44251)])
theorem t22375_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,8,0,6,5] [] [] t22375 = true := by
  dsimp only [t22375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44247_ok,t44248_ok,t44249_ok,t44250_ok,t44251_ok]
  decide +kernel
def t22374 : CertTree := (.branch false t44242 [(2,t44243),(4,t44244),(7,t44245),(8,t44246)])
theorem t22374_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,4,0,0,6,5] [] [] t22374 = true := by
  dsimp only [t22374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44242_ok,t44243_ok,t44244_ok,t44245_ok,t44246_ok]
  decide +kernel
def t22373 : CertTree := (.branch false t44237 [(2,t44238),(5,t44239),(7,t44240),(8,t44241)])
theorem t22373_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,4,0,0,6,5] [] [] t22373 = true := by
  dsimp only [t22373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44237_ok,t44238_ok,t44239_ok,t44240_ok,t44241_ok]
  decide +kernel
def t22372 : CertTree := (.conflictDup 0 3 9 11)
theorem t22372_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,4,0,0,6,5] [] [] t22372 = true := by
  decide +kernel
def t22371 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t22371_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,0,0,6,5] [8] [] t22371 = true := by
  decide +kernel
def t10853 : CertTree := (.branch false t22431 [(2,t22432),(4,t22433),(5,t22434),(6,t22435),(8,t22436)])
theorem t10853_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,4,0,7,5] [] [] t10853 = true := by
  dsimp only [t10853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22431_ok,t22432_ok,t22433_ok,t22434_ok,t22435_ok,t22436_ok]
  decide +kernel
def t10852 : CertTree := (.dual 10000 [(333,p 0x2e5a922d482e9a239482c518828c2),(334,p 0x2e5a922d482a99e39482c518828c2),(666,p 0x2e5a922d482689a314824418820c2),(1000,p 0x294a1a294a)] [])
theorem t10852_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,4,7,0,5] [] [] t10852 = true := by
  decide +kernel
def t10851 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t10851_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,7,4,0,0,5] [] [] t10851 = true := by
  decide +kernel
def t10850 : CertTree := (.branch false t22425 [(2,t22426),(4,t22427),(6,t22428),(8,t22429),(9,t22430)])
theorem t10850_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,0,4,0,0,5] [] [] t10850 = true := by
  dsimp only [t10850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22425_ok,t22426_ok,t22427_ok,t22428_ok,t22429_ok,t22430_ok]
  decide +kernel
def t10849 : CertTree := (.dual 9999 [(833,p 0x2eb9694154c831439882c518828c2),(278,p 0x2eb96941344731431882c518828c2),(556,p 0x5494a4318c),(277,p 0xa528318c)] [])
theorem t10849_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,0,4,0,0,5] [] [] t10849 = true := by
  decide +kernel
def t10848 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t10848_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,0,4,0,0,5] [] [] t10848 = true := by
  decide +kernel
def t10847 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t10847_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,4,0,0,5] [7] [] t10847 = true := by
  decide +kernel
def t10825 : CertTree := (.branch false t22383 [(2,t22384),(3,t22385),(4,t22386),(5,t22387),(7,t22388)])
theorem t10825_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,7,6,5] [] [] t10825 = true := by
  dsimp only [t10825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22383_ok,t22384_ok,t22385_ok,t22386_ok,t22387_ok,t22388_ok]
  decide +kernel
def t10824 : CertTree := (.conflictDup 6 8 9 11)
theorem t10824_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,7,0,6,5] [] [] t10824 = true := by
  decide +kernel
def t10823 : CertTree := (.conflictDup 5 7 9 11)
theorem t10823_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,4,0,0,6,5] [] [] t10823 = true := by
  decide +kernel
def t10822 : CertTree := (.branch false t22377 [(2,t22378),(3,t22379),(5,t22380),(7,t22381),(8,t22382)])
theorem t10822_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,4,0,0,6,5] [] [] t10822 = true := by
  dsimp only [t10822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22377_ok,t22378_ok,t22379_ok,t22380_ok,t22381_ok,t22382_ok]
  decide +kernel
def t10821 : CertTree := (.branch false t22371 [(2,t22372),(4,t22373),(5,t22374),(7,t22375),(8,t22376)])
theorem t10821_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,4,0,0,6,5] [] [] t10821 = true := by
  dsimp only [t10821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22371_ok,t22372_ok,t22373_ok,t22374_ok,t22375_ok,t22376_ok]
  decide +kernel
def t10820 : CertTree := (.dual 9999 [(588,p 0x175ca41c89e58a41852082902),(1765,p 0x1544841c7962108),(1765,p 0x4c84206962108),(1764,p 0x6962108)] [])
theorem t10820_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,4,0,0,6,5] [] [] t10820 = true := by
  decide +kernel
def t10819 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t10819_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,0,6,5] [7] [] t10819 = true := by
  decide +kernel
def t4438 : CertTree := (.branch false t10847 [(2,t10848),(4,t10849),(5,t10850),(6,t10851),(8,t10852),(9,t10853)])
theorem t4438_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,0,4,0,0,5] [] [] t4438 = true := by
  dsimp only [t4438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10847_ok,t10848_ok,t10849_ok,t10850_ok,t10851_ok,t10852_ok,t10853_ok]
  decide +kernel
def t4437 : CertTree := (.dual 10003 [(244,p 0x5d72d28269a268a41852082902),(976,p 0x5d72d282689e68a41842082102),(243,p 0x5d325282279a2108),(732,p 0x1725291e6962108),(732,p 0xa52879a294a)] [])
theorem t4437_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,4,0,0,5] [] [] t4437 = true := by
  decide +kernel
def t4436 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t4436_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,4,0,0,5] [6] [] t4436 = true := by
  decide +kernel
def t4419 : CertTree := (.branch false t10819 [(2,t10820),(3,t10821),(4,t10822),(5,t10823),(7,t10824),(8,t10825)])
theorem t4419_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,0,6,5] [] [] t4419 = true := by
  dsimp only [t4419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10819_ok,t10820_ok,t10821_ok,t10822_ok,t10823_ok,t10824_ok,t10825_ok]
  decide +kernel
end Pure12L85
