import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229528 : CertTree := (.conflictDup 4 7 7 10)
theorem t229528_ok : checkTreeNode 11 72 17 [3,1,11,10,9,8,6,16,5,2] [13] [] t229528 = true := by
  decide +kernel
def t229527 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229527_ok : checkTreeNode 11 72 17 [3,1,11,10,9,8,6,0,5,2] [16,13] [] t229527 = true := by
  decide +kernel
def t227813 : CertTree := (.branch false t229527 [(7,t229528)])
theorem t227813_ok : checkTreeNode 11 72 16 [3,1,11,10,9,8,6,0,5,2] [13] [] t227813 = true := by
  dsimp only [t227813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229527_ok,t229528_ok]
  decide +kernel
def t227812 : CertTree := (.conflictDup 1 4 7 10)
theorem t227812_ok : checkTreeNode 11 72 16 [3,1,12,9,10,8,6,15,5,2] [11] [] t227812 = true := by
  decide +kernel
def t227811 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227811_ok : checkTreeNode 11 72 16 [3,1,12,9,10,8,6,0,5,2] [15,11] [] t227811 = true := by
  decide +kernel
def t224528 : CertTree := (.advance 0 3 t227813)
theorem t224528_ok : checkTreeNode 11 72 15 [3,1,11,10,9,8,6,0,5,2] [13] [] t224528 = true := by
  dsimp only [t224528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227813_ok]
  decide +kernel
def t224527 : CertTree := (.branch false t227811 [(7,t227812)])
theorem t224527_ok : checkTreeNode 11 72 15 [3,1,12,9,10,8,6,0,5,2] [11] [] t224527 = true := by
  dsimp only [t224527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227811_ok,t227812_ok]
  decide +kernel
def t224526 : CertTree := (.conflictDup 1 4 7 10)
theorem t224526_ok : checkTreeNode 11 72 15 [3,1,12,8,10,9,6,14,5,2] [11] [] t224526 = true := by
  decide +kernel
def t224525 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224525_ok : checkTreeNode 11 72 15 [3,1,12,8,10,9,6,0,5,2] [14,11] [] t224525 = true := by
  decide +kernel
def t224524 : CertTree := (.conflictDup 1 4 7 10)
theorem t224524_ok : checkTreeNode 11 72 15 [3,1,12,8,11,6,9,14,5,2] [10] [] t224524 = true := by
  decide +kernel
def t224523 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224523_ok : checkTreeNode 11 72 15 [3,1,12,8,11,6,9,0,5,2] [14,10] [] t224523 = true := by
  decide +kernel
def t217019 : CertTree := (.conflictDup 3 5 6 8)
theorem t217019_ok : checkTreeNode 11 72 14 [3,1,11,10,9,8,6,13,5,2] [] [] t217019 = true := by
  decide +kernel
def t217018 : CertTree := (.advance 5 7 t224528)
theorem t217018_ok : checkTreeNode 11 72 14 [3,1,11,10,9,8,6,0,5,2] [13] [] t217018 = true := by
  dsimp only [t217018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224528_ok]
  decide +kernel
def t217017 : CertTree := (.advance 5 7 t224527)
theorem t217017_ok : checkTreeNode 11 72 14 [3,1,12,9,10,8,6,0,5,2] [11] [] t217017 = true := by
  dsimp only [t217017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224527_ok]
  decide +kernel
def t217016 : CertTree := (.branch false t224525 [(7,t224526)])
theorem t217016_ok : checkTreeNode 11 72 14 [3,1,12,8,10,9,6,0,5,2] [11] [] t217016 = true := by
  dsimp only [t217016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224525_ok,t224526_ok]
  decide +kernel
def t217015 : CertTree := (.conflictDup 3 5 7 10)
theorem t217015_ok : checkTreeNode 11 72 14 [3,1,10,8,12,9,6,13,5,2] [] [] t217015 = true := by
  decide +kernel
def t217014 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t217014_ok : checkTreeNode 11 72 14 [3,1,10,8,12,9,6,0,5,2] [13] [] t217014 = true := by
  decide +kernel
def t217013 : CertTree := (.conflictDup 0 3 7 9)
theorem t217013_ok : checkTreeNode 11 72 14 [3,1,13,10,8,6,9,12,5,2] [11] [] t217013 = true := by
  decide +kernel
def t217012 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217012_ok : checkTreeNode 11 72 14 [3,1,0,10,8,6,9,12,5,2] [13,11] [] t217012 = true := by
  decide +kernel
def t217011 : CertTree := (.conflictDup 0 3 7 9)
theorem t217011_ok : checkTreeNode 11 72 14 [3,1,13,8,10,6,9,12,5,2] [11] [] t217011 = true := by
  decide +kernel
def t217010 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217010_ok : checkTreeNode 11 72 14 [3,1,0,8,10,6,9,12,5,2] [13,11] [] t217010 = true := by
  decide +kernel
def t217009 : CertTree := (.branch false t224523 [(7,t224524)])
theorem t217009_ok : checkTreeNode 11 72 14 [3,1,12,8,11,6,9,0,5,2] [10] [] t217009 = true := by
  dsimp only [t217009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224523_ok,t224524_ok]
  decide +kernel
def t201797 : CertTree := (.branch false t217018 [(7,t217019)])
theorem t201797_ok : checkTreeNode 11 72 13 [3,1,11,10,9,8,6,0,5,2] [] [] t201797 = true := by
  dsimp only [t201797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217018_ok,t217019_ok]
  decide +kernel
def t201796 : CertTree := (.conflictDup 3 5 7 10)
theorem t201796_ok : checkTreeNode 11 72 13 [3,1,0,10,9,8,6,12,5,2] [11] [] t201796 = true := by
  decide +kernel
def t201795 : CertTree := (.conflictDup 1 4 4 7)
theorem t201795_ok : checkTreeNode 11 72 13 [3,1,12,10,9,8,6,0,5,2] [11] [] t201795 = true := by
  decide +kernel
def t201794 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201794_ok : checkTreeNode 11 72 13 [3,1,0,10,9,8,6,0,5,2] [12,11] [] t201794 = true := by
  decide +kernel
def t201793 : CertTree := (.conflictDup 4 6 7 9)
theorem t201793_ok : checkTreeNode 11 72 13 [3,1,0,11,9,8,6,12,5,2] [10] [] t201793 = true := by
  decide +kernel
def t201792 : CertTree := (.conflictDup 2 4 4 7)
theorem t201792_ok : checkTreeNode 11 72 13 [3,1,12,11,9,8,6,0,5,2] [10] [] t201792 = true := by
  decide +kernel
def t201791 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201791_ok : checkTreeNode 11 72 13 [3,1,0,11,9,8,6,0,5,2] [12,10] [] t201791 = true := by
  decide +kernel
def t201790 : CertTree := (.conflictDup 2 4 6 9)
theorem t201790_ok : checkTreeNode 11 72 13 [3,1,12,9,11,8,6,10,5,2] [] [] t201790 = true := by
  decide +kernel
def t201789 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t201789_ok : checkTreeNode 11 72 13 [3,1,0,9,11,8,6,10,5,2] [12] [] t201789 = true := by
  decide +kernel
def t201788 : CertTree := (.conflictDup 3 5 7 10)
theorem t201788_ok : checkTreeNode 11 72 13 [3,1,0,9,10,8,6,12,5,2] [11] [] t201788 = true := by
  decide +kernel
def t201787 : CertTree := (.advance 1 3 t217017)
theorem t201787_ok : checkTreeNode 11 72 13 [3,1,12,9,10,8,6,0,5,2] [11] [] t201787 = true := by
  dsimp only [t201787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217017_ok]
  decide +kernel
def t201786 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201786_ok : checkTreeNode 11 72 13 [3,1,0,9,10,8,6,0,5,2] [12,11] [] t201786 = true := by
  decide +kernel
def t201785 : CertTree := (.conflictDup 0 3 7 10)
theorem t201785_ok : checkTreeNode 11 72 13 [3,1,12,10,8,11,6,9,5,2] [] [] t201785 = true := by
  decide +kernel
def t201784 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t201784_ok : checkTreeNode 11 72 13 [3,1,0,10,8,11,6,9,5,2] [12] [] t201784 = true := by
  decide +kernel
def t201783 : CertTree := (.conflictDup 4 6 7 9)
theorem t201783_ok : checkTreeNode 11 72 13 [3,1,0,10,8,9,6,12,5,2] [11] [] t201783 = true := by
  decide +kernel
def t201782 : CertTree := (.conflictDup 1 4 4 7)
theorem t201782_ok : checkTreeNode 11 72 13 [3,1,12,10,8,9,6,0,5,2] [11] [] t201782 = true := by
  decide +kernel
def t201781 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201781_ok : checkTreeNode 11 72 13 [3,1,0,10,8,9,6,0,5,2] [12,11] [] t201781 = true := by
  decide +kernel
def t201780 : CertTree := (.conflictDup 4 6 7 9)
theorem t201780_ok : checkTreeNode 11 72 13 [3,1,10,0,8,9,6,12,5,2] [] [] t201780 = true := by
  decide +kernel
def t201779 : CertTree := (.conflictDup 1 4 4 7)
theorem t201779_ok : checkTreeNode 11 72 13 [3,1,10,12,8,9,6,0,5,2] [] [] t201779 = true := by
  decide +kernel
def t201778 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t201778_ok : checkTreeNode 11 72 13 [3,1,10,0,8,9,6,0,5,2] [12] [] t201778 = true := by
  decide +kernel
def t201777 : CertTree := (.conflictDup 3 5 7 10)
theorem t201777_ok : checkTreeNode 11 72 13 [3,1,0,11,8,9,6,12,5,2] [10] [] t201777 = true := by
  decide +kernel
def t201776 : CertTree := (.conflictDup 2 4 4 7)
theorem t201776_ok : checkTreeNode 11 72 13 [3,1,12,11,8,9,6,0,5,2] [10] [] t201776 = true := by
  decide +kernel
def t201775 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201775_ok : checkTreeNode 11 72 13 [3,1,0,11,8,9,6,0,5,2] [12,10] [] t201775 = true := by
  decide +kernel
def t201774 : CertTree := (.conflictDup 3 5 7 9)
theorem t201774_ok : checkTreeNode 11 72 13 [3,1,0,9,8,10,6,12,5,2] [11] [] t201774 = true := by
  decide +kernel
def t201773 : CertTree := (.conflictDup 0 3 5 7)
theorem t201773_ok : checkTreeNode 11 72 13 [3,1,12,9,8,10,6,0,5,2] [11] [] t201773 = true := by
  decide +kernel
def t201772 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201772_ok : checkTreeNode 11 72 13 [3,1,0,9,8,10,6,0,5,2] [12,11] [] t201772 = true := by
  decide +kernel
def t201771 : CertTree := (.conflictDup 2 4 7 10)
theorem t201771_ok : checkTreeNode 11 72 13 [3,1,10,9,8,0,6,12,5,2] [] [] t201771 = true := by
  decide +kernel
def t201770 : CertTree := (.conflictDup 1 4 4 6)
theorem t201770_ok : checkTreeNode 11 72 13 [3,1,10,9,8,12,6,0,5,2] [] [] t201770 = true := by
  decide +kernel
def t201769 : CertTree := (.dual 5 [(1,p 0x1525071e318a)] [])
theorem t201769_ok : checkTreeNode 11 72 13 [3,1,10,9,8,0,6,0,5,2] [12] [] t201769 = true := by
  decide +kernel
def t201768 : CertTree := (.conflictDup 5 7 7 10)
theorem t201768_ok : checkTreeNode 11 72 13 [3,1,9,0,8,12,6,11,5,2] [] [] t201768 = true := by
  decide +kernel
def t201767 : CertTree := (.conflictDup 1 4 6 9)
theorem t201767_ok : checkTreeNode 11 72 13 [3,1,9,12,8,0,6,11,5,2] [] [] t201767 = true := by
  decide +kernel
def t201766 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t201766_ok : checkTreeNode 11 72 13 [3,1,9,0,8,0,6,11,5,2] [12] [] t201766 = true := by
  decide +kernel
def t201765 : CertTree := (.conflictDup 4 6 7 10)
theorem t201765_ok : checkTreeNode 11 72 13 [3,1,9,0,8,11,6,12,5,2] [] [] t201765 = true := by
  decide +kernel
def t201764 : CertTree := (.conflictDup 0 4 4 7)
theorem t201764_ok : checkTreeNode 11 72 13 [3,1,9,12,8,11,6,0,5,2] [] [] t201764 = true := by
  decide +kernel
def t201763 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201763_ok : checkTreeNode 11 72 13 [3,1,9,0,8,11,6,0,5,2] [12] [] t201763 = true := by
  decide +kernel
def t201762 : CertTree := (.conflictDup 3 5 7 10)
theorem t201762_ok : checkTreeNode 11 72 13 [3,1,9,11,8,0,6,12,5,2] [] [] t201762 = true := by
  decide +kernel
def t201761 : CertTree := (.conflictDup 2 4 4 6)
theorem t201761_ok : checkTreeNode 11 72 13 [3,1,9,11,8,12,6,0,5,2] [] [] t201761 = true := by
  decide +kernel
def t201760 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t201760_ok : checkTreeNode 11 72 13 [3,1,9,11,8,0,6,0,5,2] [12] [] t201760 = true := by
  decide +kernel
def t201759 : CertTree := (.conflictDup 0 3 7 10)
theorem t201759_ok : checkTreeNode 11 72 13 [3,1,12,8,10,11,6,9,5,2] [] [] t201759 = true := by
  decide +kernel
def t201758 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t201758_ok : checkTreeNode 11 72 13 [3,1,0,8,10,11,6,9,5,2] [12] [] t201758 = true := by
  decide +kernel
def t201757 : CertTree := (.conflictDup 4 6 7 10)
theorem t201757_ok : checkTreeNode 11 72 13 [3,1,0,8,10,9,6,12,5,2] [11] [] t201757 = true := by
  decide +kernel
def t201756 : CertTree := (.advance 1 3 t217016)
theorem t201756_ok : checkTreeNode 11 72 13 [3,1,12,8,10,9,6,0,5,2] [11] [] t201756 = true := by
  dsimp only [t201756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217016_ok]
  decide +kernel
def t201755 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201755_ok : checkTreeNode 11 72 13 [3,1,0,8,10,9,6,0,5,2] [12,11] [] t201755 = true := by
  decide +kernel
def t201754 : CertTree := (.conflictDup 1 4 7 10)
theorem t201754_ok : checkTreeNode 11 72 13 [3,1,10,8,0,9,6,12,5,2] [] [] t201754 = true := by
  decide +kernel
def t201753 : CertTree := (.branch false t217014 [(7,t217015)])
theorem t201753_ok : checkTreeNode 11 72 13 [3,1,10,8,12,9,6,0,5,2] [] [] t201753 = true := by
  dsimp only [t201753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217014_ok,t217015_ok]
  decide +kernel
def t201752 : CertTree := (.dual 7 [(1,p 0x2a520e21061e2948)] [])
theorem t201752_ok : checkTreeNode 11 72 13 [3,1,10,8,0,9,6,0,5,2] [12] [] t201752 = true := by
  decide +kernel
def t201751 : CertTree := (.conflictDup 3 5 7 10)
theorem t201751_ok : checkTreeNode 11 72 13 [3,1,0,8,11,9,6,12,5,2] [10] [] t201751 = true := by
  decide +kernel
def t201750 : CertTree := (.conflictDup 2 4 4 6)
theorem t201750_ok : checkTreeNode 11 72 13 [3,1,12,8,11,9,6,0,5,2] [10] [] t201750 = true := by
  decide +kernel
def t201749 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201749_ok : checkTreeNode 11 72 13 [3,1,0,8,11,9,6,0,5,2] [12,10] [] t201749 = true := by
  decide +kernel
def t201748 : CertTree := (.conflictDup 4 6 7 10)
theorem t201748_ok : checkTreeNode 11 72 13 [3,1,0,8,9,10,6,12,5,2] [11] [] t201748 = true := by
  decide +kernel
def t201747 : CertTree := (.conflictDup 0 3 5 7)
theorem t201747_ok : checkTreeNode 11 72 13 [3,1,12,8,9,10,6,0,5,2] [11] [] t201747 = true := by
  decide +kernel
def t201746 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201746_ok : checkTreeNode 11 72 13 [3,1,0,8,9,10,6,0,5,2] [12,11] [] t201746 = true := by
  decide +kernel
def t201745 : CertTree := (.conflictDup 1 4 7 10)
theorem t201745_ok : checkTreeNode 11 72 13 [3,1,10,8,9,0,6,12,5,2] [] [] t201745 = true := by
  decide +kernel
def t201744 : CertTree := (.conflictDup 2 4 5 7)
theorem t201744_ok : checkTreeNode 11 72 13 [3,1,10,8,9,12,6,0,5,2] [] [] t201744 = true := by
  decide +kernel
def t201743 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t201743_ok : checkTreeNode 11 72 13 [3,1,10,8,9,0,6,0,5,2] [12] [] t201743 = true := by
  decide +kernel
def t201742 : CertTree := (.conflictDup 3 5 7 10)
theorem t201742_ok : checkTreeNode 11 72 13 [3,1,9,8,11,0,6,12,5,2] [] [] t201742 = true := by
  decide +kernel
def t201741 : CertTree := (.conflictDup 1 4 5 7)
theorem t201741_ok : checkTreeNode 11 72 13 [3,1,9,8,11,12,6,0,5,2] [] [] t201741 = true := by
  decide +kernel
def t201740 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t201740_ok : checkTreeNode 11 72 13 [3,1,9,8,11,0,6,0,5,2] [12] [] t201740 = true := by
  decide +kernel
def t201739 : CertTree := (.conflictDup 1 3 7 9)
theorem t201739_ok : checkTreeNode 11 72 13 [3,1,12,9,11,6,10,8,5,2] [] [] t201739 = true := by
  decide +kernel
def t201738 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t201738_ok : checkTreeNode 11 72 13 [3,1,0,9,11,6,10,8,5,2] [12] [] t201738 = true := by
  decide +kernel
def t201737 : CertTree := (.conflictDup 3 5 7 10)
theorem t201737_ok : checkTreeNode 11 72 13 [3,1,0,10,9,6,8,12,5,2] [11] [] t201737 = true := by
  decide +kernel
def t201736 : CertTree := (.conflictDup 1 4 4 7)
theorem t201736_ok : checkTreeNode 11 72 13 [3,1,12,10,9,6,8,0,5,2] [11] [] t201736 = true := by
  decide +kernel
def t201735 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201735_ok : checkTreeNode 11 72 13 [3,1,0,10,9,6,8,0,5,2] [12,11] [] t201735 = true := by
  decide +kernel
def t201734 : CertTree := (.conflictDup 3 5 7 10)
theorem t201734_ok : checkTreeNode 11 72 13 [3,1,0,9,10,6,8,12,5,2] [11] [] t201734 = true := by
  decide +kernel
def t201733 : CertTree := (.conflictDup 0 3 4 6)
theorem t201733_ok : checkTreeNode 11 72 13 [3,1,12,9,10,6,8,0,5,2] [11] [] t201733 = true := by
  decide +kernel
def t201732 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201732_ok : checkTreeNode 11 72 13 [3,1,0,9,10,6,8,0,5,2] [12,11] [] t201732 = true := by
  decide +kernel
def t201731 : CertTree := (.conflictDup 4 6 7 9)
theorem t201731_ok : checkTreeNode 11 72 13 [3,1,0,9,11,6,8,12,5,2] [10] [] t201731 = true := by
  decide +kernel
def t201730 : CertTree := (.conflictDup 0 4 4 7)
theorem t201730_ok : checkTreeNode 11 72 13 [3,1,12,9,11,6,8,0,5,2] [10] [] t201730 = true := by
  decide +kernel
def t201729 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201729_ok : checkTreeNode 11 72 13 [3,1,0,9,11,6,8,0,5,2] [12,10] [] t201729 = true := by
  decide +kernel
def t201728 : CertTree := (.branch false t217012 [(2,t217013)])
theorem t201728_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,9,12,5,2] [11] [] t201728 = true := by
  dsimp only [t201728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217012_ok,t217013_ok]
  decide +kernel
def t201727 : CertTree := (.conflictDup 1 4 4 7)
theorem t201727_ok : checkTreeNode 11 72 13 [3,1,12,10,8,6,9,0,5,2] [11] [] t201727 = true := by
  decide +kernel
def t201726 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201726_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,9,0,5,2] [12,11] [] t201726 = true := by
  decide +kernel
def t201725 : CertTree := (.conflictDup 3 5 7 9)
theorem t201725_ok : checkTreeNode 11 72 13 [3,1,0,9,8,6,10,12,5,2] [11] [] t201725 = true := by
  decide +kernel
def t201724 : CertTree := (.conflictDup 0 3 5 7)
theorem t201724_ok : checkTreeNode 11 72 13 [3,1,12,9,8,6,10,0,5,2] [11] [] t201724 = true := by
  decide +kernel
def t201723 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201723_ok : checkTreeNode 11 72 13 [3,1,0,9,8,6,10,0,5,2] [12,11] [] t201723 = true := by
  decide +kernel
def t201722 : CertTree := (.branch false t217010 [(2,t217011)])
theorem t201722_ok : checkTreeNode 11 72 13 [3,1,0,8,10,6,9,12,5,2] [11] [] t201722 = true := by
  dsimp only [t201722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217010_ok,t217011_ok]
  decide +kernel
def t201721 : CertTree := (.conflictDup 0 3 4 6)
theorem t201721_ok : checkTreeNode 11 72 13 [3,1,12,8,10,6,9,0,5,2] [11] [] t201721 = true := by
  decide +kernel
def t201720 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201720_ok : checkTreeNode 11 72 13 [3,1,0,8,10,6,9,0,5,2] [12,11] [] t201720 = true := by
  decide +kernel
def t201719 : CertTree := (.conflictDup 1 4 7 10)
theorem t201719_ok : checkTreeNode 11 72 13 [3,1,10,8,0,6,9,12,5,2] [] [] t201719 = true := by
  decide +kernel
def t201718 : CertTree := (.conflictDup 2 4 4 6)
theorem t201718_ok : checkTreeNode 11 72 13 [3,1,10,8,12,6,9,0,5,2] [] [] t201718 = true := by
  decide +kernel
def t201717 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t201717_ok : checkTreeNode 11 72 13 [3,1,10,8,0,6,9,0,5,2] [12] [] t201717 = true := by
  decide +kernel
def t201716 : CertTree := (.conflictDup 3 5 7 10)
theorem t201716_ok : checkTreeNode 11 72 13 [3,1,0,8,11,6,9,12,5,2] [10] [] t201716 = true := by
  decide +kernel
def t201715 : CertTree := (.advance 1 3 t217009)
theorem t201715_ok : checkTreeNode 11 72 13 [3,1,12,8,11,6,9,0,5,2] [10] [] t201715 = true := by
  dsimp only [t201715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217009_ok]
  decide +kernel
def t201714 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201714_ok : checkTreeNode 11 72 13 [3,1,0,8,11,6,9,0,5,2] [12,10] [] t201714 = true := by
  decide +kernel
def t201713 : CertTree := (.conflictDup 3 5 7 9)
theorem t201713_ok : checkTreeNode 11 72 13 [3,1,0,8,9,6,10,12,5,2] [11] [] t201713 = true := by
  decide +kernel
def t201712 : CertTree := (.conflictDup 0 3 5 7)
theorem t201712_ok : checkTreeNode 11 72 13 [3,1,12,8,9,6,10,0,5,2] [11] [] t201712 = true := by
  decide +kernel
def t201711 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201711_ok : checkTreeNode 11 72 13 [3,1,0,8,9,6,10,0,5,2] [12,11] [] t201711 = true := by
  decide +kernel
def t201710 : CertTree := (.conflictDup 1 4 7 10)
theorem t201710_ok : checkTreeNode 11 72 13 [3,1,10,8,9,6,0,12,5,2] [] [] t201710 = true := by
  decide +kernel
def t201709 : CertTree := (.conflictDup 2 4 5 7)
theorem t201709_ok : checkTreeNode 11 72 13 [3,1,10,8,9,6,12,0,5,2] [] [] t201709 = true := by
  decide +kernel
def t201708 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t201708_ok : checkTreeNode 11 72 13 [3,1,10,8,9,6,0,0,5,2] [12] [] t201708 = true := by
  decide +kernel
def t175297 : CertTree := (.conflictDup 4 6 6 10)
theorem t175297_ok : checkTreeNode 11 72 12 [3,1,0,9,11,10,6,8,5,2] [] [] t175297 = true := by
  decide +kernel
def t175296 : CertTree := (.conflictDup 0 3 7 10)
theorem t175296_ok : checkTreeNode 11 72 12 [3,1,11,9,0,10,6,8,5,2] [] [] t175296 = true := by
  decide +kernel
def t175295 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175295_ok : checkTreeNode 11 72 12 [3,1,0,9,0,10,6,8,5,2] [11] [] t175295 = true := by
  decide +kernel
def t175294 : CertTree := (.conflictDup 4 6 6 8)
theorem t175294_ok : checkTreeNode 11 72 12 [3,1,0,10,9,8,6,11,5,2] [] [] t175294 = true := by
  decide +kernel
def t175293 : CertTree := (.advance 1 3 t201797)
theorem t175293_ok : checkTreeNode 11 72 12 [3,1,11,10,9,8,6,0,5,2] [] [] t175293 = true := by
  dsimp only [t175293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201797_ok]
  decide +kernel
def t175292 : CertTree := (.branch false t201794 [(2,t201795),(7,t201796)])
theorem t175292_ok : checkTreeNode 11 72 12 [3,1,0,10,9,8,6,0,5,2] [11] [] t175292 = true := by
  dsimp only [t175292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201794_ok,t201795_ok,t201796_ok]
  decide +kernel
def t175291 : CertTree := (.conflictDup 4 6 6 8)
theorem t175291_ok : checkTreeNode 11 72 12 [3,1,0,0,9,8,6,11,5,2] [10] [] t175291 = true := by
  decide +kernel
def t175290 : CertTree := (.branch false t201791 [(2,t201792),(7,t201793)])
theorem t175290_ok : checkTreeNode 11 72 12 [3,1,0,11,9,8,6,0,5,2] [10] [] t175290 = true := by
  dsimp only [t175290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201791_ok,t201792_ok,t201793_ok]
  decide +kernel
def t175289 : CertTree := (.dual 10000 [(3333,p 0xa4202108),(6667,p 0x2108)] [])
theorem t175289_ok : checkTreeNode 11 72 12 [3,1,11,0,9,8,6,0,5,2] [10] [] t175289 = true := by
  decide +kernel
def t175288 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t175288_ok : checkTreeNode 11 72 12 [3,1,0,0,9,8,6,0,5,2] [11,10] [] t175288 = true := by
  decide +kernel
def t175287 : CertTree := (.branch false t201789 [(2,t201790)])
theorem t175287_ok : checkTreeNode 11 72 12 [3,1,0,9,11,8,6,10,5,2] [] [] t175287 = true := by
  dsimp only [t175287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201789_ok,t201790_ok]
  decide +kernel
def t175286 : CertTree := (.conflictDup 0 3 7 9)
theorem t175286_ok : checkTreeNode 11 72 12 [3,1,11,9,0,8,6,10,5,2] [] [] t175286 = true := by
  decide +kernel
def t175285 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175285_ok : checkTreeNode 11 72 12 [3,1,0,9,0,8,6,10,5,2] [11] [] t175285 = true := by
  decide +kernel
def t175284 : CertTree := (.conflictDup 4 6 7 10)
theorem t175284_ok : checkTreeNode 11 72 12 [3,1,0,9,10,8,6,11,5,2] [] [] t175284 = true := by
  decide +kernel
def t175283 : CertTree := (.conflictDup 0 4 4 7)
theorem t175283_ok : checkTreeNode 11 72 12 [3,1,11,9,10,8,6,0,5,2] [] [] t175283 = true := by
  decide +kernel
def t175282 : CertTree := (.branch false t201786 [(2,t201787),(7,t201788)])
theorem t175282_ok : checkTreeNode 11 72 12 [3,1,0,9,10,8,6,0,5,2] [11] [] t175282 = true := by
  dsimp only [t175282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201786_ok,t201787_ok,t201788_ok]
  decide +kernel
def t175281 : CertTree := (.branch false t201784 [(2,t201785)])
theorem t175281_ok : checkTreeNode 11 72 12 [3,1,0,10,8,11,6,9,5,2] [] [] t175281 = true := by
  dsimp only [t175281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201784_ok,t201785_ok]
  decide +kernel
def t175280 : CertTree := (.conflictDup 1 4 6 10)
theorem t175280_ok : checkTreeNode 11 72 12 [3,1,11,10,8,0,6,9,5,2] [] [] t175280 = true := by
  decide +kernel
def t175279 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t175279_ok : checkTreeNode 11 72 12 [3,1,0,10,8,0,6,9,5,2] [11] [] t175279 = true := by
  decide +kernel
def t175278 : CertTree := (.conflictDup 3 5 7 10)
theorem t175278_ok : checkTreeNode 11 72 12 [3,1,0,10,8,9,6,11,5,2] [] [] t175278 = true := by
  decide +kernel
def t175277 : CertTree := (.conflictDup 0 3 5 7)
theorem t175277_ok : checkTreeNode 11 72 12 [3,1,11,10,8,9,6,0,5,2] [] [] t175277 = true := by
  decide +kernel
def t175276 : CertTree := (.branch false t201781 [(2,t201782),(7,t201783)])
theorem t175276_ok : checkTreeNode 11 72 12 [3,1,0,10,8,9,6,0,5,2] [11] [] t175276 = true := by
  dsimp only [t175276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201781_ok,t201782_ok,t201783_ok]
  decide +kernel
def t175275 : CertTree := (.branch false t201778 [(3,t201779),(7,t201780)])
theorem t175275_ok : checkTreeNode 11 72 12 [3,1,10,0,8,9,6,0,5,2] [] [] t175275 = true := by
  dsimp only [t175275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201778_ok,t201779_ok,t201780_ok]
  decide +kernel
def t175274 : CertTree := (.conflictDup 4 6 6 8)
theorem t175274_ok : checkTreeNode 11 72 12 [3,1,0,0,8,9,6,11,5,2] [10] [] t175274 = true := by
  decide +kernel
def t175273 : CertTree := (.branch false t201775 [(2,t201776),(7,t201777)])
theorem t175273_ok : checkTreeNode 11 72 12 [3,1,0,11,8,9,6,0,5,2] [10] [] t175273 = true := by
  dsimp only [t175273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201775_ok,t201776_ok,t201777_ok]
  decide +kernel
def t175272 : CertTree := (.conflictDup 0 3 5 7)
theorem t175272_ok : checkTreeNode 11 72 12 [3,1,11,0,8,9,6,0,5,2] [10] [] t175272 = true := by
  decide +kernel
def t175271 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t175271_ok : checkTreeNode 11 72 12 [3,1,0,0,8,9,6,0,5,2] [11,10] [] t175271 = true := by
  decide +kernel
def t175270 : CertTree := (.conflictDup 4 6 7 10)
theorem t175270_ok : checkTreeNode 11 72 12 [3,1,0,9,8,10,6,11,5,2] [] [] t175270 = true := by
  decide +kernel
def t175269 : CertTree := (.conflictDup 0 4 4 7)
theorem t175269_ok : checkTreeNode 11 72 12 [3,1,11,9,8,10,6,0,5,2] [] [] t175269 = true := by
  decide +kernel
def t175268 : CertTree := (.branch false t201772 [(2,t201773),(7,t201774)])
theorem t175268_ok : checkTreeNode 11 72 12 [3,1,0,9,8,10,6,0,5,2] [11] [] t175268 = true := by
  dsimp only [t175268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201772_ok,t201773_ok,t201774_ok]
  decide +kernel
def t175267 : CertTree := (.branch false t201769 [(5,t201770),(7,t201771)])
theorem t175267_ok : checkTreeNode 11 72 12 [3,1,10,9,8,0,6,0,5,2] [] [] t175267 = true := by
  dsimp only [t175267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201769_ok,t201770_ok,t201771_ok]
  decide +kernel
def t175266 : CertTree := (.conflictDup 3 5 6 8)
theorem t175266_ok : checkTreeNode 11 72 12 [3,1,0,9,8,0,6,11,5,2] [10] [] t175266 = true := by
  decide +kernel
def t175265 : CertTree := (.conflictDup 3 5 5 7)
theorem t175265_ok : checkTreeNode 11 72 12 [3,1,0,9,8,11,6,0,5,2] [10] [] t175265 = true := by
  decide +kernel
def t175264 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t175264_ok : checkTreeNode 11 72 12 [3,1,11,9,8,0,6,0,5,2] [10] [] t175264 = true := by
  decide +kernel
def t175263 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t175263_ok : checkTreeNode 11 72 12 [3,1,0,9,8,0,6,0,5,2] [11,10] [] t175263 = true := by
  decide +kernel
def t175262 : CertTree := (.branch false t201766 [(3,t201767),(5,t201768)])
theorem t175262_ok : checkTreeNode 11 72 12 [3,1,9,0,8,0,6,11,5,2] [] [] t175262 = true := by
  dsimp only [t175262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201766_ok,t201767_ok,t201768_ok]
  decide +kernel
def t175261 : CertTree := (.branch false t201763 [(3,t201764),(7,t201765)])
theorem t175261_ok : checkTreeNode 11 72 12 [3,1,9,0,8,11,6,0,5,2] [] [] t175261 = true := by
  dsimp only [t175261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201763_ok,t201764_ok,t201765_ok]
  decide +kernel
def t175260 : CertTree := (.branch false t201760 [(5,t201761),(7,t201762)])
theorem t175260_ok : checkTreeNode 11 72 12 [3,1,9,11,8,0,6,0,5,2] [] [] t175260 = true := by
  dsimp only [t175260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201760_ok,t201761_ok,t201762_ok]
  decide +kernel
def t175259 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t175259_ok : checkTreeNode 11 72 12 [3,1,9,0,8,0,6,0,5,2] [11] [] t175259 = true := by
  decide +kernel
def t175258 : CertTree := (.branch false t201758 [(2,t201759)])
theorem t175258_ok : checkTreeNode 11 72 12 [3,1,0,8,10,11,6,9,5,2] [] [] t175258 = true := by
  dsimp only [t175258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201758_ok,t201759_ok]
  decide +kernel
def t175257 : CertTree := (.conflictDup 1 4 6 9)
theorem t175257_ok : checkTreeNode 11 72 12 [3,1,11,8,10,0,6,9,5,2] [] [] t175257 = true := by
  decide +kernel
def t175256 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t175256_ok : checkTreeNode 11 72 12 [3,1,0,8,10,0,6,9,5,2] [11] [] t175256 = true := by
  decide +kernel
def t175255 : CertTree := (.conflictDup 3 5 7 10)
theorem t175255_ok : checkTreeNode 11 72 12 [3,1,0,8,10,9,6,11,5,2] [] [] t175255 = true := by
  decide +kernel
def t175254 : CertTree := (.conflictDup 0 3 5 7)
theorem t175254_ok : checkTreeNode 11 72 12 [3,1,11,8,10,9,6,0,5,2] [] [] t175254 = true := by
  decide +kernel
def t175253 : CertTree := (.branch false t201755 [(2,t201756),(7,t201757)])
theorem t175253_ok : checkTreeNode 11 72 12 [3,1,0,8,10,9,6,0,5,2] [11] [] t175253 = true := by
  dsimp only [t175253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201755_ok,t201756_ok,t201757_ok]
  decide +kernel
def t175252 : CertTree := (.branch false t201752 [(4,t201753),(7,t201754)])
theorem t175252_ok : checkTreeNode 11 72 12 [3,1,10,8,0,9,6,0,5,2] [] [] t175252 = true := by
  dsimp only [t175252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201752_ok,t201753_ok,t201754_ok]
  decide +kernel
def t175251 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175251_ok : checkTreeNode 11 72 12 [3,1,0,8,0,9,6,11,5,2] [10] [] t175251 = true := by
  decide +kernel
def t175250 : CertTree := (.branch false t201749 [(2,t201750),(7,t201751)])
theorem t175250_ok : checkTreeNode 11 72 12 [3,1,0,8,11,9,6,0,5,2] [10] [] t175250 = true := by
  dsimp only [t175250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201749_ok,t201750_ok,t201751_ok]
  decide +kernel
def t175249 : CertTree := (.conflictDup 0 3 5 7)
theorem t175249_ok : checkTreeNode 11 72 12 [3,1,11,8,0,9,6,0,5,2] [10] [] t175249 = true := by
  decide +kernel
def t175248 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t175248_ok : checkTreeNode 11 72 12 [3,1,0,8,0,9,6,0,5,2] [11,10] [] t175248 = true := by
  decide +kernel
def t175247 : CertTree := (.conflictDup 5 7 7 9)
theorem t175247_ok : checkTreeNode 11 72 12 [3,1,0,8,9,10,6,11,5,2] [] [] t175247 = true := by
  decide +kernel
def t175246 : CertTree := (.conflictDup 2 4 4 6)
theorem t175246_ok : checkTreeNode 11 72 12 [3,1,11,8,9,10,6,0,5,2] [] [] t175246 = true := by
  decide +kernel
def t175245 : CertTree := (.branch false t201746 [(2,t201747),(7,t201748)])
theorem t175245_ok : checkTreeNode 11 72 12 [3,1,0,8,9,10,6,0,5,2] [11] [] t175245 = true := by
  dsimp only [t175245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201746_ok,t201747_ok,t201748_ok]
  decide +kernel
def t175244 : CertTree := (.branch false t201743 [(5,t201744),(7,t201745)])
theorem t175244_ok : checkTreeNode 11 72 12 [3,1,10,8,9,0,6,0,5,2] [] [] t175244 = true := by
  dsimp only [t175244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201743_ok,t201744_ok,t201745_ok]
  decide +kernel
def t175243 : CertTree := (.conflictDup 3 5 6 8)
theorem t175243_ok : checkTreeNode 11 72 12 [3,1,0,8,9,0,6,11,5,2] [10] [] t175243 = true := by
  decide +kernel
def t175242 : CertTree := (.conflictDup 3 5 5 7)
theorem t175242_ok : checkTreeNode 11 72 12 [3,1,0,8,9,11,6,0,5,2] [10] [] t175242 = true := by
  decide +kernel
def t175241 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t175241_ok : checkTreeNode 11 72 12 [3,1,11,8,9,0,6,0,5,2] [10] [] t175241 = true := by
  decide +kernel
def t175240 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t175240_ok : checkTreeNode 11 72 12 [3,1,0,8,9,0,6,0,5,2] [11,10] [] t175240 = true := by
  decide +kernel
def t175239 : CertTree := (.conflictDup 1 4 7 10)
theorem t175239_ok : checkTreeNode 11 72 12 [3,1,9,8,0,0,6,11,5,2] [] [] t175239 = true := by
  decide +kernel
def t175238 : CertTree := (.conflictDup 2 4 5 7)
theorem t175238_ok : checkTreeNode 11 72 12 [3,1,9,8,0,11,6,0,5,2] [] [] t175238 = true := by
  decide +kernel
def t175237 : CertTree := (.branch false t201740 [(5,t201741),(7,t201742)])
theorem t175237_ok : checkTreeNode 11 72 12 [3,1,9,8,11,0,6,0,5,2] [] [] t175237 = true := by
  dsimp only [t175237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201740_ok,t201741_ok,t201742_ok]
  decide +kernel
def t175236 : CertTree := (.dual 10000 [(294,p 0x1529071e78a520528c2944),(1471,p 0x54841c79e2948),(588,p 0x29081e314a),(294,p 0x25081a294a),(882,p 0x1a294a)] [])
theorem t175236_ok : checkTreeNode 11 72 12 [3,1,9,8,0,0,6,0,5,2] [11] [] t175236 = true := by
  decide +kernel
def t175235 : CertTree := (.branch false t201738 [(2,t201739)])
theorem t175235_ok : checkTreeNode 11 72 12 [3,1,0,9,11,6,10,8,5,2] [] [] t175235 = true := by
  dsimp only [t175235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201738_ok,t201739_ok]
  decide +kernel
def t175234 : CertTree := (.conflictDup 0 3 7 10)
theorem t175234_ok : checkTreeNode 11 72 12 [3,1,11,9,0,6,10,8,5,2] [] [] t175234 = true := by
  decide +kernel
def t175233 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175233_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,10,8,5,2] [11] [] t175233 = true := by
  decide +kernel
def t175232 : CertTree := (.conflictDup 3 5 6 8)
theorem t175232_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,11,8,5,2] [] [] t175232 = true := by
  decide +kernel
def t175231 : CertTree := (.conflictDup 0 3 7 10)
theorem t175231_ok : checkTreeNode 11 72 12 [3,1,11,9,10,6,0,8,5,2] [] [] t175231 = true := by
  decide +kernel
def t175230 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t175230_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,0,8,5,2] [11] [] t175230 = true := by
  decide +kernel
def t175229 : CertTree := (.conflictDup 3 5 6 8)
theorem t175229_ok : checkTreeNode 11 72 12 [3,1,0,10,9,6,8,11,5,2] [] [] t175229 = true := by
  decide +kernel
def t175228 : CertTree := (.conflictDup 0 3 4 6)
theorem t175228_ok : checkTreeNode 11 72 12 [3,1,11,10,9,6,8,0,5,2] [] [] t175228 = true := by
  decide +kernel
def t175227 : CertTree := (.branch false t201735 [(2,t201736),(7,t201737)])
theorem t175227_ok : checkTreeNode 11 72 12 [3,1,0,10,9,6,8,0,5,2] [11] [] t175227 = true := by
  dsimp only [t175227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201735_ok,t201736_ok,t201737_ok]
  decide +kernel
def t175226 : CertTree := (.conflictDup 4 6 7 10)
theorem t175226_ok : checkTreeNode 11 72 12 [3,1,0,9,11,6,8,10,5,2] [] [] t175226 = true := by
  decide +kernel
def t175225 : CertTree := (.conflictDup 0 3 7 9)
theorem t175225_ok : checkTreeNode 11 72 12 [3,1,11,9,0,6,8,10,5,2] [] [] t175225 = true := by
  decide +kernel
def t175224 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t175224_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,8,10,5,2] [11] [] t175224 = true := by
  decide +kernel
def t175223 : CertTree := (.conflictDup 4 6 7 9)
theorem t175223_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,8,11,5,2] [] [] t175223 = true := by
  decide +kernel
def t175222 : CertTree := (.conflictDup 0 4 4 7)
theorem t175222_ok : checkTreeNode 11 72 12 [3,1,11,9,10,6,8,0,5,2] [] [] t175222 = true := by
  decide +kernel
def t175221 : CertTree := (.branch false t201732 [(2,t201733),(7,t201734)])
theorem t175221_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,8,0,5,2] [11] [] t175221 = true := by
  dsimp only [t175221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201732_ok,t201733_ok,t201734_ok]
  decide +kernel
def t175220 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t175220_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,8,11,5,2] [10] [] t175220 = true := by
  decide +kernel
def t175219 : CertTree := (.branch false t201729 [(2,t201730),(7,t201731)])
theorem t175219_ok : checkTreeNode 11 72 12 [3,1,0,9,11,6,8,0,5,2] [10] [] t175219 = true := by
  dsimp only [t175219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201729_ok,t201730_ok,t201731_ok]
  decide +kernel
def t175218 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t175218_ok : checkTreeNode 11 72 12 [3,1,11,9,0,6,8,0,5,2] [10] [] t175218 = true := by
  decide +kernel
def t175217 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t175217_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,8,0,5,2] [11,10] [] t175217 = true := by
  decide +kernel
def t175216 : CertTree := (.conflictDup 3 5 7 10)
theorem t175216_ok : checkTreeNode 11 72 12 [3,1,0,10,8,6,9,11,5,2] [] [] t175216 = true := by
  decide +kernel
def t175215 : CertTree := (.conflictDup 0 3 5 7)
theorem t175215_ok : checkTreeNode 11 72 12 [3,1,11,10,8,6,9,0,5,2] [] [] t175215 = true := by
  decide +kernel
def t175214 : CertTree := (.branch false t201726 [(2,t201727),(7,t201728)])
theorem t175214_ok : checkTreeNode 11 72 12 [3,1,0,10,8,6,9,0,5,2] [11] [] t175214 = true := by
  dsimp only [t175214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201726_ok,t201727_ok,t201728_ok]
  decide +kernel
def t175213 : CertTree := (.conflictDup 5 7 7 9)
theorem t175213_ok : checkTreeNode 11 72 12 [3,1,0,9,8,6,10,11,5,2] [] [] t175213 = true := by
  decide +kernel
def t175212 : CertTree := (.conflictDup 0 4 4 7)
theorem t175212_ok : checkTreeNode 11 72 12 [3,1,11,9,8,6,10,0,5,2] [] [] t175212 = true := by
  decide +kernel
def t175211 : CertTree := (.branch false t201723 [(2,t201724),(7,t201725)])
theorem t175211_ok : checkTreeNode 11 72 12 [3,1,0,9,8,6,10,0,5,2] [11] [] t175211 = true := by
  dsimp only [t175211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201723_ok,t201724_ok,t201725_ok]
  decide +kernel
def t175210 : CertTree := (.conflictDup 3 5 7 10)
theorem t175210_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,9,11,5,2] [] [] t175210 = true := by
  decide +kernel
def t175209 : CertTree := (.conflictDup 0 3 5 7)
theorem t175209_ok : checkTreeNode 11 72 12 [3,1,11,8,10,6,9,0,5,2] [] [] t175209 = true := by
  decide +kernel
def t175208 : CertTree := (.branch false t201720 [(2,t201721),(7,t201722)])
theorem t175208_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,9,0,5,2] [11] [] t175208 = true := by
  dsimp only [t175208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201720_ok,t201721_ok,t201722_ok]
  decide +kernel
def t175207 : CertTree := (.branch false t201717 [(4,t201718),(7,t201719)])
theorem t175207_ok : checkTreeNode 11 72 12 [3,1,10,8,0,6,9,0,5,2] [] [] t175207 = true := by
  dsimp only [t175207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201717_ok,t201718_ok,t201719_ok]
  decide +kernel
def t175206 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t175206_ok : checkTreeNode 11 72 12 [3,1,0,8,0,6,9,11,5,2] [10] [] t175206 = true := by
  decide +kernel
def t175205 : CertTree := (.branch false t201714 [(2,t201715),(7,t201716)])
theorem t175205_ok : checkTreeNode 11 72 12 [3,1,0,8,11,6,9,0,5,2] [10] [] t175205 = true := by
  dsimp only [t175205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201714_ok,t201715_ok,t201716_ok]
  decide +kernel
def t175204 : CertTree := (.conflictDup 0 3 5 7)
theorem t175204_ok : checkTreeNode 11 72 12 [3,1,11,8,0,6,9,0,5,2] [10] [] t175204 = true := by
  decide +kernel
def t175203 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t175203_ok : checkTreeNode 11 72 12 [3,1,0,8,0,6,9,0,5,2] [11,10] [] t175203 = true := by
  decide +kernel
def t175202 : CertTree := (.conflictDup 5 7 7 9)
theorem t175202_ok : checkTreeNode 11 72 12 [3,1,0,8,9,6,10,11,5,2] [] [] t175202 = true := by
  decide +kernel
def t175201 : CertTree := (.conflictDup 0 3 4 6)
theorem t175201_ok : checkTreeNode 11 72 12 [3,1,11,8,9,6,10,0,5,2] [] [] t175201 = true := by
  decide +kernel
def t175200 : CertTree := (.branch false t201711 [(2,t201712),(7,t201713)])
theorem t175200_ok : checkTreeNode 11 72 12 [3,1,0,8,9,6,10,0,5,2] [11] [] t175200 = true := by
  dsimp only [t175200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201711_ok,t201712_ok,t201713_ok]
  decide +kernel
def t175199 : CertTree := (.branch false t201708 [(6,t201709),(7,t201710)])
theorem t175199_ok : checkTreeNode 11 72 12 [3,1,10,8,9,6,0,0,5,2] [] [] t175199 = true := by
  dsimp only [t175199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201708_ok,t201709_ok,t201710_ok]
  decide +kernel
def t175198 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t175198_ok : checkTreeNode 11 72 12 [3,1,0,8,9,6,0,11,5,2] [10] [] t175198 = true := by
  decide +kernel
def t175197 : CertTree := (.conflictDup 3 5 5 7)
theorem t175197_ok : checkTreeNode 11 72 12 [3,1,0,8,9,6,11,0,5,2] [10] [] t175197 = true := by
  decide +kernel
def t175196 : CertTree := (.conflictDup 0 3 4 6)
theorem t175196_ok : checkTreeNode 11 72 12 [3,1,11,8,9,6,0,0,5,2] [10] [] t175196 = true := by
  decide +kernel
def t175195 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175195_ok : checkTreeNode 11 72 12 [3,1,0,8,9,6,0,0,5,2] [11,10] [] t175195 = true := by
  decide +kernel
def t175194 : CertTree := (.conflictDup 1 4 7 10)
theorem t175194_ok : checkTreeNode 11 72 12 [3,1,9,8,0,6,0,11,5,2] [] [] t175194 = true := by
  decide +kernel
def t175193 : CertTree := (.conflictDup 2 4 5 7)
theorem t175193_ok : checkTreeNode 11 72 12 [3,1,9,8,0,6,11,0,5,2] [] [] t175193 = true := by
  decide +kernel
def t175192 : CertTree := (.conflictDup 2 4 4 6)
theorem t175192_ok : checkTreeNode 11 72 12 [3,1,9,8,11,6,0,0,5,2] [] [] t175192 = true := by
  decide +kernel
def t175191 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t175191_ok : checkTreeNode 11 72 12 [3,1,9,8,0,6,0,0,5,2] [11] [] t175191 = true := by
  decide +kernel
def t140664 : CertTree := (.conflictDup 4 6 6 9)
theorem t140664_ok : checkTreeNode 11 72 11 [3,1,0,0,9,10,6,8,5,2] [] [] t140664 = true := by
  decide +kernel
def t140663 : CertTree := (.conflictDup 3 5 6 9)
theorem t140663_ok : checkTreeNode 11 72 11 [3,1,0,10,9,0,6,8,5,2] [] [] t140663 = true := by
  decide +kernel
def t140662 : CertTree := (.conflictDup 0 3 6 8)
theorem t140662_ok : checkTreeNode 11 72 11 [3,1,10,0,9,0,6,8,5,2] [] [] t140662 = true := by
  decide +kernel
def t140661 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140661_ok : checkTreeNode 11 72 11 [3,1,0,0,9,0,6,8,5,2] [10] [] t140661 = true := by
  decide +kernel
def t140660 : CertTree := (.branch false t175295 [(2,t175296),(4,t175297)])
theorem t140660_ok : checkTreeNode 11 72 11 [3,1,0,9,0,10,6,8,5,2] [] [] t140660 = true := by
  dsimp only [t140660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175295_ok,t175296_ok,t175297_ok]
  decide +kernel
def t140659 : CertTree := (.conflictDup 3 5 6 9)
theorem t140659_ok : checkTreeNode 11 72 11 [3,1,0,9,10,0,6,8,5,2] [] [] t140659 = true := by
  decide +kernel
def t140658 : CertTree := (.conflictDup 2 4 6 9)
theorem t140658_ok : checkTreeNode 11 72 11 [3,1,10,9,0,0,6,8,5,2] [] [] t140658 = true := by
  decide +kernel
def t140657 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140657_ok : checkTreeNode 11 72 11 [3,1,0,9,0,0,6,8,5,2] [10] [] t140657 = true := by
  decide +kernel
def t140656 : CertTree := (.conflictDup 4 6 7 10)
theorem t140656_ok : checkTreeNode 11 72 11 [3,1,0,0,9,8,6,10,5,2] [] [] t140656 = true := by
  decide +kernel
def t140655 : CertTree := (.branch false t175292 [(2,t175293),(7,t175294)])
theorem t140655_ok : checkTreeNode 11 72 11 [3,1,0,10,9,8,6,0,5,2] [] [] t140655 = true := by
  dsimp only [t140655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175292_ok,t175293_ok,t175294_ok]
  decide +kernel
def t140654 : CertTree := (.conflictDup 0 3 5 7)
theorem t140654_ok : checkTreeNode 11 72 11 [3,1,10,0,9,8,6,0,5,2] [] [] t140654 = true := by
  decide +kernel
def t140653 : CertTree := (.branch false t175288 [(2,t175289),(3,t175290),(7,t175291)])
theorem t140653_ok : checkTreeNode 11 72 11 [3,1,0,0,9,8,6,0,5,2] [10] [] t140653 = true := by
  dsimp only [t140653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175288_ok,t175289_ok,t175290_ok,t175291_ok]
  decide +kernel
def t140652 : CertTree := (.branch false t175285 [(2,t175286),(4,t175287)])
theorem t140652_ok : checkTreeNode 11 72 11 [3,1,0,9,0,8,6,10,5,2] [] [] t140652 = true := by
  dsimp only [t140652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175285_ok,t175286_ok,t175287_ok]
  decide +kernel
def t140651 : CertTree := (.branch false t175282 [(2,t175283),(7,t175284)])
theorem t140651_ok : checkTreeNode 11 72 11 [3,1,0,9,10,8,6,0,5,2] [] [] t140651 = true := by
  dsimp only [t140651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175282_ok,t175283_ok,t175284_ok]
  decide +kernel
def t140650 : CertTree := (.conflictDup 0 3 5 7)
theorem t140650_ok : checkTreeNode 11 72 11 [3,1,10,9,0,8,6,0,5,2] [] [] t140650 = true := by
  decide +kernel
def t140649 : CertTree := (.dual 9999 [(1333,p 0x2a520e21061e314824418820c2),(667,p 0x8420294a1c318818c2)] [])
theorem t140649_ok : checkTreeNode 11 72 11 [3,1,0,9,0,8,6,0,5,2] [10] [] t140649 = true := by
  decide +kernel
def t140648 : CertTree := (.conflictDup 5 7 7 10)
theorem t140648_ok : checkTreeNode 11 72 11 [3,1,0,0,8,10,6,9,5,2] [] [] t140648 = true := by
  decide +kernel
def t140647 : CertTree := (.branch false t175279 [(2,t175280),(5,t175281)])
theorem t140647_ok : checkTreeNode 11 72 11 [3,1,0,10,8,0,6,9,5,2] [] [] t140647 = true := by
  dsimp only [t140647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175279_ok,t175280_ok,t175281_ok]
  decide +kernel
def t140646 : CertTree := (.conflictDup 0 3 7 9)
theorem t140646_ok : checkTreeNode 11 72 11 [3,1,10,0,8,0,6,9,5,2] [] [] t140646 = true := by
  decide +kernel
def t140645 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t140645_ok : checkTreeNode 11 72 11 [3,1,0,0,8,0,6,9,5,2] [10] [] t140645 = true := by
  decide +kernel
def t140644 : CertTree := (.conflictDup 4 6 7 10)
theorem t140644_ok : checkTreeNode 11 72 11 [3,1,0,0,8,9,6,10,5,2] [] [] t140644 = true := by
  decide +kernel
def t140643 : CertTree := (.branch false t175276 [(2,t175277),(7,t175278)])
theorem t140643_ok : checkTreeNode 11 72 11 [3,1,0,10,8,9,6,0,5,2] [] [] t140643 = true := by
  dsimp only [t140643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175276_ok,t175277_ok,t175278_ok]
  decide +kernel
def t140642 : CertTree := (.advance 1 3 t175275)
theorem t140642_ok : checkTreeNode 11 72 11 [3,1,10,0,8,9,6,0,5,2] [] [] t140642 = true := by
  dsimp only [t140642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175275_ok]
  decide +kernel
def t140641 : CertTree := (.branch false t175271 [(2,t175272),(3,t175273),(7,t175274)])
theorem t140641_ok : checkTreeNode 11 72 11 [3,1,0,0,8,9,6,0,5,2] [10] [] t140641 = true := by
  dsimp only [t140641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175271_ok,t175272_ok,t175273_ok,t175274_ok]
  decide +kernel
def t140640 : CertTree := (.conflictDup 3 5 7 10)
theorem t140640_ok : checkTreeNode 11 72 11 [3,1,0,9,8,0,6,10,5,2] [] [] t140640 = true := by
  decide +kernel
def t140639 : CertTree := (.branch false t175268 [(2,t175269),(7,t175270)])
theorem t140639_ok : checkTreeNode 11 72 11 [3,1,0,9,8,10,6,0,5,2] [] [] t140639 = true := by
  dsimp only [t140639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175268_ok,t175269_ok,t175270_ok]
  decide +kernel
def t140638 : CertTree := (.advance 1 3 t175267)
theorem t140638_ok : checkTreeNode 11 72 11 [3,1,10,9,8,0,6,0,5,2] [] [] t140638 = true := by
  dsimp only [t140638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175267_ok]
  decide +kernel
def t140637 : CertTree := (.branch false t175263 [(2,t175264),(5,t175265),(7,t175266)])
theorem t140637_ok : checkTreeNode 11 72 11 [3,1,0,9,8,0,6,0,5,2] [10] [] t140637 = true := by
  dsimp only [t140637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175263_ok,t175264_ok,t175265_ok,t175266_ok]
  decide +kernel
def t140636 : CertTree := (.branch false t175259 [(3,t175260),(5,t175261),(7,t175262)])
theorem t140636_ok : checkTreeNode 11 72 11 [3,1,9,0,8,0,6,0,5,2] [] [] t140636 = true := by
  dsimp only [t140636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175259_ok,t175260_ok,t175261_ok,t175262_ok]
  decide +kernel
def t140635 : CertTree := (.conflictDup 5 7 7 10)
theorem t140635_ok : checkTreeNode 11 72 11 [3,1,0,8,0,10,6,9,5,2] [] [] t140635 = true := by
  decide +kernel
def t140634 : CertTree := (.branch false t175256 [(2,t175257),(5,t175258)])
theorem t140634_ok : checkTreeNode 11 72 11 [3,1,0,8,10,0,6,9,5,2] [] [] t140634 = true := by
  dsimp only [t140634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175256_ok,t175257_ok,t175258_ok]
  decide +kernel
def t140633 : CertTree := (.conflictDup 0 3 7 9)
theorem t140633_ok : checkTreeNode 11 72 11 [3,1,10,8,0,0,6,9,5,2] [] [] t140633 = true := by
  decide +kernel
def t140632 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t140632_ok : checkTreeNode 11 72 11 [3,1,0,8,0,0,6,9,5,2] [10] [] t140632 = true := by
  decide +kernel
def t140631 : CertTree := (.conflictDup 5 7 7 9)
theorem t140631_ok : checkTreeNode 11 72 11 [3,1,0,8,0,9,6,10,5,2] [] [] t140631 = true := by
  decide +kernel
def t140630 : CertTree := (.branch false t175253 [(2,t175254),(7,t175255)])
theorem t140630_ok : checkTreeNode 11 72 11 [3,1,0,8,10,9,6,0,5,2] [] [] t140630 = true := by
  dsimp only [t140630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175253_ok,t175254_ok,t175255_ok]
  decide +kernel
def t140629 : CertTree := (.advance 1 3 t175252)
theorem t140629_ok : checkTreeNode 11 72 11 [3,1,10,8,0,9,6,0,5,2] [] [] t140629 = true := by
  dsimp only [t140629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175252_ok]
  decide +kernel
def t140628 : CertTree := (.branch false t175248 [(2,t175249),(4,t175250),(7,t175251)])
theorem t140628_ok : checkTreeNode 11 72 11 [3,1,0,8,0,9,6,0,5,2] [10] [] t140628 = true := by
  dsimp only [t140628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175248_ok,t175249_ok,t175250_ok,t175251_ok]
  decide +kernel
def t140627 : CertTree := (.conflictDup 3 5 7 10)
theorem t140627_ok : checkTreeNode 11 72 11 [3,1,0,8,9,0,6,10,5,2] [] [] t140627 = true := by
  decide +kernel
def t140626 : CertTree := (.branch false t175245 [(2,t175246),(7,t175247)])
theorem t140626_ok : checkTreeNode 11 72 11 [3,1,0,8,9,10,6,0,5,2] [] [] t140626 = true := by
  dsimp only [t140626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175245_ok,t175246_ok,t175247_ok]
  decide +kernel
def t140625 : CertTree := (.advance 1 3 t175244)
theorem t140625_ok : checkTreeNode 11 72 11 [3,1,10,8,9,0,6,0,5,2] [] [] t140625 = true := by
  dsimp only [t140625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175244_ok]
  decide +kernel
def t140624 : CertTree := (.branch false t175240 [(2,t175241),(5,t175242),(7,t175243)])
theorem t140624_ok : checkTreeNode 11 72 11 [3,1,0,8,9,0,6,0,5,2] [10] [] t140624 = true := by
  dsimp only [t140624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175240_ok,t175241_ok,t175242_ok,t175243_ok]
  decide +kernel
def t140623 : CertTree := (.branch false t175236 [(4,t175237),(5,t175238),(7,t175239)])
theorem t140623_ok : checkTreeNode 11 72 11 [3,1,9,8,0,0,6,0,5,2] [] [] t140623 = true := by
  dsimp only [t140623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175236_ok,t175237_ok,t175238_ok,t175239_ok]
  decide +kernel
def t140622 : CertTree := (.branch false t175233 [(2,t175234),(4,t175235)])
theorem t140622_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,10,8,5,2] [] [] t140622 = true := by
  dsimp only [t140622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175233_ok,t175234_ok,t175235_ok]
  decide +kernel
def t140621 : CertTree := (.branch false t175230 [(2,t175231),(6,t175232)])
theorem t140621_ok : checkTreeNode 11 72 11 [3,1,0,9,10,6,0,8,5,2] [] [] t140621 = true := by
  dsimp only [t140621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175230_ok,t175231_ok,t175232_ok]
  decide +kernel
def t140620 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t140620_ok : checkTreeNode 11 72 11 [3,1,10,9,0,6,0,8,5,2] [] [] t140620 = true := by
  decide +kernel
def t140619 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t140619_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,0,8,5,2] [10] [] t140619 = true := by
  decide +kernel
def t140618 : CertTree := (.conflictDup 4 6 7 9)
theorem t140618_ok : checkTreeNode 11 72 11 [3,1,0,0,9,6,8,10,5,2] [] [] t140618 = true := by
  decide +kernel
def t140617 : CertTree := (.branch false t175227 [(2,t175228),(7,t175229)])
theorem t140617_ok : checkTreeNode 11 72 11 [3,1,0,10,9,6,8,0,5,2] [] [] t140617 = true := by
  dsimp only [t140617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175227_ok,t175228_ok,t175229_ok]
  decide +kernel
def t140616 : CertTree := (.conflictDup 0 3 5 7)
theorem t140616_ok : checkTreeNode 11 72 11 [3,1,10,0,9,6,8,0,5,2] [] [] t140616 = true := by
  decide +kernel
def t140615 : CertTree := (.dual 5 [(1,p 0xa90838b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t140615_ok : checkTreeNode 11 72 11 [3,1,0,0,9,6,8,0,5,2] [10] [] t140615 = true := by
  decide +kernel
def t140614 : CertTree := (.branch false t175224 [(2,t175225),(4,t175226)])
theorem t140614_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,8,10,5,2] [] [] t140614 = true := by
  dsimp only [t140614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175224_ok,t175225_ok,t175226_ok]
  decide +kernel
def t140613 : CertTree := (.branch false t175221 [(2,t175222),(7,t175223)])
theorem t140613_ok : checkTreeNode 11 72 11 [3,1,0,9,10,6,8,0,5,2] [] [] t140613 = true := by
  dsimp only [t140613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175221_ok,t175222_ok,t175223_ok]
  decide +kernel
def t140612 : CertTree := (.conflictDup 0 3 5 7)
theorem t140612_ok : checkTreeNode 11 72 11 [3,1,10,9,0,6,8,0,5,2] [] [] t140612 = true := by
  decide +kernel
def t140611 : CertTree := (.branch false t175217 [(2,t175218),(4,t175219),(7,t175220)])
theorem t140611_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,8,0,5,2] [10] [] t140611 = true := by
  dsimp only [t140611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175217_ok,t175218_ok,t175219_ok,t175220_ok]
  decide +kernel
def t140610 : CertTree := (.conflictDup 5 7 7 9)
theorem t140610_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,9,10,5,2] [] [] t140610 = true := by
  decide +kernel
def t140609 : CertTree := (.branch false t175214 [(2,t175215),(7,t175216)])
theorem t140609_ok : checkTreeNode 11 72 11 [3,1,0,10,8,6,9,0,5,2] [] [] t140609 = true := by
  dsimp only [t140609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175214_ok,t175215_ok,t175216_ok]
  decide +kernel
def t140608 : CertTree := (.conflictDup 0 3 4 6)
theorem t140608_ok : checkTreeNode 11 72 11 [3,1,10,0,8,6,9,0,5,2] [] [] t140608 = true := by
  decide +kernel
def t140607 : CertTree := (.dual 5 [(1,p 0xa90838b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t140607_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,9,0,5,2] [10] [] t140607 = true := by
  decide +kernel
def t140606 : CertTree := (.conflictDup 3 5 7 10)
theorem t140606_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,0,10,5,2] [] [] t140606 = true := by
  decide +kernel
def t140605 : CertTree := (.branch false t175211 [(2,t175212),(7,t175213)])
theorem t140605_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,10,0,5,2] [] [] t140605 = true := by
  dsimp only [t140605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175211_ok,t175212_ok,t175213_ok]
  decide +kernel
def t140604 : CertTree := (.conflictDup 0 3 4 6)
theorem t140604_ok : checkTreeNode 11 72 11 [3,1,10,9,8,6,0,0,5,2] [] [] t140604 = true := by
  decide +kernel
def t140603 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t140603_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,0,0,5,2] [10] [] t140603 = true := by
  decide +kernel
def t140602 : CertTree := (.conflictDup 5 7 7 10)
theorem t140602_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,10,9,5,2] [] [] t140602 = true := by
  decide +kernel
def t140601 : CertTree := (.conflictDup 4 6 7 10)
theorem t140601_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,0,9,5,2] [] [] t140601 = true := by
  decide +kernel
def t140600 : CertTree := (.conflictDup 0 3 7 9)
theorem t140600_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,0,9,5,2] [] [] t140600 = true := by
  decide +kernel
def t140599 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t140599_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,0,9,5,2] [10] [] t140599 = true := by
  decide +kernel
def t140598 : CertTree := (.conflictDup 5 7 7 9)
theorem t140598_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,9,10,5,2] [] [] t140598 = true := by
  decide +kernel
def t140597 : CertTree := (.branch false t175208 [(2,t175209),(7,t175210)])
theorem t140597_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,9,0,5,2] [] [] t140597 = true := by
  dsimp only [t140597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175208_ok,t175209_ok,t175210_ok]
  decide +kernel
def t140596 : CertTree := (.advance 1 3 t175207)
theorem t140596_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,9,0,5,2] [] [] t140596 = true := by
  dsimp only [t140596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175207_ok]
  decide +kernel
def t140595 : CertTree := (.branch false t175203 [(2,t175204),(4,t175205),(7,t175206)])
theorem t140595_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,9,0,5,2] [10] [] t140595 = true := by
  dsimp only [t140595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175203_ok,t175204_ok,t175205_ok,t175206_ok]
  decide +kernel
def t140594 : CertTree := (.conflictDup 3 5 7 10)
theorem t140594_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,0,10,5,2] [] [] t140594 = true := by
  decide +kernel
def t140593 : CertTree := (.branch false t175200 [(2,t175201),(7,t175202)])
theorem t140593_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,10,0,5,2] [] [] t140593 = true := by
  dsimp only [t140593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175200_ok,t175201_ok,t175202_ok]
  decide +kernel
def t140592 : CertTree := (.advance 1 3 t175199)
theorem t140592_ok : checkTreeNode 11 72 11 [3,1,10,8,9,6,0,0,5,2] [] [] t140592 = true := by
  dsimp only [t140592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175199_ok]
  decide +kernel
def t140591 : CertTree := (.branch false t175195 [(2,t175196),(6,t175197),(7,t175198)])
theorem t140591_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,0,0,5,2] [10] [] t140591 = true := by
  dsimp only [t140591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175195_ok,t175196_ok,t175197_ok,t175198_ok]
  decide +kernel
def t140590 : CertTree := (.branch false t175191 [(4,t175192),(6,t175193),(7,t175194)])
theorem t140590_ok : checkTreeNode 11 72 11 [3,1,9,8,0,6,0,0,5,2] [] [] t140590 = true := by
  dsimp only [t140590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175191_ok,t175192_ok,t175193_ok,t175194_ok]
  decide +kernel
def t101377 : CertTree := (.conflictDup 5 7 7 10)
theorem t101377_ok : checkTreeNode 11 72 10 [3,1,0,0,0,9,6,8,5,2] [] [] t101377 = true := by
  decide +kernel
def t101376 : CertTree := (.branch false t140661 [(2,t140662),(3,t140663),(5,t140664)])
theorem t101376_ok : checkTreeNode 11 72 10 [3,1,0,0,9,0,6,8,5,2] [] [] t101376 = true := by
  dsimp only [t101376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140661_ok,t140662_ok,t140663_ok,t140664_ok]
  decide +kernel
def t101375 : CertTree := (.branch false t140657 [(2,t140658),(4,t140659),(5,t140660)])
theorem t101375_ok : checkTreeNode 11 72 10 [3,1,0,9,0,0,6,8,5,2] [] [] t101375 = true := by
  dsimp only [t101375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140657_ok,t140658_ok,t140659_ok,t140660_ok]
  decide +kernel
def t101374 : CertTree := (.conflictDup 0 3 7 9)
theorem t101374_ok : checkTreeNode 11 72 10 [3,1,9,0,0,0,6,8,5,2] [] [] t101374 = true := by
  decide +kernel
def t101373 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t101373_ok : checkTreeNode 11 72 10 [3,1,0,0,0,0,6,8,5,2] [9] [] t101373 = true := by
  decide +kernel
def t101372 : CertTree := (.conflictDup 5 7 7 9)
theorem t101372_ok : checkTreeNode 11 72 10 [3,1,0,0,0,8,6,9,5,2] [] [] t101372 = true := by
  decide +kernel
def t101371 : CertTree := (.branch false t140653 [(2,t140654),(3,t140655),(7,t140656)])
theorem t101371_ok : checkTreeNode 11 72 10 [3,1,0,0,9,8,6,0,5,2] [] [] t101371 = true := by
  dsimp only [t101371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140653_ok,t140654_ok,t140655_ok,t140656_ok]
  decide +kernel
def t101370 : CertTree := (.branch false t140649 [(2,t140650),(4,t140651),(7,t140652)])
theorem t101370_ok : checkTreeNode 11 72 10 [3,1,0,9,0,8,6,0,5,2] [] [] t101370 = true := by
  dsimp only [t101370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140649_ok,t140650_ok,t140651_ok,t140652_ok]
  decide +kernel
def t101369 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t101369_ok : checkTreeNode 11 72 10 [3,1,9,0,0,8,6,0,5,2] [] [] t101369 = true := by
  decide +kernel
def t101368 : CertTree := (.dual 5 [(1,p 0x2a420e34b1c318818c2),(1,p 0x21081648e18c4),(1,p 0x162108)] [])
theorem t101368_ok : checkTreeNode 11 72 10 [3,1,0,0,0,8,6,0,5,2] [9] [] t101368 = true := by
  decide +kernel
def t101367 : CertTree := (.branch false t140645 [(2,t140646),(3,t140647),(5,t140648)])
theorem t101367_ok : checkTreeNode 11 72 10 [3,1,0,0,8,0,6,9,5,2] [] [] t101367 = true := by
  dsimp only [t101367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140645_ok,t140646_ok,t140647_ok,t140648_ok]
  decide +kernel
def t101366 : CertTree := (.branch false t140641 [(2,t140642),(3,t140643),(7,t140644)])
theorem t101366_ok : checkTreeNode 11 72 10 [3,1,0,0,8,9,6,0,5,2] [] [] t101366 = true := by
  dsimp only [t101366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140641_ok,t140642_ok,t140643_ok,t140644_ok]
  decide +kernel
def t101365 : CertTree := (.branch false t140637 [(2,t140638),(5,t140639),(7,t140640)])
theorem t101365_ok : checkTreeNode 11 72 10 [3,1,0,9,8,0,6,0,5,2] [] [] t101365 = true := by
  dsimp only [t101365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140637_ok,t140638_ok,t140639_ok,t140640_ok]
  decide +kernel
def t101364 : CertTree := (.advance 1 3 t140636)
theorem t101364_ok : checkTreeNode 11 72 10 [3,1,9,0,8,0,6,0,5,2] [] [] t101364 = true := by
  dsimp only [t101364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140636_ok]
  decide +kernel
def t101363 : CertTree := (.dual 5 [(1,p 0x54841c78c628b1c318818c2),(1,p 0x10840631848e18c4),(1,p 0x63182108)] [])
theorem t101363_ok : checkTreeNode 11 72 10 [3,1,0,0,8,0,6,0,5,2] [9] [] t101363 = true := by
  decide +kernel
def t101362 : CertTree := (.branch false t140632 [(2,t140633),(4,t140634),(5,t140635)])
theorem t101362_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,6,9,5,2] [] [] t101362 = true := by
  dsimp only [t101362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140632_ok,t140633_ok,t140634_ok,t140635_ok]
  decide +kernel
def t101361 : CertTree := (.branch false t140628 [(2,t140629),(4,t140630),(7,t140631)])
theorem t101361_ok : checkTreeNode 11 72 10 [3,1,0,8,0,9,6,0,5,2] [] [] t101361 = true := by
  dsimp only [t101361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140628_ok,t140629_ok,t140630_ok,t140631_ok]
  decide +kernel
def t101360 : CertTree := (.branch false t140624 [(2,t140625),(5,t140626),(7,t140627)])
theorem t101360_ok : checkTreeNode 11 72 10 [3,1,0,8,9,0,6,0,5,2] [] [] t101360 = true := by
  dsimp only [t101360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140624_ok,t140625_ok,t140626_ok,t140627_ok]
  decide +kernel
def t101359 : CertTree := (.advance 1 3 t140623)
theorem t101359_ok : checkTreeNode 11 72 10 [3,1,9,8,0,0,6,0,5,2] [] [] t101359 = true := by
  dsimp only [t101359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140623_ok]
  decide +kernel
def t101358 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t101358_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,6,0,5,2] [9] [] t101358 = true := by
  decide +kernel
def t101357 : CertTree := (.conflictDup 5 7 7 10)
theorem t101357_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,9,8,5,2] [] [] t101357 = true := by
  decide +kernel
def t101356 : CertTree := (.conflictDup 4 6 7 10)
theorem t101356_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,0,8,5,2] [] [] t101356 = true := by
  decide +kernel
def t101355 : CertTree := (.branch false t140619 [(2,t140620),(4,t140621),(6,t140622)])
theorem t101355_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,0,8,5,2] [] [] t101355 = true := by
  dsimp only [t101355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140619_ok,t140620_ok,t140621_ok,t140622_ok]
  decide +kernel
def t101354 : CertTree := (.conflictDup 0 3 7 9)
theorem t101354_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,0,8,5,2] [] [] t101354 = true := by
  decide +kernel
def t101353 : CertTree := (.dual 9 [(1,p 0x2241cc34b1c318818c2),(1,p 0x1e39cc34b1c318818c2),(1,p 0x1e39cc3491c318818c2),(1,p 0x1ce7162108)] [])
theorem t101353_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,0,8,5,2] [9] [] t101353 = true := by
  decide +kernel
def t101352 : CertTree := (.conflictDup 5 7 7 9)
theorem t101352_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,8,9,5,2] [] [] t101352 = true := by
  decide +kernel
def t101351 : CertTree := (.branch false t140615 [(2,t140616),(3,t140617),(7,t140618)])
theorem t101351_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,8,0,5,2] [] [] t101351 = true := by
  dsimp only [t101351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140615_ok,t140616_ok,t140617_ok,t140618_ok]
  decide +kernel
def t101350 : CertTree := (.branch false t140611 [(2,t140612),(4,t140613),(7,t140614)])
theorem t101350_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,8,0,5,2] [] [] t101350 = true := by
  dsimp only [t101350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140611_ok,t140612_ok,t140613_ok,t140614_ok]
  decide +kernel
def t101349 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t101349_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,8,0,5,2] [] [] t101349 = true := by
  decide +kernel
def t101348 : CertTree := (.dual 5 [(1,p 0x2a420e34b1c318818c2),(1,p 0x21081648e18c4),(1,p 0x162108)] [])
theorem t101348_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,8,0,5,2] [9] [] t101348 = true := by
  decide +kernel
def t101347 : CertTree := (.conflictDup 4 6 7 9)
theorem t101347_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,0,9,5,2] [] [] t101347 = true := by
  decide +kernel
def t101346 : CertTree := (.branch false t140607 [(2,t140608),(3,t140609),(7,t140610)])
theorem t101346_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,9,0,5,2] [] [] t101346 = true := by
  dsimp only [t101346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140607_ok,t140608_ok,t140609_ok,t140610_ok]
  decide +kernel
def t101345 : CertTree := (.branch false t140603 [(2,t140604),(6,t140605),(7,t140606)])
theorem t101345_ok : checkTreeNode 11 72 10 [3,1,0,9,8,6,0,0,5,2] [] [] t101345 = true := by
  dsimp only [t101345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140603_ok,t140604_ok,t140605_ok,t140606_ok]
  decide +kernel
def t101344 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t101344_ok : checkTreeNode 11 72 10 [3,1,9,0,8,6,0,0,5,2] [] [] t101344 = true := by
  decide +kernel
def t101343 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t101343_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,0,0,5,2] [9] [] t101343 = true := by
  decide +kernel
def t101342 : CertTree := (.branch false t140599 [(2,t140600),(4,t140601),(6,t140602)])
theorem t101342_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,0,9,5,2] [] [] t101342 = true := by
  dsimp only [t101342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140599_ok,t140600_ok,t140601_ok,t140602_ok]
  decide +kernel
def t101341 : CertTree := (.branch false t140595 [(2,t140596),(4,t140597),(7,t140598)])
theorem t101341_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,9,0,5,2] [] [] t101341 = true := by
  dsimp only [t101341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140595_ok,t140596_ok,t140597_ok,t140598_ok]
  decide +kernel
def t101340 : CertTree := (.branch false t140591 [(2,t140592),(6,t140593),(7,t140594)])
theorem t101340_ok : checkTreeNode 11 72 10 [3,1,0,8,9,6,0,0,5,2] [] [] t101340 = true := by
  dsimp only [t101340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140591_ok,t140592_ok,t140593_ok,t140594_ok]
  decide +kernel
def t101339 : CertTree := (.advance 1 3 t140590)
theorem t101339_ok : checkTreeNode 11 72 10 [3,1,9,8,0,6,0,0,5,2] [] [] t101339 = true := by
  dsimp only [t101339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140590_ok]
  decide +kernel
def t101338 : CertTree := (.dual 5 [(1,p 0x5511ce61a294824418818c2),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t101338_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,0,0,5,2] [9] [] t101338 = true := by
  decide +kernel
def t62528 : CertTree := (.branch false t101373 [(2,t101374),(3,t101375),(4,t101376),(5,t101377)])
theorem t62528_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,6,8,5,2] [] [] t62528 = true := by
  dsimp only [t62528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101373_ok,t101374_ok,t101375_ok,t101376_ok,t101377_ok]
  decide +kernel
def t62527 : CertTree := (.branch false t101368 [(2,t101369),(3,t101370),(4,t101371),(7,t101372)])
theorem t62527_ok : checkTreeNode 11 72 9 [3,1,0,0,0,8,6,0,5,2] [] [] t62527 = true := by
  dsimp only [t62527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101368_ok,t101369_ok,t101370_ok,t101371_ok,t101372_ok]
  decide +kernel
def t62526 : CertTree := (.branch false t101363 [(2,t101364),(3,t101365),(5,t101366),(7,t101367)])
theorem t62526_ok : checkTreeNode 11 72 9 [3,1,0,0,8,0,6,0,5,2] [] [] t62526 = true := by
  dsimp only [t62526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101363_ok,t101364_ok,t101365_ok,t101366_ok,t101367_ok]
  decide +kernel
def t62525 : CertTree := (.branch false t101358 [(2,t101359),(4,t101360),(5,t101361),(7,t101362)])
theorem t62525_ok : checkTreeNode 11 72 9 [3,1,0,8,0,0,6,0,5,2] [] [] t62525 = true := by
  dsimp only [t62525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101358_ok,t101359_ok,t101360_ok,t101361_ok,t101362_ok]
  decide +kernel
def t62524 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t62524_ok : checkTreeNode 11 72 9 [3,1,8,0,0,0,6,0,5,2] [] [] t62524 = true := by
  decide +kernel
def t62523 : CertTree := (.dual 1 [(1,p 0x21081a59218c6)] [])
theorem t62523_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,6,0,5,2] [8] [] t62523 = true := by
  decide +kernel
def t62522 : CertTree := (.branch false t101353 [(2,t101354),(3,t101355),(4,t101356),(6,t101357)])
theorem t62522_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,8,5,2] [] [] t62522 = true := by
  dsimp only [t62522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101353_ok,t101354_ok,t101355_ok,t101356_ok,t101357_ok]
  decide +kernel
def t62521 : CertTree := (.branch false t101348 [(2,t101349),(3,t101350),(4,t101351),(7,t101352)])
theorem t62521_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,8,0,5,2] [] [] t62521 = true := by
  dsimp only [t62521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101348_ok,t101349_ok,t101350_ok,t101351_ok,t101352_ok]
  decide +kernel
def t62520 : CertTree := (.branch false t101343 [(2,t101344),(3,t101345),(6,t101346),(7,t101347)])
theorem t62520_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,0,0,5,2] [] [] t62520 = true := by
  dsimp only [t62520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101343_ok,t101344_ok,t101345_ok,t101346_ok,t101347_ok]
  decide +kernel
def t62519 : CertTree := (.branch false t101338 [(2,t101339),(4,t101340),(6,t101341),(7,t101342)])
theorem t62519_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,0,0,5,2] [] [] t62519 = true := by
  dsimp only [t62519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101338_ok,t101339_ok,t101340_ok,t101341_ok,t101342_ok]
  decide +kernel
def t62518 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t62518_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,0,0,5,2] [] [] t62518 = true := by
  decide +kernel
def t62517 : CertTree := (.dual 3 [(1,p 0xa9e39cc34b1c318818c2)] [])
theorem t62517_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,0,5,2] [8] [] t62517 = true := by
  decide +kernel
def t31905 : CertTree := (.branch false t62523 [(2,t62524),(3,t62525),(4,t62526),(5,t62527),(7,t62528)])
theorem t31905_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,6,0,5,2] [] [] t31905 = true := by
  dsimp only [t31905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62523_ok,t62524_ok,t62525_ok,t62526_ok,t62527_ok,t62528_ok]
  decide +kernel
def t31904 : CertTree := (.branch false t62517 [(2,t62518),(3,t62519),(4,t62520),(6,t62521),(7,t62522)])
theorem t31904_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,0,0,5,2] [] [] t31904 = true := by
  dsimp only [t31904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62517_ok,t62518_ok,t62519_ok,t62520_ok,t62521_ok,t62522_ok]
  decide +kernel
def t13356 : CertTree := (.advance 8 10 t31905)
theorem t13356_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,6,0,5,2] [] [] t13356 = true := by
  dsimp only [t13356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31905_ok]
  decide +kernel
def t13355 : CertTree := (.advance 8 10 t31904)
theorem t13355_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,0,0,5,2] [] [] t13355 = true := by
  dsimp only [t13355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31904_ok]
  decide +kernel
end Pure11L72
