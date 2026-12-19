import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224023 : CertTree := (.conflictDup 0 3 7 10)
theorem t224023_ok : checkTreeNode 11 72 15 [3,1,14,2,8,9,13,7,5,6] [] [] t224023 = true := by
  decide +kernel
def t224022 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224022_ok : checkTreeNode 11 72 15 [3,1,0,2,8,9,13,7,5,6] [14] [] t224022 = true := by
  decide +kernel
def t224021 : CertTree := (.conflictDup 0 3 7 10)
theorem t224021_ok : checkTreeNode 11 72 15 [3,1,14,2,8,13,9,6,5,7] [] [] t224021 = true := by
  decide +kernel
def t224020 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224020_ok : checkTreeNode 11 72 15 [3,1,0,2,8,13,9,6,5,7] [14] [] t224020 = true := by
  decide +kernel
def t215682 : CertTree := (.conflictDup 2 5 6 8)
theorem t215682_ok : checkTreeNode 11 72 14 [3,1,13,2,6,9,10,11,7,5] [] [] t215682 = true := by
  decide +kernel
def t215681 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215681_ok : checkTreeNode 11 72 14 [3,1,0,2,6,9,10,11,7,5] [13] [] t215681 = true := by
  decide +kernel
def t215680 : CertTree := (.conflictDup 4 6 6 9)
theorem t215680_ok : checkTreeNode 11 72 14 [3,1,0,2,8,13,9,7,5,6] [] [] t215680 = true := by
  decide +kernel
def t215679 : CertTree := (.conflictDup 0 5 6 10)
theorem t215679_ok : checkTreeNode 11 72 14 [3,1,13,2,8,0,9,7,5,6] [] [] t215679 = true := by
  decide +kernel
def t215678 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215678_ok : checkTreeNode 11 72 14 [3,1,0,2,8,0,9,7,5,6] [13] [] t215678 = true := by
  decide +kernel
def t215677 : CertTree := (.branch false t224022 [(2,t224023)])
theorem t215677_ok : checkTreeNode 11 72 14 [3,1,0,2,8,9,13,7,5,6] [] [] t215677 = true := by
  dsimp only [t215677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224022_ok,t224023_ok]
  decide +kernel
def t215676 : CertTree := (.conflictDup 0 3 4 6)
theorem t215676_ok : checkTreeNode 11 72 14 [3,1,13,2,8,9,0,7,5,6] [] [] t215676 = true := by
  decide +kernel
def t215675 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215675_ok : checkTreeNode 11 72 14 [3,1,0,2,8,9,0,7,5,6] [13] [] t215675 = true := by
  decide +kernel
def t215674 : CertTree := (.conflictDup 1 3 7 9)
theorem t215674_ok : checkTreeNode 11 72 14 [3,1,13,2,8,7,12,9,5,6] [] [] t215674 = true := by
  decide +kernel
def t215673 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215673_ok : checkTreeNode 11 72 14 [3,1,0,2,8,7,12,9,5,6] [13] [] t215673 = true := by
  decide +kernel
def t215672 : CertTree := (.branch false t224020 [(2,t224021)])
theorem t215672_ok : checkTreeNode 11 72 14 [3,1,0,2,8,13,9,6,5,7] [] [] t215672 = true := by
  dsimp only [t215672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224020_ok,t224021_ok]
  decide +kernel
def t215671 : CertTree := (.conflictDup 0 5 6 10)
theorem t215671_ok : checkTreeNode 11 72 14 [3,1,13,2,8,0,9,6,5,7] [] [] t215671 = true := by
  decide +kernel
def t215670 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215670_ok : checkTreeNode 11 72 14 [3,1,0,2,8,0,9,6,5,7] [13] [] t215670 = true := by
  decide +kernel
def t215669 : CertTree := (.conflictDup 3 6 6 8)
theorem t215669_ok : checkTreeNode 11 72 14 [3,1,0,2,8,9,13,6,5,7] [] [] t215669 = true := by
  decide +kernel
def t215668 : CertTree := (.conflictDup 0 3 4 6)
theorem t215668_ok : checkTreeNode 11 72 14 [3,1,13,2,8,9,0,6,5,7] [] [] t215668 = true := by
  decide +kernel
def t215667 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215667_ok : checkTreeNode 11 72 14 [3,1,0,2,8,9,0,6,5,7] [13] [] t215667 = true := by
  decide +kernel
def t215666 : CertTree := (.conflictDup 2 4 7 9)
theorem t215666_ok : checkTreeNode 11 72 14 [3,1,13,2,9,8,6,10,5,7] [] [] t215666 = true := by
  decide +kernel
def t215665 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215665_ok : checkTreeNode 11 72 14 [3,1,0,2,9,8,6,10,5,7] [13] [] t215665 = true := by
  decide +kernel
def t198851 : CertTree := (.branch false t215681 [(2,t215682)])
theorem t198851_ok : checkTreeNode 11 72 13 [3,1,0,2,6,9,10,11,7,5] [] [] t198851 = true := by
  dsimp only [t198851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215681_ok,t215682_ok]
  decide +kernel
def t198850 : CertTree := (.branch false t215678 [(2,t215679),(5,t215680)])
theorem t198850_ok : checkTreeNode 11 72 13 [3,1,0,2,8,0,9,7,5,6] [] [] t198850 = true := by
  dsimp only [t198850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215678_ok,t215679_ok,t215680_ok]
  decide +kernel
def t198849 : CertTree := (.branch false t215675 [(2,t215676),(6,t215677)])
theorem t198849_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,0,7,5,6] [] [] t198849 = true := by
  dsimp only [t198849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215675_ok,t215676_ok,t215677_ok]
  decide +kernel
def t198848 : CertTree := (.conflictDup 4 6 7 10)
theorem t198848_ok : checkTreeNode 11 72 13 [3,1,0,2,8,12,7,9,5,6] [] [] t198848 = true := by
  decide +kernel
def t198847 : CertTree := (.conflictDup 2 4 7 9)
theorem t198847_ok : checkTreeNode 11 72 13 [3,1,12,2,8,0,7,9,5,6] [] [] t198847 = true := by
  decide +kernel
def t198846 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198846_ok : checkTreeNode 11 72 13 [3,1,0,2,8,0,7,9,5,6] [12] [] t198846 = true := by
  decide +kernel
def t198845 : CertTree := (.conflictDup 4 6 7 9)
theorem t198845_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,7,12,5,6] [] [] t198845 = true := by
  decide +kernel
def t198844 : CertTree := (.conflictDup 0 3 5 7)
theorem t198844_ok : checkTreeNode 11 72 13 [3,1,12,2,8,9,7,0,5,6] [] [] t198844 = true := by
  decide +kernel
def t198843 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198843_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,7,0,5,6] [12] [] t198843 = true := by
  decide +kernel
def t198842 : CertTree := (.branch false t215673 [(2,t215674)])
theorem t198842_ok : checkTreeNode 11 72 13 [3,1,0,2,8,7,12,9,5,6] [] [] t198842 = true := by
  dsimp only [t198842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215673_ok,t215674_ok]
  decide +kernel
def t198841 : CertTree := (.conflictDup 2 4 7 9)
theorem t198841_ok : checkTreeNode 11 72 13 [3,1,12,2,8,7,0,9,5,6] [] [] t198841 = true := by
  decide +kernel
def t198840 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198840_ok : checkTreeNode 11 72 13 [3,1,0,2,8,7,0,9,5,6] [12] [] t198840 = true := by
  decide +kernel
def t198839 : CertTree := (.conflictDup 3 6 7 9)
theorem t198839_ok : checkTreeNode 11 72 13 [3,1,0,2,8,7,9,12,5,6] [] [] t198839 = true := by
  decide +kernel
def t198838 : CertTree := (.conflictDup 0 3 5 7)
theorem t198838_ok : checkTreeNode 11 72 13 [3,1,12,2,8,7,9,0,5,6] [] [] t198838 = true := by
  decide +kernel
def t198837 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198837_ok : checkTreeNode 11 72 13 [3,1,0,2,8,7,9,0,5,6] [12] [] t198837 = true := by
  decide +kernel
def t198836 : CertTree := (.conflictDup 4 6 7 10)
theorem t198836_ok : checkTreeNode 11 72 13 [3,1,0,2,7,12,10,8,5,6] [] [] t198836 = true := by
  decide +kernel
def t198835 : CertTree := (.conflictDup 1 3 7 9)
theorem t198835_ok : checkTreeNode 11 72 13 [3,1,12,2,7,0,10,8,5,6] [] [] t198835 = true := by
  decide +kernel
def t198834 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198834_ok : checkTreeNode 11 72 13 [3,1,0,2,7,0,10,8,5,6] [12] [] t198834 = true := by
  decide +kernel
def t198833 : CertTree := (.conflictDup 3 6 7 10)
theorem t198833_ok : checkTreeNode 11 72 13 [3,1,0,2,7,12,8,10,5,6] [] [] t198833 = true := by
  decide +kernel
def t198832 : CertTree := (.conflictDup 2 5 7 10)
theorem t198832_ok : checkTreeNode 11 72 13 [3,1,12,2,7,0,8,10,5,6] [] [] t198832 = true := by
  decide +kernel
def t198831 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198831_ok : checkTreeNode 11 72 13 [3,1,0,2,7,0,8,10,5,6] [12] [] t198831 = true := by
  decide +kernel
def t198830 : CertTree := (.conflictDup 4 6 7 9)
theorem t198830_ok : checkTreeNode 11 72 13 [3,1,0,2,7,10,8,12,5,6] [] [] t198830 = true := by
  decide +kernel
def t198829 : CertTree := (.conflictDup 0 4 5 7)
theorem t198829_ok : checkTreeNode 11 72 13 [3,1,12,2,7,10,8,0,5,6] [] [] t198829 = true := by
  decide +kernel
def t198828 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198828_ok : checkTreeNode 11 72 13 [3,1,0,2,7,10,8,0,5,6] [12] [] t198828 = true := by
  decide +kernel
def t198827 : CertTree := (.conflictDup 3 6 7 9)
theorem t198827_ok : checkTreeNode 11 72 13 [3,1,0,2,7,8,10,12,5,6] [] [] t198827 = true := by
  decide +kernel
def t198826 : CertTree := (.conflictDup 0 4 5 7)
theorem t198826_ok : checkTreeNode 11 72 13 [3,1,12,2,7,8,10,0,5,6] [] [] t198826 = true := by
  decide +kernel
def t198825 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198825_ok : checkTreeNode 11 72 13 [3,1,0,2,7,8,10,0,5,6] [12] [] t198825 = true := by
  decide +kernel
def t198824 : CertTree := (.branch false t215670 [(2,t215671),(5,t215672)])
theorem t198824_ok : checkTreeNode 11 72 13 [3,1,0,2,8,0,9,6,5,7] [] [] t198824 = true := by
  dsimp only [t198824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215670_ok,t215671_ok,t215672_ok]
  decide +kernel
def t198823 : CertTree := (.branch false t215667 [(2,t215668),(6,t215669)])
theorem t198823_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,0,6,5,7] [] [] t198823 = true := by
  dsimp only [t198823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215667_ok,t215668_ok,t215669_ok]
  decide +kernel
def t198822 : CertTree := (.branch false t215665 [(2,t215666)])
theorem t198822_ok : checkTreeNode 11 72 13 [3,1,0,2,9,8,6,10,5,7] [] [] t198822 = true := by
  dsimp only [t198822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215665_ok,t215666_ok]
  decide +kernel
def t171379 : CertTree := (.conflictDup 5 7 7 10)
theorem t171379_ok : checkTreeNode 11 72 12 [3,1,0,2,6,11,10,9,7,5] [] [] t171379 = true := by
  decide +kernel
def t171378 : CertTree := (.conflictDup 1 3 8 10)
theorem t171378_ok : checkTreeNode 11 72 12 [3,1,11,2,6,0,10,9,7,5] [] [] t171378 = true := by
  decide +kernel
def t171377 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171377_ok : checkTreeNode 11 72 12 [3,1,0,2,6,0,10,9,7,5] [11] [] t171377 = true := by
  decide +kernel
def t171376 : CertTree := (.conflictDup 4 6 7 9)
theorem t171376_ok : checkTreeNode 11 72 12 [3,1,0,2,6,11,9,10,7,5] [] [] t171376 = true := by
  decide +kernel
def t171375 : CertTree := (.conflictDup 1 3 8 10)
theorem t171375_ok : checkTreeNode 11 72 12 [3,1,11,2,6,0,9,10,7,5] [] [] t171375 = true := by
  decide +kernel
def t171374 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171374_ok : checkTreeNode 11 72 12 [3,1,0,2,6,0,9,10,7,5] [11] [] t171374 = true := by
  decide +kernel
def t171373 : CertTree := (.conflictDup 3 6 7 9)
theorem t171373_ok : checkTreeNode 11 72 12 [3,1,0,2,6,10,9,11,7,5] [] [] t171373 = true := by
  decide +kernel
def t171372 : CertTree := (.conflictDup 1 3 8 10)
theorem t171372_ok : checkTreeNode 11 72 12 [3,1,11,2,6,10,9,0,7,5] [] [] t171372 = true := by
  decide +kernel
def t171371 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171371_ok : checkTreeNode 11 72 12 [3,1,0,2,6,10,9,0,7,5] [11] [] t171371 = true := by
  decide +kernel
def t171370 : CertTree := (.advance 8 10 t198851)
theorem t171370_ok : checkTreeNode 11 72 12 [3,1,0,2,6,9,10,11,7,5] [] [] t171370 = true := by
  dsimp only [t171370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198851_ok]
  decide +kernel
def t171369 : CertTree := (.conflictDup 1 3 8 10)
theorem t171369_ok : checkTreeNode 11 72 12 [3,1,11,2,6,9,10,0,7,5] [] [] t171369 = true := by
  decide +kernel
def t171368 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171368_ok : checkTreeNode 11 72 12 [3,1,0,2,6,9,10,0,7,5] [11] [] t171368 = true := by
  decide +kernel
def t171367 : CertTree := (.conflictDup 5 7 7 10)
theorem t171367_ok : checkTreeNode 11 72 12 [3,1,0,2,6,11,10,7,9,5] [] [] t171367 = true := by
  decide +kernel
def t171366 : CertTree := (.conflictDup 1 4 8 10)
theorem t171366_ok : checkTreeNode 11 72 12 [3,1,11,2,6,0,10,7,9,5] [] [] t171366 = true := by
  decide +kernel
def t171365 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171365_ok : checkTreeNode 11 72 12 [3,1,0,2,6,0,10,7,9,5] [11] [] t171365 = true := by
  decide +kernel
def t171364 : CertTree := (.conflictDup 4 6 7 9)
theorem t171364_ok : checkTreeNode 11 72 12 [3,1,0,2,6,11,9,7,10,5] [] [] t171364 = true := by
  decide +kernel
def t171363 : CertTree := (.conflictDup 0 3 8 10)
theorem t171363_ok : checkTreeNode 11 72 12 [3,1,11,2,6,0,9,7,10,5] [] [] t171363 = true := by
  decide +kernel
def t171362 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171362_ok : checkTreeNode 11 72 12 [3,1,0,2,6,0,9,7,10,5] [11] [] t171362 = true := by
  decide +kernel
def t171361 : CertTree := (.advance 7 9 t198850)
theorem t171361_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,9,7,5,6] [] [] t171361 = true := by
  dsimp only [t171361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198850_ok]
  decide +kernel
def t171360 : CertTree := (.advance 7 9 t198849)
theorem t171360_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,0,7,5,6] [] [] t171360 = true := by
  dsimp only [t171360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198849_ok]
  decide +kernel
def t171359 : CertTree := (.branch false t198846 [(2,t198847),(5,t198848)])
theorem t171359_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,7,9,5,6] [] [] t171359 = true := by
  dsimp only [t171359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198846_ok,t198847_ok,t198848_ok]
  decide +kernel
def t171358 : CertTree := (.branch false t198843 [(2,t198844),(7,t198845)])
theorem t171358_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,7,0,5,6] [] [] t171358 = true := by
  dsimp only [t171358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198843_ok,t198844_ok,t198845_ok]
  decide +kernel
def t171357 : CertTree := (.branch false t198840 [(2,t198841),(6,t198842)])
theorem t171357_ok : checkTreeNode 11 72 12 [3,1,0,2,8,7,0,9,5,6] [] [] t171357 = true := by
  dsimp only [t171357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198840_ok,t198841_ok,t198842_ok]
  decide +kernel
def t171356 : CertTree := (.branch false t198837 [(2,t198838),(7,t198839)])
theorem t171356_ok : checkTreeNode 11 72 12 [3,1,0,2,8,7,9,0,5,6] [] [] t171356 = true := by
  dsimp only [t171356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198837_ok,t198838_ok,t198839_ok]
  decide +kernel
def t171355 : CertTree := (.branch false t198834 [(2,t198835),(5,t198836)])
theorem t171355_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,10,8,5,6] [] [] t171355 = true := by
  dsimp only [t171355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198834_ok,t198835_ok,t198836_ok]
  decide +kernel
def t171354 : CertTree := (.branch false t198831 [(2,t198832),(5,t198833)])
theorem t171354_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,8,10,5,6] [] [] t171354 = true := by
  dsimp only [t171354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198831_ok,t198832_ok,t198833_ok]
  decide +kernel
def t171353 : CertTree := (.branch false t198828 [(2,t198829),(7,t198830)])
theorem t171353_ok : checkTreeNode 11 72 12 [3,1,0,2,7,10,8,0,5,6] [] [] t171353 = true := by
  dsimp only [t171353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198828_ok,t198829_ok,t198830_ok]
  decide +kernel
def t171352 : CertTree := (.branch false t198825 [(2,t198826),(7,t198827)])
theorem t171352_ok : checkTreeNode 11 72 12 [3,1,0,2,7,8,10,0,5,6] [] [] t171352 = true := by
  dsimp only [t171352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198825_ok,t198826_ok,t198827_ok]
  decide +kernel
def t171351 : CertTree := (.advance 8 10 t198824)
theorem t171351_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,9,6,5,7] [] [] t171351 = true := by
  dsimp only [t171351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198824_ok]
  decide +kernel
def t171350 : CertTree := (.advance 8 10 t198823)
theorem t171350_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,0,6,5,7] [] [] t171350 = true := by
  dsimp only [t171350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198823_ok]
  decide +kernel
def t171349 : CertTree := (.advance 8 10 t198822)
theorem t171349_ok : checkTreeNode 11 72 12 [3,1,0,2,9,8,6,10,5,7] [] [] t171349 = true := by
  dsimp only [t171349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198822_ok]
  decide +kernel
def t171348 : CertTree := (.conflictDup 3 6 7 10)
theorem t171348_ok : checkTreeNode 11 72 12 [3,1,0,2,8,11,6,9,5,7] [] [] t171348 = true := by
  decide +kernel
def t171347 : CertTree := (.conflictDup 1 3 8 10)
theorem t171347_ok : checkTreeNode 11 72 12 [3,1,11,2,8,0,6,9,5,7] [] [] t171347 = true := by
  decide +kernel
def t171346 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171346_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,6,9,5,7] [11] [] t171346 = true := by
  decide +kernel
def t171345 : CertTree := (.conflictDup 4 7 7 10)
theorem t171345_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,6,11,5,7] [] [] t171345 = true := by
  decide +kernel
def t171344 : CertTree := (.conflictDup 1 3 8 10)
theorem t171344_ok : checkTreeNode 11 72 12 [3,1,11,2,8,9,6,0,5,7] [] [] t171344 = true := by
  decide +kernel
def t171343 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171343_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,6,0,5,7] [11] [] t171343 = true := by
  decide +kernel
def t135848 : CertTree := (.branch false t171377 [(2,t171378),(5,t171379)])
theorem t135848_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,10,9,7,5] [] [] t135848 = true := by
  dsimp only [t135848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171377_ok,t171378_ok,t171379_ok]
  decide +kernel
def t135847 : CertTree := (.conflictDup 4 6 7 9)
theorem t135847_ok : checkTreeNode 11 72 11 [3,1,0,2,6,10,0,9,7,5] [] [] t135847 = true := by
  decide +kernel
def t135846 : CertTree := (.conflictDup 2 4 8 10)
theorem t135846_ok : checkTreeNode 11 72 11 [3,1,10,2,6,0,0,9,7,5] [] [] t135846 = true := by
  decide +kernel
def t135845 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135845_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,0,9,7,5] [10] [] t135845 = true := by
  decide +kernel
def t135844 : CertTree := (.branch false t171374 [(2,t171375),(5,t171376)])
theorem t135844_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,9,10,7,5] [] [] t135844 = true := by
  dsimp only [t135844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171374_ok,t171375_ok,t171376_ok]
  decide +kernel
def t135843 : CertTree := (.branch false t171371 [(2,t171372),(7,t171373)])
theorem t135843_ok : checkTreeNode 11 72 11 [3,1,0,2,6,10,9,0,7,5] [] [] t135843 = true := by
  dsimp only [t135843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171371_ok,t171372_ok,t171373_ok]
  decide +kernel
def t135842 : CertTree := (.conflictDup 2 4 8 10)
theorem t135842_ok : checkTreeNode 11 72 11 [3,1,10,2,6,0,9,0,7,5] [] [] t135842 = true := by
  decide +kernel
def t135841 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t135841_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,9,0,7,5] [10] [] t135841 = true := by
  decide +kernel
def t135840 : CertTree := (.conflictDup 3 6 7 9)
theorem t135840_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,0,10,7,5] [] [] t135840 = true := by
  decide +kernel
def t135839 : CertTree := (.branch false t171368 [(2,t171369),(7,t171370)])
theorem t135839_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,10,0,7,5] [] [] t135839 = true := by
  dsimp only [t135839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171368_ok,t171369_ok,t171370_ok]
  decide +kernel
def t135838 : CertTree := (.conflictDup 2 4 8 10)
theorem t135838_ok : checkTreeNode 11 72 11 [3,1,10,2,6,9,0,0,7,5] [] [] t135838 = true := by
  decide +kernel
def t135837 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135837_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,0,0,7,5] [10] [] t135837 = true := by
  decide +kernel
def t135836 : CertTree := (.branch false t171365 [(2,t171366),(5,t171367)])
theorem t135836_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,10,7,9,5] [] [] t135836 = true := by
  dsimp only [t135836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171365_ok,t171366_ok,t171367_ok]
  decide +kernel
def t135835 : CertTree := (.conflictDup 4 6 7 9)
theorem t135835_ok : checkTreeNode 11 72 11 [3,1,0,2,6,10,0,7,9,5] [] [] t135835 = true := by
  decide +kernel
def t135834 : CertTree := (.conflictDup 0 3 8 10)
theorem t135834_ok : checkTreeNode 11 72 11 [3,1,10,2,6,0,0,7,9,5] [] [] t135834 = true := by
  decide +kernel
def t135833 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135833_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,0,7,9,5] [10] [] t135833 = true := by
  decide +kernel
def t135832 : CertTree := (.branch false t171362 [(2,t171363),(5,t171364)])
theorem t135832_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,9,7,10,5] [] [] t135832 = true := by
  dsimp only [t135832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171362_ok,t171363_ok,t171364_ok]
  decide +kernel
def t135831 : CertTree := (.conflictDup 4 6 6 8)
theorem t135831_ok : checkTreeNode 11 72 11 [3,1,0,2,6,10,9,7,0,5] [] [] t135831 = true := by
  decide +kernel
def t135830 : CertTree := (.conflictDup 0 4 6 8)
theorem t135830_ok : checkTreeNode 11 72 11 [3,1,10,2,6,0,9,7,0,5] [] [] t135830 = true := by
  decide +kernel
def t135829 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t135829_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,9,7,0,5] [10] [] t135829 = true := by
  decide +kernel
def t135828 : CertTree := (.conflictDup 4 6 8 10)
theorem t135828_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,0,7,10,5] [] [] t135828 = true := by
  decide +kernel
def t135827 : CertTree := (.conflictDup 3 6 6 8)
theorem t135827_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,10,7,0,5] [] [] t135827 = true := by
  decide +kernel
def t135826 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t135826_ok : checkTreeNode 11 72 11 [3,1,10,2,6,9,0,7,0,5] [] [] t135826 = true := by
  decide +kernel
def t135825 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t135825_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,0,7,0,5] [10] [] t135825 = true := by
  decide +kernel
def t135824 : CertTree := (.conflictDup 3 5 7 9)
theorem t135824_ok : checkTreeNode 11 72 11 [3,1,0,2,10,9,8,7,5,6] [] [] t135824 = true := by
  decide +kernel
def t135823 : CertTree := (.conflictDup 1 3 8 10)
theorem t135823_ok : checkTreeNode 11 72 11 [3,1,10,2,0,9,8,7,5,6] [] [] t135823 = true := by
  decide +kernel
def t135822 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135822_ok : checkTreeNode 11 72 11 [3,1,0,2,0,9,8,7,5,6] [10] [] t135822 = true := by
  decide +kernel
def t135821 : CertTree := (.conflictDup 4 6 7 10)
theorem t135821_ok : checkTreeNode 11 72 11 [3,1,0,2,10,8,9,7,5,6] [] [] t135821 = true := by
  decide +kernel
def t135820 : CertTree := (.conflictDup 1 3 8 10)
theorem t135820_ok : checkTreeNode 11 72 11 [3,1,10,2,0,8,9,7,5,6] [] [] t135820 = true := by
  decide +kernel
def t135819 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135819_ok : checkTreeNode 11 72 11 [3,1,0,2,0,8,9,7,5,6] [10] [] t135819 = true := by
  decide +kernel
def t135818 : CertTree := (.advance 8 10 t171361)
theorem t135818_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,9,7,5,6] [] [] t135818 = true := by
  dsimp only [t135818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171361_ok]
  decide +kernel
def t135817 : CertTree := (.advance 8 10 t171360)
theorem t135817_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,0,7,5,6] [] [] t135817 = true := by
  dsimp only [t135817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171360_ok]
  decide +kernel
def t135816 : CertTree := (.conflictDup 4 6 7 10)
theorem t135816_ok : checkTreeNode 11 72 11 [3,1,0,2,10,9,7,8,5,6] [] [] t135816 = true := by
  decide +kernel
def t135815 : CertTree := (.conflictDup 1 3 8 10)
theorem t135815_ok : checkTreeNode 11 72 11 [3,1,10,2,0,9,7,8,5,6] [] [] t135815 = true := by
  decide +kernel
def t135814 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135814_ok : checkTreeNode 11 72 11 [3,1,0,2,0,9,7,8,5,6] [10] [] t135814 = true := by
  decide +kernel
def t135813 : CertTree := (.conflictDup 3 6 7 10)
theorem t135813_ok : checkTreeNode 11 72 11 [3,1,0,2,10,8,7,9,5,6] [] [] t135813 = true := by
  decide +kernel
def t135812 : CertTree := (.conflictDup 1 3 8 10)
theorem t135812_ok : checkTreeNode 11 72 11 [3,1,10,2,0,8,7,9,5,6] [] [] t135812 = true := by
  decide +kernel
def t135811 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135811_ok : checkTreeNode 11 72 11 [3,1,0,2,0,8,7,9,5,6] [10] [] t135811 = true := by
  decide +kernel
def t135810 : CertTree := (.advance 8 10 t171359)
theorem t135810_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,7,9,5,6] [] [] t135810 = true := by
  dsimp only [t135810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171359_ok]
  decide +kernel
def t135809 : CertTree := (.advance 8 10 t171358)
theorem t135809_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,7,0,5,6] [] [] t135809 = true := by
  dsimp only [t135809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171358_ok]
  decide +kernel
def t135808 : CertTree := (.conflictDup 3 6 7 10)
theorem t135808_ok : checkTreeNode 11 72 11 [3,1,0,2,10,7,9,8,5,6] [] [] t135808 = true := by
  decide +kernel
def t135807 : CertTree := (.conflictDup 1 3 8 10)
theorem t135807_ok : checkTreeNode 11 72 11 [3,1,10,2,0,7,9,8,5,6] [] [] t135807 = true := by
  decide +kernel
def t135806 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135806_ok : checkTreeNode 11 72 11 [3,1,0,2,0,7,9,8,5,6] [10] [] t135806 = true := by
  decide +kernel
def t135805 : CertTree := (.conflictDup 4 6 6 8)
theorem t135805_ok : checkTreeNode 11 72 11 [3,1,0,2,10,7,8,9,5,6] [] [] t135805 = true := by
  decide +kernel
def t135804 : CertTree := (.conflictDup 1 3 8 10)
theorem t135804_ok : checkTreeNode 11 72 11 [3,1,10,2,0,7,8,9,5,6] [] [] t135804 = true := by
  decide +kernel
def t135803 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135803_ok : checkTreeNode 11 72 11 [3,1,0,2,0,7,8,9,5,6] [10] [] t135803 = true := by
  decide +kernel
def t135802 : CertTree := (.advance 8 10 t171357)
theorem t135802_ok : checkTreeNode 11 72 11 [3,1,0,2,8,7,0,9,5,6] [] [] t135802 = true := by
  dsimp only [t135802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171357_ok]
  decide +kernel
def t135801 : CertTree := (.advance 8 10 t171356)
theorem t135801_ok : checkTreeNode 11 72 11 [3,1,0,2,8,7,9,0,5,6] [] [] t135801 = true := by
  dsimp only [t135801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171356_ok]
  decide +kernel
def t135800 : CertTree := (.advance 8 10 t171355)
theorem t135800_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,10,8,5,6] [] [] t135800 = true := by
  dsimp only [t135800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171355_ok]
  decide +kernel
def t135799 : CertTree := (.conflictDup 3 6 7 10)
theorem t135799_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,0,8,5,6] [] [] t135799 = true := by
  decide +kernel
def t135798 : CertTree := (.conflictDup 1 3 8 10)
theorem t135798_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,0,8,5,6] [] [] t135798 = true := by
  decide +kernel
def t135797 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135797_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,0,8,5,6] [10] [] t135797 = true := by
  decide +kernel
def t135796 : CertTree := (.advance 8 10 t171354)
theorem t135796_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,8,10,5,6] [] [] t135796 = true := by
  dsimp only [t135796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171354_ok]
  decide +kernel
def t135795 : CertTree := (.advance 8 10 t171353)
theorem t135795_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,8,0,5,6] [] [] t135795 = true := by
  dsimp only [t135795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171353_ok]
  decide +kernel
def t135794 : CertTree := (.conflictDup 1 3 8 10)
theorem t135794_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,8,0,5,6] [] [] t135794 = true := by
  decide +kernel
def t135793 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t135793_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,8,0,5,6] [10] [] t135793 = true := by
  decide +kernel
def t135792 : CertTree := (.conflictDup 4 6 7 9)
theorem t135792_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,0,10,5,6] [] [] t135792 = true := by
  decide +kernel
def t135791 : CertTree := (.advance 8 10 t171352)
theorem t135791_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,10,0,5,6] [] [] t135791 = true := by
  dsimp only [t135791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171352_ok]
  decide +kernel
def t135790 : CertTree := (.conflictDup 1 3 8 10)
theorem t135790_ok : checkTreeNode 11 72 11 [3,1,10,2,7,8,0,0,5,6] [] [] t135790 = true := by
  decide +kernel
def t135789 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135789_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,0,0,5,6] [10] [] t135789 = true := by
  decide +kernel
def t135788 : CertTree := (.conflictDup 3 5 8 10)
theorem t135788_ok : checkTreeNode 11 72 11 [3,1,0,2,10,9,8,6,5,7] [] [] t135788 = true := by
  decide +kernel
def t135787 : CertTree := (.conflictDup 2 4 8 10)
theorem t135787_ok : checkTreeNode 11 72 11 [3,1,10,2,0,9,8,6,5,7] [] [] t135787 = true := by
  decide +kernel
def t135786 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135786_ok : checkTreeNode 11 72 11 [3,1,0,2,0,9,8,6,5,7] [10] [] t135786 = true := by
  decide +kernel
def t135785 : CertTree := (.conflictDup 3 5 8 10)
theorem t135785_ok : checkTreeNode 11 72 11 [3,1,0,2,10,8,9,6,5,7] [] [] t135785 = true := by
  decide +kernel
def t135784 : CertTree := (.conflictDup 2 4 8 10)
theorem t135784_ok : checkTreeNode 11 72 11 [3,1,10,2,0,8,9,6,5,7] [] [] t135784 = true := by
  decide +kernel
def t135783 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135783_ok : checkTreeNode 11 72 11 [3,1,0,2,0,8,9,6,5,7] [10] [] t135783 = true := by
  decide +kernel
def t135782 : CertTree := (.advance 7 9 t171351)
theorem t135782_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,9,6,5,7] [] [] t135782 = true := by
  dsimp only [t135782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171351_ok]
  decide +kernel
def t135781 : CertTree := (.advance 7 9 t171350)
theorem t135781_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,0,6,5,7] [] [] t135781 = true := by
  dsimp only [t135781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171350_ok]
  decide +kernel
def t135780 : CertTree := (.dual 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] [])
theorem t135780_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,10,6,5,8] [] [] t135780 = true := by
  decide +kernel
def t135779 : CertTree := (.conflictDup 3 6 7 10)
theorem t135779_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,0,6,5,8] [] [] t135779 = true := by
  decide +kernel
def t135778 : CertTree := (.conflictDup 1 4 8 10)
theorem t135778_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,0,6,5,8] [] [] t135778 = true := by
  decide +kernel
def t135777 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135777_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,0,6,5,8] [10] [] t135777 = true := by
  decide +kernel
def t135776 : CertTree := (.conflictDup 3 5 8 10)
theorem t135776_ok : checkTreeNode 11 72 11 [3,1,0,2,10,9,6,8,5,7] [] [] t135776 = true := by
  decide +kernel
def t135775 : CertTree := (.conflictDup 2 4 8 10)
theorem t135775_ok : checkTreeNode 11 72 11 [3,1,10,2,0,9,6,8,5,7] [] [] t135775 = true := by
  decide +kernel
def t135774 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135774_ok : checkTreeNode 11 72 11 [3,1,0,2,0,9,6,8,5,7] [10] [] t135774 = true := by
  decide +kernel
def t135773 : CertTree := (.conflictDup 4 6 6 9)
theorem t135773_ok : checkTreeNode 11 72 11 [3,1,0,2,9,10,6,8,5,7] [] [] t135773 = true := by
  decide +kernel
def t135772 : CertTree := (.conflictDup 2 4 8 10)
theorem t135772_ok : checkTreeNode 11 72 11 [3,1,10,2,9,0,6,8,5,7] [] [] t135772 = true := by
  decide +kernel
def t135771 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135771_ok : checkTreeNode 11 72 11 [3,1,0,2,9,0,6,8,5,7] [10] [] t135771 = true := by
  decide +kernel
def t135770 : CertTree := (.advance 3 5 t171349)
theorem t135770_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,6,10,5,7] [] [] t135770 = true := by
  dsimp only [t135770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171349_ok]
  decide +kernel
def t135769 : CertTree := (.conflictDup 2 4 8 10)
theorem t135769_ok : checkTreeNode 11 72 11 [3,1,10,2,9,8,6,0,5,7] [] [] t135769 = true := by
  decide +kernel
def t135768 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135768_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,6,0,5,7] [10] [] t135768 = true := by
  decide +kernel
def t135767 : CertTree := (.branch false t171346 [(2,t171347),(5,t171348)])
theorem t135767_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,6,9,5,7] [] [] t135767 = true := by
  dsimp only [t135767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171346_ok,t171347_ok,t171348_ok]
  decide +kernel
def t135766 : CertTree := (.branch false t171343 [(2,t171344),(7,t171345)])
theorem t135766_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,6,0,5,7] [] [] t135766 = true := by
  dsimp only [t135766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171343_ok,t171344_ok,t171345_ok]
  decide +kernel
def t96951 : CertTree := (.branch false t135845 [(2,t135846),(5,t135847),(6,t135848)])
theorem t96951_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,0,9,7,5] [] [] t96951 = true := by
  dsimp only [t96951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135845_ok,t135846_ok,t135847_ok,t135848_ok]
  decide +kernel
def t96950 : CertTree := (.branch false t135841 [(2,t135842),(5,t135843),(7,t135844)])
theorem t96950_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,9,0,7,5] [] [] t96950 = true := by
  dsimp only [t96950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135841_ok,t135842_ok,t135843_ok,t135844_ok]
  decide +kernel
def t96949 : CertTree := (.branch false t135837 [(2,t135838),(6,t135839),(7,t135840)])
theorem t96949_ok : checkTreeNode 11 72 10 [3,1,0,2,6,9,0,0,7,5] [] [] t96949 = true := by
  dsimp only [t96949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135837_ok,t135838_ok,t135839_ok,t135840_ok]
  decide +kernel
def t96948 : CertTree := (.conflictDup 1 4 8 10)
theorem t96948_ok : checkTreeNode 11 72 10 [3,1,9,2,6,0,0,0,7,5] [] [] t96948 = true := by
  decide +kernel
def t96947 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96947_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,0,0,7,5] [9] [] t96947 = true := by
  decide +kernel
def t96946 : CertTree := (.branch false t135833 [(2,t135834),(5,t135835),(6,t135836)])
theorem t96946_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,0,7,9,5] [] [] t96946 = true := by
  dsimp only [t96946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135833_ok,t135834_ok,t135835_ok,t135836_ok]
  decide +kernel
def t96945 : CertTree := (.branch false t135829 [(2,t135830),(5,t135831),(8,t135832)])
theorem t96945_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,9,7,0,5] [] [] t96945 = true := by
  dsimp only [t96945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135829_ok,t135830_ok,t135831_ok,t135832_ok]
  decide +kernel
def t96944 : CertTree := (.branch false t135825 [(2,t135826),(6,t135827),(8,t135828)])
theorem t96944_ok : checkTreeNode 11 72 10 [3,1,0,2,6,9,0,7,0,5] [] [] t96944 = true := by
  dsimp only [t96944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135825_ok,t135826_ok,t135827_ok,t135828_ok]
  decide +kernel
def t96943 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t96943_ok : checkTreeNode 11 72 10 [3,1,9,2,6,0,0,7,0,5] [] [] t96943 = true := by
  decide +kernel
def t96942 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t96942_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,0,7,0,5] [9] [] t96942 = true := by
  decide +kernel
def t96941 : CertTree := (.branch false t135822 [(2,t135823),(4,t135824)])
theorem t96941_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,8,7,5,6] [] [] t96941 = true := by
  dsimp only [t96941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135822_ok,t135823_ok,t135824_ok]
  decide +kernel
def t96940 : CertTree := (.conflictDup 3 5 8 10)
theorem t96940_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,8,7,5,6] [] [] t96940 = true := by
  decide +kernel
def t96939 : CertTree := (.conflictDup 2 4 8 10)
theorem t96939_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,8,7,5,6] [] [] t96939 = true := by
  decide +kernel
def t96938 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96938_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,8,7,5,6] [9] [] t96938 = true := by
  decide +kernel
def t96937 : CertTree := (.branch false t135819 [(2,t135820),(4,t135821)])
theorem t96937_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,9,7,5,6] [] [] t96937 = true := by
  dsimp only [t96937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135819_ok,t135820_ok,t135821_ok]
  decide +kernel
def t96936 : CertTree := (.conflictDup 3 5 8 10)
theorem t96936_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,0,7,5,6] [] [] t96936 = true := by
  decide +kernel
def t96935 : CertTree := (.conflictDup 2 4 8 10)
theorem t96935_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,0,7,5,6] [] [] t96935 = true := by
  decide +kernel
def t96934 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96934_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,0,7,5,6] [9] [] t96934 = true := by
  decide +kernel
def t96933 : CertTree := (.advance 3 5 t135818)
theorem t96933_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,9,7,5,6] [] [] t96933 = true := by
  dsimp only [t96933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135818_ok]
  decide +kernel
def t96932 : CertTree := (.advance 3 5 t135817)
theorem t96932_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,0,7,5,6] [] [] t96932 = true := by
  dsimp only [t96932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135817_ok]
  decide +kernel
def t96931 : CertTree := (.conflictDup 2 4 8 10)
theorem t96931_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,0,7,5,6] [] [] t96931 = true := by
  decide +kernel
def t96930 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96930_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,0,7,5,6] [9] [] t96930 = true := by
  decide +kernel
def t96929 : CertTree := (.branch false t135814 [(2,t135815),(4,t135816)])
theorem t96929_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,7,8,5,6] [] [] t96929 = true := by
  dsimp only [t96929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135814_ok,t135815_ok,t135816_ok]
  decide +kernel
def t96928 : CertTree := (.conflictDup 3 5 8 10)
theorem t96928_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,7,8,5,6] [] [] t96928 = true := by
  decide +kernel
def t96927 : CertTree := (.conflictDup 2 4 8 10)
theorem t96927_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,7,8,5,6] [] [] t96927 = true := by
  decide +kernel
def t96926 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96926_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,7,8,5,6] [9] [] t96926 = true := by
  decide +kernel
def t96925 : CertTree := (.branch false t135811 [(2,t135812),(4,t135813)])
theorem t96925_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,7,9,5,6] [] [] t96925 = true := by
  dsimp only [t96925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135811_ok,t135812_ok,t135813_ok]
  decide +kernel
def t96924 : CertTree := (.conflictDup 3 5 8 10)
theorem t96924_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,7,0,5,6] [] [] t96924 = true := by
  decide +kernel
def t96923 : CertTree := (.conflictDup 2 4 8 10)
theorem t96923_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,7,0,5,6] [] [] t96923 = true := by
  decide +kernel
def t96922 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t96922_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,7,0,5,6] [9] [] t96922 = true := by
  decide +kernel
def t96921 : CertTree := (.advance 3 5 t135810)
theorem t96921_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,7,9,5,6] [] [] t96921 = true := by
  dsimp only [t96921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135810_ok]
  decide +kernel
def t96920 : CertTree := (.advance 3 5 t135809)
theorem t96920_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,7,0,5,6] [] [] t96920 = true := by
  dsimp only [t96920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135809_ok]
  decide +kernel
def t96919 : CertTree := (.conflictDup 2 4 8 10)
theorem t96919_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,7,0,5,6] [] [] t96919 = true := by
  decide +kernel
def t96918 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t96918_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,7,0,5,6] [9] [] t96918 = true := by
  decide +kernel
def t96917 : CertTree := (.branch false t135806 [(2,t135807),(4,t135808)])
theorem t96917_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,9,8,5,6] [] [] t96917 = true := by
  dsimp only [t96917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135806_ok,t135807_ok,t135808_ok]
  decide +kernel
def t96916 : CertTree := (.conflictDup 3 5 8 10)
theorem t96916_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,0,8,5,6] [] [] t96916 = true := by
  decide +kernel
def t96915 : CertTree := (.conflictDup 2 4 8 10)
theorem t96915_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,0,8,5,6] [] [] t96915 = true := by
  decide +kernel
def t96914 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96914_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,0,8,5,6] [9] [] t96914 = true := by
  decide +kernel
def t96913 : CertTree := (.branch false t135803 [(2,t135804),(4,t135805)])
theorem t96913_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,8,9,5,6] [] [] t96913 = true := by
  dsimp only [t96913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135803_ok,t135804_ok,t135805_ok]
  decide +kernel
def t96912 : CertTree := (.conflictDup 3 5 8 10)
theorem t96912_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,8,0,5,6] [] [] t96912 = true := by
  decide +kernel
def t96911 : CertTree := (.conflictDup 2 4 8 10)
theorem t96911_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,8,0,5,6] [] [] t96911 = true := by
  decide +kernel
def t96910 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t96910_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,8,0,5,6] [9] [] t96910 = true := by
  decide +kernel
def t96909 : CertTree := (.advance 3 5 t135802)
theorem t96909_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,0,9,5,6] [] [] t96909 = true := by
  dsimp only [t96909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135802_ok]
  decide +kernel
def t96908 : CertTree := (.advance 3 5 t135801)
theorem t96908_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,9,0,5,6] [] [] t96908 = true := by
  dsimp only [t96908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135801_ok]
  decide +kernel
def t96907 : CertTree := (.conflictDup 2 4 8 10)
theorem t96907_ok : checkTreeNode 11 72 10 [3,1,9,2,8,7,0,0,5,6] [] [] t96907 = true := by
  decide +kernel
def t96906 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t96906_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,0,0,5,6] [9] [] t96906 = true := by
  decide +kernel
def t96905 : CertTree := (.branch false t135797 [(2,t135798),(5,t135799),(6,t135800)])
theorem t96905_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,0,8,5,6] [] [] t96905 = true := by
  dsimp only [t96905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135797_ok,t135798_ok,t135799_ok,t135800_ok]
  decide +kernel
def t96904 : CertTree := (.branch false t135793 [(2,t135794),(5,t135795),(7,t135796)])
theorem t96904_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,8,0,5,6] [] [] t96904 = true := by
  dsimp only [t96904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135793_ok,t135794_ok,t135795_ok,t135796_ok]
  decide +kernel
def t96903 : CertTree := (.branch false t135789 [(2,t135790),(6,t135791),(7,t135792)])
theorem t96903_ok : checkTreeNode 11 72 10 [3,1,0,2,7,8,0,0,5,6] [] [] t96903 = true := by
  dsimp only [t96903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135789_ok,t135790_ok,t135791_ok,t135792_ok]
  decide +kernel
def t96902 : CertTree := (.branch false t135786 [(2,t135787),(4,t135788)])
theorem t96902_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,8,6,5,7] [] [] t96902 = true := by
  dsimp only [t96902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135786_ok,t135787_ok,t135788_ok]
  decide +kernel
def t96901 : CertTree := (.conflictDup 3 5 7 9)
theorem t96901_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,8,6,5,7] [] [] t96901 = true := by
  decide +kernel
def t96900 : CertTree := (.conflictDup 1 4 8 10)
theorem t96900_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,8,6,5,7] [] [] t96900 = true := by
  decide +kernel
def t96899 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96899_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,8,6,5,7] [9] [] t96899 = true := by
  decide +kernel
def t96898 : CertTree := (.branch false t135783 [(2,t135784),(4,t135785)])
theorem t96898_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,9,6,5,7] [] [] t96898 = true := by
  dsimp only [t96898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135783_ok,t135784_ok,t135785_ok]
  decide +kernel
def t96897 : CertTree := (.conflictDup 3 5 7 9)
theorem t96897_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,0,6,5,7] [] [] t96897 = true := by
  decide +kernel
def t96896 : CertTree := (.conflictDup 1 4 8 10)
theorem t96896_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,0,6,5,7] [] [] t96896 = true := by
  decide +kernel
def t96895 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96895_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,0,6,5,7] [9] [] t96895 = true := by
  decide +kernel
def t96894 : CertTree := (.advance 3 5 t135782)
theorem t96894_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,9,6,5,7] [] [] t96894 = true := by
  dsimp only [t96894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135782_ok]
  decide +kernel
def t96893 : CertTree := (.advance 3 5 t135781)
theorem t96893_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,0,6,5,7] [] [] t96893 = true := by
  dsimp only [t96893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135781_ok]
  decide +kernel
def t96892 : CertTree := (.conflictDup 1 4 8 10)
theorem t96892_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,0,6,5,7] [] [] t96892 = true := by
  decide +kernel
def t96891 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96891_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,0,6,5,7] [9] [] t96891 = true := by
  decide +kernel
def t96890 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t96890_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,9,6,5,8] [] [] t96890 = true := by
  decide +kernel
def t96889 : CertTree := (.conflictDup 3 5 7 9)
theorem t96889_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,0,6,5,8] [] [] t96889 = true := by
  decide +kernel
def t96888 : CertTree := (.conflictDup 0 3 8 10)
theorem t96888_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,0,6,5,8] [] [] t96888 = true := by
  decide +kernel
def t96887 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96887_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,0,6,5,8] [9] [] t96887 = true := by
  decide +kernel
def t96886 : CertTree := (.branch false t135777 [(2,t135778),(5,t135779),(6,t135780)])
theorem t96886_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,0,6,5,8] [] [] t96886 = true := by
  dsimp only [t96886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135777_ok,t135778_ok,t135779_ok,t135780_ok]
  decide +kernel
def t96885 : CertTree := (.branch false t135774 [(2,t135775),(4,t135776)])
theorem t96885_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,6,8,5,7] [] [] t96885 = true := by
  dsimp only [t96885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135774_ok,t135775_ok,t135776_ok]
  decide +kernel
def t96884 : CertTree := (.branch false t135771 [(2,t135772),(5,t135773)])
theorem t96884_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,6,8,5,7] [] [] t96884 = true := by
  dsimp only [t96884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135771_ok,t135772_ok,t135773_ok]
  decide +kernel
def t96883 : CertTree := (.conflictDup 1 4 8 10)
theorem t96883_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,6,8,5,7] [] [] t96883 = true := by
  decide +kernel
def t96882 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96882_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,6,8,5,7] [9] [] t96882 = true := by
  decide +kernel
def t96881 : CertTree := (.conflictDup 5 7 7 9)
theorem t96881_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,6,9,5,7] [] [] t96881 = true := by
  decide +kernel
def t96880 : CertTree := (.branch false t135768 [(2,t135769),(7,t135770)])
theorem t96880_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,6,0,5,7] [] [] t96880 = true := by
  dsimp only [t96880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135768_ok,t135769_ok,t135770_ok]
  decide +kernel
def t96879 : CertTree := (.conflictDup 1 4 8 10)
theorem t96879_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,6,0,5,7] [] [] t96879 = true := by
  decide +kernel
def t96878 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t96878_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,6,0,5,7] [9] [] t96878 = true := by
  decide +kernel
def t96877 : CertTree := (.advance 3 5 t135767)
theorem t96877_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,6,9,5,7] [] [] t96877 = true := by
  dsimp only [t96877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135767_ok]
  decide +kernel
def t96876 : CertTree := (.advance 3 5 t135766)
theorem t96876_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,6,0,5,7] [] [] t96876 = true := by
  dsimp only [t96876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135766_ok]
  decide +kernel
def t96875 : CertTree := (.conflictDup 1 4 8 10)
theorem t96875_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,6,0,5,7] [] [] t96875 = true := by
  decide +kernel
def t96874 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t96874_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,6,0,5,7] [9] [] t96874 = true := by
  decide +kernel
def t59295 : CertTree := (.branch false t96947 [(2,t96948),(5,t96949),(6,t96950),(7,t96951)])
theorem t59295_ok : checkTreeNode 11 72 9 [3,1,0,2,6,0,0,0,7,5] [] [] t59295 = true := by
  dsimp only [t59295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96947_ok,t96948_ok,t96949_ok,t96950_ok,t96951_ok]
  decide +kernel
def t59294 : CertTree := (.branch false t96942 [(2,t96943),(5,t96944),(6,t96945),(8,t96946)])
theorem t59294_ok : checkTreeNode 11 72 9 [3,1,0,2,6,0,0,7,0,5] [] [] t59294 = true := by
  dsimp only [t59294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96942_ok,t96943_ok,t96944_ok,t96945_ok,t96946_ok]
  decide +kernel
def t59293 : CertTree := (.branch false t96938 [(2,t96939),(4,t96940),(5,t96941)])
theorem t59293_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,8,7,5,6] [] [] t59293 = true := by
  dsimp only [t59293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96938_ok,t96939_ok,t96940_ok,t96941_ok]
  decide +kernel
def t59292 : CertTree := (.branch false t96934 [(2,t96935),(4,t96936),(6,t96937)])
theorem t59292_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,0,7,5,6] [] [] t59292 = true := by
  dsimp only [t59292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96934_ok,t96935_ok,t96936_ok,t96937_ok]
  decide +kernel
def t59291 : CertTree := (.branch false t96930 [(2,t96931),(5,t96932),(6,t96933)])
theorem t59291_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,0,7,5,6] [] [] t59291 = true := by
  dsimp only [t59291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96930_ok,t96931_ok,t96932_ok,t96933_ok]
  decide +kernel
def t59290 : CertTree := (.conflictDup 1 4 8 10)
theorem t59290_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,0,7,5,6] [] [] t59290 = true := by
  decide +kernel
def t59289 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59289_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,0,7,5,6] [8] [] t59289 = true := by
  decide +kernel
def t59288 : CertTree := (.branch false t96926 [(2,t96927),(4,t96928),(5,t96929)])
theorem t59288_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,7,8,5,6] [] [] t59288 = true := by
  dsimp only [t59288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96926_ok,t96927_ok,t96928_ok,t96929_ok]
  decide +kernel
def t59287 : CertTree := (.branch false t96922 [(2,t96923),(4,t96924),(7,t96925)])
theorem t59287_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,7,0,5,6] [] [] t59287 = true := by
  dsimp only [t59287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96922_ok,t96923_ok,t96924_ok,t96925_ok]
  decide +kernel
def t59286 : CertTree := (.branch false t96918 [(2,t96919),(5,t96920),(7,t96921)])
theorem t59286_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,7,0,5,6] [] [] t59286 = true := by
  dsimp only [t59286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96918_ok,t96919_ok,t96920_ok,t96921_ok]
  decide +kernel
def t59285 : CertTree := (.conflictDup 1 4 8 10)
theorem t59285_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,7,0,5,6] [] [] t59285 = true := by
  decide +kernel
def t59284 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59284_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,7,0,5,6] [8] [] t59284 = true := by
  decide +kernel
def t59283 : CertTree := (.branch false t96914 [(2,t96915),(4,t96916),(6,t96917)])
theorem t59283_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,8,5,6] [] [] t59283 = true := by
  dsimp only [t59283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96914_ok,t96915_ok,t96916_ok,t96917_ok]
  decide +kernel
def t59282 : CertTree := (.branch false t96910 [(2,t96911),(4,t96912),(7,t96913)])
theorem t59282_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,8,0,5,6] [] [] t59282 = true := by
  dsimp only [t59282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96910_ok,t96911_ok,t96912_ok,t96913_ok]
  decide +kernel
def t59281 : CertTree := (.branch false t96906 [(2,t96907),(6,t96908),(7,t96909)])
theorem t59281_ok : checkTreeNode 11 72 9 [3,1,0,2,8,7,0,0,5,6] [] [] t59281 = true := by
  dsimp only [t59281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96906_ok,t96907_ok,t96908_ok,t96909_ok]
  decide +kernel
def t59280 : CertTree := (.conflictDup 1 4 8 10)
theorem t59280_ok : checkTreeNode 11 72 9 [3,1,8,2,0,7,0,0,5,6] [] [] t59280 = true := by
  decide +kernel
def t59279 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59279_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,0,5,6] [8] [] t59279 = true := by
  decide +kernel
def t59278 : CertTree := (.advance 3 5 t96905)
theorem t59278_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,8,5,6] [] [] t59278 = true := by
  dsimp only [t59278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96905_ok]
  decide +kernel
def t59277 : CertTree := (.advance 3 5 t96904)
theorem t59277_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,8,0,5,6] [] [] t59277 = true := by
  dsimp only [t59277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96904_ok]
  decide +kernel
def t59276 : CertTree := (.advance 3 5 t96903)
theorem t59276_ok : checkTreeNode 11 72 9 [3,1,0,2,7,8,0,0,5,6] [] [] t59276 = true := by
  dsimp only [t59276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96903_ok]
  decide +kernel
def t59275 : CertTree := (.conflictDup 1 4 8 10)
theorem t59275_ok : checkTreeNode 11 72 9 [3,1,8,2,7,0,0,0,5,6] [] [] t59275 = true := by
  decide +kernel
def t59274 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t59274_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,0,5,6] [8] [] t59274 = true := by
  decide +kernel
def t59273 : CertTree := (.branch false t96899 [(2,t96900),(4,t96901),(5,t96902)])
theorem t59273_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,8,6,5,7] [] [] t59273 = true := by
  dsimp only [t59273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96899_ok,t96900_ok,t96901_ok,t96902_ok]
  decide +kernel
def t59272 : CertTree := (.branch false t96895 [(2,t96896),(4,t96897),(6,t96898)])
theorem t59272_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,0,6,5,7] [] [] t59272 = true := by
  dsimp only [t59272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96895_ok,t96896_ok,t96897_ok,t96898_ok]
  decide +kernel
def t59271 : CertTree := (.branch false t96891 [(2,t96892),(5,t96893),(6,t96894)])
theorem t59271_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,0,6,5,7] [] [] t59271 = true := by
  dsimp only [t59271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96891_ok,t96892_ok,t96893_ok,t96894_ok]
  decide +kernel
def t59270 : CertTree := (.conflictDup 0 3 8 10)
theorem t59270_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,0,6,5,7] [] [] t59270 = true := by
  decide +kernel
def t59269 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59269_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,0,6,5,7] [8] [] t59269 = true := by
  decide +kernel
def t59268 : CertTree := (.branch false t96887 [(2,t96888),(4,t96889),(6,t96890)])
theorem t59268_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,6,5,8] [] [] t59268 = true := by
  dsimp only [t59268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96887_ok,t96888_ok,t96889_ok,t96890_ok]
  decide +kernel
def t59267 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t59267_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,8,6,5,0] [] [] t59267 = true := by
  decide +kernel
def t59266 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59266_ok : checkTreeNode 11 72 9 [3,1,0,2,8,7,0,6,5,0] [] [] t59266 = true := by
  decide +kernel
def t59265 : CertTree := (.conflictDup 1 4 7 9)
theorem t59265_ok : checkTreeNode 11 72 9 [3,1,8,2,0,7,0,6,5,0] [] [] t59265 = true := by
  decide +kernel
def t59264 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t59264_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,6,5,0] [8] [] t59264 = true := by
  decide +kernel
def t59263 : CertTree := (.advance 3 5 t96886)
theorem t59263_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,6,5,8] [] [] t59263 = true := by
  dsimp only [t59263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96886_ok]
  decide +kernel
def t59262 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931439882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2),(8,p 0x5294)] [])
theorem t59262_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,8,6,5,0] [] [] t59262 = true := by
  decide +kernel
def t59261 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59261_ok : checkTreeNode 11 72 9 [3,1,0,2,7,8,0,6,5,0] [] [] t59261 = true := by
  decide +kernel
def t59260 : CertTree := (.conflictDup 1 4 7 9)
theorem t59260_ok : checkTreeNode 11 72 9 [3,1,8,2,7,0,0,6,5,0] [] [] t59260 = true := by
  decide +kernel
def t59259 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t59259_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,6,5,0] [8] [] t59259 = true := by
  decide +kernel
def t59258 : CertTree := (.branch false t96882 [(2,t96883),(4,t96884),(5,t96885)])
theorem t59258_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,6,8,5,7] [] [] t59258 = true := by
  dsimp only [t59258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96882_ok,t96883_ok,t96884_ok,t96885_ok]
  decide +kernel
def t59257 : CertTree := (.branch false t96878 [(2,t96879),(4,t96880),(7,t96881)])
theorem t59257_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,6,0,5,7] [] [] t59257 = true := by
  dsimp only [t59257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96878_ok,t96879_ok,t96880_ok,t96881_ok]
  decide +kernel
def t59256 : CertTree := (.branch false t96874 [(2,t96875),(5,t96876),(7,t96877)])
theorem t59256_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,6,0,5,7] [] [] t59256 = true := by
  dsimp only [t59256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96874_ok,t96875_ok,t96876_ok,t96877_ok]
  decide +kernel
def t59255 : CertTree := (.conflictDup 0 3 8 10)
theorem t59255_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,6,0,5,7] [] [] t59255 = true := by
  decide +kernel
def t59254 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59254_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,6,0,5,7] [8] [] t59254 = true := by
  decide +kernel
def t30179 : CertTree := (.advance 3 5 t59295)
theorem t30179_ok : checkTreeNode 11 72 8 [3,1,0,2,6,0,0,0,7,5] [] [] t30179 = true := by
  dsimp only [t30179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59295_ok]
  decide +kernel
def t30178 : CertTree := (.advance 3 5 t59294)
theorem t30178_ok : checkTreeNode 11 72 8 [3,1,0,2,6,0,0,7,0,5] [] [] t30178 = true := by
  dsimp only [t30178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59294_ok]
  decide +kernel
def t30177 : CertTree := (.dual 9 [(1,p 0xaaa520e44731439882c518828c2),(2,p 0x4c8420318c),(1,p 0x4a52)] [])
theorem t30177_ok : checkTreeNode 11 72 8 [3,1,0,2,6,0,7,0,0,5] [] [] t30177 = true := by
  decide +kernel
def t30176 : CertTree := (.dual 9998 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0x9a239ce),(833,p 0x264210),(2500,p 0x4a52)] [])
theorem t30176_ok : checkTreeNode 11 72 8 [3,1,0,2,6,7,0,0,0,5] [] [] t30176 = true := by
  decide +kernel
def t30175 : CertTree := (.conflictDup 1 3 3 5)
theorem t30175_ok : checkTreeNode 11 72 8 [3,1,7,2,6,0,0,0,0,5] [] [] t30175 = true := by
  decide +kernel
def t30174 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t30174_ok : checkTreeNode 11 72 8 [3,1,0,2,6,0,0,0,0,5] [7] [] t30174 = true := by
  decide +kernel
def t30173 : CertTree := (.branch false t59289 [(2,t59290),(4,t59291),(5,t59292),(6,t59293)])
theorem t30173_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,7,5,6] [] [] t30173 = true := by
  dsimp only [t30173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59289_ok,t59290_ok,t59291_ok,t59292_ok,t59293_ok]
  decide +kernel
def t30172 : CertTree := (.branch false t59284 [(2,t59285),(4,t59286),(5,t59287),(7,t59288)])
theorem t30172_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,7,0,5,6] [] [] t30172 = true := by
  dsimp only [t30172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59284_ok,t59285_ok,t59286_ok,t59287_ok,t59288_ok]
  decide +kernel
def t30171 : CertTree := (.branch false t59279 [(2,t59280),(4,t59281),(6,t59282),(7,t59283)])
theorem t30171_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,0,0,5,6] [] [] t30171 = true := by
  dsimp only [t30171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59279_ok,t59280_ok,t59281_ok,t59282_ok,t59283_ok]
  decide +kernel
def t30170 : CertTree := (.branch false t59274 [(2,t59275),(5,t59276),(6,t59277),(7,t59278)])
theorem t30170_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,0,0,5,6] [] [] t30170 = true := by
  dsimp only [t30170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59274_ok,t59275_ok,t59276_ok,t59277_ok,t59278_ok]
  decide +kernel
def t30169 : CertTree := (.conflictDup 0 3 8 10)
theorem t30169_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,0,0,5,6] [] [] t30169 = true := by
  decide +kernel
def t30168 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t30168_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,0,5,6] [7] [] t30168 = true := by
  decide +kernel
def t30167 : CertTree := (.branch false t59269 [(2,t59270),(4,t59271),(5,t59272),(6,t59273)])
theorem t30167_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,6,5,7] [] [] t30167 = true := by
  dsimp only [t30167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59269_ok,t59270_ok,t59271_ok,t59272_ok,t59273_ok]
  decide +kernel
def t30166 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t30166_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,7,6,5,0] [] [] t30166 = true := by
  decide +kernel
def t30165 : CertTree := (.branch false t59264 [(2,t59265),(4,t59266),(6,t59267),(9,t59268)])
theorem t30165_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,0,6,5,0] [] [] t30165 = true := by
  dsimp only [t30165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59264_ok,t59265_ok,t59266_ok,t59267_ok,t59268_ok]
  decide +kernel
def t30164 : CertTree := (.branch false t59259 [(2,t59260),(5,t59261),(6,t59262),(9,t59263)])
theorem t30164_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,0,6,5,0] [] [] t30164 = true := by
  dsimp only [t30164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59259_ok,t59260_ok,t59261_ok,t59262_ok,t59263_ok]
  decide +kernel
def t30163 : CertTree := (.conflictDup 0 3 7 9)
theorem t30163_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,0,6,5,0] [] [] t30163 = true := by
  decide +kernel
def t30162 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t30162_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,6,5,0] [7] [] t30162 = true := by
  decide +kernel
def t30161 : CertTree := (.branch false t59254 [(2,t59255),(4,t59256),(5,t59257),(7,t59258)])
theorem t30161_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,6,0,5,7] [] [] t30161 = true := by
  dsimp only [t30161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59254_ok,t59255_ok,t59256_ok,t59257_ok,t59258_ok]
  decide +kernel
def t30160 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t30160_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,6,7,5,0] [] [] t30160 = true := by
  decide +kernel
def t30159 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30159_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,6,0,5,0] [] [] t30159 = true := by
  decide +kernel
def t30158 : CertTree := (.dual 9 [(1,p 0x1529492a520e44731439882c518828c2),(2,p 0x14a508420318c)] [])
theorem t30158_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,6,0,5,0] [] [] t30158 = true := by
  decide +kernel
def t30157 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30157_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,6,0,5,0] [] [] t30157 = true := by
  decide +kernel
def t30156 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30156_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,6,0,5,0] [7] [] t30156 = true := by
  decide +kernel
def t12412 : CertTree := (.branch false t30174 [(2,t30175),(5,t30176),(6,t30177),(7,t30178),(8,t30179)])
theorem t12412_ok : checkTreeNode 11 72 7 [3,1,0,2,6,0,0,0,0,5] [] [] t12412 = true := by
  dsimp only [t12412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30174_ok,t30175_ok,t30176_ok,t30177_ok,t30178_ok,t30179_ok]
  decide +kernel
def t12411 : CertTree := (.dual 30 [(1,p 0x155555511ca40c51852882942),(2,p 0x5555513c62902946),(2,p 0x2aa9e79a2948),(1,p 0xa4a479a294a)] [])
theorem t12411_ok : checkTreeNode 11 72 7 [3,1,6,2,0,0,0,0,0,5] [] [] t12411 = true := by
  decide +kernel
def t12410 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t12410_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,0,0,5] [6] [] t12410 = true := by
  decide +kernel
def t12409 : CertTree := (.branch false t30168 [(2,t30169),(4,t30170),(5,t30171),(6,t30172),(7,t30173)])
theorem t12409_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,0,5,6] [] [] t12409 = true := by
  dsimp only [t12409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30168_ok,t30169_ok,t30170_ok,t30171_ok,t30172_ok,t30173_ok]
  decide +kernel
def t12408 : CertTree := (.branch false t30162 [(2,t30163),(4,t30164),(5,t30165),(6,t30166),(9,t30167)])
theorem t12408_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,6,5,0] [] [] t12408 = true := by
  dsimp only [t12408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30162_ok,t30163_ok,t30164_ok,t30165_ok,t30166_ok,t30167_ok]
  decide +kernel
def t12407 : CertTree := (.branch false t30156 [(2,t30157),(4,t30158),(5,t30159),(7,t30160),(9,t30161)])
theorem t12407_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,6,0,5,0] [] [] t12407 = true := by
  dsimp only [t12407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30156_ok,t30157_ok,t30158_ok,t30159_ok,t30160_ok,t30161_ok]
  decide +kernel
end Pure11L72
